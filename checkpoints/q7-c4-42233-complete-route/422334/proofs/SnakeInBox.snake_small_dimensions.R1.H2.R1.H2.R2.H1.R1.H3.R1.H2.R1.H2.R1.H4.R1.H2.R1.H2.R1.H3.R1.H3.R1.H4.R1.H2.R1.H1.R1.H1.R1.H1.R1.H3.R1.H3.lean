import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2398691 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080783412) (lf 155653) (lf 155653)) (lf 4228243495) (lf 14966989007) (lf 2089147)) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 12765570287955625000986) (lf 3195139)) (node (lf 10537361557) (lf 106115557138605) (lf 15839297700) (lf 3522875)) (node (lf 10846928735012479320070) (lf 97322144410151951708749891) (lf 17114718443) (lf 3359103))) (node (node (node (lf 1220741) (lf 16107044881) (lf 1220741) (lf 1220741)) (lf 62125695672361) (lf 16174948557) (lf 16980484285)) (node (node (lf 99516339626131) (lf 117661166649416) (lf 99516339626131) (lf 99516339626131)) (lf 4362543145) (lf 16980353243) (lf 3293453)) (node (lf 10805829787) (lf 35738356244511) (lf 59930565173291) (lf 3457359)) (node (lf 89464347826477860678582308) (lf 1630279) (lf 111225898279995991998988336) (lf 12080021509))) (node (node (node (lf 9887797121271134814212) (lf 128654135607336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3557187619) (lf 14295793812) (lf 17114587327)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 1116994424628740264) (lf 69825364418639) (lf 3227941)) (node (lf 12953329821) (lf 106115691372703) (lf 68726792478765) (lf 3441003)) (node (lf 96218878664867) (lf 114362699776136) (lf 958515) (lf 16643981317))) (node (node (node (lf 1433745) (lf 139650057355316) (lf 1433745) (lf 1433745)) (lf 103366442524820) (lf 8120885321) (lf 17249067249)) (node (node (lf 50031738707987) (lf 138555109113976) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 17248788689) (lf 3522861)) (node (lf 10773096719422698307588) (lf 96718788228420168508112928) (lf 9298240007368015970476) (lf 3252619)) (node (lf 11879686315) (lf 100344827939109294114947140) (lf 8523800663) (lf 13422878792)))) (node (node (node (node (lf 1204359) (lf 12483436602) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 16040714443) (lf 1144052859522465978)) (node (node (lf 5570207763) (lf 138550948364346) (lf 5570207763) (lf 5570207763)) (lf 66524279136309) (lf 999920078253801626) (lf 3293443)) (node (lf 12684861589) (lf 139101174472861) (lf 15973531814) (lf 3350935)) (node (lf 11745435815) (lf 111063963566275) (lf 17114718383) (lf 3473791))) (node (node (node (lf 188423) (lf 16912449553) (lf 188423) (lf 188423)) (lf 132503030849705) (lf 6107603027) (lf 2089087)) (node (node (lf 810733704834072708) (lf 136352864600136) (lf 810733704834072708) (lf 810733704834072708)) (lf 106115288719541) (lf 14832804045) (lf 3244303)) (node (lf 10671579287) (lf 69823350956079) (lf 13355938164705535475754) (lf 3424597)) (node (lf 97318121824421) (lf 13893181639) (lf 132507191877809) (lf 12482723845))) (node (node (node (lf 1417373) (lf 139649252048936) (lf 1417373) (lf 1417373)) (lf 3691405331) (lf 6376054867) (lf 70927023841393)) (node (node (lf 2214780949) (lf 128657491050586) (lf 2214780949) (lf 2214780949)) (lf 34638710399019) (lf 14967038159) (lf 3227943)) (node (lf 2885984291) (lf 105015911309487) (lf 13429788193594314162220) (lf 3285391)) (node (lf 102816082649251) (lf 50033081278531) (lf 811059) (lf 17046683653))) (node (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 93696104730989123407855654) (lf 696393) (lf 17249050873)) (node (lf 102815008792731) (lf 35738221977645) (lf 140752388325536) (lf 3424565)) (node (lf 11611185315) (lf 106115557105825) (lf 62129856929839) (lf 3449251)) (node (lf 12685025453) (lf 14832771277) (lf 8121147497) (lf 14362402902)))) (node (node (node (node (lf 1597587) (lf 13422960712) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 8781650092566125297862) (lf 14020102025498824900700)) (node (node (lf 84672462880915) (lf 117660629778496) (lf 84672462880915) (lf 84672462880915)) (lf 3825655849) (lf 51133398294557) (lf 3482023)) (node (lf 1302559) (lf 9298023808194401697964) (lf 66528037642281) (lf 3473729)) (node (lf 12282290339) (lf 13490495683) (lf 70926084202605) (lf 3309953))) (node (node (node (lf 1368199) (lf 98967321215016) (lf 1368199) (lf 1368199)) (lf 132504104607913) (lf 6107586579) (lf 14093889002893308837950)) (node (node (lf 3691241495) (lf 119860995244116) (lf 3691241495) (lf 3691241495)) (lf 136902151184567) (lf 16980353181) (lf 3227927)) (node (lf 14966579351) (lf 69823216705567) (lf 16040960235) (lf 3391835)) (node (lf 828755251310133384) (lf 7896134315035445444742) (lf 1153054011731837104) (lf 14227767301))) (node (node (node (lf 253969) (lf 109963242962996) (lf 253969) (lf 253969)) (lf 93091568025198314593337364) (lf 122609976533143) (lf 70927023743041)) (node (node (lf 270357) (lf 139652607492186) (lf 270357) (lf 270357)) (lf 11584825526706189451290) (lf 17114587295) (lf 3424553)) (node (lf 6644129827) (lf 140200551833759) (lf 15906726061) (lf 3441009)) (node (lf 1417261) (lf 1053955576194228418) (lf 8121131093) (lf 11274616839))) (node (node (node (lf 139273) (lf 131953610063926) (lf 139273) (lf 139273)) (lf 93696104730988573316399126) (lf 1794139) (lf 17249050817)) (node (lf 1286173) (lf 68723570810925) (lf 7181459523) (lf 3408183)) (node (lf 12148088997) (lf 9445602264933595545760) (lf 69826438324271) (lf 3219847)) (node (lf 15906349229) (lf 15906611405) (lf 17181909176) (lf 16643981319)))) (node (node (node (node (lf 172037) (lf 14362484822) (lf 172037) (lf 172037)) (lf 8781505959783715651750) (lf 12396576851988690042896) (lf 14020088509751603462204)) (node (node (lf 46732801122323) (lf 136352327729216) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023605) (lf 68725718556701) (lf 3178765)) (node (lf 6375596059) (lf 9298023808193998979228) (lf 61030211084387) (lf 3424585)) (node (lf 26940786663461) (lf 13758963909) (lf 70926084186161) (lf 139269))) (node (node (node (lf 900799099506311300) (lf 109962437656616) (lf 900799099506311300) (lf 900799099506311300)) (lf 8855301943827497287824) (lf 102762974726246480931749908) (lf 17249067199)) (node (node (lf 84023517546408279781031942) (lf 138552693194836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136901614280873) (lf 1826911) (lf 3244315)) (node (lf 4362346527) (lf 106115691405495) (lf 68727060930667) (lf 3318163)) (node (lf 58827831894059) (lf 114912455614601) (lf 1153054011597390000) (lf 14630469637))) (node (node (node (lf 647199) (lf 128654940913716) (lf 647199) (lf 647199)) (lf 103916265447589) (lf 122060220711062) (lf 70926621089857)) (node (node (lf 10330428900450144256008) (lf 139653681234026) (lf 10330428900450144256008) (lf 10330428900450144256008)) (lf 1548349) (lf 14967087313) (lf 3162411)) (node (lf 93469629776035) (lf 70922862469153) (lf 139104396091597) (lf 3359091)) (node (lf 7315267629) (lf 6241755211) (lf 7852433461) (lf 12214919222))) (node (node (node (lf 1187977) (lf 105565599039546) (lf 1187977) (lf 1187977)) (lf 104465954168998) (lf 51133398212635) (lf 17248952513)) (node (lf 4093911069) (lf 106115557187757) (lf 1933508) (lf 3359035)) (node (lf 30239321546787) (lf 1597507) (lf 16175194319) (lf 3441021)) (node (lf 7449485359) (lf 7449862223) (lf 2072795) (lf 17046757502))))) (node (node (node (node (node (lf 286727) (lf 12214255633) (lf 286727) (lf 286727)) (lf 7449468967) (lf 16040730831) (lf 1925339)) (node (node (lf 1543675923) (lf 128655343566906) (lf 1543675923) (lf 1543675923)) (lf 35737953558581) (lf 12765570287955624935450) (lf 3219847)) (node (lf 10805813397) (lf 106115557138589) (lf 16040648871) (lf 3277117)) (node (lf 96218610196643) (lf 13356277955) (lf 16040943823) (lf 3383707))) (node (node (node (lf 1351813) (lf 16107315312) (lf 1351813) (lf 1351813)) (lf 62126769446957) (lf 16174948553) (lf 16980353213)) (node (node (lf 117108525670547) (lf 119860189937736) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023593) (lf 14832853149) (lf 3326221)) (node (lf 10805829783) (lf 69823350956091) (lf 59930564976683) (lf 3342673)) (node (lf 89464347790445215167578120) (lf 43435608825923) (lf 111225898279995991730552880) (lf 12080685108))) (node (node (node (lf 1286289) (lf 131952670539816) (lf 1286289) (lf 1286289)) (lf 3557187603) (lf 120960574849172) (lf 1153061708313116862)) (node (node (lf 819742003734659206) (lf 136353804124246) (lf 819742003734659206) (lf 819742003734659206)) (lf 1116998273120780456) (lf 69825364418591) (lf 3309861)) (node (lf 864779649745649808) (lf 140200686117047) (lf 68727060930637) (lf 3457387)) (node (lf 102816082665643) (lf 1663051) (lf 974947) (lf 16644087928))) (node (node (node (lf 1695889) (lf 102266795671606) (lf 1695889) (lf 1695889)) (lf 101167217803412) (lf 712777) (lf 141304358904001)) (node (node (lf 10404224882845128286226) (lf 139654620758136) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860085) (lf 14832771233) (lf 3440943)) (node (lf 10773132750418740527108) (lf 106115691389089) (lf 1957999) (lf 3375481)) (node (lf 11611234469) (lf 13758980293) (lf 8523800631) (lf 14227767303)))) (node (node (node (node (lf 1335431) (lf 12885426193) (lf 1335431) (lf 1335431)) (lf 16040468655) (lf 14966972615) (lf 2072701)) (node (node (lf 10134659219) (lf 139650460008506) (lf 10134659219) (lf 10134659219)) (lf 35737953558569) (lf 1810525) (lf 3350935)) (node (lf 14832345237) (lf 139100905971885) (lf 1622182) (lf 3375425)) (node (lf 12282306727) (lf 1613893) (lf 9372026984762365821102) (lf 3506559))) (node (node (node (lf 319495) (lf 16912621692) (lf 319495) (lf 319495)) (lf 132504104607919) (lf 5704933443) (lf 69826438225983)) (node (node (lf 954848892909928580) (lf 138551887888456) (lf 954848892909928580) (lf 954848892909928580)) (lf 101717107974313) (lf 16980353237) (lf 3260687)) (node (lf 12819095707) (lf 69823350956063) (lf 13355938164705535279146) (lf 3424599)) (node (lf 101716168335525) (lf 14430052551) (lf 141303419347153) (lf 12885426181))) (node (node (node (lf 1679517) (lf 100067638165556) (lf 1679517) (lf 1679517)) (lf 1482805) (lf 6376054807) (lf 70927023841345)) (node (node (lf 188437) (lf 131956025983066) (lf 188437) (lf 188437)) (lf 34638710399003) (lf 17114587351) (lf 3309863)) (node (lf 6644080675) (lf 105015911309471) (lf 16175177963) (lf 3342703)) (node (lf 129204361715875) (lf 58829979639883) (lf 679987) (lf 17046741118))) (node (node (node (lf 1695903) (lf 117659958689846) (lf 1695903) (lf 1695903)) (lf 93696104730989123407855638) (lf 991317) (lf 141304224751809)) (node (lf 102815008776339) (lf 68723839311925) (lf 1153043565163184288) (lf 3473717)) (node (lf 12148056227) (lf 141300197695649) (lf 69826572574799) (lf 3473785)) (node (lf 15906250925) (lf 15906513101) (lf 113643749955258445950943288) (lf 14630469639)))) (node (node (node (node (lf 1597603) (lf 14227767313) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 1712209) (lf 14020102025498824900668)) (node (node (lf 1220629) (lf 119859653066816) (lf 1220629) (lf 1220629)) (lf 8120639543) (lf 68725718605901) (lf 3514795)) (node (lf 4228128799) (lf 9298023808194401697948) (lf 62129453998121) (lf 3522881)) (node (lf 12282355879) (lf 13758931139) (lf 62129856946257) (lf 57349))) (node (node (node (lf 1630343) (lf 100066832859176) (lf 1630343) (lf 1630343)) (lf 7084346957107568115856) (lf 1744981) (lf 14093889002892771967038)) (node (node (lf 5838921751) (lf 128657088397396) (lf 5838921751) (lf 5838921751)) (lf 136901614297257) (lf 139103053717709) (lf 3424537)) (node (lf 14966841503) (lf 69823216672815) (lf 15906726059) (lf 3440987)) (node (lf 828759099802173576) (lf 1646665) (lf 1085498367919390896) (lf 14228168788))) (node (node (node (lf 385041) (lf 116560312827956) (lf 385041) (lf 385041)) (lf 93091568007182266614972436) (lf 14899929286) (lf 70926889590897)) (node (node (lf 172041) (lf 131957099724906) (lf 172041) (lf 172041)) (lf 11584834533905444192282) (lf 140202699579599) (lf 3457321)) (node (lf 11208532131) (lf 7084410014100092207262) (lf 16980517101) (lf 3457393)) (node (lf 3020251173) (lf 1053962173398221003) (lf 8121131061) (lf 12080021511))) (node (node (node (lf 270353) (lf 136351656640566) (lf 270353) (lf 270353)) (lf 105015777091751) (lf 52233044189267) (lf 17249018097)) (node (lf 1946378261) (lf 68723570810909) (lf 7181459491) (lf 3424567)) (node (lf 12148121765) (lf 9445602264933595480224) (lf 13503521126143666798638) (lf 3375485)) (node (lf 8707709976289488486564) (lf 1695823) (lf 2039992) (lf 16644104312)))) (node (node (node (node (lf 303109) (lf 14630469649) (lf 303109) (lf 303109)) (lf 1450033) (lf 14027448521) (lf 17249050861)) (node (node (lf 3557007381) (lf 138551351017536) (lf 3557007381) (lf 3557007381)) (lf 3825639465) (lf 12839352759550854397980) (lf 3195149)) (node (lf 4228112407) (lf 1564735) (lf 61030211084363) (lf 3490121)) (node (lf 57727649128487) (lf 14295834821) (lf 62129722499121) (lf 1187845))) (node (node (node (lf 237585) (lf 116559507521576) (lf 237585) (lf 237585)) (lf 8855301943827363070096) (lf 121510330671253) (lf 141304358756543)) (node (node (lf 100615985488019) (lf 139652204838996) (lf 100615985488019) (lf 100615985488019)) (lf 136902151184553) (lf 69825364451415) (lf 3277083)) (node (lf 4362346525) (lf 106115691405487) (lf 62129722712141) (lf 3514795)) (node (lf 58827831861283) (lf 936859236700815496) (lf 974965) (lf 15704342533))) (node (node (node (lf 647215) (lf 131953475846196) (lf 647215) (lf 647215)) (lf 101716973625493) (lf 122060220711062) (lf 14167680481138641338432)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 17248805085) (lf 3195179)) (node (lf 1351717) (lf 96718788228421268288241712) (lf 139104396091565) (lf 3391859)) (node (lf 7315234853) (lf 6241787981) (lf 8523817079) (lf 12482723847))) (node (node (node (lf 1319057) (lf 109963645616186) (lf 1319057) (lf 1319057)) (lf 104465954168982) (lf 52232909905947) (lf 9482770506747171700928)) (node (lf 6241394717) (lf 106115557187741) (lf 1933476) (lf 3391803)) (node (lf 30239724216359) (lf 5033730115) (lf 16175194287) (lf 3473789)) (node (lf 3154468903) (lf 100949364644900102929465414) (lf 2072763) (lf 11274616849))))) (node (node (node (node (node (lf 548899) (lf 12215001142) (lf 548899) (lf 548899)) (lf 91277957943850287122169894) (lf 13893198023) (lf 1925307)) (node (node (lf 1812111379) (lf 131953878499386) (lf 1812111379) (lf 1812111379)) (lf 31339772813353) (lf 12765561280206010400794) (lf 3227907)) (node (lf 12684894365) (lf 139101174472885) (lf 1949894) (lf 3162431)) (node (lf 11342766243) (lf 13624713411) (lf 16040943791) (lf 3408255))) (node (node (node (lf 1613957) (lf 16643981329) (lf 1613957) (lf 1613957)) (lf 62126769446953) (lf 8855378520966094717072) (lf 141304224653533)) (node (node (lf 117110136283283) (lf 128656283091016) (lf 117110136283283) (lf 117110136283283)) (lf 8120705081) (lf 121510733455565) (lf 3162383)) (node (lf 12819112095) (lf 35738356211743) (lf 58830516477995) (lf 3375445)) (node (lf 89464347826477860678582280) (lf 13490512067) (lf 111225898279994892218925104) (lf 12214255621))) (node (node (node (lf 1417361) (lf 136350717116456) (lf 1417361) (lf 1417361)) (lf 3959873587) (lf 120960574849172) (lf 2105473)) (node (node (lf 963857191810515078) (lf 138552827412566) (lf 963857191810515078) (lf 963857191810515078)) (lf 1116998273120764072) (lf 14967070935) (lf 3162407)) (node (lf 1335331) (lf 140200686117039) (lf 68727060930605) (lf 3309933)) (node (lf 102815948431523) (lf 50032947060803) (lf 974899) (lf 16912449541))) (node (node (node (lf 1302663) (lf 105565330604086) (lf 1302663) (lf 1302663)) (lf 103366241058964) (lf 991319) (lf 17249067201)) (node (node (lf 10404368998033204142098) (lf 139654889193596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860077) (lf 140752388325584) (lf 3375413)) (node (lf 95119098552483) (lf 141300197744825) (lf 69826572574827) (lf 3408249)) (node (lf 15906218155) (lf 15906480331) (lf 7986667575) (lf 14228185172)))) (node (node (node (node (lf 1597575) (lf 12886089792) (lf 1597575) (lf 1597575)) (lf 11745452199) (lf 16040714439) (lf 70926889492573)) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (lf 4362543159) (lf 51133398294605) (lf 3416479)) (node (lf 14832607389) (lf 139100905971869) (lf 15973531814) (lf 3408193)) (node (lf 100617059360931) (lf 42336097181763) (lf 1974385) (lf 3539327))) (node (node (node (lf 1122439) (lf 17046683665) (lf 1122439) (lf 1122439)) (lf 132503030833321) (lf 6107619411) (lf 14093889002893308969054)) (node (node (lf 1237015) (lf 139651399532616) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 14832803997) (lf 3293455)) (node (lf 14966579355) (lf 69823216705591) (lf 13355929156955920744490) (lf 3178841)) (node (lf 828759099802173604) (lf 14430036163) (lf 132507057660081) (lf 13422362629))) (node (node (node (lf 1679533) (lf 102266661453876) (lf 1679533) (lf 1679533)) (lf 93089501971846011145191444) (lf 7986667543) (lf 70927023808625)) (node (node (lf 270359) (lf 136354072559706) (lf 270359) (lf 270359)) (lf 11584834534455804051498) (lf 14967038111) (lf 3375401)) (node (lf 2886000675) (lf 140200551866551) (lf 16980484331) (lf 3375473)) (node (lf 1053937981860438178) (lf 58829979607107) (lf 13651122103079349665842) (lf 1187847))) (node (node (node (lf 1695919) (lf 119858981978166) (lf 1695919) (lf 1695919)) (lf 93696104703966975552176150) (lf 991305) (lf 17249050865)) (node (lf 837756402579759250) (lf 68723839311917) (lf 140752388227232) (lf 3522869)) (node (lf 99517413531813) (lf 7121298999747529801888) (lf 69826572574767) (lf 3539321)) (node (lf 12684992677) (lf 14832738501) (lf 2097401) (lf 15704342535)))) (node (node (node (node (lf 873787397950718084) (lf 14228267092) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 62127843434569) (lf 14020102025498824769596)) (node (node (lf 3556941843) (lf 128655746220096) (lf 3556941843) (lf 3556941843)) (lf 35737953542185) (lf 68725718605853) (lf 3547567)) (node (lf 6375612447) (lf 9298023808194401632412) (lf 66527500509225) (lf 3547567)) (node (lf 6715398561535624495238) (lf 14295802051) (lf 62129856946225) (lf 1105925))) (node (node (node (lf 4899282953) (lf 102265856147496) (lf 4899282953) (lf 4899282953)) (lf 8855234388183685070992) (lf 51132995624981) (lf 14093884494345342271550)) (node (node (lf 47832446984211) (lf 131955623329876) (lf 47832446984211) (lf 47832446984211)) (lf 106115288703145) (lf 139103053717661) (lf 3162395)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 1071986469458493610) (lf 3490139)) (node (lf 1400875) (lf 99135754491495030974873608) (lf 9445818464107209818288) (lf 14362001413))) (node (node (node (lf 647185) (lf 117659824472116) (lf 647185) (lf 647185)) (lf 93091568025196665124454420) (lf 14899929238) (lf 70926889590849)) (node (node (lf 466965) (lf 136355146301546) (lf 466965) (lf 466965)) (lf 12550758555) (lf 140202699579551) (lf 3506473)) (node (lf 11476967587) (lf 9371810785588751483038) (lf 16175177933) (lf 3482023)) (node (lf 7315234859) (lf 1053962173263995074) (lf 8389566549) (lf 12080701492))) (node (node (node (lf 401425) (lf 138550679928886) (lf 401425) (lf 401425)) (lf 101717107859607) (lf 52233044189211) (lf 141303956250817)) (node (lf 6241361947) (lf 95507501207548606221221916) (lf 1594332548849745954) (lf 3473719)) (node (lf 6641602578041397330052) (lf 9445602264933327044768) (lf 16175194347) (lf 3391869)) (node (lf 1433647) (lf 6376005711) (lf 2089213) (lf 16912449543)))) (node (node (node (node (lf 565253) (lf 15704342545) (lf 565253) (lf 565253)) (lf 62125695688745) (lf 16174948559) (lf 17249050845)) (node (node (lf 5704687637) (lf 139650862661696) (lf 5704687637) (lf 5704687637)) (lf 66524279119913) (lf 14832853205) (lf 3244301)) (node (lf 6375596055) (lf 35738356244535) (lf 61030211084331) (lf 3457357)) (node (lf 57727649128485) (lf 14295867589) (lf 111225898279995991999184976) (lf 1187973))) (node (node (node (lf 368657) (lf 117659019165736) (lf 368657) (lf 368657)) (lf 3691421747) (lf 14765695172) (lf 17114718431)) (node (node (lf 118208171532435) (lf 119861129461846) (lf 118208171532435) (lf 118208171532435)) (lf 864792845495992488) (lf 69825364451407) (lf 3178789)) (node (lf 10805829789) (lf 106115691405471) (lf 62129722712109) (lf 3195235)) (node (lf 10994736874783114616866) (lf 110514207752328) (lf 958563) (lf 15704563818))) (node (node (node (lf 9961593105864873607174) (lf 136351522422836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996881045) (lf 8120885333) (lf 17249067261)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311931) (lf 14967087265) (lf 3244331)) (node (lf 29139809902627) (lf 96718788228421268288241696) (lf 16980484301) (lf 3424627)) (node (lf 7315365933) (lf 7315497029) (lf 8121147479) (lf 12885426183))) (node (node (node (lf 1450129) (lf 116560715481146) (lf 1450129) (lf 1450129)) (lf 101167352037526) (lf 52232909840411) (lf 3162371)) (node (lf 6241361941) (lf 103916399665325) (lf 15839297700) (lf 3440955)) (node (lf 30239724199971) (lf 6644342851) (lf 140203907735759) (lf 3506557)) (node (lf 4228243499) (lf 14027448523) (lf 2089195) (lf 11275477032))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482723857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 14966972619) (lf 1794235)) (node (node (lf 3422724115) (lf 136351925076026) (lf 3422724115) (lf 3422724115)) (lf 3825655861) (lf 12765570287405265141786) (lf 3252619)) (node (lf 14832378013) (lf 139101174472877) (lf 1949862) (lf 3277119)) (node (lf 100617059377319) (lf 13624729795) (lf 17114718415) (lf 3441023))) (node (node (node (lf 73735) (lf 16644186232) (lf 73735) (lf 73735)) (lf 106114751783085) (lf 5839167571) (lf 1153060608667254972)) (node (node (lf 117110136348821) (lf 131954818023496) (lf 117110136348821) (lf 117110136348821)) (lf 8120639529) (lf 121510733455517) (lf 3211535)) (node (lf 14966595743) (lf 69823350956087) (lf 13355938164705535475786) (lf 3391829)) (node (lf 89464347826477860678565896) (lf 118211393167559) (lf 141303419363565) (lf 12214902838))) (node (node (node (lf 1679505) (lf 138549740404776) (lf 1679505) (lf 1679505)) (lf 3691405347) (lf 1761367) (lf 70927023841401)) (node (node (lf 963870386419851398) (lf 139652339056726) (lf 963870386419851398) (lf 963870386419851398)) (lf 1531963) (lf 14967070879) (lf 3211559)) (node (lf 2617548835) (lf 140200686117023) (lf 13429734148749316948012) (lf 3342701)) (node (lf 129204227498147) (lf 58829979623499) (lf 811091) (lf 16912523388))) (node (node (node (lf 1695879) (lf 109963377180726) (lf 1695879) (lf 1695879)) (lf 1499191) (lf 8120868937) (lf 141304224751857)) (node (lf 87421711769747) (lf 68723570860061) (lf 122060556337312) (lf 3391797)) (node (lf 11342749859) (lf 106115557171361) (lf 62129856929871) (lf 3424633)) (node (lf 11879686309) (lf 14027432133) (lf 2039929) (lf 14362001415)))) (node (node (node (node (lf 1335443) (lf 13422362641) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 16040845519) (lf 70926889492541)) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 66524816023607) (lf 68725718605909) (lf 3449251)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 66528037642313) (lf 3440961)) (node (lf 11745419427) (lf 117111478853827) (lf 62129856946281) (lf 3178881))) (node (node (node (lf 1237127) (lf 17046839422) (lf 1237127) (lf 1237127)) (lf 132504104607917) (lf 6107586627) (lf 14093889002893308969022)) (node (node (lf 3691175955) (lf 117661971955796) (lf 3691175955) (lf 3691175955)) (lf 106115288719529) (lf 16980353229) (lf 3326223)) (node (lf 12819095703) (lf 69823216705583) (lf 13355938164155175485482) (lf 3359067)) (node (lf 792726454291169416) (lf 14430101703) (lf 1153054011731837136) (lf 13422862408))) (node (node (node (lf 918828892453732484) (lf 105565196386356) (lf 918828892453732484) (lf 918828892453732484)) (lf 93091568025198314593337380) (lf 103367511432038389123694614) (lf 70927023808577)) (node (node (lf 466967) (lf 138553095848026) (lf 466967) (lf 466967)) (lf 11584834534455804051482) (lf 17114587343) (lf 3408169)) (node (lf 3422871587) (lf 140200551833775) (lf 15906726093) (lf 3408241)) (node (lf 1053944579064422562) (lf 981897982156300482) (lf 8389599349) (lf 1187975))) (node (node (node (lf 927837191354318982) (lf 128655075131446) (lf 927837191354318982) (lf 927837191354318982)) (lf 93696104730989123407757334) (lf 1549304248285167688) (lf 141304224686273)) (node (lf 981871590655615122) (lf 68723839311901) (lf 140752254009504) (lf 3359031)) (node (lf 11611218085) (lf 9445602264933595545776) (lf 69826438324303) (lf 3187075)) (node (lf 15906218149) (lf 15906480325) (lf 17181909176) (lf 16107044871)))) (node (node (node (node (lf 73733) (lf 14362001425) (lf 73733) (lf 73733)) (lf 16040583343) (lf 62127843418185) (lf 14020102025498287898684)) (node (node (lf 5704425491) (lf 131954281152576) (lf 5704425491) (lf 5704425491)) (lf 4362543157) (lf 68725718556749) (lf 3383707)) (node (lf 4228112411) (lf 9298010295745849426076) (lf 1925227) (lf 3457347)) (node (lf 1384489) (lf 117111747322053) (lf 62129722695761) (lf 1089543))) (node (node (node (lf 756683911430455428) (lf 105564391079976) (lf 756683911430455428) (lf 756683911430455428)) (lf 8855301943827497320592) (lf 6241820693) (lf 17249067231)) (node (node (lf 47832447049751) (lf 136353669906516) (lf 47832447049751) (lf 47832447049751)) (lf 136902151184565) (lf 9298154428528259072156) (lf 3195163)) (node (lf 1318945) (lf 96111964126363120197550110) (lf 1941613) (lf 3277149)) (node (lf 58827831877675) (lf 114912455614661) (lf 1153054011731607728) (lf 14362386518))) (node (node (node (lf 647175) (lf 119858847760436) (lf 647175) (lf 647175)) (lf 93091568025198314593222676) (lf 14430027926) (lf 70926889525313)) (node (node (lf 270345) (lf 138554169589866) (lf 270345) (lf 270345)) (lf 855787295844155546) (lf 9371950412022486253726) (lf 3522857)) (node (lf 11476983971) (lf 1581121) (lf 16175177901) (lf 3539313)) (node (lf 3288703013) (lf 1679437) (lf 8389566517) (lf 12214255623))) (node (node (node (lf 663569) (lf 139650191573046) (lf 663569) (lf 663569)) (lf 105015642742935) (lf 51133398278171) (lf 17249018049)) (node (lf 2214830101) (lf 106115557187765) (lf 15906414757) (lf 3522871)) (node (lf 1368103) (lf 9445602263833815416992) (lf 17114734831) (lf 3416479)) (node (lf 3288719399) (lf 7449731147) (lf 2072811) (lf 17046683655)))) (node (node (node (node (lf 1122437) (lf 15704662122) (lf 1122437) (lf 1122437)) (lf 62126769446959) (lf 14027432137) (lf 17249050813)) (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (lf 8120639541) (lf 14832853197) (lf 3260685)) (node (lf 6375858207) (lf 35738356244527) (lf 59930565173323) (lf 3490125)) (node (lf 89462576903014139050622984) (lf 7822338331541218279556) (lf 111225898279995991999184944) (lf 11274616837))) (node (node (node (lf 630801) (lf 119858042454056) (lf 630801) (lf 630801)) (lf 3959857203) (lf 14765695124) (lf 17114718399)) (node (node (lf 118209782145171) (lf 128657222615126) (lf 118209782145171) (lf 118209782145171)) (lf 1116998273120780468) (lf 69825364451359) (lf 3195173)) (node (lf 12953329823) (lf 106115691372719) (lf 68726792478797) (lf 3391851)) (node (lf 10994736881380318601250) (lf 114362699792520) (lf 958547) (lf 16107044869))) (node (node (node (lf 1302673) (lf 138550545711156) (lf 1302673) (lf 1302673)) (lf 103366442524836) (lf 712789) (lf 17249067257)) (node (node (lf 50031738740763) (lf 139654083887216) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504365) (lf 17248805025) (lf 3309867)) (node (lf 29140078370853) (lf 96718788228421268019740704) (lf 16980484269) (lf 3539315)) (node (lf 90673421238059478307651620) (lf 7315628109) (lf 8121147447) (lf 13422362631))) (node (node (node (lf 1712273) (lf 117660227125306) (lf 1712273) (lf 1712273)) (lf 104465886920854) (lf 12765570287955625001034) (lf 3187075)) (node (lf 10805813403) (lf 103916399665309) (lf 1605796) (lf 3506491)) (node (lf 10846892702916925472774) (lf 6644359235) (lf 140203907735727) (lf 3539325)) (node (lf 7449468971) (lf 14027448519) (lf 2089179) (lf 12080021521))))))
set_option maxRecDepth 524288 in
private def p2398691 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x122c14986969377136c3468805136e132c4d9882b105e268425c848b050217b4413869780fe01f44df86970f0218b43188563065a20242db89bb104526fe2e7807f00fa01e43b18773122a184429b85b91046143c36a88108e9b1e043c1874c935b26b440849bd8dce1852346c68d1046132c4d9882b137a209c2e7882f0c8e26dc25c848b00fe01f426d85b90b6e14dc2b1861112df1b9c316468d899626cc41589bd104e20bc4db84b90916136c4df82810b9e191c4b7880d05520abc40087fd0a2217ac3b187650d2e1a343c087750c2a26ec171880892df191c4b786970f0218c44dd8323101125be14085cf0ec61dcc48a896f0a22200415587fc937f173c323807d00f626fc3c086970ee6185430882d90a720ddc40f880d0c0a0b7440449bf80fa01ec31889bb063620241ba8323101926f64de84db0be126f6265882f136620ac4db84b909160ac4156880d1002192c17585d70c2a1dcc34b87810c620c8c40489bb1236208a4ddc9931373181440f49b7899620bc2ed8827136b136c2f649b3895626824d8c07f00f21b524d7c23d049d199e33385ec935b01fc03c863a9357027412949a189b626844d4c5ed104d269e32883270d6209a44d2c78713471da437949a188d620524cfc0430f3a02fc055499d844a06924cdc45d1031266622f8814932f08942cf4995927a09aa4b4c07d00f20acc4b449938aca18b24c8c1910a191c4e0c8850a8d2b1a54389498f848a09aa4c6c2ad04bd262e18e826a8d031dc434046a78d4e01724c3c23d04d525e604d825092e70b6c1ae4699853208fc16d88f68cff1a64020467d8cfe19f24b7c2eb0caa1852189c09d04a10c461898049062125ae210898692d3062c0d94935861224d21f5c3eb07ce13e24b3c57b031e141a4aac141096213a24a3c513075622a2395c3af0e5525162bd85b6924701ec03f84ec923b008c3cdc02509fd1e66091812f06e51e561d485048f271324272472b8af21412383c6110dcf24ac3b946d7928e18b2368c7770d9d1ac62f183270c611abe3b4872a8d1f08940d3468b80ba0cdc35587490e0d1a1e0b884fa8c770eac1df42f785ee097a225c05d0d161aba12bc2e3059d046e11e8252800303342258000819f15540274001800224743e040b98d2a1b5a000c7b500021eac056867712dd000600085ec802f1da43684001802e1e943da80cf019a02b4000879304ae046c05c86b10d0e1aa44b4879b0f2a1e643c98329064601743d483f31246064c4a0806e84af191400d80190d1e1f2431d865d12aa095c3e2468f8c8a006c00c86d30f421a3c2dd85c504a61b9c4a2868d0f3e1c34339835f044a1efa347c6d30f42191434746d3855a17ca00bc5ed0f6a033c06680ad002e0c9c4b94017802e25ca12bc7a105d6175c1ae897904ad005e4b58645002e1e84347c6690ce61f143df85d70da5005e4b586450036005c498879f0ce61efc112835f0e161c3c34b868f0f021b444b381a70a261eb24c4c39b09f1156e2ac855b0206013a4c3c5550b7125c62ac897092b30d0c49d48eb91d61ba2226c18b0a0d112e05987a5015a006c00c844d08ca112c06787c10bda191433b86690ce625643d587c50f7e0c6c4aa87a105d6175c13d825705661b9c3cf868d044a1c341b049598c8a19dc33486730cbe1eac3e287bf0f9218c43c086970e160d741af82eb044a25643d04985881a16da4c1c3ab0a0924763da80ad12392606109806e92ff0ac44bec6770be125ee099845492f31c344bbc7770dcd25d6262845492e724e43e449718ab6013a366c8fb0d9925be2f6891d0f8125b61cd84fe92d7177c2f187c112d3197c3e449678c8a259631884b912c70eac22c496189520e5c21e46ef8dde1e0c385495f82ee24624aec68f0ecd1ad63b786b48c7718ec22a491d88da24724adc39b08792566498879e87f318c41fc862e8d6f1dc435b46d380360064175824d0dca1b9c4ac86e88d231b4c1ad86910e21256634b868d0d1e1e0438687790c5e0d6c2ca861292af0e740274955855a09ea4a9c2dd0c29254634886d2929f18544a6c76512971ddc3ba49498cee17b24a3c92b0dc9251615989429207240c3c04943831609f24a0c4cd08a924fe15b85ee927b23ec372493b855209ea49cc4cb08a9249e49386d2926f158c28346ed8d2a1bb249ac307009d24ce155827c8e4f1ddc3934931857217ca497c39b095610f2496c76312571e0c3c049298ece1da43a849278eaa1daa364c7610d91093612685c104ad249616686f98d2e1be2491c27f0f361e541a5834900dd2486335891f856217c248ec7ad0e370eac22b46d587360f02349c6d50d261c6a480c9010dcd246e33985ec92330eac2854917847e0b8c12749158c8e17aa489c23d0f021e1c34b868f0dca1c2c379825106ba0324135491189fe13ec1f78557009d243e27f84fb07de0e7a483c40d120d24362c4840d00dd242e32389098bb618ba483c21700dd24162eb82eb0c96184a481c7830d9924063bb876491df23bc00348ff816609aa341c68301321a0400346a78d4e1a6e02086830d3519f633e800691fb001c020867d0ede1a6247dc7830ddd23e62af804e91ef174c12748f58bc60cb431748f385d6184a478c3ab08a523be02e86810ee21a9a476c6a700b923ae347877891d3062c28548e7814e013c402828d1019) (q (ReplayFast.packedGroup 6 0x5623b0c18f0a191d7e019802f08ad1d76191832d10c91d6e318875513ad1d6643c86b110c51d562f1832d0c610eee1cb83ba871f0e3c1dd474985420a34419473d8f86209c027473b8882042c21e4739806600c4286473582aa1cd2145c31d05160d6a39ac1e300451cc62e78914802b1edc00a472f8f661cd2390c7a70e611c7e3e1872e8e3b1f2c39047098f5e1c7a037c7a30e3900b63ce8708803f007c0164037803e00da01cc01f00710036006806e8017002c0374009801201ba00ac7e900291cd63f280148e631f6400a472f8fe60052390c7f900291c7e3f080148e3b1f5400a47098f9e0052032c065002900ce0198014806300c400a402d805a0052033c067002900be017801480831c24020405d8e720172003c739000d1a7e3a4869e8d131d2434446858ec21a12360c7610d8113d63b884f48db71dc436d46bf8ee21afa382c76f0e091b663b786d88d8b1dbc36246ad8ed21ab238bc7770eb51c563bb87308df71ddc37d46ab8f061aaa380c7830e5d077e38a81de8dc71c5438046a38e761a8a370c73b0e690fee3aa83fa87c31d541f043818eaa0e022e6c75f0b991ab63ae85cc8d571d642e644f58e7a13d21fdc72107f50f8638e83e08d471c7c1f043818e2e0e02102c6e30409077e37081de80bb1ab402e469f8d560172020c6a300811a7634e80408d131a7c02040078d12001a342c685000d244e14389129343178c4d348e78042239a4aac5d713fd24562ed8914869700cc1a549478bae268248bc511128d24363388954920f175c48b4425806624320b1c01b02c5058600d816082ff00ac0bf41818056060220cc07708310bde15a82f6876300cc1d8423580fe1092054c021015102ae01080aa80fb01f411a423380fa08ca11cc07d047108ee03e823a828701ec0a14037805a00da01cc02d00710e7e0198906818700bc06140c5805e0312063c02f018d06560188194846f00941cf417580fa08da011c02302e90e161f1838494270ebc2864a11881e10042db44038b62100c2dc4a0f84d226943174a0d8c0222ea3a1c7550e85282e12786e98ed21ba2504c4bb11611cfe3bb873e940f0eac4f546a58d4a0172502c1e50399280e267864294030bcc30a49ff81360bcc12849fd81fa09424fdc46d113d1a8602087390d4127e629c861293ef0aec2f949f593261b9c4dd49f3898a114a340c681000d27c62b1898293df024c12849ed8e9a167a4f5c465115d27a621688b093cf19e421185b685ef05c417b49e58b3e184c4f1c94b0e9d27861cc84f893bf14dc2d240cf8aae033a4eec18b04f1276e122832d059d276647a862f13af0c8c43249d593aa178c2f288c693ab21ac2f0887693a717742ef886a939f064413f497b825e25ea261c4c30c610d2e1a58906896712d4259804e939b12bc258804e921f220c16e88948f371e6c48749cb863a09a23adc75b0b9927260b384fa930300c44c049b9845215fc2db49b3847e08f443146a58ede1a921c2c38507a1267e11f824e933708942d2499984b613fa394c079008612744cc44a18ed21ca2021c0790942010a359c7690d65010e34680430c8a248a3bac327125919d633a85ec808701e424e868d1336209c03c8043100a20ac03f807b091620542ea84ed0ce6197c33b8823105e20342f18327133e18bc3c287770eea27224cfc8230aca180c40f492d847a2714141892c808720644cd882700f21a34245849d1246205422a8677133e20344158045008626cc40082ad04c2181c18a49b38baa0bac04e8297138a1de43b486e904a208fc30388088e331da438c499b90321a344cd881508a60eac4d9499b893a01e2496c779134609aa37bc7150ded1d9e496862c8de7266c3184697830a141a03cc68d00fe01ec0218047091601e441584b709da191434b89cd0ece01e44158697139a1a3424586f31396114a3c0c46d104d1bce03f807b09da1914030805f0f9e19cc33b8455101a02b437985c10bae20042f9893105020ab440280c3064e09ac00786f7032a1c54283878d0ac618ba379c823139e202437989bb13711bce05687810de6274614085f28f0318a4402806100c617cc30282750b16141a379c7730f061e043bc87690de60c9c137862f126f05dc49b49cf815a0c8c4a987790ee61da43c186f30f0218bc2b185070be605dc140827504de20124e6c68d00fe01ec276864510560184031848b0b7611544e6882f0bb6178c41388050ce619dc4b4880d0be61ff415082ad04ea200428389c50b1614c43bc860509f61da4404815b0dd2245a4e6c68d08a601fc03d84ed0cbe272e41383ab138f11b44084767905e197c33086650c02209c411880d1012173c4e389530ef21da43b382a50bd51a5e021804700f212dc34b88189393254c4dd89b910111a5e2318696938f143c34b49c585d6175c30a461d8da6200203cc61d00f2209a4cdc92d0bd51d4e3aa87528c3b18742f6407980fe01e4255881508ce20441df83ab1335270e0b884fe93830c8c31746a98d5201724dfc05f0f9e029406149bb8a7218424dbc70d06b926ce233881093530e5427c468d89b61a344d446d18da21dd24d8c53709f51a3634684651031268617186148d2f26c4408468d899620bc4d9882b0d1a191432389a88d1b136c4dd868d0be2209a346c4db0d1a20144db84cb136620ac41789a10972) (ReplayFast.packedGroup 6 0x2bbc3b1892b0c5a264c2b1846513062a9257cc39b09fe288c0a9850695eb236c46e892f144311ac45a479d8f3a2bd4379c6f315fe2be411f8b070fe2209444c88a906460b6c1128513006a2884387870d0e16005c37486fb1256069c0d28a53059e0b341fc862f02ba080c08c8a9c960f2bbc3b68695160e2c145804b0786462c0257fcaf9047e236c3f787bf1042225c453832305b614542f587650ec625dc37d892b14a61a6412882cf059a0fe4317815d0232021407981ff00ba1a7c47686810dbe1aec0de8a2b01c91bce57c8aff122a1bcc44c491586462c1448a86308de714443798b0188da223257fc8db112e229c28a86f295eb19c4516c8ab08da23823cec79d15ea28b433d4af9853a0a5444c4a2d95f208fc14d8aff160228b42f587f1104a226451082db15b31c3c386870b0dd21bec4958a53133e0b3c56c82cc945b1d943b18977125618bc2b28a2c960b0b6c50f4a2d847e24bc5818acf05b628b2581c5f711652c0614d823f0a22226451082db0e1e1ba44cf8acf02b625b445b4aff89720c8c44c846515fb23c44484af989722be257dc4bb08ba232c51388b495f3236c2328af791e2230257ac67115e62382576c56315d92bce25c8465156f23c44624a27893a256a3cec79d0c621e1c3c686e912ba1a54578867114420a742f5829d0a22289a510c89905b62882513c8db144e225a3cec323156e1e1c4ae8af10ce222643ce8aef112d2bc647088dd053a2bbe28885ea956f0c8c577889b156e225a577c62d0ac619c44708aed88ca260c4624aeb8916256a172c2e515d315143094ae789e21a12572c73f0e2a121c2e3852e95c728a44834a89847e122c23a843f059e024c5444ae18dd2094256fc6310f0e1e14374894b0c2614dc27d815b0536241a541c49709321f6421b8a82951b1a8436f82e3047e2a3256ec2e30dca1bb4495877f0c5a251c309856b092e12642a287d895b70cbc19882e3047e0a6c4bc8955120e09444008a870d3a057404a84150d0a0e8c5564ad987f218bc0ae811903fe2a76476856515392b5e4a586f095ab180c4204ad391d6251a568c7790dd22b3e14d8312958323ac1284a8d920e2a345604acd82b62442565c60311292b2630188be958f08842a2859e958b006400d8254956b114c22a843f01162ad2561c56d037a1b7c350860310392b06168815d03792afe1288947157b024c5474979853625e4529869a95770c8c3fcc2db0ff12ae61918630956f264c5164a83847e0b7c5414ab5887e10f455180a9070612240258603080a0f42559c54b09f125364a6894695631b640de4aaf8aa613ea556c69b0cfe23b433e856b07920fea513c2db144d2aae37685150eda17aa554c4170a7616721ecc48107b2121a553c1930a192a962fb88be831b063413c4aa3820202340544917922e114a4fec23f13f92a864008aa107b61a6a4fec2e113f92a8631588010b3a2a7e1ef869a953b1b6c0de4979847e0b844bc4a9b85ca184c0ea82cc90030cc419788ec8fe709143f9406f90020024006800b00dd2a66065826a952f0f1423f4a958eca1d8c37d892b059e11d431840898df60222539ca730ef12a4e1cd84409523251c547c48b087d2a3608b8a74950308fc5204089810a0224168871703fa2a02545c23f05c6251c30983df124a2a1c07a80fd059e2a2612886e90df92a1e24d86890e6d2a16526869c932b002c38f4001800228544ca87a4924b08fc4924a8382be0952540c521037929fe049843f0fc529f61cd84fc94f710fc45b4a79933e294c0ae88fc94ef0e5421e4a75847e294c1288689010a1aec0724a738dd20c4a538c99f0c2629be0ad89b094d708fc1718a6d07f21e1c3c286e912961bec5278a53128e0b3c24b8a6b0d6a19fa536c23f05c61a7c35286bb14da251c3098497093219fc492ca5303aa24943724a6d847e1de43b986e90df20b3c535c23f149e094404c80e494d306f41684a6790b2159442d4a65871613fa531c505075a1e6a530c6f10f0a09ac519863094bf109c4634a5d913a0c7443b4a5b83220ebc5244a5980e201d40d34a57885606f252ac8950aca225a529c2df02be267a0cec59d033a1682215c42b14a313c43564a4f847e0b8404f8250949b1b040b04a4b824e0dca524c00d001200c2523c3ad0fc11ade35b86db037a0b4404280e4948b152c27d4a438dd229061288a3f812610fa51ec4bf097a28ac51dc4f30d0223b41978571121127fe2a989fe947315d42824a378aca23d251ac6e30f19286e14e823f143528ce25c8a31815a1152517ca2b0e2e10c621886848de70c8c15186f2945b17dc44a4a2b89e210bc38b47678ece17aa514c15b09f5289e34c819d06b528961c58a2389fe13e40f78022944321143fc88da943f08941ad4a1d887a189c1ce893494370b7c0af88f69433069c0d281470301285e218842f01be23ba50ac0190036094a4ffc2d90c4d275e1c5815b09fd269e0ca801302a61e6a48ac6950f191fe6112829506b51fce196826a8fd310341d847e58bee22923f0c39507111f66198832f0d4d1f5607088fc8f9f0a042f847a38f46038a3e5c8bb0bc222ba3dbc5f511891e9e2c088be8f471adc476479d8f3a0a8c14c88308f3b20dc14e884e8f07091413447598eb61d623bbc4d309aa00323b8c31d05ba0d6a3b7c0a7060609823b4c211042a))) (q (ReplayFast.packedGroup 6 0xfe408c8a6c88cf0a6c2334683885613cc341446789ea1b6441287f10f820b8c23386ed0efe251c30982e50a72245c46684bd1505245e30188d488cf1b6431588250fe212e4171823f04a2024c4a6877b0ea629a425e84bb1002230c23388250f82245c22089790736150c45484170b3929a611f8251012623344918466929b294c41287f10f820b8c11f89470c2627f42a186890fb21cdc25e8acf09351b66171823f053a144457787650ed61d8c4a589770df61d4c49589470c260b9456288f711f227f42a1853902ba1b6416682cf0c5e2a5408c8a751586206a36cc9fd047e0b8c562862b15ea19fc54686d908ea29a2351c2cd0a3a18ba27ac8db053a12e427a86ed0eda1cc428a88a715f62bda27ac2e3047e13d456788b489eb0a7411f82e304a2024c220839b1541119e56788b6871b0884171846709ea2b7c14d832f05c608fc56c8a1504a2294c049838d0f0e1e144ae894b0df62bbc4a38613104a122c4fe85430a722a342478a7a871b08fc1718ad904a2024c197832d066218b44c9838d104a2afc577894d15221d921c6c56b0ac608fc17182510126241c0ae8a15155a1fc44618801130622a404e809512f222dc3408543082e0e344918613087e23343be848b078a1a8a556c56b14a608fc50a832f065a0b8c2888aef0eca1dac4a58951128e184c4fe85430b2a1a743ec8aa58d92009c50c44f58442119c14d84f49507124c24a87d889eb0b8c11f8ad904a22a9427a86310f0e1e144ae894b15de251c21b88b689eb2b6c541842d129a13d43c3878512ba252c5778947091e22da4a6c82510262bbc247894c89eb18b42b5890702ba294c11f82e304a2285440084f515de22dc5278099091e1f643408947078a1dcc380847e89eb18b42b588010db6264c1978331047e0b8c1288a150eca1dac4a58717128e184c27a837f13fa124c2c9808915592a0e1978a53047e28541718a830f0e1e144ae894b0df62bbc4a38613104a22dc24c84970a722a32541c32f065a0cc456d8993157e2a0a56dc7f108ba1f8a55fc90702ba294c4128abf15de06043b28adb0d8d2a0e316856b13260cbc198890702ba294c11f82e304a228544008adb0eca2bbc45b8a4f15061adc4a38aed8dc61dfa56dc23f05c609444a586fb128e27f435b4ad985c61b94376892b0efe1db4318862d1326251c30982e515de15ac46a85430f821fc441287d9092a180c4664aa585c608fc128809312462a9431887851523252c5484aa5847e0b8c128809314a628542198aa50f0e1e143c4895d12962bbc4a387f1104a23342458493088a0e6c56d88a8957f01c403a88250a222bbc554c92703492a96316856b13260cbc198890702ba294c11f82e304a228544aa8095154a10b455487790ee625743808aef0fe2209435487d90d0a124c54b4aa9847e0b8c55f46938d260ed2552c32f066223343f5881b15de20043b286fb0d6d119e46d8a21053a0b8c11f8aa504a2024c21f844109160e6c4a388a70ef214542334aa5853a1b94376892b0eda18b439885630a2a2be4453446792ba1cc2110c22108ce1ef44234a3d843e0d6a292c2970625119e110823f0a4a25243de87f51052237444d832305b60a542334a2d86462c12491c49d087d149611085250f7a2374379889a922b13a4277840104691ef633485ec8de70a5448a4525929208861108525108a11b441c45258442211c42285250de620f23cec4cd09922922379c5f713060eac28582150b161a3626484528a4b24bc22e883a844328f411086f288cf2b645824221947a1e745528a2d044212e423387c3104e22a43468469116d119e292829d15de1d8c495876b0ea614443de85650c5e0cc44918af5143a2aa423385f915d92bd603b80750b45119e25e829d15de1d8c49588f90eca25dc11f8a1508ce1f8c4bc88ec95db119c4584a1d88d6227a491c433004212e4346807b00fe010c27547bd89721ef42fb88a508ce22ca3dec4ab0f7a01ec03f84ea8f7b17dc3de868c91f30cbc39ec56d0c5d1a3650e890d0abf157447c45258bf212ec23088a284431a3445485130bee23544c9878d044217dc46a856513261e243a98aa90bf2233411f878514561c5437d8787104a1fc43e08aed0abe22dc21486ad09e6248c585867f0fb2149433e80e105a5157e41387c309562c4450e85370aba157c2ce873d08262bce08184ee95db209c3e185f9119a17dc46a88250fe21f0420a83cb0b3a14dc50e88b708522c2c27986ac943b12ac50e4923847e0b8406e82d10a4a121a346c5f7053a2bbc3b1892b132611b445240258d1a248a010c021004a1ecc25584448d1b01ec03f868d09dd2a9646d8aa188da229a51ecaa509722bb451e88e1154223c44614aa1897617e44664a3d95e62bd425c823f0a220a7457787650ed61d4c3b1892b12ee285450d8b0f149e2c4c21488f10e2e12f438a88170fce17dc45f8565147a18bc0708aa10fb20f1c2424b1391e217e445e4b11895610fa587c4b9125e23c44574af5897611744978af18bf222c2576c4b911ba2bdc25d85f911952a9657a8aa511c22bc43b1892b15da18b2586c41900821c8a585c48708fe038406e848d11f9088616f815f044206dc29e81de960f104c2774aa5954a209c01b8b07118617dc584c9830756142c1df82150836162a583c92f15ff117c45b4aa58536) (q (ReplayFast.packedGroup 6 0xf163e287b1071b19b4255819c86ff1e5c3e687f50fc61f7433684ab0c4e25c421f837d82060cbe1b985ad09dd016602c837c81131e1c31687410e660b2416582df05c20cbc198858d01120dfc3ec844b0e960f642e38573078e14b41ef848286ff1e1c31685630ade11b41bf8b0311710dfe02d8af90fc90226044805905b211b41bec181044319b40cec5530c4d06064678a271155022657888b880b72be4455405989561274467405784420004421805b0fa21fec171823f00ae01644228089030218c2044c2e30f0a252c4a38613091e14e456a883e80b3015c3e887fb05c608fc04480590ef21dcc37486f912560b3416788f907f20df202cc7d10f3e1fec171823f128e0b9424b84990d360674374829f00b1067637e8787059e23e41fc811911d9054648082508113015c3cf87fb05c608fc31887870f0a1ba44a586fb128e0b94166849709321a84361819c80af1f443cf87fb05c608fc044884502a2015c3c2818191f218bc1fc8565108206043bc87730dd21be416682cf0232017436f81bd120e0a042f882970cee20da0dec14903a606f20c0c7d10f3e1fec23a8603107d05463cf87fb05c608fc31887870f0a1ba44a586fb128e184c17282cd059e03d42a18a870d4211dc36186ad02a2058448380d581aa0952044c7d10f3e1fec171823f011218c447c862f07f2015c3b281810ef21dcc37486f9059a0b3c1bec1190d521b040cec29f11ee05240e9816083030b8c309858f053e1cc2044c2e3047e1e1c3c286e912961bec4a3861305ca0b34167854301ea1a8454386c308ee1ab40a88161053e23da02dc32d064620cc41b897f108a016c421829f08d60b8c11f883b011220ec3e8879f0ff60b8c4a3861305ca150c0ff89fd092a1bb441f876d144e1cc4287883880b72114421829f00b503ce0a5816080b71f443cf87fb05c608fc02d883b15ba0c4a02dc2e3047e016c044c7790dd2257447b873102b6143c4b6883880b71f443cf87fb05c608fc4a3861305ca14dc02d862d0f0e1ba451488f680b7150c2b5858f0fb21cc448089fc800308841c6808901e6060414d800080af0b8c11f894b0df6251c30982e508ea0b3c2a180f5150d00061be819d00020b8c11f805706fe067400083c50dca016a1e2c94709320b9424b86a10dbe0b8c3098539091e08fc37c892b122e0b3447c80030379016e0ce894705c608fc02cc43704a1015e02c805700b612f4535419d80020df40ce4001847e000450a826712ee1b743868a2c86fb0b8c2f68677101628b4387870d0dd2252c538419d85c608fc0ce837d06ff1de43b9877f0dd2268c37c892b0d2a241c52982cd059e23e43178a2d02ba04642b281bd0dbe0174014826b0db10df61718947151611d454487e2833b12f41fc86e715150606079818105c608fc5688323065a0b8c4a38613091e14e40ce8323112a180c449419d8cee112448f860310dd060614d808906460cbc196833101e6179c171823f0dba1b640c083fb06fe1de43bd86e90ea6241c128815d0126248c0ce8449097a12ec40086a50e5a25e42a180950d020f1421786ad08de0df420b83e08893224c4bf886c833b294c483862b13fa07fc2a183db03390dfe196832307f6060436c86dd065e12e4171823f128e184c172848b0a8614e40ff80f1092a27f407a86e50df20b441bf84c110021b6c0de815108921aaa1fdc88f12fe21a21bfc37f087e11541e4c08b01510dfe56488bc83ff2a1c25e87d881e7022423388210f7e1fbc079829b05c608fc1bf87790ee61ba437c892b120e094452982cd059e18bc1fc815d013204640ff86a900ba1a1436f8a5686ff0b8c4a38613092e126449286a10e8a151c11f837f0dd210ac128809914f10dfe37e87870d4503ce14d88b510421efc3f782e3047e03cc3bc87730dd21be4495890704a2294c16682cf0c5e0fe40ae8093010a04640ff86a900ba1a1449186df119606f423d8a5081e722d441087bf05c6251c5448a8a81130b8c04486310f0e1e144a586130a6e274407941a19292202a079c6e915c5022627a89d1065e0cb419886f305c608fc36c86dd030202243bc87730dd21be4380892b120e0944529862d132605742b588ed0db606f416880f3010a1a6c35b86810926285c54b41819016034e4bf880281130b8c30985390a86251c17286f3065a1b7436c832f047e06843ec869d0d4215ac36486df0c5a1e1c3c28789002e1ba437d890704a22a340ae80890d0a10bc1e486ad06fe0fec0c085970b36034c0d246dd8f4a25fc3d546d98fba25fc3eb41a1865e0cb4198823f13fa03d437586e512a21be449582d10c5a15ac2ca858f034206f436f86dd154a01720d0c15d029a068227ac2e3047e1fbc3df882108ce18c43c3878512961bec4a3861315360b34167829b01ea0f7c35087450d3a1ba4171823f120e09442a3815d010a14843428a2f08562a1a233c32d064621c44bf8896871b08841c6829b08ce13d436c88250fe21f04171823f129a12f425f84750ef21dcc37486f91256241c52982cd11f218bc0ae8a9c88eb12fc25e82e3047e251c172847509261254167869b0dc623b43c688f8929b13d436c88250fe21f04171823f119a25343bc87730dd2245c12888b70126248a4a6c4f50db220943f887c105c608fc54589170dca2b3a48bc2e3047e1be449582cf11f2) (ReplayFast.packedGroup 6 0x2c004800d0e4107e631783f9022607e4476479d8f2e226c32788e48f2f191c32a889c8f27226c44489cb10e91d7e211867909dd1d2e02087470a8d1d1605280a701dd09a611e828304d11ce611186a6861b2474186472d923a1e7202dc91d00b5157e48e855e86d324741b4415d923a0572381c91d14b51bde48e8a4880cb2474032402f923a00ba033c91d00cd00c648e80308ddb24743af4033923a00ca259c91d0965033e48e80ce8dc724744e646dd923a24d236cc91d1221013e48e804e8daf12ec31643f5923a1ce20c0c3f503011b56157833913b91ade06b83608d472b4c483466b8976264a31dc0c104fd188e09f83748c4310742d745cd897618c208ac34313b9044e08981150c6116b62eb822505d627922cdc6130b2f252c3864201827e139a0fbc20103ed053e0a78147049d07de0fb835a8ae702cc137455b8baa123c30a42e985d2057c12741d785d2093c0eb835a8ab31c344a589c48a9f1b240bf452d85d6192c1ad40b78bca08f41418325016e09aa27ac283063a25ca271c5650c5d11ee2eb8ac10c2511d62b786a4823b178c19a826b023a18c2239c08501c511be1788ae888cf178c19a80b104d5112633585ec886f125c30843fb927a094217ac6890e060bd207cc35f01f20d6a1fbc32704d10f862ba898287b31414285857b03290a2e112828a878b19dc49f437f8bca23fa1bec6ab0ee50da62a8854f009d0d9e2eb88f2861b0c2c186804e86131bdc2e6430788460efa16fc42d0d5904ee177813b06c10b2e309861105de0bb41ed8b0c824f049c0a1419d8252030a0c0c11f11d9057621f8441021a255a02dc00b001a00ba010c057058e0084305815d062219e401282e3047e00dc02d846b159e1bb43bf81810591016e02b82c70042182c0ae83110cf2009414d82e3047e016c3e188b70596067445b405b8536015c16380210c1605741888679004a0b8c11f805b08da1ebc44f819d05971de43748a43120e12b4566419d85c6182c16389470c26122c29b843f0212067418b405b80ae19e401280370846016c50383be83030b8c02b89470c26122c29b818082bb057401082e30646015c11f846b159e209c44c86ed006e1dfc4a38613091614dc0c082c988d222a20ffc5750a0d0576191805702ba2264191888f101a00dc02d8b0082bb247402b8679004a00dc01082e302ba1bb43bf89470c26122c29b81810592015c33c8025006e00840ae86ed0efe251c24582e30c2614dc0c086e5047e0b1c18486ab060e088421f843d15460e541ce82cb05c61bb43bf86130a6e251c372892b0b1a13ec39a846d0f821fc441288cd092a07fc2a088d50e560f3c16f41ff87be1a840ff87450c5a14642a3430783d213ec39a84f9072a10fc551830686130084376877f128e122c21f843d072a0e7418442cb898a0b2c197c41d09c90c26551802105c61bb43bf86130a6e251c24586e512561be402b823f058e13ec39a8307044211b4184841d0f250c2629b848b05960f3c466847308ee18b416885630a3a14d446a43078c1622a423288a10e560b2c1e7860905bf15d429a42cb898a180c1c28488844311b423188c2830319e40128423077e13bc2dc85af09f6103409f822b045e002c011415d80ae19e4012803705360084171831b047e241c562825102b6057404a8221059213ec33c8025019e12b40c042c993f622da110c679004a0cc418d842300b622dc40987e309f614dc2a580cf0302088430988b30946050424587790ee622c427686ad0e0224ac25c84f108fe18b41fb8a3a84431f8c4098679004a0c6c29b854b019e060430988b3094605043b988b109da24ac21784b90d0218b42b788008043015c48d802083d30e7427c4089897a18b2010c3230636015c11f802108d61f0c41388e1113219b404482d9126a12bc210855909ca13bc25c83690b6a158c36b8ace8113209c044419d83da13ea0c0c679019e050419740898cda154c313891d05910166214848080430c8c196831b00ae00843e1882711c222dc43988990cda12ac21f8059126a0c2421084ef06ce0f2413d40598cda189c1be897080430c8c02b80590972008445c88150f66223c336890d12e20224311893508421392044c66d0646223c3d9881506360b2a010c4b9053a0c8c11f819d011200840f485eb0a2a22ac0c084bb156d07a614e823f0eca25dc128809308820e6c03c4021853a19b42558021004a13942118421087e24d4049888d155609420cec2d9011312e4044866d09560084588802509d2156c3134059853a015c11f80591052204c33684ab13fe07a40ce405986460c6c02b8059044222e440a87b3111e19b42a982df060e24d44e6842109de0da44b542df8cda0b2e31382c9939a08bc1b984e30b71088614e8057047e088404481e98cda12ac01080250c42290c21f8787021218b42b185b10b5e07a4210804e84430a7411f846508da0f642b1862d0f0e1ba41288093162220ac455803700b50226415803700b601e623688aa80b7108c36a4059853a0c8c18d82d905c20b7c16582c906fe0f14044895d0bd6145402c8815113e119421180370c7622ba02cc31b06460dfc02c847107c2016c25584ad00f21f1c45580cf1311016e110805a87c3158c316878507f62b941f083c70fb10fee1c6857511ad0f861e58ae487b30e3446289831155)))) (q (q (ReplayFast.packedGroup 6 0xea44c789468a5b177423688a103f62a9c20d894688eb0ffc1d843038caa1eda0fdc5870b12251a0ecc14703f6074c0ec407d840e01f20fcc57108e907de1818301009d066617581f706b6175c12781d7033207660bf86bd02c103ee175864b0e1e1de43c3852d06ba24144e281d903f203ec54f48f9856617ca149c2a505262192093c4ef024e1392415c34f0fd3064c13c47c78a0e1fa428543318bb6173c3b28763129624ac47c8973066215ac25e882a86630cc41728a830d4a1f1a4b9c763125623e43b2894b05ca18c41fc84bf0d4a23b44b987c6829b0c740a641cb8396002a546c2fb05f2013a545c3c70d4d1ece161825e804b00943d947c3804a1f0a3e6c0250f991f9601287e4861b0094186472d804a1cb202dc02500b5157e012855e86d300941b4415d804a0572381c0250e05002e012800a80130094004400d804a0032259c0250965033e01280ce869700941a546e3804a1b8a36ec0250db9109601284248db3009436c4037804a00da01cc02500710e7e012839e809f009402744a78af20ea428444a5804a129c252804e951307bc1324995804a00344ca4a798bae025412847778816103c4c8471f804a1c7c26a84d300110ba6340869b04820ba238fc02509aa134c00587770e3d29d601284b30ac129c601281710d0e13fc1f787cc94db237c193889694d717042dd832704d50a3e2eb8056829b0a3c0a643e989d213b41f48234829b195c2e785df029a17aa17fc02505fd0c560f6810d062929a62cb891c922f009413e850b122e141a531c9e30b39296e3298655112d295e22a8a518116030a527c2150329292601284a9095a013a521c79d11c128ee012839b12b613e427f873b07e207bc02743cf880a0e1c1e74a2f817e09fa516c1670ed116ae27485ab09cd1e8e1d7841d0f45285e0818142940f14e442c49ff891e18424e6c12f08a90e9e26483a708a51b16149884a8d7b1b1435e422385da088c1ad414d8eda1a543b188fb0eca1bec4a582dd048a254c48e82e50f060b3c16683df01ea14e433f81f7029a2ac2239c48508fe0464239406f8992133403749cb804a16c42d7822f08421b8c36e8626817b02f403249c78e2e29824dfc78511e909c6196824504e126be3a9859e92df18442f1896e935b184437386b0935706140d8498f8326141a4c5c7170f0a18d24c0c91d12f31b9c55c4969909a0914425494d8506262a1bec37d0c21251e012800900b5247e0c3827887f70fec1bf4917825e0e7a47fc2150ded23de06084548def009437b433785d60cda010c24b004100060cb800080af18a402b48e7851a239a19bc2f3066d00860cb8020800318a400045ad8cae16b202bc24b00ad239e2f088fe905f260c531407f8cae01fa415c5db11ed209e2ec89aa87ef178c1fb446f8bae11ba174c29505d107a62aa81e89047176456748158af61c122e6c5e10b99060603b81809023192c4e2480d8bb2293a0cec08f03391e563ca83f4901300942c384250ffa142a1fac0250012003400583f4900b062c42247fd804a260237bc00b0ded1e0601185008e530cb43c146db8bae0bac363c283135d187600780a884070b8c23d41a7813a0a1c128407f85ba0a2a03dc5d705c6184a031c32704d1018618e898e80bf08f4136404780260ec2022c5770a0d010e00880a8805b26f431740258e52247c40a802512b62042012c781122e20ac406802d10120b74012894d0e52247c40a807f00f6197c273882f09720c8c21f8043100a178c3aa82450f0e1e344d18695008a09ac066835c808b20141ab806100be0114031804711ce0a0c0374043805a202440680250cbe20bc191807b0e5201fc27384b90ce6208c48b882b05ba253413389690ffa187401a8513044a0d6c387870d0e16005c37d892b034a069c3188633040617142b28a19059a1b1c36d81bc805b0094021880d08da209c016861d928e0a34402402d80f61ca403f84e70c52017c031802d0c0e135a016c07b0e5201fc48f881508da209c27384b9122e20ac4bc880d129a018402f8063087e024c4e3862d0f0e1e14374894b0c3a2014016806f103f175c4d6402d8e52247c40a843f087a00943398917008a011c05289bf08ae18141c18561005a05ac27d461d804a19cc41189171056181440f8539120a18724e3c46d104e00943398823122e20ac4bc880d129a178c40289690c0a1ff440f85130a7216b430e49ad85d608f41284979804a1804302882f103e159441186730f01010e417865f104e1184021480d804a203433b878092e71254249869a92e3175417784990c291ce634a8360843f087c39c481982ee09a2021c07f00f6206402189578996139a4a6c6450049247e22f891e928f0a844b487fc927b0274126493582d60992492c5130d1f00d4150868e923f206423489ac923b0b743094917804a19a448b882691ff0c9c47f491788d6205449789c69223165c1ae490d85d611ea480c2310b6123de326862c91e71a541ad4801802202aa3e6c26304be04243e642ff85fa0bfc02747e584c6097c27d84ff02120fbc3e6c1f1009d1f1e30886150a860b9c33f47c3857200da3c5c6e10f151ece1f8810d009d10c621784308f4715e42648410890f121c23f811701ea1e8a3d7c627088613dc132479f88461392382c1890a0d0cde17182f1066e1c1433f4721900a) (q (ReplayFast.packedGroup 6 0x2152558c8d90a72237a556c23f05b60b3a54fc46b11c503b624480ed087d2a761c183b08cbb016c54e88e286cb1974471864911b50d8e1b2836281db02340764a9d8bc2230a1b1c36309dd2a4e47288dd0ca2226a32ec6470cb9280e5018a438b9e175c42e4a0391c2174c42f49d38a7201ea4acc05b0bc621ca479c1c902b120ae32487368fab0a4c2f54797910e11ac43e410180022172076c10101d9095e11f8256855307dc154825e8ec31354521473791be192c44b4721918a117c45c46b780b621cc2f288c28c830f9c11b42718bc609c231fc04b009a0c5a2efc4cd0992002c39b45db87ce0fb427740d7846206ca02dc05b0bbe035a26ac7971132192c47140d781ae274c2ed887709aa23c418144d589a6135439046378a72149a2eec1850a150e3e0b3879a81af177c02d85db10ee162438285dd0bbe016c1c788711066144431b85db10ee16240fa87d71006274c26585f50c8621d433286010bfa2194431886f05ba0c8406b45dd8c6e176c2ef805b10ee16244e985dd10ca132c33286428bbb177c02d88330bbe016c1c788710cb2176c43b85bb0c0217f42fa886310de21d416e89f90b2e177231cc0dd0fa918de2ef805b0bb621dc10989588bbb19641518a1e871f016c4e985db0bbe21dc2bb8983060711b443340658a7216b202dc38f00b618f431b86410a0e134435b405b8ec217741c785fd117e180443f85f5118a019441e805b10aa0a742e283030aee230429c86530406024c04e88af08da2a4c450430386060e3c32186450ec20e3c2ee86610cca230444885dd00b61d8442a838f0c0221fc2fa88c505c617f445f8065107a0a742dd89f9044a24343bf869501a20d82181c5dd00b61d8442a838f0c0221fc2fa88c505c617f445f8065107a16ec18d834f06860d4431f863911220054181850507fe01f446089f90f6f165c3fc4761871e1d841fa87b7069e0d4431f8a03153e09dc55847b78c8623cc13f830103610fd626a84d30c8218f41fa4761871e016c03285e70f6e1d84415866505891ede1c7863711ed1d861c78637153e2a9422943f587ea064c13f87b708a21d82541c009032628ba31dc2770a190f5657682ce80cb0e3c31d85dd03160f54285844d084a2ab403283a515050f562ee838f0c76062c54e8abf04fe0d4400a858707aa143255fc8e9001e0e3c235863b018a01ac2ee88af002628ec1d84a9d801e01a41a780c5139d18ee0c5863b153a2afa054ca49087e14b40544abf83162ac255bc46d10a12ac631d87b7069e18fc552850c921b171429c890c955b0d4405d827e9557062c48c4a9d953e25662c4850692770eb401948f3818207ea3dbc63b04fe28bc0fd88f3005d18ee1a8863a8e3b0bac1ae44598182115a1c7c5db0bba231c1c780bf0e360d321c7c5db0bba231c22c845708b2176c2ee88c70f6e030449d871d0a16064c0c586f7006e0e3c1a6493b8e2611662ed85dd08b2231a479c3ad0a191ede2ed846b11751e9e27784c904691b2e36e86268cbb194c46f438f91e210041c7405b8bb6177402d88c708b2176c02d85dd118e1b2c32e871d017e115a32ec65d0f4e04c42ed805b0bba231c264800d0326142a3d3c5db00b6177422b88c68e6f0024006871c8d97176c02d834d0bb6016c2ee88c707561c4a344c40f0266085c005465d8bb6016c2ee88c708b2114a2f4c5850b06251a2dbc89d0cb2237a22cc3ab069b11b4456407d8b6e16bc0f5823280b7016c1a6807c88231b0434e434d89aa23da180c4d50182140c22d407d8bba1edc02d83510bba0d34208889112760aa4098812304f21164180807d093715dc331864280fb01f4332837488b30dc41b6866300fa079c12f44118bba016c1a8834d107a1164268841088b319542ee85bb0ac615dc3d388c10a2214e411289e505ba180443f44118bba016c1a8834d107a044432186010bfa22fc2f485dd10fe0a9432a8411063e0b743f3881701ae198446040d78caa0a942ef85bb13f214e411287790efe279400b86950ace0d8402e80d70d962862208c87f05ba16ec33088c113f208941ddc8f30efd0d3615589dc80b717742e285bb00b6256432e831b069a0d3c22c87b5102e224443f8015153a0a9401b883d060617d446282dd15560d6c386894b0df6254c48e8a9b059e0f7c07a86890e6e0eec1eac3a915050eee267858708da11ac45088af0936106c1c783bb08e210442fe83d49557161c10d82251182198420e85b688b319741a7805b09962a7c22c8aa5875a0ebc0048032953f064400585871425005600680090016005254ec2ab1285280e22d83af07e9197602d827f0cba191435bc1930dee161c501465d80b609ec155828104fe05dc4ac85dd0b76064c37b8587099e180432185fd036221fc32e8661117e224441e88c5118214e416e8511044a24743bc877f002e1a5435b81a4935f14e44d741b183261c0c22d4175836606c40f38174952f0aac48f405b83f6016c2834a95952a042c52480aa952b14b40558973809e1af61ce843c8a5b012c081823509cd016e29680bf0326016c38184d308a514b629681fb0d7a09d428346bd9056133c4a3452d818a00442968973080a1af41d849738bba25cc541c46d114125ce0fd8aa70f2914b62ee81fb08da228429686bd08222a9c4a346bd83f61af2296c5dd08da22840fd852d0d7b) (ReplayFast.packedGroup 6 0x2f6636c816f009d0c5e1b78375151a07dc0f88105062d2f5e15e85f29513009454446c5853e1b125eac5d304a52f4e42c885b13f2217a172c2e50b2e088a5e8c039035d2ab6556885e979f29bc4834bcd82d213ea1f2caa50a090e16202838509f22e241f24aad91122ab444d4bcb831214225c8c2eb17352e2e5c888ff17152f2613586ef0e392b062eb8ac0978f0e545114bc58b0a1c125e1c3b1081108de3cd8a230046013411b4bc196da2312032c879110a20d4441888900ca21325dfc87b110a144c41a4387880a0e1c2044bbd9746223a5ddc9a3130d259e4b3800a937b26f43164bb991360c9c43a4bb78816103c282420b8416081c283420d841a08442834bb583222cc25d4cba911692ece453856511492ec620487fd073e141a5d7c2170b152d562938b550c5d00c601880330a152eb61d784529757142c28282150b152ea62b288b28813142c47f8504880b10242028504974f141c206850a974b117c42a4ba388be224218ccb8906312e8631886e70c251dd63258774973f004c5114b61844e2d821f2c1ef09f20f940274b9d8c921c1a0d3c23d034d044e089835c83df13fc0f784f8973708f41418ac097331eec3f6881d0d4d209e42f8875047a217c43a8287104d06ce1148187036508ce2dc85af041608ca4a3c0c1128d2e5e4a58a6095f708f457d4b9584d61fcc58d4b93911e0a344344b918dee05d248fc349123d261e1418986971f05bc27e4b8d82de13ea5c5c20b03650c660f8831895832b0430a49e18aaa27825c4c04b009215825c3c04902e61b6205ac0b500bd2de611e832705062de25c2c54d11b12e0e292889c8e130024006800b0e11069e2ec81a697031e144e04b598bb219fc34e867d0d8202641288255052a0582190c32115592bee1758afa929b178c4a64b3b8aca2cea1fdc23d07f52cae32b8b2a9577194455d4afb8baa2bea165c077059529862f18a60929b0c9c4a64b45893a2d1259dc65716b12c663148b3a8663194c19849798e6e2c62010c62900410fee2ec83fa8fab016c3ea415180b60542486c64b12f114b632b890c8217042c29649818c9626024d6c64b1359000612580008a4b1764292438f80260e3a111c657044527fe2ea89fe939719e44e54a79848629e2101c23f04052bbe02d8aee961708fc5854a7587e229d23f9c5e30fe51c0e0c987028bd7016c2f54b49858e2d225b4c66316d12c862f38b20905718a441545df8996177a012c1f100492dfe039807506c128d619189c1146a2ab23f2c16b0fc90fee04e828707f502e605c875696fb05ac3cd4b7b8dde2db24a6c245050625325b6c245051a2db25bcc6ad01f5253607d89a312992bee14b809d15c32b8407d440188022bea5bbc8bb16eb117c4634a6394c618425b9c1530061004600880c283cf079c0f6837296e3234c32988d687ab091416e891d063a0f525b7c88f104e213a5b6c31d06fd019e20684090712019a5b5c45f11892da62bf8345868a190a5b3c57f128d0d4e035806d0afa0d4c3214b65828213aa5b1cad90c25292e0998a4a8d5708fc3554b61951a0cec1b940ab801e02aa5afc84d1572213a5aec85905c6220a251c33b067a128a5adc07300ea0d7a090c66d0c4d03fe09080ff02852d664e08225135f26bc3c449fb88d627ea5abc88511ea21c25aac7430f112d4e171823f05992ce659c88e296a3268c13445b58afa16d24cac57d0c851c1e383862e894700244ca449f893e128a5a7c49d08792d360f6831896972264175885c96931d7452e4b4791b221644088894936726cc4444b458802139a5a1c2b704bd2d06207858a967f22d422f88c0967b117c23488a0952716dc47188db0ca222622dbca930b6d2cee3188b3513262cb259cc873064e226259bc46111212cd644a86b110dd2cce4378327112927b64c9856513d923ce479818f00152cc60e28158965f23742b288e4965b29b44384b2b85d627e2594c8690baa21d2593c8e50baa22ea479c8f30015100611a806b080203b24bcc97912a52c9630a8ad9111621344088878962b2b6458a884c96471854308890f0a7222144a988969643088423288a08b3f14e42cf4b1f910a015c42d408f811e00ba58ec08b087d281e503885a94bb29744454b1782622c5a58dc32710f12c6644588e5113a2ac448e4b178252122252fca5f11751ce611287390ed927ae4f58aff95fe230a4f5c46b13d52c5617588789627091443941518ba605442f5408b811600ba0c1c18302b12c3e0b2815882db05b412f476780b61d9a586c879064e218a585c2e305a12c1622b808b0dd926ce18e887492d326cc4b44b03832609fa57dc48909ce04840764af991120c8c44d4af791060c8c44a4af190de14e44384a938c9e193444b44a38946013a39bc73715252b9643e88bb00ae214a56fc85b1376216256ec7fd0a19296e085810d04c9196632c8a5b11b6195c44c46599136238432c88dc95b7211446d885d00ca226256cc2e305ba213a56ac2ff04c906660a7819893a7221c46a88e111b6274c42e4ad395a622e42ec885e95a7175c2ea885295a3222c4728861156201ea567c05b12b2238a080c88711c604044224ac9959222221b2c36511ca238432688dc959b22244728ac980ae217a533ca6710c12b160fb82649587221c42e823f059d1cde39b882b0cae227255fc87f051e))) (q (q (ReplayFast.packedGroup 6 0x222c17185d709f6056c05188490bda28ec456823f0536093c37589510ce619dc46f89251139028e2f68645111623e443b8c2709f213ec1ce839502b605bc0b3804f0062028c21f848b096a239414386a2984f17b4322888b0a2e14dc5c2855111ca01ec3bc86e911ca17cc44582e30bae08fc140825101262e6a5cfcba70a161f1c54e8b9e96e7004c0078b7309f500ce3878779044625c40194c25848a0c243c14c238ef225742f54a138b06284a49ec2eb127930861d7868c86ab01ac0368354983f25cc21f8a77183b028c0184c1b88fa18cc08b81fd0d152f6e1ca84fe96cb19e45b24b0f8c060f3c29a41658bfa225200fc165003e2c3a10cc185161e2f6c3b48507038e162a0e5c009031e072c2c28218840313341004769831e1da42834c19875a2d225fbc04d038a0bfc16b4b2188ae2fdc2294a9596421f3646184631151019e58080670f3307a45c382c397ea013a033cb0117ea25cc0b984ff152a2c0451d88a9044230645fa897302e601341ca87e514ea07940f581f10f9a02940338031127205640c881850586030c332879898332c0460bcbf5182b25cc0b98c1386d213ea4b9ca4912e5304626684550246139a203c40707a52a565808a3b16422fd43f2836914ea029403384cb1272114c49d83af02d62a5427f804d087608d427384e5024619940a14a75887e2a2453a47e589f613e40b9839d009d019e5808a3b00ce00c40b587e509fe0e745a085050a0e0ebc0c88185031e002411a82c3099a2b1409f8c0f8876139a5a0c7691682162c206845280cf004c1ca806697db11ac41d4b0193d62c045a4c45708a604c45db8408960327ac1d589fb93f60b2445b4afd830a056256bc5831333161400447a3891e22f23b7c33d0011019e49d850500ce2eaa3aec507174e162a15ac56511b505b615a876f03ee05b2377cb1b15ae24722eec1a909f517463b886ef163515e6546833d06e507fe0c581fe890f22dc24788cc87b715ec2bc8008872f0f6c4cd4293887a10fc1cb80a7009d041e0838487112e11b4446829310f218142fd8607112a226c44985cf0ba20a4c43c86071126181444a8601113a11b44468487112e041c02d877312562c6433584b915f9174644d87a313750a4e149846d111a174451d888e85272194122846d111a121c44b81070526016c2ee889b0bee17d444a889d169215945078177123226622eec46d111a121c44b810705261d74577883708ca22444c183ab1232177422982150e591d7630582c708da223424381070eca1d744a5889d0bfe17f44498b230f47122c4ad8c0a8ebb1d742438897020e016c40587dd0f561d8c49584e3112a17dc301889b0662224a243c4651602121c448471b8e3623c43d18bf695e712e44784ae188d6223a3cec577130516de33084cb0c85121e57e871b0e562fda124c24704921a141e68486820f2c042db85e7020d16de32285b70f3a11ac236888f111a0d4e2558b1108462bcc09341078c8a17d432c84231332132c1a98b8f09da01a4083499988ca22421a9c4230c02132c1a9845509da048c00447c382a606521bec42906f90e7e2268a2f031623a41cf812f04f9017e014802b00be1f5a397c5d300411c262f9839b0bda1f0c1e084e113321112376c841056621ba2c8c5910b2a0d8225bc525034e21921dec351001107861f7843c806710dc34d401f83c206ba00ac23113cd003611e8bec8017175c1938283047a2b82004c01f0e12003400580090dda118c00a401f896e002c00680090066007c1cd83bc896f002c00680090e5e12dc22f80148def12ec4d044b7896e11a438444b78dee2462086c10d096d0fb61f383ed09d51e4e3c98889048a21d25fbc45102621022534ca690ee1293e2828a4f0a1528be47483ad03162e9c2268a2f0062273c5168946961b13942768107820e050a4a7c94f0bd50f661c183d894bf297c2ff89e993d22fdc4574a5d94ba2d245864c0d90da0c9c44949e997ee27a2605c89b091e223a604c8ad180f118c4634c0588c622aa1eac8c5115e17541ea4bbb90f6118c43f4b1b96921e0a4a2c20b128909c62f18c030f0e268c137827116352e3e26584e48d631ac41938bbb0f0d1d66385892b0e1e268c2f1875914662e52312c5ed171e0e741ca8625087e30140b78167009e028c3764c058c3613ea312c4b30c4a2e325c7c5ed087a12cc3128b8e98072764586862e82db05b402742df85be2342600c39b088a024c27f815b0499299637484a1052e22ec2ec8525013a172c11f824d1116056c30388d10f7a23942478a6508712ffe120854717fb13cc38b4ae185d62b825fdc9970e9a27621eac86b10fe0f544484405880a0f425fcc44d11d20d041cf4bf78852109c45e491793ba062c48b4bf5814e01245cdca49087d0fee2f982b305762e6c3038a5d113a0ae443088771176222c16d83fb118e13144788bf388d222b25cdc2b910c222ec2ec82b310ee027415d889d11a21ef447282eb091e2e6c5f8c6450bd92fbe3ac86e71649156617582250cae15641ad4bed8bc20a5c19388e717d7268c07d4be982ee14225f3c889110a195c43c4be58cbe17b25f1c53f0a821a725f0c521059910de2a184368c2f1ba43634597917221f443488b510760b7403f85970c2d055e0ab819483c7078c0e64bdf83b20b325eec50f0a2220e25edc185174d) (ReplayFast.packedGroup 6 0x16446d88870bf61804471860511aa181c46688a906361064199833511c214e42b287c10fe220940a280810252167426484cd082a002447986a90392060c225815b02d610c4422843f10ba280c1248093050a094a046c2f709921334004844b087a10fc1ce8c1d011a2a3402781c305ad112e2548a4909b613745b042f788a611541d782f6883312e42298455075e0eb409482f7811e022c05e843f001212a452481c3151a0b5a094c453075e1154094843d087e0e74085804f046a05a460888f2825312a45248a8d02d2071416b812911e50206302860111b6144c4228167030a1da43ae4059910e181c466860511aa180447185fb11c21f043f888db104a112445b8487137610a43bc8773125619ac4618af300b2264c27184b9097a12fc18d841910e62ce419988ed11e222a42898845071e0bdc42e823d0d5a10ac27986811832020220cc11711e222a208bc513145e211202cc8870c0a235430388cd0c02238c2fd88e1090e11244dd8773125619ac4618059097223c44fd4059910e181c466860511aa180447185650bf6238429c8487089226ec3bd87430b86149c1e583c70a522b3c2f18af30ee624ac33588c30e021d4c45b87f1104a0164319811718360c6c0fe8a2f089621143918513044a10642d04af393f6221c30288d50c0e233430088e30bf62384243844913761dcc495866b11862bcc443860511aa181c466860111c617ec4708487089226ec3b9892b0cd6230c380877b0e861d4c45b84290a7215943f8882500b211fc4c9896f0796170c56785291556306c4cb88449417175c505475984ce1d62590c28316412f263288bfa96f3175c5bc427184ce09c25cac23d179129b60548a6c8017178c0054a0f8bc6283a572c44915c9253e2e7894e9723178c5ca4559852a1562397c5e70e5d2c6e1338b1a87b3004c1ec42e58cae0b92595c5d7172124f61228c288daf0a5c49e466b8bc219aa21bc5d5086d03be2f086d6814b175c5954031814a00c2073c0e7006103ae0758030817f02fc018408d811a00c2040c0810061003e00780ee8187003c06140c5801e0312627c3510ff9302e41f848f10752c8e2248b230f4e0b74440848f10f91e9e6058892820712b421f81030f4d313625d886c989718143ca4c4993ae10e2051c60311a215342a58537188e18140514c4791ca175c45d848f12fe1cdc44e861105d629943bc4915828224525dccbb911c92bee61d884a94db1efc3f7882111ba237c42d887114da225c57d88b4988b12b460f45978b2e223a621c749106e0a444324c4182d6056261fc4bb10d60c9c4484bf9919620fc468888111261a3c4514beb97f228ba566c8e5159a1784462418382ce060a3cac0a310c1160e00485830f291a9e06f86a696432fac1344a0b81f60bac5054a83875a2c8249dc9c5157a002a13bc013075a293a0d8cbb1174e2edc13b81b0815302a445a8c3f186d02a646f85e11182178c43880a9017e115c22a840b0d121334541468982662ec2054c8df0bc223042f1887118422c8449d81910a0e02a422a8689139d02a646f85e310e21784460805b11b63084590893b0322141c3698c3f018211442f48b4102d202a261fcc3f187a237a61fc05b11b617b402d865f11b530f62f08b6b118125b60ad896c956b12742628931156930be617884b052e219261dc84f064e21825b5cb6b13050ec61d88baa9873082c0d7430f875a141212ec10903da097418746b18bc61ac21f4c06b027e13341f44c3788d2229a092c12507d130d63868aba986730cc14d8297106d30ce42782a1106130c6234888c8f4f1e9c2744c2f851a0a1c4274a8b87962a2a616c89d0bc22242614c32d06fd0246048803097d30e845f44373868e0dca05dc88b047e2182017c0bb005d085610a82070b612dae1d588f1081e2c82594c29f10612c9e4a587150c2a120416c80db05ad0486255812095a70b4c4c2848493e30c144afc6710c4d112658084490f7a2b4a224c4490baa1ef461485bb16d617cc14082b7055a17b444d8b290c8a2f94593832712be02b453589a30f0e25964f8862e92bf0c9c2dd895f13461e1c4b2495f8b82257c1fb4b6b8f7a11242ea8b6a985706741c2849f091130a622487bd0baa309e23488aa96fb004c5be478b8f1611fa5c9c65113812e163de88dc8b7b199c580430d8b7a14f40db8528846719b437182330c4e10841864b558bce019a050c0a10061112622485e7160119061db8640889322dc2248691923622d22e8c4cf16a9112622488bb17ca22da224c4490f7a22da224c6910f0e268c224888f116e170456985d1115e239c36988688ba32b4c45b85d1116622e429c86910f121d4c3c389a30892223c32885650b8224c4369883b10d22e4c4cb83f70a2605dc5c246918892223c32888b70ba222cc2b285bb0c5e0c9c43487bd0da62b4a224c8b70d2211245694691878a22da2e8c5f715a624c441d8be50ba2181443e45d18bee2b4c1e2888f11721b4c1638869172616ec45d864b0bda19cc45a822500fe174438581771256141c2b18c028d1f192428982a1044a0b7419186910d1d2e1648c889e96ab134400449858dc21bfa351c5bb0b7a2d52127c3b108ea2612051c88b047e145c2f68645014621241278537170a154447285d705c601ec3bc86e91736024c14d8250849f093c2fb88e4849f)) (q (ReplayFast.packedGroup 6 0x101c5cc401188a6115c26680108f670b8c0d347a98ca627e23bbc7810cb1022620386a503f20222021c777008629dc58e477788aa115c20587a907360e541ce80390d1226d421f8c1d009e25040048b030eed1ea622a89b50879010e3d484410e76010c04547a9872a0e6c52489b50f52114a0aec26302e6057413047818c16169e5f28736896b15ac25e87668967288c27f84f902a6169c283430b89660c2c259817304ca12cc0b984b50abe10ec280455d809a15743c0401f807217cc15e8185003d1ea601c80bd017e1dde2f98aa504160af40c4877582de06ba3a6c0430c3a2c122edc43d087e285c27785db02511c8e11e8327172e0d9a38fc1e505ad195e24a869c824b01ac09243eb8cae1edc052423587d608d236bc48f0cae254a346cb9f0d1a01b4034818f178610241c18a228d1b269c5cf4663931e137232fc09d116118f631480a9163d18ce314884f185a015a310c9970e9a03ba2e1c60700c916d626688f682270cac089459d92221852299c6790462108c2dc4529892a2802268c41d0a51129e09f86790b5210842bc449b89a2126a1dcc2eb137908260c584a713ba250c097800907b608240d98bcb077216ca06bc03901ad14a633185b4868319e41ed86210681126e1a3849a8a4f19e426484cd06830f6c004822b0b61091e1238bfc867f0cfc1a0800889bb174432144d98a0e08543e144c390d227fc43643b789b210f41db8a9c86e704fc1b944a58aae2622144c289047a0472203c4bf065618c21ffc2eb0ab50b26129843885870acc1cf406585862dac032840710f90b0e03282c910f9019648d82c3109a252443c829700ca2f943de888b1112204458a87790dd20ffc251c39b180207bc52443ff894620d44a48879110a1ef4161884d052e22240328be5111620443bc80170ab20c6c2f982bd10f62efc01a899d08c605dc43f8ba718320ffc13f44a38f7a0b0c42688890bae252443c80650f52201c3ed8be511f2246c445886317ce178c0068bef0eea28cc43f42c38be60adc48d87bd17ce246c44285f3056e21e415c88350da6218c3848be5177e222c52e85e3083214dc161855111061594271874d132d0b0e2f98419089613fc1ce82c28897096c0b984f71492111220cc4fb0fca05cc0b58c44866b00d4492899d02b605dc27d85070a6e158c5ce4325864a04e41af406588321b4c19a887d083223e441a897f1236122c3de806510fe10f453b8a3b073a30845a4812907fe30445d882198e0609fa032c33510fa10644bf8889162a246c5f3884d10f222143d488070fb6065c5f2888b0bc2112c0fd8219094622045138603177e220c2b280648947122c24a849301de158c2b5850711da064434d81d1183d112e19a887d083225fc43c829709161e1c3748c0108c621ea20cc33510fa122c3d488070fb6218c2f686690cbe19dc444888b10f210644268a3f001510662f6865f0cd20cd443e891b08322fd460a838501da182220cc33510fa1c245dd4335866a101e234887a87ff02fc060819112ce23e42838bbf0ac617a403243358f7a2224247888104720b2622f887e84a7275c36b4239875627ca103c15b1249071e0e381f302b2081c11c424992d6154c36e84fb0c4e05bc37142198656130a0fdc56d065218ba0dac2430132094a076c975098a127458b80ec826313ec3f28173014e10fc25a84a50c1102365e281310491016646d808d11c60cd41648a3b1152144c4228059036a0f940fd84550e3e18f438241fb843207ec282870515490f960b38afc8233046408f8ac2822f292421e405991b60cd41648a3b1152144c422808d11c617d447085fd11aa14e402c84cb12722d241d7811707ca21745388687138629d4155839d14ae10ec11a8c1087cb01ec5768b52822f132c45488db0636045c439831d113219941f481fb0c850b2645b833516d60b2219acaff050b28ec54a408d960228ec3e688db147622a428988450c520a14046887312b22d2446d88d50aca016447a878512961e1c4d1832d0c520ebc1d683350a0e05dc3c1828114e20a1c42e43358b1628b419a8687006229d219ac58b145a016416389d3162230742af8b8d12e5023646d88a90a262114226808d145e10345d742858a2621140988bc50492115c22a84cd1549092610c85e907c908660358a83017904c60b3818509f614cc0ac411b826217a2040c2af122d01660408059044228ec454408d8a262014285408180b2221c040808d11b628ec454851305090236443811b0102016446d85fb11c2181446a85390c02238c2b286070492086442e82850b5a023444c42858c0a18044228805145e0d243ae421997ea25cc026817315aa2ed40184129846a0ffc346408d8c0a181c1248601067202344e781290eee11445d5411b94760162040c0591476221c30088e312b2016446d860511aa1594040862f0f0e1e14374894b10e6236c2fd88e10c0a235429c860111c6181c124811b1132241442e8bf512e6013417e81730f662b5410c80308237181430382490236114c1d784a30252023208dc6050c0e09242fd84c9099a128c004808d0392060c0c7844b11e62114620843f02b621745018093050a046a040c8870c02238c4ac887300b2181c30288d511b60c6c59c841913261e1c3c287890dd21c543a98081011a09261d68a770fc2114c25484068103) (ReplayFast.packedGroup 6 0x2d62548126814717b4424891b11be19dc44e82250c8a010c3de88e50be60a0405188610da61c2443b8449016a14dc534860500c902d645d84fb02d6293c1d58b748147246c02181bf0146262405a88ba837f092c0bfc5ed0cee2f5a0a9c6510646270402b878d10621a5450f40bb85d6123c25d89bc816f01b403484d680ff178c3248327014a1b9c31740438f7a010c5bb80b710c223942eb807f0ef21ba405d88ad12922274175817f11ca252444e82eb10920a5425140bb980e010e46c88df11ca14e405b807f0ef61d4c05880bb147622b401c89490086212428981528087010c0c2816718721d720bfc8f910ee25b436340bb91b2239405b807f0ef202ec46888df11ca14e443085ed0be6311c1fd86770579057e23488ba817722ec43086e90c0e019405d82e312922e0a05bc0b111b201fc3bd87531262212405b88ad0f7a237c28988e50a720f140a9c8df113a1cdc4cb40b78e1222ec498803716122dd205acb6b16e901fe3de88d911be239403f8861014a252444e407f91b2237c4728539016a22ec0588bf50e1222b41e2889d0eee24c44248513132e17cc3a887570fca1b4c14080170d2a112c43b803500fe13fc4ce8065072a0e740bb856115aa2cc401840b582a602d44a48780816b236446f85390c1610cc2248611091e23443038979078a2b42058cbe5000a02c445d80f116e902c60028be50ac602c407888d90ad2159c0af817f129222743058777016a218446384630e1222b205acbe5118e179429c882d0f921fdc2eb80a505d608f4141877908f6268c04980b711da06fc49182df09e213cc283868102ee02d20dfc7c90fee297c45d86830d5905fe5f2800510ee25fc5f2800510ee057c46c80f1016205fc369886082ff2f9444e80a505d61de40bf8a3b14c905fe5f28c0882bf2f9400281538f7a239209dc4ff02a6288a078c9490be62f942b1830f000a03c42f689830a0a141c61082350276115413a815f087e29240bf804314ea10620bfcbcd14ea007a0afc275011629440a98123181e13fa09dc4db099a177c21f87030312063c01882bc81e3158c4c1800501c72fcc45d40b1800a2f9446f4005800a2e14019c033175200142b18b3f130611a45d9405d8c8a24fc415403381e2001431485630066299c2f9805d11820c3c3848bf50a0a10644b983af089629d40f78235013710ec0188c110ed2002202ec0050c520d5c0198a670da62cb443885f30502192c0548563016601743ed842d097617343c389a30d5e09bc5f4844e80bb181c314860b06ae2d3c002803314ce1b4c59688710be60a0432580a900ca0b743f989a30e1e1e1c1ae875b070a1c241ce813709722d12019c005052e0bac2eb864b06ae234c2b88629015220843df87ef0be600cc0cb82b310e22cb4006800b01f62c84460809b0dd2053c0bf87230d922f8a019c357000a17cc1258563057a141c0c88043147623042318bb2800b159402e800512622102002c05d0da6159402e83c514aa0a840028ba908921ef446b87cd103a1eec3f6856b0ada21bc59980331346038c386870b129624ac4b88437166a02c40ef8b98816312fc05888c90fe6170a071c56500ba0f1452a886f0ada15ac3de88d70f9a00142248ba916660a841128563064a01fc09d822300ca2e643038543092e1f6c4d68469097622944c188be80670a84112870f00660c94476405d800a2ea42b286290f7a235c3e6856b0ada299c02e848f1192181c0328b5d01c603c64a48a5481c708fc04e82970a4a080c4bb870d0a8901760028ba90c52299c04e84490aca1ef446b87cd103a1eec3f6856300ba065c14d894914aa2d1c175800b0ef22b0443784a10b96141c21c8191144901760028ba9013a15943de88d710820174071897d14a9038e04e881d0f761fb400588f910dd01762b288410f7a235c40e87bb0fda0aec376800b14a900162b286290f7a235c3e6881d0f761fb44a48a550be60a0402e800501e2299c5a3877f0d2a038c37685e3064e002c49680c90e39038e2b5856d0aca1fb440e87bd11ae1f34314894914aa17cc14080f114ce01740028b470efe1a542c9869f0d760bac3bc86e914f21dcc3808563032e08942ac8abb057a04ec57b862b01c6141c30381910fb6010c240842d117d03c62b285f3055a21bc2f182b910822524599805d000a0a0452a87bd11ae1f343848419176614dc28983350da2184202ec5650be60a044a48a550c521ef446b85630b82175c5338709055a0ae42838bb310de21040bb8513006a0fdc366899c800b15942f982811292295421987bd11ae1f342b5856d000a0ab415c886f166621042f1822500ba1c34385894b1256057c07881bf03bf0bb457440f181e20bbc30985370fc906fe40e87bb0f6e2a1a0afc7cd0a86124c30988c90c0e243a02ec7cd04460d6c09d83251732243c2498607119100162b285f30502252452a86290f7a235c3e6881d0f761fb42b5856d14ce0bac2c787790efe1ba434a8a790a8a16443ed84930b2612545cc821f00ba23b411186df064e0c8c37682e902be00140df81de8b270cac09c871c8b23248c04982030b8515162ca85430a8a164409d81391731163e2b287bd11ae158c48285370b26163c282898909f20e8428384fb17660e2c0d5815b1082249401a86928fb7232c2b288c88f9b19245f288d88f6f))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec4bb823f01ea121c14c8699142a09444fe81db086a2a1c34e87e305d903d64a585d705c6011c30a848b0cc210cc07a84cb127213a40918a17087d03d62ff822301ea252c2eb82e30c2a01ec1ef815d0df625dc11f82990d3228544fe81db150e1a7421687e705d903d6466842d118503861b7863f062d011e4a582e30bae011c29b8619091615dc1f585d7008e038432a894b05c614dc30c8577091619842ff860b049603d43d383130a0e14140678195099e17444b388150456064c51189e707b2093a0cac6610c860f545b240f58bae011c070865512960b8c29b86190aee122c330831301ea133c2e88411128903d62eb804712960b8c29b86190aee038432a83130916198432185fd01ea041c5b4832e81eb1bec18d825701ea17fc111834307521eac1d2849303290cbe197800886271984034849b09ba0d4408340e1847e175c111894b05c614dc30c8577091619842ff815d0df61fc43e088cd090e124c24a83eb062601a426e831b06a217f45a982570d6e23540dd81b701c228ac47e43138bfe088c46686610df60edc03683f309ba17f418d88d516a606dc18943b78cc200244a28bb10a0a0edc321441187d60edc20443eb8cc216dc49c8b8f025e0f5620e8bb0808f15dc02343b98fe21f0447743a9919a19544494047808e19842d785070cc61074627419582ba1bec18d8343069e0d445a98257001206e40db80df07e61a6c18988ed0caa1f72023c047099616dc33085b10e56082c4e68008808f19841d485af0b62141c282841d0846082c0238194875301142ee85b0874b235432a88948733126c1a04335844625dc17185d709f6056c4cf85fd053e2352192c5fd11a90c4e11187c10fe2057437d8b5304ae06e406e86a685d31bec515852105d10bb623b843102922c2a174c63905a10b7e0ed841101e50aee5db8688844725dc4a585ed0be619141408bcf00f5080e23188a6837f252448d81bf12ee252c17185d70f02185424589d1040506fe4a48223037e223c4bb894b05c6175c11f82bb0f02225c4fc8aca857719cc2f782810625088e0df89491126223c171894b0ab61914247894b05c6175c30c853712ee13ec0ad87cf133d087e2f9843f050227ba0dfc94b120a14dc4bb829715c505764bb894b05c6175c11f815d102606fc41282231016094c48288110a6e122c10f843e844706fc41286750446024c0df882510420aec165c64904a50aee0ae8a911025094e5f2882c844706fc412897705c6175c11f825112fe0a1c401421f812628a412a41bf82ba204c4bb894b05c6175c11f81bf0c32122c14f8a4084070b8c2eb8a8083bf25dc57141bf8a6e25dc14f8ae282bb25dc2358825013a0b8c2eb823f04a20b8c11f829b0a4a1fec0abc9f71015038e1cd84450916038c28041539846184209ec43b02b904b649485a4821f189c3d780a70abd04365c98903124904160f68109009d02ee31681050c5d015e4a4800596d6028461987bd0e6e11240518057000a043c303812d0e4202ec42d885310aa215c50388590cd6031e37389fe8177112408680c7116a232c05d8896826f12ec1dc40c7818e117c44740c785d6117c45988b10a72031c335410d93d211244578891117a0bac2ad87790dd2094c086412d9866178461e8c2d0f96231442a88bf013a14b2087c0a3000a1cdc0328acd0c7a18cc1918ad902a6178442a883d07d622fa02bc60301421ef439b8449014618140328acd0c7a18cc191810f15ca2afc02b8857091e12ec486410f8bc21f2c42a88bd107a123c2ac410d8942027422f87a30871031e22487851296184c39040a1806e1ef439b844901461b4c62180a1000a031c3038b0900ca29744ea89d90f0e1e143c689a312961a540868bbd021e2f0443a410f85ba27e41ad82251081043644b887116da2302063c0a1006e2c243de87210f7a1cdc3698b3f13aa028c05080050766112406381df020a18bc3c2878912961d4c086883f117a1ee446484c10a72224c11282cb0b41043625d848f137622fa082cc3f1819031e05080a30f7a1cdc36989d516321e144a58bbd018e039c605848b0f1a1a543c48753006e00146218449044a14e44fc84c30b420b64591832708260d7c1df81370752139c26b8689025a01a416b81570eb9039e464848f1165031e2248b3f137622cc22f88be81431ef43698c430e6e028c30280a102d613ec3b483690b06296c09e81bf02d613ec301853709fe004c03283ab0c82275427385310972141c3ad81770f0e1e144d1894b0f262c6c26140a18f7a1b4c3028a5d00ca00dc10185f318861cdc0518603149e0e941d583a913aa2cfc08280a104ca031c0b980db009e039c0048585041a141c58781770a6e0f5408688cf10ea226c12286f6821b310c39b8449021a1e9c3778c4d1301043639b845f0b2d028612d80a11825031e01b8203188611241328173009e024405680c7024601a408781950916141c2b18c030f0e1e144d1894b0e421fcc4a98864820b275422480a305b2096408684ff09f6190429b8369020a139c25c8ba10e41080e20f83990781077e50488ae837f293c28585050a622dca0afc61b0bd902d621080b48147028c48d88de81c714dc30c40a3837e028c20c80e28147163402180a3115a0da45fa815e837f16340218605014622b40af858d0f2a010a071c0a301c5) (q (ReplayFast.packedGroup 6 0x18140018807051e178c06940e38bae0a7432980d681c315d4301853507c60f3c51c40d78a222bbc06ac92714b1034603a80710e1e1c4400b8753034a24dc57a40a38bfa20b204ac3ad0a1a114c08d8456810b204c22e881680f722ec54f800380060fec051404389f213ec1ce816702de311402740039236010c00180a2808f059c0b78c1e800724c462540018006000411188e3053e000c04a800111be02140ad897705c6175c11f82510126027445d843f004312b436c40018446252c001800109aa0342000c08500360254001822302ba25dc4a582e30bae182c11f802101520d9446d87ef000201ec30a8047053e11ac4aa81db07be2a1a068c07b14de0212010c08504460b8c11f802101a2175c4a5815b12ee208c45b829b04a2024c4d88a8f0c310346111802101a2182c12582c7108a0354439828701ad035633c82af01a9035e010822312ee08fc4aa80850036057437d8873065a2d4c0a481d3150a252c17185d7047e088c04280d1004225dc4aa8a7912b21bec43989db065a2d4c0a481d314de1864422823102b6092c1638493149a1ae407281110232119c00489a30f0e18d42b189e703122f42010c97712960b8c2eb86470c2a008414f89fd00b6175c11f815d010a006c4a582e30c2a01ec1ef82df0e2e076c4bb8251086a2a1c023824f0fc50086042894b0c8e01ec0ed85d705c618541ef805b003602540ae86fb12ee08fc397829d04ae09444fe874b004210d406b4047810a252c03d81db0bae0b8c30a83df00360574023865681a3107433c894b05c6175c068864700f6185429b848b0b5e103c27240d1810a056c111897705c6175c11f80e1116e027441187b304a22114439828104620342070c223010a056c0708679081613245088231006e0c1c54a40e1883a19e4070840309fa08bc1ce8a4916ca013a068c18b03590216001822312ee0b8c2eb860b047e092c163899f04aa0a0406880850c8a135414f8287013a0a6c43988b7108a08c406a840314221074070c557019e29245b240d788ee2a1a06ac231067e0dd4070813f0a66002401c81b2810b25dc17185d7133e0a7c0ae80951296175c171861500f60f7c4bb823f04aa006407e80e30e96035400182230df6238c042895910e61c5c19680e6810b08fc2eb822312960b8c03d897704aa14dc068899f0502021444c809d053622dc42288051312035a042c0030446238c3f8815d012a252c2eb82e30c2a01ec1ef8977047e095400c80fd01c61d2c33f853701a2267c14086fb06460a545a98257108a06ec04288050cfa08241cf83790f8d00864a5807b04461bec2eb823f0e2e0084073c52116a5038e4bb82e30bae267c14f80d1129601ec111854111aa175c11f86fb1536000c471832d10e625dc171899f053607fc42240d592ee08fc17185d704aa252c30a899f044610d42458093053e29ea068c09505c6175c4bb899f04460a7c46d409592ee0b8c2eb823f012a03544cf40959296088c001860b0b1a0d94537807a808f252c2eb82e30c2a125403d83df02ba1bec11f82ed0229000e111894b05c6175c30585ff0006025432c861501ea011c06887a90bfa039a068c8cb0ab622d2023c9770bae08fc4a58003012a182c111865901ea0a7c50a82e30c2a27f40ae807b07be241c0ed80410e8e016c2198a8701a21fbc023854681a3175c4a582e30006182c11180950cb218544bb80f5053e27f40ae823f142a01ec1ef890703b610cc54386a10dbe1b0c128809302b6016c37d87a902ca11dc38b846d01a203cc071873915dd0596171823f059e2c2c0fe81bc81c7038c446411585be1c5a07ac94b0006182c11180950cb2092c16385fd13a50256111809501ea0a04143829b10e6045442240f592ee0b8c2eb823f04a2024c1118003012a236c2ff894b01ea14e430c848b087e121a07ac09504460c9204ac97705c6175c11f894b0006025414f8251012617fc30585fd16e21854245843f01cd025614f85ff0006175c171894b0f52232c3df805b0cca057439f86fb12ee08fc483825101ea18642498495012a1a7450d81d310860b34168831b08f214ac2b1870509b9025600185ff11961efc3f7823f0bae28ac37d82ed0e2e13cc04a868481eb016c00185d705c6252c3d487bf0fde17fc4658977120e08fc128809302b6057429f81950e2e10a445a80e31541011e0ae894b05c6175c03d8615092a077c5f140038bfe05744bb894b05c6175c11f858d008e01ec30a853707be03d419a854102ca016c14c8a15120e09444fe8be300821d1c174800306261fac2ad87e28627175c11f81df116210d404c8ae70e2d000e2a083df0bae000c5ff81df086a22c2174c94b008e01ec29b80f502ca093c14cc66104960a0414e8b29046213442d8857f00120d1c311424f92960b8c2eb8615091625dc54041df87be057437d82e30bae08fc0ca82ed0e2d05964a5804700f614dc07a822312ee2b8c0b2828710e50596330834302c903d607a82971296011c03d853703bd05962bb866281eb03d44a585d705c6011c30a807b07be17fc111815d047e22643d587dd1126016c38b8165032b13cc2a082e881eb252c2eb82e3008e185424586610bfe1bec11f80f5112610b423b8891059e132c49c831b171e13a42db841d02462d9a07ac94b0bae0b8c023861500f60f7c2ff822302ba) (ReplayFast.packedGroup 6 0x17a42d685390fd9009e01387bd0fe9009e01f87eb0fae17cc14080270fa62f943fb85e300be1bc44a589770bda191401486770fb900a64e283ff103e122c53f40278c1617cc48d82b70eee009c5f287f6804f17cc15c87d112361fbc15b87dd044a0a0401580270052178c193826f0dea268c4a88787133a067c317851302b6158c3ef8709105d00fe3eb85f3050200ac01485ff0fee17e43fa805112360adc01f805d0c0e09c2028c5f90fea1f5c2ff87f70bc617cc14087d300be1bc411185c2807f246c30180f0807b134c4ca403b8176181c601402589fe0e0c3cd4015802a209401d87fb004a00fc41480d702ad009601d87fb002a209401289310ffd009601d87fb002a209401288f91005009601d87fb002a20940ab8025007a205c2f0803f105201cc19380b300a100f6012803f105200ec3fd8015104a23e449888030ffe08f448d8949185e20844058723007a1d6429c8605103901461418b94807f00543de8824804b20b400a8be510490056029801510420144012817700e2200c02a805b00761fec0c481850d0e1ffc2e9823d007e203c28785eb0ec623ec13680ad08c2205c396845480a7005441080530a1e00fc407405396aa1ffc2e98537002a2084028805500ea01dc09685ea807f11ac51d8812802b01c4401805500761fec03a846b10260054405803f00a614dc2a98555019e20a42e780d314d20bac40387ff02e2029c56a4053802a00fc405803b0ff600940bb80711006015402d807500e60214416805306360d7c38789a304d2028a042c015007e202c01d87fb010a028e34387fe80a7198410a857709b9005601d87fb0cf2014c416801501a9014e235881300761fec33c823112d6014c0518557019e29240a0875f01a9028e33c803b0ff608c4012817700e2200c02a8901080616e42b188ff094e201c122832d141d02862a986dd024100fe01f880a810b00940bb80711006016c042832716a21c3a012c02501a90216038880300aa01d4039832706bd009648c80a2802b108c4dc85d1002a14cc118857d001204fc1b9802509d501c605180a1101602143ff805500761fec038807308d611b4409880f074e16d400481870172201c1a4860104fe20b4056864f01a21c3c38686b3129603640498b1110522bac40840d18ffe00f42fd88288173028440580850ffe174c02a82db01722dfc01fc64f0caa00fa05cc23f0e1e1c34374815d04a220a40498b108143028c01d8beb0ff5021601d87fb05560154038807308d611b42328813101e205c2da83a70012247c54b8187069e0c6c19f8933105a202c056864f16b61c3c35980d9012610fc5888263062a098202ac055054a202a02ac0d500761fec14f846b0ffe204c4b0816c807b0bac5bf4011875a004201dc03b02b6021401e880f00aa209405088210162144c05c89d114b102e603a8077002e1d445f885a28143039c02ac03d01a9014e02888210c8a193c323880b105212ac2a986ca807b065c01d803d00a6246c41285050a160f6c2bd87c308b2028a029c15b032e01544128a3b00a50156410851100a201d4038850b0a0a05dc2b181a301722bd201ec1970756205c01e8a3b1026014c22e882480a72f9402b40518ca6193401fc0f5105100f607383ab014500ee072882509f613fc01d8515101e0e6c2358812807700f402a803f00a600ec02880851732039441280a10ffe0a742e980d11052038c410807500e203cc3b58731105a15dc3008507100e05dc00086cf034903ce29b803d00aa00fc029803b00a202145cc80e5104a02843ff829d0ba6034441480e3104201d40388951034a05dc236880f0736204c022882d0c8e1cc43b2815d100e174c0a9848f01e5038e03a80770a2214e432980e281a3039441280a10ffe0344557882081a3174c14e80d10c9a03d62fa882c81cb0394414815f09f5039605080e50ffd03ce303881a81cb26c40d085d705d60a5406980d78c96094a069c59b16fd02865aa882501a60f14042891b104202843ab869510160a845bf8b5b05b22634401832704a5034e48d8821059620a4069880b0ca2094a069c305168502862c680b100ea01dc4d885a0810b034c04283c50142209206ac46d101d028e232881681432d5406940858bee034c05188291016028441285cf05460344410854b09f6056c06a8515101e0f844c4808481ab03542f540d180ea01dc28880d715de056c3b584fb0ea6277a050c0d3032e2f9448d882113a20344289880f0e120282068c0d31236208440585f7014620a40688b7f05ba0392051c8290146202c3bb865501cf246c41240a38c8a24fc41286470145038e0968aee81a7038c41085f710521ffc2eb80d3104a0a74288865315de03cc3b581770ea6141c2b18af481a7038c41080d30bee20a43ff807500ee039c27d85630b0214dc41686490b421d3c4a58367034103ce2eb807500e20a74288865315522bba073c0e31042034c3ff85f71052065c03a807709f614dc2fe8605105a201c3248001051e1d3c2f085a5102e144c4c1880e81c72914069c1970e6a056c2fb88290ffe01d403980d310160bac14a80e110421ddc0718361104a1c3411180e58c0a201a070c54b01c22aca069c7ff032e1cd406984f9027614c428340d382b617dc41484f701c220840718825059617dc41480e11042038c41281970bfa))) (q (ReplayFast.packedGroup 6 0x1134283887302ee0a3439440cd80f200fc3e085c1059e0b3406e80df037206dc0af404988920b641c6403f889228ec0f5803f0da61ef4024403f807e01bc22485bb030e03342fc86030c0e012411d80651262246c1e28419107a23044488537179103363de803f019a11242dd804917e22fd41e280bb182a08ea066c03f030e21ac3c3878d13461a543de80491262246c5f883c5107a310c4608891044a0c9c1af80cd14d5061e2dd81870492074c33385f70bf6118c058806511460cb433484bb0be218d41408787134624f20e9c249030e00fc2e085bb00922fc41e282610f0e02ec11d860503a509864d188e708c622320e9c62903a61822124c1870bf2180c303804917e201942dd83c50476300c3c389a313a224f211dc91b0161061e23188668093012401f8249009200fc2eb809b88c6215201fc03f030e026c0bf41eb97ca000a04dc91b08920f0c5fa8973009a05cc0948a471842106460a81ef013629d20c3c4490c4a00e448d8043030e2e244b9816f03de07ac0d78395042730840c281890e5a002405e8454830f010c1b485510a621a5c62240499156175c428403f84c2112447c8be5123625fc2da803f087e10f453b8a17073a04a427384c9098a00241328609030e012410982170a0d012622481c70092307411d81ca831b213c3478850830f0ab4018818703190996004834904320ab40c68030843300241a48aa3038e307408481c905ad071e3a683c9043100fe13085ed0892246c4bf8be5149212b426d849d0952115401f8609038e0f242208395017e05a45da426391ae175c42c41c7855a05cc17f825e807f112447c8551038e0ab401f41c78aa2181422483c9062211041ca80bf02d2071a130c4490cce248425586690b6a176a12bc84f0c422152129c031087d083e42385d7106107fe46e85d710b501ce03988e0811b06ec08a406f83fe01bc2af844900f202342a988db0a9a083c1cd83951152144c42282531621095644c88db11aa1f042dd88e31526067c4e08a350f0a045439f830c84a7112460e818507ca17d4106875c841f01bc22481ff0e76157a0ffc06f089212ac03781ff09f211241ce84fb0c4e041421f41ff80f20234322806f0892187c0908058811b1ef4037c1ff00de01ce0338a4280df01cc498891b089201cc0ff85d713ee213c03c85c10b761ddc5f280030be623e4140884b15f6083c42a806f136a1154056826b13461e1c317808d033d01be4ad8047087e00e4610810b00de062461c410b88aa042c1e4420f80f217042dd88e713461e1c2e6862f10ae180c0cf419b9142144c4604073889228ec5f28003123611244a485f3050217b432281ff0bae01e42e0807304120e741ca86d30832112c107819b106e20cc19381d3033e158450781f103ca05dc1328c410061074e60b8448833711242f9841908961b4c5f280031236252414085ed0c8a01e42898b2d112e21c40e980650336305c0cf419b90e217045ab8a0f0f1a066c34a877083a711242e081d2841f11242e08839114e219c4468225064e083c0e9cad5014e00c460a804f033e074c598420f911a170403287710e1e1d644d18b6d114101ce2f985ed041e12cc224873b00e5083e22484ff0412096c220420990622144289885a83ff01e447081ff0412246c2248a3b1156083c124c4631189083e224807911c227dc2f686450be60a0451d88dd041e010c47c8bb911ca00e443a81970b822ad453088cf12ee1bec1248605033e2e24507897302ee093e0f587748493226c42f85c111121d6455682db059a13d423e86b1134203240ecc1d90499083e03c8be511c1082648d8847089223742898a3b115507fe48d88dd1262211c28981df115507f61a783bc83f3045416941db80ce280a03cc5cf03b601e40efca3b0891076e224892f0ba62d5455b41d382ee283a0dec72b07b6263c00441b396be21820d6c46d114506961f784f70551068e24e81a307a20ff403584e509ce0dac50b41a3893a10020cfc0b1033d06862b1844c833f0ad446a41958a8214fc03a41818d920342095c3af075a061c1d783ad03022ec405e812b012106061d78180830f00c40c0c97b00121ff41078c4082db035403a4165817201d2044c7b5118a002c42a4015802a0ee2013c027002a02220afc015004e2a2a0aec027002a1a2a0abc027002a2c820a6c015004e282a0a4c027002a24ea005c027002a002a006c015004e00320a0c01517c504f6013801516b104b601380151299046e00a802716f1046600a82f4822b009c00a863881f7005401380fa8223009c00a81f881eb00540a640f3802a009c19840f1804e10c2073c015066d0396013818081c7005401387d8800f009c00340d7804e1a0206ac0270cf9034e013801511d9034601380150d5102e600a80270d49028e00a86a0808300540204085802a1a7203bc0150d3501d600a867e80e7033c3f24071906220dc111864b1701017e524829280bb2c4c443405594262662029c4c9099a002201fc173027a1402013c0270fe200fc23687de807f28ec01f40518462092201fc7e3004e11ac3f840298756260c2c3850b06021022013c0290fbe28ec01387e708be1f8a015c91b00ad00a601384630fcd009e2f9802716d60b0c15682b10fbe1f443e987dd0bda19cc33485b516921fbc3fa81b10e06144c283827f0ac6) (q (ReplayFast.packedGroup 6 0x18140328b25162a0c8c1dd403390b62f9400185d50066216456f89e30b3d026e48d897f17ca17cc14088f90076000c04d828f00ca1814019801d891e10a42ea809d18620bac1ff8ac1005a26f43bc877b0b92090c1208329065612f4250874301a6007421c80d708d20dec45386371149026e4bf85f30502123c01d85c5013a2b041758c3080e300ec59e4057807610cc5f280030c0e01940618057129203fc0388b9f032204ec11b83830a0a158c04d82230f0a27045d1409b81362142038c4330076252402b80c30c0e01943018be50006175426284531236009431e80b1051e056c0c6807081ff25240618bd680af030c0bf897f123610cc305803b0c060e142ea860717ca000c061863d00ca2c5402b870d020625d4262845318322eb401280bf046a05a424f848901fe139a081c5e1185a215455d883c8187180c4fb80c3123623e45f280030bc6181c03285d510962bc408688eb16c5030e48d80c281b3141c28281ab0049030e30389f7162a01943018be5000602c402b878511f2300a02bc5d50c16252c1118bd2807710cc5f280031236015c4a488f9018620ac06c806f0c0e08e403289d5020600ec3c387851346088c427885516da212a081c603006503663058be51292246c21980c300ae23e453680031056175424780d9164a26ec3028b4681b317545f280030866246c02b894911f2030c247882b01da040c21485f305021de425086e9021a0364093823d064e2dbc04e8c48824f2f9448d843300ae000c4a488f9018620ac07685d5091e040c3bc86e9094210a4432809d059104362e285e310ca0bac25b41039056212c57d85e30206036606c8772820720ac592860515bd03b65d2848f013a2e8c595845f10d5030e4988056810b08f4193828314c100ae5f289310055007600e80190871007e1d7863b08b5004e3de800d802623140068c048027246c00988b9001a309a009c949001a169c44d88dd17ca23942f985ed010a004c00f85b505660ab4423885f018612e426d84c9087e08640328af9047e0b6c3fc86f30e1e16ec374821e818717cc15685b508aa09d406140cd82d22f340f2815881872eb4283810b0bd22d040b48b9a803f021400680ad08aa030c0358123046a139c52481ef179a007c21d8a88815b17cc26484cd001208340c78c4103060af2042c00d0bda17cc01c808509b61324266843f14ee307c0048031183a082c15d81c7057a05bc10981ae810b17cc22a808505660ab45e380be810b114c22a80ad11ba169c44d8be511ca21d45dc85e3183202f40458aa5087e2e6c10684a9095a02143c389a3130e217c5448418810b138c31788d70ac60da4587400d94762f9406685ed1292246c44d85f30502191447287c5089222e402b819705660ae443a8bb910be178c11e8239001a040c2148491091a03b438586e503ae209c04286c102c2052c4e34103819a17cc48d8be500ae0acc15c885f11ca22e404e89490892226c2f68645001a10a407687250dca10e44eb882681db239443a85e3177203664958964819b28ec39040b78e120af203ec03d0d4501e62bb894500f901ce199873c80df17b40378677112501be00681ea807f178c0ab400d801a17b43398629007e22c402b806e807f17b433988cb001a1ef4467862906ae17cc03984fb131210640ad82bd17f200fc3028539119101ce2f9800d107e17b433988cb044a1ef446783570c8a14dc01f886d181a0af42f187091146144c60b88cb119202c44d784e2807f17cc006883f0bda19cc46582250f7a233c1568857120a1dec3bf87530d2a2aec03288cb0bda191451d86051146232405885130b3d003600688b1007e01be23488a2801b23e43de88cf0bda1914006893110ad0036436828d0bc60d5c60687b9047a003445e8b97029100fe3de88cf06ae1ee44988857052e23e44368c0d0bc608f4005814d12da197a01ec079007e00f446a85f703b50136025839d0aba18742214049852224f44d28a36807b00fc224828503be00f42c68517007e11240248a0317ea25cc3f2804d02e607bc0f28a7503e204a412f843b182201bc0d2836314a225d449c86090e8a0b5a037c1270286255c33d4049889201e401f81df115200f42dd85f90bf617d425588cd110e238c21e8a770aca0e74024804f0abe13ec02f815b02de2264086884480bf1b744af404988922c4403c803f0bf6221c2fa83c7079a077c01e858d0a2e029c0818c1d10ba19c40a28254807b012403c803f007a226446d844903d20282024c079007e01ca01ec079007e236c01e8887007e17ec037403d80f200fc46d844900920c6c18e832310e6238c2fa8a030cc2017c05b88c30b6e00f42bf85b50011017e252805e816f111c01f8a94809301e401f804911c6236c01f85f500df280c3cc844880930b1c01f83c3089201240768a271529012631482c706ae01e401f88db0a2e11242dd88cd0c1219b402480cd0dfa1bec359801713461c643c28187157218d403c803f11b6145c31482c70c12057c42285710ac61124255866d119a0f2c1ab806f152a1e7c21180b700f901be03c803f089212ac336835700de0f0c588871b087a024c454838b006a0364056845508ae13341d08a17160e0ed206cc2a10fe603641ac8139030228620c3c4ab097212ec4618b1108aa13a40918a1682bf00fc03c85bb0ac6) (ReplayFast.packedGroup 6 0x1a544e8835a80ff00f40248a3b010a01fc101408588c620e203fc6d3000a019400982dd016e2dec14540558c0601ba01eca3b007a02b403780bb0da620f403f88c0807b012451d800500ca004c3058be50006015c01e883d106201540df8085016d015e05481ff163d0156009860b17ca001441e80bb00a900f600280650026012416e8be500060c8c51d8057044a21441048c3306b61a3c386815b129600f42dd89b1123900f65f28003002600140328b3b007a2162056c6d308e200145f280031476004c30580ac80ff00140328be5000602dc2f18bf50026012416e85e705161c2c4958b93182a067a024c04900fe01ba024c837112e28ec5f280030026001403280bb112230b4147884f17ea1b4c60a80b70092225205dc5f3169e0e7424e8a77124600142628603034501fe51d888d000a004c3058be5000611c4231889100fe02b605b8c430bc600f4304407f8026182c5f2800500ab16d45a487030c120154283403d9236305c002806517ca000c009828f162a20c4428884f10b6082401a822506460d6c387870b002e24ac4ce8937172500360aa81e2800b0334002807f02fd0016002803d001a04ea01ec5370831003606680b717ca000c2f1807f000a0f1462185fb1236169c30280b1001a092c16380bb16321e1c3c287891346252c38a875302ae00f42458493092a02b4061812b0be629dc20c87c7089605dc27f814b073a17042b0861303a205643d5811882b32f9400185e3064e15ca056c005078a246c5f280cd0c0a29dc1298bb7015a0ec201ec03d12dd055e3848004817711c45f28003000a12e425d80bb0f121d4c384812b8bf60f1448d85a70c0a02c403f80c3112220f4460819b132d030e00280cd08aa114c5fa819d12e604ac20c82fd0e3d02ee06680b717ca000c2f185fb000a0f1448d85a70c0a02c405d862f002211545d6845306362fd40ce897305fa2fdc061413b8c0e01ba03fc93113ee17ec03f8b6b000a18140668039123600441098043027604de127856080ff17b42fd8005019a30bc30280b70c8a2f9448d800313aa02c430380bb0f0e268c51d804300722e244b9824f02ee052c11e8855187615ca002c005003a04da002c1370c02000c48d80cd016e252444783270c96178c0028605116602c445a862f0a7201fc3c488530ea624c44cb883a800b246c06680b7000a214c4a4888f0c0a22cc2f380b1116a01fc0ab4005800a24c441d40059292065c48d88b50a26227c5f2800482af18040a1414b87ee09b4059889082770fc40f0408981122242066c6070c02033409bc5fb001900f62df803d08fd0336037814b12fe182c48d85a711f2000c51d85f30da6181405880cd173e064c0c8827302760e540b3843f0916055c44b80a910b623040ff813682af057c0ab82090a26066c2eb81591149059e551816d183a059c27d416d940a0c6416b41678e6a2d3416b415782be055c44a8891185a213c25d85d713e9055e30581570a72281c45f826305d612ec2f089bc82bf182c420883d041e056625d85e113e9055e2d68256819b052c36985b5184230645a481b104321c0c5cd827f019a02fa0a5c6050c0223e42fd800d003a20ec001815702960d5c48d8005003a227c4598449116a2ea429c8513044a265c2d689e50ea2214c16c8017055a081c12f414b8bf6003400e814a82af000c00e864b029725fc44741498032006c126414580ca221a0a1c00311c5049e1e683c702d9021e11681f28077021c01d406f80de2334235812680f3108c3308078807f0bac01f823d033104e608f815c824f22c403788cd147606b2086c33b0edd03462a780d080f728ec03d410394760aec0868809025e258c081410d9476260c081cbe513d503fe16b820d039903061d580c1017e0e441c3838881b7059c4d540d9907a20c42f0828e816f246c05b80db01b201ac08180ff10d213344a08bf5083208d40918c1512e629d4273843b03dd040e076817e816f252405b40ff803a004a06cc949123603b4009801d10d203640088c210be6002415e8bf5083230542258a750ed200c206cc0d9016f004c00e886901da02dc2f940ed8026007443489311292246c51d80390086036c0088c210426093c5248b9b183e02b408540db802600744348a3b01b3219c231886a81af154c55781730465026e27d857709b102462a1839681070e6c2118071078205bc01b40719492256a02bc223186900ce193803e803b2fc400e83c5006500ee041826a806700cc48d803b186d00ce00e803b00ae10cc305891b12622df4527802502e6056c6218be50006175403885f304ee308412d8259013601bc214848f012218140328a5d00660914530894b0dae30c2048c60b0c12030c22a809109721a2406d82d509022c9c37087850efa26ec59a40c3833a02f45528bb1041a0b5a04dc60312ea131461540578da60072019c86710661a3c432401d8c16026c48d8be5006610cc06189f714da17cc01d838f00ae01bc0018c191692036401285630a06056c00e8055017a250200ecc2f091e175421980d70ef21ba4076884b021a0072076c77312561de43748c2f0bc618bc1938afb047a2dba06bc9bb168d030e019817e813700cc02b806f007610cc34689f701d900ce02b806f091e00ec5f280030baa25fc48d85f311f20a0404d8831109e216c10482250066)))) (q (q (ReplayFast.packedGroup 6 0x1e1c03040258006051404680470892021405180ad01520c740158043185e0b6c01281b100fe019429e853b00ea17d40a1816d033e138c50787870dd210ac406814f027901d62fa8136804b00ac6178043010a0514054831d011a112429b807500ca000438680790cc202bc0648577008a1e7428285b1004a06a404d40af80021bc4042831d02ee09a203cc065015202140568143026e030c07d86e9007d01d60098075032e02340238429028a02a4015804305b630bc042831d000611242fa813700f21aac3568c250dca1bf45ef86c680f30514054802b00860b6c042831d0006023422480a30a422abc166815b0c2e1bf203ac08d008e10a43368145015200ac02182db010a0c740018449014614dc557809b02b604dc36386e50df22f843554061859e0b3406f80dd0a3a06e403a8635097a02e2015c53709f602140a280a9063a000c04680470892028c056817101621d2401581b100fe019429e853b044a17d40a1813702da067c2718a0f0f0e1e340bc89a308561a545c880f900ea02bc06a402b815205c43a48085028a023402384490146035c078805700f2050c09b80c316d6012421380b300c200ac4d185190f0e23d2078c3b3011a057a071c4f301a9023629b80e3011a13ec4d48b8702d600c45cd408d814614dc042808d01c6048403280a91476015c0218157185e08f40988143002218040a2831d01e228a436d40f1828a14fc2a080ad0a6e1bac37286f9059e0b3406f80dd0a42148c0dd81b9032a050408a80b901e20e8c1c0838b09f104c6042823d015a14dc0a5832714520532090c1210bf62c4412e8aae81c714dc0d880650bea038c2fd813081c702340d88065014617d40a1807f026e05640b684e30f0e1ba404280a913461e3434a87850df6010c617823d00c62c4404985fb028a0b6c55d81d90599023629b808d0362019425586bd00bd023629b84f9147614dc046839d072a19e427d8341027e038c2568a4917b21f94117808906ed038e1a0813f00d219e427484ef1496149c2d4823108ea1f0c284408d81460e7405080650a7e150404280ad0a6e0b6454681f7028a000c02180010f0a038c04685c709e213cc28c85210a3e04541cc82d102861bfc47a86e10c1a1212071c39d034a10fc08284fa811b14dc0468399028502361ce80a100ca07dc0218a8d028a00043c286f101b2000c16c8085015a052c04684b9097601245188043010a0a1c3f9408d865a14fc2a0808d0eaa1834071402f939211340c588e909f2161c1c1842503fa00bc13f418983161d720c1c57b031208a428485b3030613e20e6c25b09f5071e2fd8064837f18040a241b78a7a14ec03a404180821d1c2a440e38ade14740db898505a20b3406e80e2811b18d44c58785085e1bec167808d059906de2b785710a36120c06f80dd02c906d65ee88430a2a229a00fc1fd0b0e0fd400f41b1814614e403f416f947600f2043c08703622142043c043147611ac4294083845a2f342d8808302de021a041c211039d01c604180710aae29f20bbc177008906c62368042835f11c4304400f88e2003a0d6c47107a501be263806e8357131403741a5893a01ba0d1c0d91591066e0a58b1882a7194437940b58b9e054a025c04b016904ce02589148237178c08d40ed81da2b7a092c1330249066632881fa80c7178c031418f8bc61ca20c6c5d90369061e510807e83070e0c3204107820e02a20c0cb290161017614f805c82ff1224037405d854a213a001c00300b90056001801482db000c5494059800601620b3c0031529058e0018b0082bf000c4fd40678006019a0acc0031671055e0018b4a82ab000c32c414b8006256209bc003159d04b600183648257000c32e410f8006274a080c0030f2d03b60018a4281b3000c50140cd80060402064c0030d6d030e00187608177000c16240b7800619ea058c003108902b600187c08153000c44c40a380062352048c003057d022600182c0810b000c439407f8006236a032c00311c1015e00188a88093000c4614047800622da021c00310b900f600189ea806b000c56d88d4805709141848060803b000c1104017860a0c2c08740039292000a009c5f900dd00462ff806e800b00043c240038026182c001891b0b4d000e009801d0022005c001893110a5000e00b8013003a00443d8888f002600140328be5000606fc38686f105ba0c8c14b835d005623e4076402b852e1fcc064800a802f004c00e8011000a0194447883b002e214c5f28003037e1c3455d8690802f0044009801d10760014032888f05ba2f9400183230f621124125802b113e0a8401a891b116a089417285130d1e0d6c387870d0e22005c4a58753133a254c4fc8091028e22cc0b186030d8601bc24a80a28023246c002806500262f94001803d009224c447c80b714ba25a461780570eb229840df884f0ee2086c51d80390022010c109824f035e292402340578026001458a860b17ca000c03288910f6a215404481bf025a03244db4049807a24c401e8be50006001447c80b714ba25a4617804900de17343c389a306fd012647c80b70026182c5f28003169e289c1ce80390c0602c45078177026e010a01ec0130c162f94001800500ca28ec024803d088e1784147807f00ae03641048b3b10b2180c1128be500060014032801305ba0c8c03785cd0f1a) (q (ReplayFast.packedGroup 6 0x79a063c0c70c59044609f867908461334276410f802e2ada015c02b009b05bc0b3402b8356005c015815f183201340f481a5033a05fc02a84048217005c0af40e181c21cd452241058186000443e40ff85ae2a8c21f4003800606ba07cc003136503de0018b2e81e3000c18b40e980062f4a071c0030345037e001815481bb000c09640d98006043a06bc00301b103560018792816f000c05b40d18006235a064c00310e901960018064818b000c44d40c3800622e205cc00311b902d600188e48167000c45540af80062312055c003108d029e00188888143252c00086130caa21e204fc543092602d204dcb37111900fe193803e812f02f409a4093847e06fa02fc2f30932027c560405185e6253c07e8150809b06ac22a4017835623c2001c0030ce2013400b8162809b000c049804d0142017a026c0930956014402640938b7a024a028c093000619bc028409382c6017e0018671095624bc21e8133073a017a046c2a70301017e2af805e81073084478810a802f005c001402d96d6057a001c00316d600b2001c003007901f649588fb07f2066420380d100c501e62268a2f042e062203ac50f143900b60af80038bea000c016816c80e308fc17080f704a101b606f832080c30c7c51e40038bea000c030802b00c2059c336835280c3012c58884ab087a000c2da8071142e24bc03a84e70bee014c264819300c202ec13e827908a201b2025ca3b02cd000e2fa8a3b000600b633684ab1622012c2a98627020a2aba001c13700e201e40ac814302ce2c4401685f70086021405480a30006020c0cf807d122500b6038804301520b6c01640798bee12ac0b3843d00e22c440498039012204dc00985fb12d2041c03a8c11142e139c25c80530992025c04687631256020c03c81b2812f06d45c58704811b1f542e98ab680f301e444540838336308425c810a80f30b6c0a8407587ce04a2038cb11014e157c3f2406f847a2f52036cbaf15b901ae247837c806f000419687850c6100c600089be8027004c3628287008500be2c48704805b17ec0a240278976123c4fa40138d8a0212003c2f905f625ca001c5370006009c0d88065000e011c2fa8143095601fc2fd8013028a01bc024812b097600b4035806d005e02c421e8b1114ee0e7402f80a906aa054c0218031018a273a016c06f125e00b405885f50256050c255807f087a2c4453b839d153a017c0548153008600c40c88991006e162a037c5f50286067c255807f18422c442da8009087a29dc0498193073a017c054803700860b6c11f806101620a5455d870f0e161ba449582510b762e4a030c44d175e28ba01bc03117ea31040e08972805b23a454e84f8800f00b4003402f805e0622016c00300c20ebc4748061075e00b420d8037077d018603083ab005900ee3f4803a80c3009c0d880650bea2eaa01dc94704f500b6219815e804f009c0168025009100b60158002804f000c013802b8b6a06f2013c07102cd001e219803c8007000c09d8003038e14dc0d88007004e04fc1a04027811a057c00381b1000600ac29b8679084616e41178341004e0cf4546804f06e203a404481cd126a03fa013c341027e01a433c84fb09f227843e1839307da149c3e340078056001c09b8143011a011c24780a30c1610a400182c7089202b429b80a902b2030c3a4802d0a3613e41c58027032a25c417787790b3a128407b8438804f15c40888027097e1e2a016c60b0186056405481370286123c2a08429010a02b429b802d0c5e0bbc3c3878509f2065425089a30e2a091c1c586b5087200ec09384728057001c0a181b1011a011c2148003010a028c05685370056012403785190d0e060c39580430012046c03080a880df00ac02481b1000e04dc0a1808d008e123c3058003089214dc34381830e56002403081590186055c01640618cf208c409f896b0af100ae046802588be011a003c601000714dc01280610732028c00380650a7e15040018145011a011c2248085015a050c09b832d00de123c03a87870056183c17388f50eaa0fe40ca8571097e02e2037c061004a023429b834100de00f4020c8f102bd001e0a28085004a17d40a1832d026e14dc030860b00261634001808d008e112405180ad000e01040e881dd03aa1b8c16689f10dfa010c37481a6800f14dc012806100f2051404285f502860cb404680470cf2182c0098429026e16341ab80030892028c1eb83df07ba017c36e86e3010602c414880070f0e12844d18a990871001e148832d085202b431a88f5097e12f432d878f0f2202e40bd8783184a1bc427884f30e4e001c04b843880f3158c4e540418852010424880dd00ea1bf439982d30a461212030c0250006051404680470892021405180ad0a6e06c403f80650a7a14ec2fa8013028604dc0cf832d00c227c424586e3095e12c403a8173158a1e1c31a84b9097602ac400804901161152030c145010a00940d880650bea050c196819f011a011c0098429026e19c4051807f0a7614f40018449015a010c03c86e5050e018203cc6f90d5613c4279852103f10186196853b0a7a14dc40681b700c20b64313848b00ea1bf43a08787146e18d42cc84bf097a02e40dc82d3040a11f40be852f09e2045203ac42908561ab427985210a3e045456940618852094404c802b0856038c356402b8dfa) (ReplayFast.packedGroup 6 0x14007862900261444287801d17da009622688e9069628ba00bc005002b00345104005800e000c02e800d01be035c51d8005002a005c3b285eb036a143c517801f1159005e006800301be252c0008367014a005c30080238c0a2ac200bc88b0bfa220a00aca3b00dd001651d800f001a011400981b50a1e11344748a2f0ac60c6c1a5890b000a21ea009c00705d6000c02e805b001a037c06b85eb129e1d943b1876d092a252c4bb892b0d2a11bc0a481130332013a007c013001e00f2009c00f001a28ec00a81b5089a23a42068a9d03de045a007c00d001e004c00b81b4803b016c235800d0006037c5728aab113d003e007800300ba003406f80d70bd61d94000813b0201003e008800d1476005400781b4802b000c02e813b0022001c175805b001a037c06b85eb0eca25744bb800101420524442888b0a7203ec02a8af6800f000c0068897000e143c4468a3b15c1001e001800715c1004e008800d001f015403c4007800e000c0834007800628ec04d800300ba035c00680df0bd61d9400088790c0222741338897000e027c3b1892b0ed61d4c4a587ab00b6181452a8079112a242c316883713f2167c08f821d01cd001e001805d01ae003406f85eb0eca000409d88788007000c00980410046020405840038082010c032800d01ae000c00885fd0362024c300814505c6001c023848f14e61862003c07b000700540958137000600b419c8c21018218142da80070012064c13f8025149212a425681c3035a0b5c523800f011d000e02080150256003406e804300ca05140018047013a0234247810a8007005409581370182000c61085b50012064c19f800d15ae0254553827f017e11440e58083044e2e6a00ac00d01ba01040a1807f00ca035c0578031002a012400e8047004e1814051401d9476059c00ac041002a02c401882c7015e003406e814300fe010c056806506ae035c5b580570a2600740158047091e00dc30281b10146031c4ff8a630e0e12f425f877b0ea62b1c2cf821d01ca057403b823d00bd00de2a1841714c500ae006804100fe02c45b580570a2601946108605000e04340d880a30056099c04480370972020c229845517360eb40ce82f7038a0b5a01bc00d008201fc03280d713ea27b4245821b087e0db41b784df010500ae610810d000e0b1c006804100fe01941ab80d7010a16d400481f5032609fc012848b14c61c1c4fa84150271009621f8a7701fe0724045401d8082050c00680310c0a067a00ac041002a0124012801d00ad009651d8024802b010402180310daa021411e8197015e003406e814300ca035c01b86050362028c02984bd097e025c023848f13fe01ac383877909e213cc19986e9002a034c04c818d0d7e00ac56040978082050c00680dd015e00c403286050362028c02984b90daa3084041800708aa04345cd819d0e3e2e32029c00d008200dc03f806501ae27d4063848b008e308421f8007021a020c07f820d00a500de2b1830f0a0a1a5c38283af154a014c086813f01d6025a018c0af001a037402081430086019406b80cd028a00043c28031009212ec07780370ac61134042403180ca00043788beb010a00c449b818e815f0104006814300aa067c09d800d01ba01040a1804300ca035c066814500620204042408d847e0b8c560405188c202ba020c08d007a023402884cb00810236028807b947600340b386650996308422983e9001210941a2406f801a2a82028c05100de01ce23580c280df014451d846d01650146026805100262fac046405180a22dac55b4051819e0114037800d01ba014403d834c80a3003406b807301c201440da851114762fb2039c00d01ae03845b5803900a2143c235889f18423064034823510f6001c0868605114a2ecc29c8073091629244b78b8d0972093c0c282f680e73084086820101fe08340044051847a016c2f580510eca1d8c4a58977125623ec237801b00e50386235886914760c0a039c0730512013a037c00d01ba0d5c06b8beb008a01bc3d0886110622bbc28887650ed6252c3a9810f01e6027c42686050f42003406e80d714ce03b40748ac7092a0462037c04517d6003406e80d701c211ac45d883b0a2201bc0af40e1819e01145f5800d01ba035c51d8c21036a16d42f580090eca07d44a5800108de14a4236800d01ba035c45687ad10f6013c30284bf17661d9a067c01702be03060d5800d034a020c21f406f930601bc2b184b90ecd01be1d587130182116a022c00d008901a611e8001065a2982027c4b5013e059200dc019003601bc3d24045830e11b451d88a680570bc40b04023854e0a6c021400d804600340b385770cc2108c081894509b900864a5855b0041008e0068577008a1cac2db87fd025e24e2010c10510a50036006803d1476059c006c02b01e200b40f48a3b1832008c03484cd0b6a115401c8091025e048c05e80db01c20084006816914922e6c0278003021203fa010c4fb004216aa011cc190e560f6c0048bb112ce205407080030046033c2ab8c1d1735008e106820b102a141c10a84fb0b66008c0f684e101fd03c60788111022a057a078c6790e560f6c00481bd1762141c4a2822b102a085421080f0822b19e439581e9022a0f6c00481bd1762141c1158815042a03c604480f0822b19e409f84cd09d211545248021025e))) (q (q (ReplayFast.packedGroup 5 0x50c00880ad01ae28ec02b800b001e06c405180d90ef21dcc37486f9120e01b40ad8013016200d4112899b14a6159c1b0841701a601c403b40139476062c5ed87c6801f001400385fd0285002e001800e800f0134002800d0006037c02c8629001a001403f80030152010c056806501be035c003814b010a056411e800b01f61ba44d1803f0e1a1c2c4a5892b06ce2714237819907f204742a180fd02c9001e00280130162001c00a860502890056006800500fe000c054804300ca000461a4013801a000c31480b7089a28bc03c8aab024a2b5a003c00500ca000c006819f00690016043800500e6001c00280130c0202d2003c005000e032411e800300ba035c00680df017228ec059850f0bd61db434a876311f61d9437d8977018a016c05380f901aa0b6c1458bdf0d31004e00280070192000c02e80d7001a037c05c8a3b0166143c2f5876311f624ac062832700c624dc48440078006017406b800d01be001405c8a3b0166143c2f5876312561dac3a9805b00a2000c00380b5001f007c51780bb184200ea003c00d0172000c06280df0c5202dc0038605004a034405580f7132608942d184b9082616d458640078006031400680df014e038c0d089c0800b003c01e800f002a2dac03a8b6b0026003c002800705d6000c02e800d01be035c2f5876512960d9c00b80110c02008200bc00d0046005a009c015001e2dac03a8015000a001c001805d001a037c06b85eb00261d943b6894b12ee1a541b3801b007e01545784015802a003e025801d0c02009c007800300ba28ec002800705d6003406f88ad10ee143c11e8018804f0074007800d0c02237a00ec00f000628ec002800700b6003400b806f003a06d4287802f10ce21ec000831d012200e4378881902e900760068007000a000c02e896905d6037c00cc94f157a054200bc8df0f9222b443b888b0a1e03d2007c00300ba28ec002800700b6003406f80d7001e04ec00b81b5032e006428788670f5a08f4193803301f605340a386e900fa1c2c01f40198c520014003800300ba016c00687bf165a21c407d800b1346032c4c340178c520014003800300ba016c00680df01ae17ac009895d0f7e2cb407d400f800a000c02e800d01be003c00b850f10ce01a443d4017800a25a4001862914ba001c175805d00b6003406f80d70bd605444ae801901f5003e006800301be21c40348884800b001401e8a3b02ce0016007800705d6000c02e800d000a005c013802b0a22007401281b50052212200ec0170006017400382eb001e0014013802b0a1e0074014815e8057003400180df01ae17ac4a78765091e28340104027802e) (ReplayFast.packedGroup 2 0x21418e87f901621bc40048b6d0091002651d8005000e050c017800b000624e46108c190012024401c80db0179002e00280070286003400180df0c02016400280070286004400680650006010c06f81450016011c247809d0119002e00280650006055c0a280a9001a037c03f804300021c34030874f000e)) (q (ReplayFast.packedGroup 1 0x50c30080050016021400381430022003400180a90086019406f8001008e123c04e8b2a800300140a280030152010c03280010e1a003403f80df0016) (ReplayFast.packedGroup 0 0x19c0018005008602a414b8005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398691 : (runProg 6 (evenMask 217) (s2398691,get4 s2398691 0) p2398691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h12 h44 h76 h112 h114 h115 h116 h122 h123 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398691 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1127 7),(R u71 Z1993 71),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z368,Z4081,Z368,Z368⟩,Z1375,(R Z2299 u61 61),Z3319⟩,⟨(R u70 Z664 70),Z1518,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3596⟩,⟨(R Z924 u51 51),Z1661,(R u115 Z2843 115),Z3880⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4007,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1176,(R u112 Z2051 112),(R u125 Z3193 125)⟩,⟨⟨Z453,Z4103,Z453,Z453⟩,(R u12 Z1392 12),(R u112 Z2358 112),Z3378⟩,⟨(R u71 Z714 71),Z1537,Z2707,Z3684⟩,⟨Z973,Z1746,Z2883,Z3907⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4043,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1225 57),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u125 Z3253 125)⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,(R Z1425 u76 76),Z2399,Z3491⟩,⟨(R u112 Z781 112),Z1566,Z2762,Z3805⟩,⟨Z1031,(R (R Z1851 u108 108) u116 116),(R u57 Z2918 57),Z3933⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4062,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1318 u89 89) u122 122),(R u44 Z2231 44),(R u112 Z3298 112)⟩,⟨⟨Z599,Z4165,Z599,Z599⟩,Z1487,(R u112 Z2475 112),Z3534⟩,⟨(R Z868 u50 50),Z1613,Z2803,Z3854⟩,⟨(R u70 Z1086 70),Z1926,(R u57 Z3011 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1144 71),(R u71 Z2000 71),(R u125 Z3155 125)⟩,⟨⟨(R u1 Z377 1),Z4088,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1379,(R Z2324 u105 105),Z3325⟩,⟨(R u70 Z676 70),Z1523,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3613⟩,⟨(R u115 Z931 115),(R (R Z1687 u105 105) u113 113),(R u115 Z2850 115),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4011,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1196,(R u57 Z2070 57),Z3211⟩,⟨⟨(R Z468 u76 76),Z4110,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1402,(R u112 Z2366 112),Z3385⟩,⟨(R u71 Z723 71),Z1543,(R Z2722 u61 61),Z3710⟩,⟨Z978,(R u115 Z1778 115),Z2895,Z3911⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4047,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1232 57),(R u44 Z2171 44),Z3266⟩,⟨⟨(R u12 Z528 12),Z4135,(R u12 Z528 12),(R u12 Z528 12)⟩,Z1430,(R u112 Z2413 112),Z3501⟩,⟨(R u1 Z798 1),Z1571,(R Z2779 u50 50),Z3823⟩,⟨Z1041,Z1863,(R u57 Z2927 57),Z3937⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4066,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1344,(R u44 (R u12 Z2238 12) 44),(R u112 Z3302 112)⟩,⟨Z609,Z1492,(R u112 (R Z2484 u108 108) 112),Z3566⟩,⟨(R u114 Z878 114),Z1627,Z2810,Z3861⟩,⟨(R u70 Z1097 70),(R u70 Z1946 70),(R u44 Z3060 44),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1152 71),Z2005,(R Z3179 u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4092,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u12 Z1383 12),Z2336,Z3335⟩,⟨Z686,Z1529,Z2665,Z3617⟩,⟨(R u115 Z939 115),(R u114 Z1722 114),Z2861,Z3891⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4032,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1207,(R u57 Z2083 57),(R Z3234 u61 61)⟩,⟨⟨(R u12 Z480 12),Z4114,(R u12 Z480 12),(R u12 Z480 12)⟩,Z1408,(R u112 Z2371 112),Z3425⟩,⟨(R u71 Z730 71),Z1550,(R u125 Z2728 125),Z3735⟩,⟨(R Z1001 u116 116),Z1794,(R Z2907 u116 116),Z3917⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4051,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1292,Z2214,Z3273⟩,⟨⟨(R u44 (R u12 Z540 12) 44),Z4139,(R u44 (R u12 Z540 12) 44),(R u44 (R u12 Z540 12) 44)⟩,(R Z1453 u61 61),(R u112 Z2418 112),Z3510⟩,⟨(R u1 Z811 1),Z1579,(R u114 Z2786 114),Z3828⟩,⟨Z1057,(R Z1901 u69 69),(R u57 Z2949 57),Z3945⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4073,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1348,Z2276,(R u112 Z3306 112)⟩,⟨Z633,Z1499,(R u57 Z2505 57),Z3574⟩,⟨(R u114 Z886 114),Z1636,Z2821,Z3868⟩,⟨(R u70 Z1103 70),(R u70 Z1951 70),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3996,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1158,(R Z2033 u48 48),(R Z3183 u61 61)⟩,⟨⟨Z431,Z4099,Z431,Z431⟩,Z1388,Z2348,Z3372⟩,⟨(R u7 Z701 7),Z1533,Z2701,Z3654⟩,⟨Z952,(R u114 Z1731 114),Z2874,Z3899⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4036,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1214,Z2142,(R u125 Z3241 125)⟩,⟨⟨Z500,Z4121,Z500,Z500⟩,Z1416,Z2382,Z3445⟩,⟨(R u12 Z745 12),Z1561,Z2755,Z3756⟩,⟨Z1019,Z1832,(R Z2911 u116 116),Z3921⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4058,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1306,(R (R Z2221 u108 108) u123 123),Z3282⟩,⟨⟨(R u12 Z548 12),Z4161,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1481,(R u112 Z2463 112),Z3517⟩,⟨(R (R Z840 u89 89) u113 113),Z1607,Z2793,Z3833⟩,⟨(R u6 Z1073 6),(R u6 Z1914 6),(R u57 Z2956 57),Z3950⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4077,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1370 u89 89) u123 123),Z2285,(R u112 Z3310 112)⟩,⟨(R u6 Z647 6),Z1509,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3589⟩,⟨Z900,Z1640,(R u115 Z2838 115),Z3876⟩,⟨(R u7 Z1120 7),(R u7 Z1978 7),(R u125 (R u121 Z3137 121) 125),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3985,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z1129 7),(R u71 Z1994 71),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u1 Z370 1),Z4085,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1376,(R Z2300 u61 61),Z3320⟩,⟨(R u70 Z670 70),Z1519,(R u115 Z2639 115),Z3602⟩,⟨Z925,(R u65 Z1670 65),(R u115 Z2844 115),Z3881⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4008,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1178,(R u112 Z2054 112),(R u125 Z3194 125)⟩,⟨⟨Z454,Z4104,Z454,Z454⟩,Z1393,(R u112 Z2359 112),Z3380⟩,⟨(R u71 Z717 71),Z1538,Z2710,Z3696⟩,⟨Z974,Z1747,Z2884,Z3908⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4044,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1226 57),(R (R Z2168 u105 105) u122 122),(R Z3262 u123 123)⟩,⟨⟨(R Z521 u76 76),Z4129,(R Z521 u76 76),(R Z521 u76 76)⟩,(R Z1426 u76 76),Z2401,Z3495⟩,⟨(R Z786 u76 76),Z1567,Z2767,Z3806⟩,⟨Z1032,Z1852,(R u57 Z2920 57),Z3934⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4063,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1319 u89 89) u122 122),(R u44 (R u12 Z2232 12) 44),Z3299⟩,⟨⟨(R Z601 u5 5),Z4166,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1488,(R u112 Z2476 112),Z3539⟩,⟨(R Z870 u50 50),Z1619,Z2806,Z3858⟩,⟨(R u70 Z1089 70),(R u70 Z1938 70),(R u57 Z3012 57),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1146 71),(R u71 Z2002 71),Z3158⟩,⟨⟨(R u65 Z396 65),Z4089,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1380,Z2329,Z3328⟩,⟨(R u70 Z677 70),Z1525,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3614⟩,⟨(R u115 Z933 115),Z1693,Z2856,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1198,(R u57 Z2072 57),Z3231⟩,⟨⟨(R Z469 u76 76),Z4111,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1403,(R u112 Z2367 112),Z3386⟩,⟨(R u71 Z726 71),Z1544,(R Z2724 u61 61),Z3719⟩,⟨Z979,(R u115 Z1780 115),Z2899,Z3913⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4048,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1269,(R u44 Z2177 44),Z3268⟩,⟨⟨(R u44 (R u12 Z531 12) 44),Z4136,(R u44 (R u12 Z531 12) 44),(R u44 (R u12 Z531 12) 44)⟩,Z1431,(R u112 Z2414 112),Z3505⟩,⟨(R u1 Z802 1),Z1572,(R u114 Z2780 114),Z3825⟩,⟨Z1043,Z1866,(R u57 Z2928 57),Z3938⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4067,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1345,(R u44 (R u12 Z2239 12) 44),Z3303⟩,⟨Z618,Z1494,(R u112 Z2485 112),Z3568⟩,⟨(R u114 Z880 114),Z1632,Z2814,Z3862⟩,⟨(R u70 Z1099 70),(R u70 Z1947 70),Z3074,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3993,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1153 71),Z2011,(R Z3180 u61 61)⟩,⟨⟨Z421,Z4093,Z421,Z421⟩,(R u12 Z1385 12),Z2337,Z3337⟩,⟨(R u7 Z694 7),Z1530,Z2666,Z3619⟩,⟨(R u115 Z942 115),(R u114 Z1725 114),Z2862,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4033,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1210,Z2117,(R Z3235 u61 61)⟩,⟨⟨(R u12 Z484 12),Z4118,(R u12 Z484 12),(R u12 Z484 12)⟩,Z1410,Z2372,Z3434⟩,⟨(R u71 Z732 71),Z1552,(R u125 Z2735 125),Z3737⟩,⟨(R Z1002 u116 116),Z1799,(R Z2908 u116 116),Z3918⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4052,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1293,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3275⟩,⟨⟨(R u44 (R u12 Z542 12) 44),Z4158,(R u44 (R u12 Z542 12) 44),(R u44 (R u12 Z542 12) 44)⟩,(R Z1454 u61 61),Z2425,Z3512⟩,⟨(R u65 Z821 65),Z1581,(R u114 Z2790 114),Z3829⟩,⟨(R u6 Z1063 6),(R Z1902 u69 69),(R u57 Z2950 57),Z3947⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4074,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1353,Z2277,(R u112 Z3307 112)⟩,⟨(R u6 Z638 6),Z1500,(R u57 Z2506 57),Z3575⟩,⟨(R u114 Z889 114),Z1637,(R Z2829 u51 51),Z3873⟩,⟨Z1105,Z1958,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3997,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1163,(R u112 Z2042 112),(R u125 Z3186 125)⟩,⟨⟨(R u12 Z433 12),Z4100,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u12 Z1389 12),(R Z2351 u48 48),Z3373⟩,⟨(R u7 Z703 7),Z1534,Z2703,Z3658⟩,⟨Z958,(R u114 Z1733 114),Z2875,Z3900⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4037,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1215,Z2161,Z3247⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,Z1419,Z2394,Z3446⟩,⟨(R u12 Z751 12),Z1562,Z2756,Z3763⟩,⟨Z1022,(R Z1847 u108 108),(R u57 Z2914 57),Z3929⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4059,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1309,(R (R Z2222 u105 105) u123 123),(R Z3290 u48 48)⟩,⟨⟨Z580,Z4162,Z580,Z580⟩,Z1482,(R u112 Z2464 112),Z3519⟩,⟨Z845,Z1609,Z2794,Z3835⟩,⟨(R u6 Z1076 6),(R u6 Z1920 6),(R u57 Z3000 57),Z3951⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4078,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1371 u89 89) u123 123),Z2289,Z3312⟩,⟨(R u6 Z648 6),Z1510,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3591⟩,⟨Z903,(R u1 Z1647 1),(R u115 Z2839 115),Z3877⟩,⟨(R u7 Z1122 7),Z1979,(R u125 (R u121 Z3138 121) 125),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3986,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1132,(R u71 Z1997 71),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u1 Z373 1),Z4086,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1377,(R Z2301 u61 61),Z3321⟩,⟨(R u70 Z673 70),Z1520,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3606⟩,⟨(R u115 Z928 115),(R u65 Z1673 65),(R u115 Z2845 115),Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4009,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1181,Z2060,Z3198⟩,⟨⟨Z457,Z4108,Z457,Z457⟩,(R u12 Z1394 12),Z2360,Z3382⟩,⟨(R u71 Z720 71),Z1540,Z2719,Z3707⟩,⟨Z976,(R u115 Z1775 115),Z2885,Z3909⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4045,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1229 57),(R (R Z2169 u108 108) u122 122),Z3264⟩,⟨⟨(R Z522 u76 76),Z4130,(R Z522 u76 76),(R Z522 u76 76)⟩,(R Z1427 u76 76),(R u112 Z2409 112),Z3498⟩,⟨Z792,Z1569,Z2768,Z3816⟩,⟨Z1035,Z1857,(R u57 Z2922 57),Z3935⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4064,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1320 u89 89) u122 122),(R u44 (R u12 Z2233 12) 44),(R u112 Z3300 112)⟩,⟨⟨(R Z602 u5 5),Z4167,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1490,(R u112 (R Z2482 u108 108) 112),Z3563⟩,⟨Z872,Z1620,Z2808,Z3859⟩,⟨(R u70 Z1093 70),(R u70 Z1941 70),(R u57 Z3015 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1148 71),(R u71 Z2003 71),Z3172⟩,⟨⟨(R u65 Z399 65),Z4090,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u12 Z1381 12),Z2334,Z3331⟩,⟨(R u70 Z679 70),Z1526,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3615⟩,⟨Z935,Z1694,Z2859,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4013,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1202,(R u57 Z2076 57),(R Z3232 u61 61)⟩,⟨⟨Z474,Z4112,Z474,Z474⟩,Z1405,(R u112 Z2368 112),Z3388⟩,⟨(R u71 Z727 71),Z1547,(R Z2725 u61 61),Z3725⟩,⟨(R Z999 u116 116),(R u115 Z1786 115),Z2901,Z3915⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4049,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1290,(R u44 Z2180 44),Z3269⟩,⟨⟨(R u44 (R u12 Z534 12) 44),Z4137,(R u44 (R u12 Z534 12) 44),(R u44 (R u12 Z534 12) 44)⟩,(R Z1450 u61 61),(R u112 Z2415 112),Z3508⟩,⟨(R u1 Z804 1),Z1573,(R u114 Z2784 114),Z3826⟩,⟨(R Z1053 u69 69),Z1869,(R (R u57 Z2929 57) u61 61),Z3940⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4068,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1346,(R u44 (R u12 Z2243 12) 44),(R u112 Z3304 112)⟩,⟨(R Z627 u69 69),Z1496,(R u112 (R Z2486 u108 108) 112),Z3570⟩,⟨Z882,Z1634,Z2815,Z3864⟩,⟨(R u70 Z1100 70),(R u70 Z1949 70),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3994,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1155 71),Z2017,(R Z3181 u61 61)⟩,⟨⟨(R u12 Z424 12),Z4097,(R u12 Z424 12),(R u12 Z424 12)⟩,Z1386,Z2339,Z3339⟩,⟨(R u7 Z695 7),Z1531,Z2667,Z3620⟩,⟨Z945,(R u114 Z1727 114),Z2863,Z3896⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4034,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1212,Z2124,(R Z3237 u61 61)⟩,⟨⟨Z490,Z4119,Z490,Z490⟩,Z1412,Z2374,Z3441⟩,⟨Z735,Z1553,(R Z2749 u113 113),Z3739⟩,⟨Z1004,Z1822,Z2909,Z3919⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4053,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1294,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3277⟩,⟨⟨(R u44 (R u12 Z543 12) 44),Z4159,(R u44 (R u12 Z543 12) 44),(R u44 (R u12 Z543 12) 44)⟩,(R u125 Z1474 125),Z2427,Z3514⟩,⟨(R u65 Z824 65),Z1584,(R u114 Z2791 114),Z3830⟩,⟨(R u6 Z1067 6),(R Z1903 u69 69),(R u57 Z2952 57),Z3948⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4075,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1356,Z2280,Z3308⟩,⟨(R u6 Z642 6),Z1502,(R (R Z2511 u50 50) u51 51),Z3577⟩,⟨Z892,Z1638,(R u115 Z2833 115),Z3874⟩,⟨Z1110,(R u7 Z1967 7),(R u125 (R u121 Z3132 121) 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4005,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1170,(R u112 Z2045 112),(R u125 Z3187 125)⟩,⟨⟨(R u12 Z437 12),Z4101,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1390,(R u112 Z2356 112),Z3375⟩,⟨(R u7 Z704 7),Z1535,Z2704,Z3675⟩,⟨Z964,(R u114 Z1736 114),Z2880,Z3902⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4038,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1220 57),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 Z3251 125)⟩,⟨⟨Z513,Z4123,Z513,Z513⟩,(R Z1422 u76 76),Z2396,Z3488⟩,⟨(R u112 Z769 112),Z1563,Z2757,Z3767⟩,⟨(R Z1027 u5 5),(R (R Z1849 u108 108) u116 116),(R u57 Z2916 57),Z3930⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4060,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1312,(R u44 Z2226 44),(R u112 Z3293 112)⟩,⟨⟨Z590,Z4163,Z590,Z590⟩,Z1485,(R u112 Z2465 112),Z3521⟩,⟨Z847,Z1610,(R u114 Z2796 114),Z3837⟩,⟨(R u6 Z1077 6),(R u6 Z1924 6),(R u57 Z3002 57),Z3953⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4079,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1372 u89 89) u123 123),Z2291,Z3317⟩,⟨(R u6 Z651 6),Z1512,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3593⟩,⟨Z909,(R u1 Z1650 1),Z2840,Z3878⟩,⟨(R u7 Z1124 7),(R u71 Z1988 71),(R u125 (R u121 Z3142 121) 125),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1142 71),(R u71 Z1999 71),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u1 Z376 1),Z4087,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u12 Z1378 12),(R Z2302 u61 61),Z3322⟩,⟨(R u70 Z674 70),Z1522,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3610⟩,⟨Z929,(R u65 Z1679 65),(R u115 Z2849 115),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1191,(R u57 Z2067 57),(R Z3210 u122 122)⟩,⟨⟨Z466,Z4109,Z466,Z466⟩,(R u12 Z1395 12),Z2362,Z3384⟩,⟨(R u71 Z721 71),Z1541,(R Z2721 u61 61),Z3708⟩,⟨Z977,Z1777,Z2887,Z3910⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4046,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1231 57),Z2170,Z3265⟩,⟨⟨(R Z525 u76 76),Z4131,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1428,(R u112 Z2412 112),Z3500⟩,⟨(R u1 Z795 1),Z1570,(R Z2776 u50 50),Z3817⟩,⟨Z1037,Z1860,(R u57 Z2926 57),Z3936⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4065,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1322,(R u44 Z2237 44),Z3301⟩,⟨Z607,Z1491,(R u112 (R Z2483 u108 108) 112),Z3564⟩,⟨(R u114 Z875 114),Z1625,Z2809,Z3860⟩,⟨(R u70 Z1095 70),(R u70 Z1944 70),Z3052,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1150 71),(R u71 Z2004 71),Z3173⟩,⟨⟨(R u65 Z405 65),Z4091,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1382,Z2335,Z3333⟩,⟨Z682,Z1528,Z2664,Z3616⟩,⟨(R u115 Z937 115),Z1721,Z2860,Z3887⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4014,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1204,(R u57 Z2081 57),(R Z3233 u61 61)⟩,⟨⟨(R u12 Z477 12),Z4113,(R u12 Z477 12),(R u12 Z477 12)⟩,Z1406,(R u112 Z2369 112),Z3390⟩,⟨(R u71 Z729 71),Z1549,(R Z2726 u61 61),Z3733⟩,⟨(R Z1000 u116 116),(R u115 Z1789 115),(R Z2906 u116 116),Z3916⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4050,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1291,Z2196,Z3271⟩,⟨⟨(R u44 (R u12 Z537 12) 44),Z4138,(R u44 (R u12 Z537 12) 44),(R u44 (R u12 Z537 12) 44)⟩,(R Z1451 u61 61),(R u112 Z2416 112),Z3509⟩,⟨(R u1 Z806 1),Z1578,(R u114 Z2785 114),Z3827⟩,⟨(R Z1056 u69 69),(R Z1900 u69 69),(R u57 Z2947 57),Z3942⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4072,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1347,(R (R u44 Z2244 44) u48 48),Z3305⟩,⟨(R Z628 u69 69),Z1497,(R u112 (R Z2487 u108 108) 112),Z3572⟩,⟨(R u114 Z884 114),Z1635,Z2820,Z3866⟩,⟨(R u70 Z1102 70),(R u70 Z1950 70),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3995,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1156 71),Z2023,(R Z3182 u61 61)⟩,⟨⟨(R u12 Z425 12),Z4098,(R u12 Z425 12),(R u12 Z425 12)⟩,(R u12 Z1387 12),Z2346,Z3341⟩,⟨(R u7 Z700 7),Z1532,Z2700,Z3627⟩,⟨Z951,Z1730,Z2871,Z3897⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4035,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1213,(R u44 Z2130 44),(R u125 Z3240 125)⟩,⟨⟨Z493,Z4120,Z493,Z493⟩,Z1414,Z2380,Z3443⟩,⟨Z739,Z1555,Z2753,Z3746⟩,⟨Z1013,Z1826,(R Z2910 u116 116),Z3920⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4054,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1295,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3279⟩,⟨⟨(R u44 (R u12 Z545 12) 44),Z4160,(R u44 (R u12 Z545 12) 44),(R u44 (R u12 Z545 12) 44)⟩,(R Z1475 u89 89),Z2434,Z3515⟩,⟨(R u65 Z830 65),Z1587,(R u114 Z2792 114),Z3832⟩,⟨(R u6 Z1069 6),Z1905,(R u57 Z2953 57),Z3949⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4076,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1365,Z2283,(R u112 Z3309 112)⟩,⟨(R u6 Z644 6),Z1508,(R u114 Z2586 114),Z3579⟩,⟨Z898,Z1639,(R u115 Z2837 115),Z3875⟩,⟨(R u7 Z1116 7),(R u7 Z1974 7),(R u125 (R u121 Z3136 121) 125),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4006,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1172,(R u112 Z2048 112),(R u125 Z3188 125)⟩,⟨⟨Z440,Z4102,Z440,Z440⟩,(R u12 Z1391 12),(R u112 Z2357 112),Z3376⟩,⟨(R u7 Z706 7),Z1536,Z2706,Z3677⟩,⟨Z972,Z1741,Z2881,Z3905⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4039,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1223 57),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u125 Z3252 125)⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,(R Z1424 u76 76),Z2398,Z3489⟩,⟨(R u112 Z775 112),Z1565,Z2761,Z3803⟩,⟨(R Z1030 u5 5),(R (R Z1850 u108 108) u116 116),(R u57 Z2917 57),Z3931⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4061,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1317 u89 89) u122 122),(R u44 (R u12 Z2227 12) 44),(R u112 Z3296 112)⟩,⟨⟨Z596,Z4164,Z596,Z596⟩,Z1486,(R u112 Z2471 112),Z3524⟩,⟨Z856,Z1612,(R u114 Z2797 114),Z3841⟩,⟨Z1079,(R u6 Z1925 6),(R u57 Z3003 57),Z3955⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4080,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1374 u89 89) u123 123),(R Z2297 u61 61),Z3318⟩,⟨(R u70 Z661 70),Z1513,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3595⟩,⟨(R Z921 u51 51),(R u1 Z1656 1),Z2841,Z3879⟩,⟨(R u7 Z1126 7),(R u71 Z1991 71),(R u125 (R u121 Z3143 121) 125),Z3983⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398691 ok2398691)
