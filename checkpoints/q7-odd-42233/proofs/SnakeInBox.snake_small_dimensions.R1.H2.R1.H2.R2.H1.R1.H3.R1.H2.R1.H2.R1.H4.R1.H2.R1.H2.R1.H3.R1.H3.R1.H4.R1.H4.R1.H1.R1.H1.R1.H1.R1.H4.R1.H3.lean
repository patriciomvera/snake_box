import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1825469 : Store4 := (node (node (node (node (node (lf 286739) (lf 14027432139) (lf 3391829) (lf 286739)) (node (lf 12819095707) (lf 53332555816989) (lf 1474612) (lf 12819095707)) (node (lf 11879702695) (lf 15638241449) (lf 11879702695) (lf 11879702695)) (node (lf 106115557187765) (lf 17249050813) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1695903) (lf 14966972619) (lf 3359083) (lf 1695903)) (node (lf 55528088969251) (lf 9298167940976811344076) (lf 116561118134336) (lf 55528088969251)) (node (lf 1387141674337476628) (lf 132507057873125) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 12953575583) (lf 17249050817) (lf 12953575583) (lf 12953575583))) (node (node (lf 117110136283283) (lf 121510330671253) (lf 3416479) (lf 117110136283283)) (node (lf 1368227) (lf 106390194929471084095537184) (lf 125358553464916) (lf 1368227)) (node (lf 31339638497305) (lf 1974385) (lf 31339638497305) (lf 31339638497305)) (node (lf 13356277955) (lf 3244301) (lf 13356277955) (lf 13356277955))) (node (node (lf 981871590655615122) (lf 1843417) (lf 123155503644696) (lf 981871590655615122)) (node (lf 1053937981860438178) (lf 15637995687) (lf 138554169589866) (lf 1053937981860438178)) (node (lf 1414164371881811994) (lf 17181638840) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1630403) (lf 3391797) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1597587) (lf 14832771277) (lf 3359067) (lf 1597587)) (node (lf 53328528793625) (lf 68725987057693) (lf 128654940913716) (lf 53328528793625)) (node (lf 12819226791) (lf 1630363545496281162) (lf 12819226791) (lf 12819226791)) (node (lf 106115557138589) (lf 8658067569) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 10134659219) (lf 16040845519) (lf 3342701) (lf 10134659219)) (node (lf 125905424130211) (lf 6510338139) (lf 128655746220096) (lf 125905424130211)) (node (lf 103366442524820) (lf 132507057823917) (lf 103366442524820) (lf 103366442524820)) (node (lf 1581121) (lf 141303419248833) (lf 1581121) (lf 1581121))) (node (node (lf 1253527) (lf 120960574849172) (lf 3539325) (lf 1253527)) (node (lf 8560118009301034123400) (lf 9445746397716005191888) (lf 123159932829786) (lf 8560118009301034123400)) (node (lf 12953526441) (lf 111225898279994892218925104) (lf 12953526441) (lf 12953526441)) (node (lf 1613893) (lf 3162383) (lf 1613893) (lf 1613893))) (node (node (lf 85837127663781805736280084) (lf 14564368537) (lf 138548666662936) (lf 85837127663781805736280084)) (node (lf 7315234853) (lf 15570878630) (lf 7315234853) (lf 7315234853)) (node (lf 35738222026805) (lf 2072811) (lf 35738222026805) (lf 35738222026805)) (node (lf 58829979639883) (lf 3359035) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 147339658756124) (lf 15906611405) (lf 3440993) (lf 147339658756124)) (node (lf 864779649745649816) (lf 123709890977997) (lf 1523770) (lf 864779649745649816)) (node (lf 62126769446957) (lf 62129722712165) (lf 62126769446957) (lf 62126769446957)) (node (lf 1564735) (lf 8657969217) (lf 1564735) (lf 1564735))) (node (node (lf 1220629) (lf 1513262256791076940) (lf 3457393) (lf 1220629)) (node (lf 125906229469349) (lf 15101321435) (lf 1785946) (lf 125906229469349)) (node (lf 12819161239) (lf 7584211023) (lf 12819161239) (lf 12819161239)) (node (lf 96718788228421268019740704) (lf 3219847) (lf 96718788228421268019740704) (lf 96718788228421268019740704))) (node (node (lf 1269787) (lf 14899937478) (lf 3441023) (lf 1269787)) (node (lf 58827831894059) (lf 9445746397715736690848) (lf 125359358771296) (lf 58827831894059)) (node (lf 12953526453) (lf 8892402629997261095088) (lf 12953526453) (lf 12953526453)) (node (lf 117111747289283) (lf 3277077) (lf 117111747289283) (lf 117111747289283))) (node (node (lf 10805813397) (lf 52232909840411) (lf 116559507521576) (lf 10805813397)) (node (lf 11879686309) (lf 62129454227497) (lf 11879686309) (lf 11879686309)) (node (lf 68723570860085) (lf 1925307) (lf 68723570860085) (lf 68723570860085)) (node (lf 981897982156300482) (lf 3408193) (lf 981897982156300482) (lf 981897982156300482)))) (node (node (node (lf 13691617436) (lf 14027448523) (lf 3375461) (lf 13691617436)) (node (lf 11476967587) (lf 123709890928845) (lf 128655343566906) (lf 11476967587)) (node (lf 1080961229026328744) (lf 68727060930661) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 4228341807) (lf 70926889394241) (lf 4228341807) (lf 4228341807))) (node (node (lf 46732801155093) (lf 1531274456747122756) (lf 3187075) (lf 46732801155093)) (node (lf 1026919682631049378) (lf 14967070879) (lf 1966192) (lf 1026919682631049378)) (node (lf 12752044182) (lf 16175194287) (lf 12752044182) (lf 12752044182)) (node (lf 7121298999747529801888) (lf 3547567) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 10404368998033204142098) (lf 1777753) (lf 102264782405656) (lf 10404368998033204142098)) (node (lf 102815948431523) (lf 1603340847951945764) (lf 128658162139236) (lf 102815948431523)) (node (lf 12953526425) (lf 17248886969) (lf 12953526425) (lf 12953526425)) (node (lf 125358017388738) (lf 3309861) (lf 125358017388738) (lf 125358017388738))) (node (node (lf 14832607389) (lf 999920078253801626) (lf 131952670539816) (lf 14832607389)) (node (lf 15906349229) (lf 1974505) (lf 15906349229) (lf 15906349229)) (node (lf 68723839311917) (lf 1711438235534458972) (lf 68723839311917) (lf 68723839311917)) (node (lf 5436448837) (lf 3195211) (lf 5436448837) (lf 5436448837))))) (node (node (node (node (lf 548883) (lf 13758980293) (lf 3424597) (lf 548883)) (node (lf 12819095703) (lf 68725718605909) (lf 116560312827956) (lf 12819095703)) (node (lf 11745452199) (lf 16175145129) (lf 11745452199) (lf 11745452199)) (node (lf 103916399665325) (lf 778303) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 1695919) (lf 16040714443) (lf 3391851) (lf 1695919)) (node (lf 55528357437477) (lf 9298167940976811344028) (lf 119859653066816) (lf 55528357437477)) (node (lf 1387139475112755220) (lf 132507057873101) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12819325103) (lf 17248952545) (lf 12819325103) (lf 12819325103))) (node (node (lf 117110136348821) (lf 120960776315076) (lf 3441021) (lf 117110136348821)) (node (lf 1433767) (lf 141302345490653) (lf 128657088397396) (lf 1433767)) (node (lf 35737953443865) (lf 62129856946257) (lf 35737953443865) (lf 35737953443865)) (node (lf 13624713411) (lf 3260685) (lf 13624713411) (lf 13624713411))) (node (node (lf 1946378261) (lf 15101272217) (lf 125354526933016) (lf 1946378261)) (node (lf 3288703019) (lf 16040648871) (lf 138554572243056) (lf 3288703019)) (node (lf 1414163272302936090) (lf 15571026104) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1695943) (lf 3424565) (lf 1695943) (lf 1695943)))) (node (node (node (lf 1597603) (lf 15906513101) (lf 3440987) (lf 1597603)) (node (lf 35736342732825) (lf 68725718556749) (lf 131953475846196) (lf 35736342732825)) (node (lf 16040452263) (lf 1630363545496281130) (lf 16040452263) (lf 16040452263)) (node (lf 139101174472885) (lf 8658067553) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 10403094675) (lf 1712209) (lf 3285391) (lf 10403094675)) (node (lf 99517413499043) (lf 6510338127) (lf 131954281152576) (lf 99517413499043)) (node (lf 101167217803412) (lf 9298240007368015970476) (lf 101167217803412) (lf 101167217803412)) (node (lf 96718788228421268288241712) (lf 1157563658807279808) (lf 96718788228421268288241712) (lf 96718788228421268288241712))) (node (node (lf 10671546515) (lf 14967054535) (lf 3359103) (lf 10671546515)) (node (lf 8560118009301034107016) (lf 8302034753247350751392) (lf 125358956118106) (lf 8560118009301034107016)) (node (lf 1581241) (lf 141303419363565) (lf 1581241) (lf 1581241)) (node (lf 55531042021443) (lf 3211535) (lf 55531042021443) (lf 55531042021443))) (node (node (lf 10805813403) (lf 15101272217) (lf 98967321215016) (lf 10805813403)) (node (lf 7315365933) (lf 130857454583974) (lf 7315365933) (lf 7315365933)) (node (lf 35738222026797) (lf 2072795) (lf 35738222026797) (lf 35738222026797)) (node (lf 58829979607107) (lf 3391803) (lf 58829979607107) (lf 58829979607107)))) (node (node (node (lf 1417373) (lf 8707854109071898132676) (lf 3490145) (lf 1417373)) (node (lf 1008894837821505688) (lf 123709890977949) (lf 116560715481146) (lf 1008894837821505688)) (node (lf 62126769446953) (lf 68727060930667) (lf 62126769446953) (lf 62126769446953)) (node (lf 4362592315) (lf 8657838145) (lf 4362592315) (lf 4362592315))) (node (node (lf 46730922074131) (lf 123159329751244) (lf 3482023) (lf 46730922074131)) (node (lf 125906229502117) (lf 15101321423) (lf 1835104) (lf 125906229502117)) (node (lf 12752191654) (lf 7584210991) (lf 12752191654) (lf 12752191654)) (node (lf 96718788228420168508112928) (lf 3416479) (lf 96718788228420168508112928) (lf 96718788228420168508112928))) (node (node (lf 50031738724379) (lf 14899937430) (lf 3539327) (lf 50031738724379)) (node (lf 58827831861283) (lf 9445746396616225063072) (lf 128657893703776) (lf 58827831861283)) (node (lf 12416622761) (lf 9445818464106941382832) (lf 12416622761) (lf 12416622761)) (node (lf 125908377182403) (lf 3162395) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 12684894365) (lf 1558297154291458122) (lf 119858042454056) (lf 12684894365)) (node (lf 15906250925) (lf 16175145189) (lf 15906250925) (lf 15906250925)) (node (lf 68723570860077) (lf 1794235) (lf 68723570860077) (lf 68723570860077)) (node (lf 1053955576194228418) (lf 3522881) (lf 1053955576194228418) (lf 1053955576194228418)))) (node (node (node (lf 385055) (lf 14027448519) (lf 3391845) (lf 385055)) (node (lf 11476983971) (lf 139103322218709) (lf 131953878499386) (lf 11476983971)) (node (lf 1482805) (lf 68727060930637) (lf 1482805) (lf 1482805)) (node (lf 4228341791) (lf 70926084087873) (lf 4228341791) (lf 4228341791))) (node (node (lf 10182981046451145187346) (lf 1531274456747122708) (lf 3219847) (lf 10182981046451145187346)) (node (lf 1368103) (lf 1843297) (lf 2064508) (lf 1368103)) (node (lf 1515577) (lf 16040943823) (lf 1515577) (lf 1515577)) (node (lf 9445602264933595480224) (lf 3383707) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 87421711769747) (lf 53332287332377) (lf 105563317338136) (lf 87421711769747)) (node (lf 129204227498147) (lf 129757943210180) (lf 131956697071716) (lf 129204227498147)) (node (lf 12416524441) (lf 17248755897) (lf 12416524441) (lf 12416524441)) (node (lf 125358554259650) (lf 3424553) (lf 125358554259650) (lf 125358554259650))) (node (node (lf 10805829787) (lf 1810525) (lf 138549740404776) (lf 10805829787)) (node (lf 3288719403) (lf 16175145129) (lf 3288719403) (lf 3288719403)) (node (lf 68723839311901) (lf 1711438235534458940) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315529805) (lf 3178833) (lf 7315529805) (lf 7315529805))))) (node (node (node (node (lf 141841429446674) (lf 15906480331) (lf 3473749) (lf 141841429446674)) (node (lf 14966579351) (lf 53332555767885) (lf 123157382692916) (lf 14966579351)) (node (lf 12819226795) (lf 1925227) (lf 12819226795) (lf 12819226795)) (node (lf 103916399665309) (lf 1720445433782452286) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 13825851550) (lf 14966972615) (lf 3457387) (lf 13825851550)) (node (lf 55528894308389) (lf 9298167940976811278492) (lf 123158187999296) (lf 55528894308389)) (node (lf 1387141674136010772) (lf 132507057873069) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 12819325087) (lf 17248952513) (lf 12819325087) (lf 12819325087))) (node (node (lf 810733705035423890) (lf 120960776315028) (lf 3473789) (lf 810733705035423890)) (node (lf 89464347826477860678582308) (lf 141302345490649) (lf 131955623329876) (lf 89464347826477860678582308)) (node (lf 12953526453) (lf 111225898279995991999184976) (lf 12953526453) (lf 12953526453)) (node (lf 13624729795) (lf 3293453) (lf 13624729795) (lf 13624729795))) (node (node (lf 6241361947) (lf 1777817) (lf 128653061865496) (lf 6241361947)) (node (lf 3020251173) (lf 15973810374) (lf 3020251173) (lf 3020251173)) (node (lf 855787295844155546) (lf 140753059381432) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1663051) (lf 3473717) (lf 1663051) (lf 1663051)))) (node (node (node (lf 13020446866) (lf 14832738501) (lf 3318163) (lf 13020446866)) (node (lf 53328528777241) (lf 68725718556701) (lf 138550545711156) (lf 53328528777241)) (node (lf 16040583343) (lf 1071986469458493610) (lf 16040583343) (lf 16040583343)) (node (lf 9298023808194401632412) (lf 8658067521) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 10403111059) (lf 62128917192783) (lf 3375473) (lf 10403111059)) (node (lf 125905692565667) (lf 6510338079) (lf 138551351017536) (lf 125905692565667)) (node (lf 103366241058964) (lf 1957999) (lf 103366241058964) (lf 103366241058964)) (node (lf 96718788228421268288241696) (lf 3162371) (lf 96718788228421268288241696) (lf 96718788228421268288241696))) (node (node (lf 1237139) (lf 14967054487) (lf 3383707) (lf 1237139)) (node (lf 1400875) (lf 9445746397716005191840) (lf 128657491050586) (lf 1400875)) (node (lf 1515689) (lf 9445818464107210014928) (lf 1515689) (lf 1515689)) (node (lf 55531042086981) (lf 3260687) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 10537361557) (lf 52233044189259) (lf 105564391079976) (lf 10537361557)) (node (lf 11611234469) (lf 15973531814) (lf 11611234469) (lf 11611234469)) (node (lf 35738222026781) (lf 2072763) (lf 35738222026781) (lf 35738222026781)) (node (lf 12175256455500821782594) (lf 3350935) (lf 12175256455500821782594) (lf 12175256455500821782594)))) (node (node (node (lf 1679517) (lf 5436465227) (lf 3514795) (lf 1679517)) (node (lf 2885984291) (lf 121510733455565) (lf 123157785346106) (lf 2885984291)) (node (lf 132504104607913) (lf 68726792478821) (lf 132504104607913) (lf 132504104607913)) (node (lf 4362592303) (lf 70926889525345) (lf 4362592303) (lf 4362592303))) (node (node (lf 46731190509587) (lf 131955422773452) (lf 3252619) (lf 46731190509587)) (node (lf 810742502202319010) (lf 15101321375) (lf 1867876) (lf 810742502202319010)) (node (lf 12752191638) (lf 16175194347) (lf 12752191638) (lf 12752191638)) (node (lf 141300197744829) (lf 3449251) (lf 141300197744829) (lf 141300197744829))) (node (node (lf 50031738707987) (lf 14497136790) (lf 92369177608216) (lf 50031738707987)) (node (lf 10994520702001000833058) (lf 1876069) (lf 131956428636256) (lf 10994520702001000833058)) (node (lf 12416622745) (lf 9445818463007429755056) (lf 12416622745) (lf 12416622745)) (node (lf 125908377247941) (lf 3277083) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 12684861589) (lf 1558297154291458074) (lf 123156577386536) (lf 12684861589)) (node (lf 12684992677) (lf 1908965) (lf 12684992677) (lf 12684992677)) (node (lf 68723570860061) (lf 138554170359994) (lf 68723570860061) (lf 68723570860061)) (node (lf 1053962173398221003) (lf 3178821) (lf 1053962173398221003) (lf 1053962173398221003)))) (node (node (node (lf 148439304618014) (lf 14966989007) (lf 3424613) (lf 148439304618014)) (node (lf 93469629776035) (lf 123709890928797) (lf 138550948364346) (lf 93469629776035)) (node (lf 11363464596172608667668) (lf 68726792429613) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12953575611) (lf 17249050865) (lf 12953575611) (lf 12953575611))) (node (node (lf 99516339626131) (lf 1531272257522401300) (lf 3375485) (lf 99516339626131)) (node (lf 1384615) (lf 53332689952801) (lf 119860995244116) (lf 1384615)) (node (lf 35737953542185) (lf 16040943791) (lf 35737953542185) (lf 35737953542185)) (node (lf 9445602263833815416992) (lf 3178765) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 102815008776339) (lf 15101272277) (lf 1245208) (lf 102815008776339)) (node (lf 102816082649251) (lf 129757943210148) (lf 138553766936676) (lf 102816082649251)) (node (lf 34638710399019) (lf 17181769944) (lf 34638710399019) (lf 34638710399019)) (node (lf 1026937276964839618) (lf 3195179) (lf 1026937276964839618) (lf 1026937276964839618))) (node (node (lf 10805829783) (lf 53332555817045) (lf 102266661453876) (lf 10805829783)) (node (lf 4228243499) (lf 1908905) (lf 4228243499) (lf 4228243499)) (node (lf 68723570810925) (lf 1711438235534327868) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241755205) (lf 3211601) (lf 6241755205) (lf 6241755205))))) (node (node (node (node (lf 1335443) (lf 14027432133) (lf 3490133) (lf 1335443)) (node (lf 14966841503) (lf 68725987057749) (lf 125356405981236) (lf 14966841503)) (node (lf 16040452267) (lf 61030211084363) (lf 16040452267) (lf 16040452267)) (node (lf 106115557138605) (lf 2105473) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 1812111379) (lf 16040714439) (lf 3309933) (lf 1812111379)) (node (lf 10773348923201055662114) (lf 1826911) (lf 125357211287616) (lf 10773348923201055662114)) (node (lf 103366442524836) (lf 132507057823949) (lf 103366442524836) (lf 103366442524836)) (node (lf 864796144299262110) (lf 17248821441) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 954848893111279762) (lf 118761551593620) (lf 3506557) (lf 954848893111279762)) (node (lf 8560118005452542083208) (lf 123709622460577) (lf 138552693194836) (lf 8560118005452542083208)) (node (lf 1515701) (lf 111225898279995991999184944) (lf 1515701) (lf 1515701)) (node (lf 111063963566275) (lf 3326221) (lf 111063963566275) (lf 111063963566275))) (node (node (lf 4093911069) (lf 15101272277) (lf 131951596797976) (lf 4093911069)) (node (lf 7315234859) (lf 15973810342) (lf 7315234859) (lf 7315234859)) (node (lf 1548349) (lf 140753059381432) (lf 1548349) (lf 1548349)) (node (lf 58829979623499) (lf 3506485) (lf 58829979623499) (lf 58829979623499)))) (node (node (node (lf 1245321) (lf 15906480325) (lf 3408225) (lf 1245321)) (node (lf 53330676293657) (lf 123709890978005) (lf 105565599039546) (lf 53330676293657)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033)) (node (lf 9298023808193998979228) (lf 8657969249) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 84672462880915) (lf 62128917192781) (lf 3408241) (lf 84672462880915)) (node (lf 125906229436579) (lf 6376087583) (lf 1736788) (lf 125906229436579)) (node (lf 12819308711) (lf 7584211051) (lf 12819308711) (lf 12819308711)) (node (lf 96718788228421268288176160) (lf 3195139) (lf 96718788228421268288176160) (lf 96718788228421268288176160))) (node (node (lf 1302679) (lf 14966907031) (lf 3408255) (lf 1302679)) (node (lf 58827831877675) (lf 9445746397716005126304) (lf 138553095848026) (lf 58827831877675)) (node (lf 1515673) (lf 9445818464107210014896) (lf 1515673) (lf 1515673)) (node (lf 1459221259950268482) (lf 3227925) (lf 1459221259950268482) (lf 1459221259950268482))) (node (node (lf 12684861595) (lf 52233044189211) (lf 1376296) (lf 12684861595)) (node (lf 15906218155) (lf 1908841) (lf 15906218155) (lf 15906218155)) (node (lf 68723839311931) (lf 1925339) (lf 68723839311931) (lf 68723839311931)) (node (lf 12175328513094859710530) (lf 3375425) (lf 12175328513094859710530) (lf 12175328513094859710530)))) (node (node (node (lf 1679533) (lf 6375989323) (lf 3539297) (lf 1679533)) (node (lf 11208532131) (lf 121510733455517) (lf 125356808634426) (lf 11208532131)) (node (lf 864788446912544936) (lf 59930565189709) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 4362592287) (lf 70926889525313) (lf 4362592287) (lf 4362592287))) (node (node (lf 46731190542357) (lf 1744981) (lf 3449251) (lf 46731190542357)) (node (lf 1026915284316102818) (lf 14967070927) (lf 1917034) (lf 1026915284316102818)) (node (lf 12349390998) (lf 16175194319) (lf 12349390998) (lf 12349390998)) (node (lf 141300197695649) (lf 3482023) (lf 141300197695649) (lf 141300197695649))) (node (node (lf 10404224882845128286226) (lf 14899789974) (lf 98966247473176) (lf 10404224882845128286226)) (node (lf 10994736874783114616866) (lf 1603340847951945796) (lf 138553498501216) (lf 10994736874783114616866)) (node (lf 12953526441) (lf 17248887001) (lf 12953526441) (lf 12953526441)) (node (lf 116561924366530) (lf 3490077) (lf 116561924366530) (lf 116561924366530))) (node (node (lf 14832345237) (lf 14967087323) (lf 125355600674856) (lf 14832345237)) (node (lf 15906218149) (lf 15638241449) (lf 15906218149) (lf 15906218149)) (node (lf 68723839311925) (lf 2072701) (lf 68723839311925) (lf 68723839311925)) (node (lf 5167996997) (lf 3162443) (lf 5167996997) (lf 5167996997)))) (node (node (node (lf 1433759) (lf 13893198023) (lf 3457381) (lf 1433759)) (node (lf 1351717) (lf 139103053717661) (lf 1572928) (lf 1351717)) (node (lf 1387141674337476644) (lf 110016382146554406048989228) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 12953575599) (lf 17249050849) (lf 12953575599) (lf 12953575599))) (node (node (lf 117108525670547) (lf 121510599237829) (lf 3391869) (lf 117108525670547)) (node (lf 11745419427) (lf 106390194929471084095537232) (lf 123159530176596) (lf 11745419427)) (node (lf 35737953542169) (lf 1080995317913600174) (lf 35737953542169) (lf 35737953542169)) (node (lf 5033730115) (lf 3195149) (lf 5033730115) (lf 5033730115))) (node (node (lf 837756402579759250) (lf 1777877) (lf 116558433779736) (lf 837756402579759250)) (node (lf 837765199746654370) (lf 127558718357668) (lf 131957099724906) (lf 837765199746654370)) (node (lf 1414164371881812010) (lf 17181769912) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 125358554316997) (lf 3309867) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 10671579287) (lf 68725987057755) (lf 105565196386356) (lf 10671579287)) (node (lf 11879702699) (lf 16175145189) (lf 11879702699) (lf 11879702699)) (node (lf 68723570810909) (lf 17249050861) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315628109) (lf 3375445) (lf 7315628109) (lf 7315628109))))))
set_option maxRecDepth 524288 in
private def p1825469 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3fe0ce8145002617ec036807102ca06e41b880ff0a26049a2fdc145025117e6181814d06bd0c26188830883af01dc0eb8009008d060e0c181850031083e095812705ba0b7c03a820f01f20062284c2fd0a1115ee1cb857a8bef097c121442b842201e400c4429872a10aa008c01108520c7a2fac20f03b10eb603881b88143028c05083ac829305240ce85768be70c0c1b245d3874e174a1dac3b509f917c60278138877b065c1de40c785fa031a131c04904c614722f7c1ab06f617b621f83f08bd70a0c1be45e9850608ea292c3a30a49179e1cc82870aa9179617e83628bc716f41bd45e1865e13d2145c28b06f1177e130851f874e147a1abc2cf06ae0b2a2eec25d0489176e1078018863b029418e45d985e20cbc16b81b38aea106c217408b82f6022c0d9431d883a0b620bec17d063a0dea2ebc14702650f9e09083e70475031e05e814d018d16ae1d285aa8bab0cd417345d384ce14122acc1d50ab1174601480448b9f025407280d68b9b0e9c28240d3827e034a2e5c569048e0a642e4c1c103b1171e14782448ab70bc4052855a8b8b0be41b145c3828616c20d8c143011e06c22e0c1c3040607620d6c19303590ed61da85548b7f050406945bd876a04822ddc25f0b730bd41b14599827e16621b3c16906cd16de19082da80a70a0402945b58326108e0b4842280a7014c13a45b381860bb20b9c06d00560112073c17306f6039c0af45b1832616be0b781ad811e06b21aac28706a916b62238413058116ae17f83e88b53074c12145a786de134a06fc09b01bd169615b85a3833e00922ccc1690b3116862ce82570b3f0adc012459d83c600922cdc193093d166601c84230a4204822cbc2f305b9165619a82e4824700e409181e689db099427641e784b6079a2c9c03908a9164615484b08b1f097c1ae458d8092094a2c5c2df05b603dc05a45898a9208ca2c3c049026916160a5849e88a70ee42294367822604f40d5415982b20d9a0e3c2f505c9066e0e981c68333066c0cc83bc8b070be41af456b84d2053c1b040cf87861084067830a89db05641b04285850a073411c43f982d20fe2117c22f045a0ef226fc043031204a225ec10702160272110c2250442071a226c31505ad110622084df062a136a220c3130632136221dc24700ee090a21bc04d026910d62aa83790632121a215c171063210541da837a87d7005402f409981320faa20ac0a509f91026095812901ea02da1fcc13d014a047a1f6c08f028606ca1f5c0ed01690f761cb84ec80230fb4008401d88560072071c42b01c50f3e21a83ce87af10ec1fc43cd88760f721e3c44107d50f0e226840880d310541eb8068803b0f3400e4011878e00421e0c3c10021038e1e1801081ab038c06a4433840615aa212c30106c5108e047813f0359063e00b818e881b10cc21243e3886e0f8a1e4c44108450c96191832500310a261e4801c82ff0a240bf837c878b004420683c4875f0c4c1bd435584fe12f2163c2c706a900161d780048b0309fc1bc457f801e032a2bec30106bd15ee1a3837b0af310fc217452f865214ba2bbc0bd026515d617885528ae7030409c45718106021c27d406788861044144837d00ce0b022b7c12b024e01d4023456d893205bc254420b841608ca21cc3990ab90f2621c83c88ad7070c0f9456984be09122b3c31506f10d2608983488acb0de42958238880710dc201441d886e10722b1c3a50a3d158617f83628abf0bd4173455d82ee0df2218c4330861156e18882d88ab30bcc16d4413882a104a2abc31306f115560b8837c8a6f099429b455382260d1a2a8c15306bd153e06082ec87e7030417443b987720fca18bc317039a0b5a1dfc2f9073a0d7a1d7c43b075d0ef61df801c83d70ef400841e7807208ea069c0390241033e06780d304ea09cc029805503d6079c1d6454d8722064c1c243f788720fda0eec1c3040607722a5c0bd01911526105820705b5151e19c80bf05cd14ee0f1853a83af08340eb454583c20b9412b8339066e150e02780248a830984259453f841a077229ec4b908de0bc425a418b831604a2279c33909e514ee19b82e48a730c3c16d453782aa0d8229ac181024d14ce0b881608a63051c1b1452f864e00621edc43707b514b61be83b5876a0f8a295c3b5080514a60ce81348a4f0424012452585f20d72291c14706c114861f083f08a3f05441b043e188820f8228ec2b104a5106e220841a87a710e41e9451b83aa006228cc1470269145e0b7837c8a2b0bf40ab835e8a270264070443f888210fa1d9c3b3087e0df2288c261074e0d72287c25f06c5143612f83608a1705441af441f828a04d2203c2b904ad101620f84330809048e09183e7880e10541f3440188821002284c15306c50f961db83e488971134225450784fe0df21f4c14b06bd0eee1dd83e88a0b052c1b0450385ea0d72280c151074a0d7a27fc147026d13f60b8811e830f061c00c44fb84be094a06ac0fb01a90fd61fb843907e913e616f82dd041e0ca400c44f785be0b7410781d689df089c27744f586220c2a279c337004913c618a83088843113421044ef821a00921e5c177071a0dea1dbc3b7083d08161028018877f0f2c1d8c01107620efa1d6c00500220eb421c83bc89db0c64275c17706f513a61e5801c876b0ed422144e780920952272c0bd05d1) (ReplayFast.packedGroup 6 0x4ac0c6806e805700ac0368046861712cc24884810b3611742cc849e85af12cc1c9849e80bf017c313404180820032149c28f04ce090a05dc0bb0322175a148c4d3011e1192037c0f500de006211fc23f06f20df430a831902de12aa05fc0bf09c106ee309837a82f712ec0dd817a80e70b042528517092901c60388073025109de22c845b0a2e11a20cac007008d05ee2488517093d01ee0ca817b077901ae03d806b012104d61a68134841b098c23a41df82de10320e1c17102bd06ee25d8163892e12ba07ec29105250116022820d01fa0bd40b185c905a1058e17a81de82bb11e427184db0936122c23380a502820ed2096c1bb06b206e207ec277008902de083810305d9020618e8442808b01140e181c106d6020413c8373016e0bd41f580fd080d02de0e082d081030dcc17c82a7008a0dbc0e0800b00120204303862505620bd40e481df05fa188425d8017002a17cc17780b70c2e063409682d701860bb419683850932113420c83b708421114185848f0c3e05740b146258c0e0a9c0e081c903a60ac431082ef01860b3417685d702960cb416b859b0709181e15b82b900491366114833e892f0a1c25942d78be61144227841d087e0b5c26e84db09b2121c0ed84a6889b125c22686248ad7120c0528470808b0dcc0224521862a12da10ec177093d076e0bb83ae817f12cc14384c2808b0dac17a808103b6087417c85c103b2005410680bf04be091429080448a7f05042144521829604d409980c10c51011612283ab0ad601140b9827905720adc29040bf8b82076400a820d04be0914020863105720adc0068025017e175a10ec1db05ea14fc13385c103b2081c10e41db85ea076a093c607031a049a10ec2b10c4d017e11a8021043a017a318c1a704a504b6096812702aa011a247c37d0c2611f42ae848e88730df4309849508fa10e4247456d8c2618c423e431386fa0de42b683130936145c255459b8b361242016c02d0019058e24e8495050e124a07ec08500fe09e206bc16302c203f406b463182ee123a300c60108ed18be24d8555091518b618c860a8c570954314c029001900fe01f800c8c4f09e4165807b00bd125e24b8193094d189624e81930959126624c8193095114fe147853e8c47020c012429385260062084c48902120de2244c5550916155c244407980ee01e4096408185ea0202309c17102de11fa017c02f001908fe24b8517094d02060408277047d16961d585228b3f167c26b83930959167e1c6838b094908fe040820d0b92167c11f82508b3f020410681de81030dbc04041dd86fa0a1c26183af0989069e07d827881030bd4040403d807a00ba084c4990626126a040c37306d602040d381090b3e1692084c59f0b82042202fc27900be09120d3c0810b3e06440d381dd05f20ac431083ab054e0724177856904be0d8429182fd006204ec30984dd09c212b423d82a309c5184e22086130c460b5c24b85e3090d188e20c83b7089611141c2861f065e15b2309c49b0bc6122a2cfc0210c2507760408023003e10cc084c27900be15a2040c373021202041f541098212077413c80870b3d18761c584b280bf00ac02f41098212043430e82ec8c4316bc271838f09ad187e220837a87d7076c0ef800907d5063600a8017031918760e081da8c37168c27183910959184e043808104f20dbc21946018226129a2f9c4410be613722d1c3890b4517ce270831109c517b6043808104f1017e036805e8bb7061c0a281268af715ec26045af87120e2c26a45a3871a12aa2bdc28709a115be103820d05a5156602582568a5f0bdc17341b38ab60c440d94521804a030c08841e784fa079a162c2c50586090a278c1e1001913260d181a5004906860d0819f0b390d360d085a281e70d4c1a680f3022d12f62978350881b044c2bd43d78186167412b43cd82de15641f8843f0a0d0e6e00a8071046a0b2a1a2c56f008e004c05b411981e204620c3c189030d0c5e2b485f700ea176a0d5c1ab0a42047a168c25f04a10b36061813283630e6c08981b0852f06740994295852e0a5400c42bd81ea02e2104c2cd05a2082411a422d8b5e17b430041f1826e0ba430982e683db0a6414e8018838b051c094417982ae0e942f94175843e07140f84111809a04e2054c0a9097903ee03f84c881cb01c404840d585060de2034c179022206aa02ac04b0019014e1308250806b030c1734005872a0a1c2b38445081a13d4278843d078610c4221841d088e0c54289831705b20d141a381cb012a039411680fb045e13a41e683d7000a03540f68055006a014c0ba82bd00d1186611285268c2f030c0a581328c2b126c18c8496899300b402f435586aa12fc14184c88c27020c27745d9821600922e1c04f04a50a8e18885c285430a8400a82a28b870e442ec45b18726170a0d6c393035916be1cc85b08ab30e642d74327864e15622dac3930b6915761c6855c81bf040c06f461182ce00c4094427f855209fc15f460f800e0112306c38b06f1178e0b885e28c1705c41bd460980120112303c097016d0a36003805e82f705ec146837c8c0b053c1b1460385ea0d7a08ec039023914e6228844f080610fc11c8379039214e2300c16f06f5139617b84e48bff04ac014856e8bfb022416045fb862a0b62289c3190a260b5a2b2c3130ac9144e1db844506f1)) (q (ReplayFast.packedGroup 6 0xe741ae8265073a0d7c0a3839d06ba09841af836d029605ac2594085814a02120b5c4af0b0a0e4c1854153890a11f40d6847e80e70c4417883910aa610bc1e48309054607dc216844b070a085c27a83c7087e0abc13682a904e2159c0a980d102c201cc27441538722054c25d836d092a09841cf852282a706cc24041378ade1722028c05102c904a61b1835f04c20eaa093c2c10866127a08ec177023903560f1822505a100f6208840f080610fc01e86110bd5024e06a852b0bd101c6038809282470dbc0ba830c82230784079c251056600da06cc01701b2060c0b2403784aa00dc12840df85ba0b6c059851a818b010c14e8244817b0aa425940bb8742142a058c335002e0c8c1a8820106e20c3406f85d4815302f417d85d48107119405480bd09ca13bc04181368147098420340a183220e12046c39506321602044c3990969021613e8122806f093c042834e80670fcc25a83410a7a09f429b825b08ba11bc1c782a900660b0415f808d0112023c24f8151005206440d0803708a2113c201843f047600c405d4037871e0e1419683330686153c1178409014600c418b82d8805305442eb841f018200a2019c38f04fa1044207841708060f6c21f83b9047208ec14281cb006200dc01980a10162127c0a880bb831604a425d81670bd502c60898143036202ec06240a989ca078405e82f7044e1194088800d0ae602a42a140af829a109203dc045052501e607981db0466005c08b401380260a92023c147077e011c25d407382da05aa023c2f90a02127c039849105f2055422e82f906be0e1c023851708920ee40b78193012212cc0aa800f011e16c40d7810f0a9611ba039c07306e61644058407380160efc09382f906be0e1c2e28259008e02442808073097e1284263815508be023c160840f087e145c0578371092501ce2e2854105f2140404880470b8a0efc1af8387097609640a984010806103c22182c1057e18340fd807902aa01cc24f407985f214040058091008e0efc1af83870976100c221837d01d60ffc1e1844b06e605541b8807902f609cc0f48567060e129c03d838482f70a44254415385f2140404880470b8a0efc1af8387024e12ec12c815502a60dcc24f845d0962023c2f482c10062103c1bd812882a7127c22e820f02f5049e12f85c4808f0be4298825f05f205540488147077e0d5417c8531008e093415c826b026d011e17c809104f6051c1df835506e6140402381f1001609e41b7821f02a604dc060834500120c6c00b812682a7051c00582f9005208a406080830bad00a62048029068902c604884b2815f13042b384c281230be402540798996133c18a84cc807b17a425d400b80f20be401e80af0016163c27b4079807a02bc17c815309f2002c1ad807909ee010c122403d807a02440f081c68123122c01ec2f9001a14ec174803d04820d3a025c3a3012100f617c853b01620b1c280801f0096045c23d848d007a162425e42e985f2003417382e90672167402584fe807b016c01e448d856a0984129447b80960b8c23d855889170be419c8337004a1514027847b810e1462215c42b09010a0617e825f029a0d8a046c28101190d561aa84cf09ae09f4263447984b612ca234c2fd08190c6e10f81f283e315dc05e81f08497054426f410b856e092c08541df83be11ba145c31b05150fce17e855086b303041f983590265108e25f84a10906108c22f40ed81da0382232c0bd0a5d10ce047845c82d705ac1d843ed89a61344242855b08e907f626d84d108c611dc30083ed094d07e60fe81f9057d0fe605682dc840b087c21982db060208121f2c3f907ca156a226c4b508de156c24041ab895a11ec26e849d091a044c0528169035510d609e84548857178c248440d817a05340f88576880f0e7c1ae4345868a1022202c3a507d10fae22e8039090108a62a38024844b089411482e4820f040c08382e686a70d4c26e43cd83c6014a1dec5fb096d063e00a818e87670d3c29384ef05cd0cfe086833e87530e8428a410b85d20b94085833e873712dc19784b887330c4425b434f85d21764172421f8446087c172422785ce089c17440cb87460c0c065406f87460c0c03780cb001d056617f83a302b1081607b820505b503de16f80f705b50cae21a862e84ef00e4092421184220caa024c049029e0d3c2c34073850e09dc047807286f7059c1d940bf86fa0dec05f83150af5096e257825b08b905560aa806c835b06b422b439789fe149c28c4365829a15f21a9c4e1091a12b427181b308f50136026800c869f149c09b431d8b7a0df218bc40504750c0600a801306550b1e00980b309f102c618080b0811b0234160420f811e16b2105c36f096d01be0ab806f02f1034e25380d308c5076e1a7820b06a501ee1c6807a830b0e5c0ed40f9841e03e207fc18501fd01be1d4806e857b0e641e6422d871608b203bc077073501a61cb806884ff0e2c13f426b8186168207cc0f9062d0906061859c831705140c541d78482075a107c0f90855035e01380d6837b12cc24f84810b6a11720c6c38b097d054e057820e819709ac06540b18162054c107415b84d618120acc26b06b9032e0ad836481930e9c13581588173051c1af409184c20d7203ec07d012101be08a80c90196025c15e80b9037a03dc163406d84ca0d8a023c02b0252) (ReplayFast.packedGroup 6 0x3c30e817106ee015201dc00f00fa019421f817106ee063425f803b05aa01561b780be807710fc0b8860b061e0f8426082f505ba027c08f813b0c060e941b781dc801f01f41d3800f0076130417a83e88077003c03e83e1087e046c16a803b098a0be4064806f08be01b40a08470801f01f421f800f0076052c1d38054801f01f41d3806507c2052c3018171001e0bf423b85bf04c6118a007c3a70c0605c4064846304ee16fc007809f018e11da032c06500fb006c24f4065887e0ddc03283550c3a1552032c14b00c901b60b8812109fa046c20a85930ad5019621f83a70c0612d401d80558b0612e201dc3890c59006e1e3843f0796064c18781c3019a006c01d82d5005a06a417c83350baa165409180170162040405481168077006c1a0843f0aba0f1c0c9853300ca0f2c0ff830f071a039c1f0803b09fa0f1404f8427063e0c142cb802c8077006c0d4811b027604f401d805508e205ec23b82690ac1015600d803b027e04ec181806d08be118c12f80ae807704fc09d81a907c210fc0b885e700760154069846107460d9202ac0cb0106134201dc13d0352046c0bd847702b211d200dc43f0aba0f1c0c9853300ca0f2c0ff81c3071a039c0d483e102e2046c02a8027078a0f040f583d907be0f3c1e9807d09720f7400d811f027a04fc01d85e708d2072c106817a80370254053855d00ca064c1c684b9030a0d9c2e783ef00360ccc225805904de153203ec43f079615740ff83c7032614cc032838d01ce05c41f081c300aa00c413d856880ab0484092813d012a12e41e283dd00a901ce0bc830302ae0454134857e80ab0f64053400d80aa003202bc14f0165014e1d58502804700ac12c836b0c42047401180530886100c02b40238056000c12f8053088e104c130854106ee099412c84b900e60bd408582f506e6019c10280f70602084401182790b1603ec2b985ed0519008e17a8147004604a2039c53d096a117402184af096e0cbc002406785ea0b6a02bc1c9047212ba029c25f06e61244130837704ca0df41bc8167061e0dbc18984890be6008c0e282f503ae0b6a001c4b10a8200ac12f826104ca09641bb82a1097202f423784af08ba000c02b8411081e100c21f81e70bd20df4240803100a5015e1608057011e1612001c4af0972159400140578582023c24f82bf0456072402b840303ce17a42408031038a04ac0b38181030e027c2f58491087a0f0c13981e504260c3c033832f019d019e02b841d00e60bc416c40578816110c2ab808d00e5000e25c80bd095e117411c83ff0802100c22583c3081e110c033827504e60afc021837d06f20a2c10a834301d607ac1c283d307ee06640f7800300ad01ce154827304fe07e40df8215039e0fd40f7402b84be09840b140238296008c010804f0269008e0a5807100460d3416680248047052c1b98023056e078c12b85ff023201cc07f822304f200ac07d8189038901ce0a58373005206c417a8205034d014e0b381c4800300ec00080d68083162c16f82db012e0d2c2af4015809209840208073002a0b0c14c829d09f60b442e885c9048d005613081ab0bee014c0e085dd009201040ec80150c1e18a4246859d00e617d42e08481074e05ec24685dd00620e9c1cf8387048204e40c881a309de04140c18491061a03b42f14053809201042ee8073073e0e9c130805301560acc15a8075004a00dc1c382fd02e600c40bd85b3016e0cb419e833f02ca0d4c2f9842a80e701f402982b505660094130858f05de0d840208133029a01cc14d861b0b660cb419e81e906a502ae304860f0c5501ce02482610bee177407282d30ade01ca03ec26106c204ec2c78041009202ac0188133029a04c407281e305c20824012824f027206440d1849100fa04dc2fb407d84f60a6c30d8183096a057418c807c815709842e5407d8bc61202020c2610a460984020805304aa0acc15a8025028e030c166810d05d9010602082610a6101061cf8261018a01f416282470526090c27d80070262076c0f082e1004a036402081a3015503660f6839f03c20b8402080d9015501f602485c90532081c03e82b3056a093c1cb407d84c2031428f84fb00fa0d5a0fbc37903e30dc401641e98be60202086c10d0c4505162a48234826709842e64081896a11bc24f8081090104c615a85c28207097c2b140ff82620bb2076c3a30881026e02e816480ff05ac25d402d8a4212d2004c18101fe05140ce85290266001c0b28103013603b429a4007801201fc0034009805a01fc00441db84ba078c128411d829a020a06dc2670a4902ae14981ed06ea02ac06d809c81bf090409c40b384d20d8a040c08109d5010e15685fc805f0b7406f80b30086091414f829506e90036006802e80e708d410d82b304a100ce11b803280c30cbc039405b827e0472006c05b0019017602e800c801300240304007800e01820e5c473050611c20e3c46708b611541b38458837b154c24f41b985960d6c16741af8a5a047a024c14f04ca16342738049086e06ba024c26509ce078c2c68087009106ce1d98227044a04c41eb41b1831206e20d7c4f1049e15ca0d6c4f305d506ae0a685e48317078417241838356138a0bdc17b08b610d422b417b82f6050409f846c82f711fc0a1846a82df027c27b416b85f20e741ae825f02d505b61f881bc82d7))) (q (q (ReplayFast.packedGroup 6 0x2601d814b0b75001e01184b1007607c4004800f0292052c0ce8297002216bc29e83710736143c170801709aa134426983ed08320edc20d8421088a10bc2f083790c3e0d1c066827b0056059c0878007075a091200bc5af0b02110c25c841d089a12da007c371004600241bb803900760be412f8013001e13cc19b85f105c600da009c2f90076143c0d281a3025e00b4012400f85f2062c01a82e70182017400781d9002e010a007c03b0bee003c0098043831e009a01cc3770046167c00481f1075600e423480808013008c1bb803b028e011c00483ab0a19008e01d80db002a00ec13382f50a62015c0988023022203cc0d980750482011409c8095009900f604384ba80770db400e84ba80730bbc1af814d0a7900b60f181ac80130dc40044027804e0592014c21f03e9009e08380e0803b12bc001c0030712009c25c4003803a000c2ef8027003a08dc001802904c2012401c84b106e614741588509092209441e6853d06de07841cd802d0076110c30f8167009a071403b81948077007411b841d077a027c0a385fe805b00b429e84a703be136a01cc003009209840148039088a112421883b9096a127c013801d0006142429e82bb08ba12e423783190226050c2ba834901160ccc198803b039a08c41fd83fd05120ec40cb806880770a0c28940398506009c014807306e208fa014c01d028e0ddc01382f50251009e048800280470acc1e6401d803a12d424080270046000c1d185f900920074014844307c611bc052845d00b601c2014c4b1050601cc2aa8082804f008c00183a30bf2012400e837305f2160c248851102760dbc2b6802d0376110c1f18481046e01b406940238092007400184690a7a008c1b98491097204cc240817b06de00b41cd85e303be00e422d4023803a11a429e8049000612c425c83eb096a0c640408093074e0964282401d85ea007425884810006012c2888377025204ec130815b050608dc0118039043a0c72011c45b02ee04440b781ae803b000c17a8511009608dc17a837706de0814001815b04c214741588251022204a41e6803b009a051405680fd04f201ac0dc401b85fa0bd41cd80730af20e5417782f5005a023a001c469003a12cc143800300360e2c11b82f9009205ec0138023054e0aa42a284b109ee0dcc04f8491087215b41da80650891009e024801d09660a1c001801b071608dc12d80270886100c04b402783ee10e2011c04900060be4234801d09660a1c00d838b046e00d429d801f009e096c29c8023039208e41ff84030786110c306837d08720c3c0b38373034a165c258809900a209d2011c2f90082162c03c8573065a028200ec0470005006e17c8404800b0504042400380de051c259838b06ee08dc1438469009211e400e80050962000c0298523003600f41d582bf005206440da8385038a12e41a1803101250016024823708f211a4259838b050e0dbc1cd802300e614f422384b9082612d422e84b70086001200ec049046e11e4037846909660e2c14382a909620dbc01180730886100c00e40238046014a00ec23706de0dcc24882ad05560aa41c58287047600c40e2816703ba10f41dd838302be0584031802700b20f5400e80d1096d01be2598287046e01bc2218403009211e404bc3eb047501be23484b3071608dc14380970006014c039837106561242029c37700de014a04bc37306de042200dc44f087e006c25c406f85ea01bc0a585b900060dbc011406f870e0fa42d14061897601c403f809700de12041cf836906d612c425b849103260fcc2378061013612d204bc4bb012e026e17a80a2812f01c403f84bb00de12d4248836908d212dc1f2846e80ff0db425d40718266127a00cc14b002a097c03f804f00e2025c1288019033e03fc1a6833b09b1006612f804f012e0944125814b0a1e14141668359004a013411081d10bb6061c00c80f10259025e0d082410bad025605683f901de0272047c1bd08dd023618c81130bdd021e00185a4801f097c2fb843b0549002e17f800b0b2e02640078375010e030406a8035099217c2043c00b0b2e026405a80f5010e069404d408785fe00d2007c2f3001d01d601281a302e6021c01f807501ba0592043c0ab0ba2037a041c371092101fe12984ff0a32095404386188027005c009407d8922064c2da81c680bf07840cd40358a7613cc01a802480430a3c02f81f30432008416482cb036e039202fc28f00bd01ce016837880df01fc25c40658772054a022c1ed0bb9001e0b2800704a900ee16f81c109ed006e04684b480230e942c1400f864216dc19a836f061a080c0ba85948003003c00085d300f90006259803b087e0e2c305830f00020bfc008809f05b9004601d800102e2003c1f0811f05fe04ec2874001887e05c41c5837d04f6182c0ff817f0a0e00ec1a0800f00360f8401683050002129c26583a5002203a40928031049201141f44001887e0e2c305802d060a05c41be81ff02fe141c01d800f003605f403284a3078a038c1d283df07a2000404f80a500e611ca000c237078e0f840b8811f024a00040a085f908e5019621f838b0c1601561b7802c807712cc25c817106ee188421f8507075e082c258400f887e05c41bb806500fa003c01d8055010601bc26a8621075e169a041c28707161552037c5ab09a10156032843f05aa) (ReplayFast.packedGroup 4 0x11fc22b8193057a08b402a84b0801b0024003849102d612ec17c8057001e00040b6400b85f2163c0b58007008200d400881d3003e013c27d85730c0e0034005832506e9002600d800902d60da41cd4009803605ac00e800f000e124401182f502aa0dac258802504b60b5c15484b901720e041bf81c500ce00c40e4802108221144093854d0011008612d84030041009617a800706d2097c2c7837f005d008e00d816b0972009400d802906d612c42348023004e0072011c36b096205ac00e800709220e1c011402986d2006a013c033095d009600d8369000e124400d8025070e0a040b5801d06d612c4011c2a9004610b4225854d093d008e29e8022804b097c29140238112023a00dc04700460bf400781470c3612ec001801d007a0eac291850d005613141b7801a8047011c00783ab0171008611e84ae803b003c259401787d60f9a007c00f002b036c00a826700c20ddc003801702620bd407980d504820094173833d06e9005e133807b06c60a4c0ea828f0b52171c003804905620dbc010401388d611fc24381930119004606a85710765003601f800c801f00740304009894209f4252400786e601fc01183770076001c17a8009001e00ec17a8371064e00a42068013006a017c2f8800b01820ca407c805d004d003e1bb83ab0b1d)) (q (ReplayFast.packedGroup 3 0x542598001000e1244240800907420e9425d84b90016143c17a804908d212d422e853f08dd002e00081a90b09002612f8505000301242348001000612ec1b584b10012120400e827d001205ec0038491093e08dc12d8169002d0006257800d001e0b5c12f800b00120074003849108d201240bd801109760eac2b68503002600041f881fd00fa10a4236401180160124234800906d60da41cd8481003a12c4154849f001e0b5c005801d000e124403e84530a99003625c800b801e0b5c0b584bb0006002400384910016120c2508001032601241f88422801711a417c816b0976002400e80070922015c0bd800b001a) (q (ReplayFast.packedGroup 1 0x161430184ed096a001422e40098002001c257800309760dac258816b0972018425983a101760bd401940078002001c0a8850f02060bd40248018800f) (ReplayFast.packedGroup 0 0x48481000e12bc0018061096612ec000836b09620e840d483a908de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825469 : (runProg 5 (evenMask 217) (s1825469,get4 s1825469 0) p1825469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h36 h59 h60 h63 h100 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u91 := (R (R (R Z4065 u27 27) u36 36) u100 100)
  have u107 := (R (R (R Z4103 u36 36) u43 43) u100 100)
  have u115 := (R (R (R Z4107 u36 36) u51 51) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825469 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u70 Z1935 70),Z3708,(R u1 Z15 1)⟩,⟨(R u71 Z726 71),Z2333,(R (R Z4051 u36 36) u100 100),(R u71 Z726 71)⟩,⟨(R u71 Z1142 71),(R u124 Z2688 124),(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1508,(R u125 Z3188 125),Z1508,Z1508⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1999 71),Z3801,(R u71 Z312 71)⟩,⟨Z849,Z2376,Z4091,Z849⟩,⟨(R (R Z1292 u25 25) u58 58),Z2780,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨(R u91 Z1566 91),(R u124 Z3303 124),(R u91 Z1566 91),(R u91 Z1566 91)⟩⟩,⟨⟨Z457,Z2161,Z3875,Z457⟩,⟨(R u115 (R u91 Z939 91) 115),Z2458,Z4116,(R u115 (R u91 Z939 91) 115)⟩,⟨Z1389,Z2859,Z1389,Z1389⟩,⟨(R u65 Z1670 65),Z3375,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨(R Z628 u69 69),(R u124 (R u107 Z2255 107) 124),Z4024,(R Z628 u69 69)⟩,⟨(R Z1053 u69 69),(R u115 Z2630 115),Z4160,(R Z1053 u69 69)⟩,⟨(R (R Z1451 u25 25) u61 61),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,⟨(R u115 (R u107 Z1786 107) 115),Z3564,(R u115 (R u107 Z1786 107) 115),(R u115 (R u107 Z1786 107) 115)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1946 70),Z3733,(R u65 Z32 65)⟩,⟨Z746,Z2345,Z4058,Z746⟩,⟨(R u71 Z1153 71),(R (R Z2721 u49 49) u61 61),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1519,(R u63 Z3266 63),Z1519,Z1519⟩⟩,⟨⟨(R u65 Z396 65),(R u71 Z2004 71),Z3817,(R u65 Z396 65)⟩,⟨Z875,(R u63 Z2385 63),Z4097,Z875⟩,⟨(R (R Z1318 u89 89) u122 122),Z2792,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,⟨Z1587,Z3310,Z1587,Z1587⟩⟩,⟨⟨(R u107 (R u91 Z510 91) 107),(R (R Z2168 u105 105) u122 122),Z3879,(R u107 (R u91 Z510 91) 107)⟩,⟨Z1002,Z2482,Z4132,Z1002⟩,⟨(R u91 Z1406 91),Z2885,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z1693,Z3382,Z1693,Z1693⟩⟩,⟨⟨Z656,(R u124 Z2265 124),Z4030,Z656⟩,⟨(R u6 Z1076 6),(R (R u115 (R Z2644 u113 113) 115) u123 123),(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1482,(R u125 (R u121 Z3136 121) 125),Z1482,Z1482⟩,⟨Z1866,Z3589,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u70 Z1951 70),Z3760,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z786 u72 72),Z2357,(R (R Z4078 u36 36) u100 100),(R Z786 u72 72)⟩,⟨Z1178,Z2754,Z1178,Z1178⟩,⟨Z1534,(R u63 Z3273 63),Z1534,Z1534⟩⟩,⟨⟨Z421,(R (R Z2033 u8 8) u36 36),Z3829,Z421⟩,⟨Z886,(R u107 Z2409 107),(R (R Z4104 u36 36) u100 100),Z886⟩,⟨(R u91 Z1365 91),(R u63 Z2814 63),(R u91 Z1365 91),(R u91 Z1365 91)⟩,⟨Z1612,Z3320,Z1612,Z1612⟩⟩,⟨⟨Z580,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3883,Z580⟩,⟨Z1019,Z2486,Z4140,Z1019⟩,⟨(R u124 Z1414 124),Z2908,(R u124 Z1414 124),(R u124 Z1414 124)⟩,⟨Z1724,Z3417,Z1724,Z1724⟩⟩,⟨⟨(R u70 Z670 70),Z2291,Z4037,(R u70 Z670 70)⟩,⟨(R u70 Z1095 70),Z2660,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1488,(R u125 (R u121 Z3149 121) 125),Z1488,Z1488⟩,⟨(R Z1900 u69 69),Z3615,(R Z1900 u69 69),(R Z1900 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1988 71),Z3775,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u65 Z824 65),Z2366,Z4085,(R u65 Z824 65)⟩,⟨(R Z1212 u72 72),Z2764,(R Z1212 u72 72),(R Z1212 u72 72)⟩,⟨(R u63 Z1549 63),Z3280,(R u63 Z1549 63),(R u63 Z1549 63)⟩⟩,⟨⟨Z437,(R (R Z2138 u41 41) u58 58),Z3866,Z437⟩,⟨(R Z896 u66 66),(R u107 Z2421 107),(R (R Z4109 u36 36) u100 100),(R Z896 u66 66)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u115 Z2839 115),(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,⟨Z1634,Z3339,Z1634,Z1634⟩⟩,⟨⟨(R Z602 u5 5),Z2223,Z4018,(R Z602 u5 5)⟩,⟨Z1035,(R (R Z2563 u49 49) u58 58),Z4148,Z1035⟩,⟨(R u124 Z1420 124),(R u124 Z3096 124),(R u124 Z1420 124),(R u124 Z1420 124)⟩,⟨(R (R Z1742 u66 66) u100 100),Z3495,(R (R Z1742 u66 66) u100 100),(R (R Z1742 u66 66) u100 100)⟩⟩,⟨⟨(R u70 Z679 70),(R Z2324 u105 105),Z4044,(R u70 Z679 70)⟩,⟨(R u70 Z1103 70),(R u124 (R u115 Z2678 115) 124),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1496,(R (R Z3179 u58 58) u61 61),Z1496,Z1496⟩,⟨(R u6 Z1918 6),Z3663,(R u6 Z1918 6),(R u6 Z1918 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u70 Z1938 70),Z3710,(R u1 Z16 1)⟩,⟨(R u71 Z729 71),Z2335,Z4052,(R u71 Z729 71)⟩,⟨(R u71 Z1148 71),(R u124 Z2691 124),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1512,(R u63 (R u59 Z3230 59) 63),Z1512,Z1512⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z2000 71),Z3803,(R u71 Z313 71)⟩,⟨Z858,Z2378,Z4093,Z858⟩,⟨(R (R Z1293 u25 25) u58 58),Z2782,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,⟨(R u91 Z1571 91),(R u124 Z3307 124),(R u91 Z1571 91),(R u91 Z1571 91)⟩⟩,⟨⟨Z466,(R (R Z2164 u105 105) u122 122),Z3876,Z466⟩,⟨(R u115 (R u91 Z942 91) 115),Z2464,Z4118,(R u115 (R u91 Z942 91) 115)⟩,⟨Z1392,Z2862,Z1392,Z1392⟩,⟨(R u65 Z1673 65),Z3376,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨(R u6 Z638 6),(R u107 Z2256 107),Z4025,(R u6 Z638 6)⟩,⟨(R u6 Z1060 6),(R u115 Z2639 115),Z4163,(R u6 Z1060 6)⟩,⟨(R (R Z1453 u25 25) u61 61),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,⟨(R u115 (R u107 Z1789 107) 115),Z3566,(R u115 (R u107 Z1789 107) 115),(R u115 (R u107 Z1789 107) 115)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1947 70),Z3737,(R u65 Z33 65)⟩,⟨Z751,Z2346,Z4059,Z751⟩,⟨(R u71 Z1155 71),(R (R Z2722 u49 49) u61 61),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1520,(R u63 Z3267 63),Z1520,Z1520⟩⟩,⟨⟨(R u65 Z399 65),Z2011,Z3823,(R u65 Z399 65)⟩,⟨Z876,(R u63 Z2390 63),Z4098,Z876⟩,⟨(R (R Z1319 u89 89) u122 122),Z2803,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,⟨Z1609,(R Z3314 u127 127),Z1609,Z1609⟩⟩,⟨⟨(R u107 Z513 107),(R u107 Z2201 107),Z3880,(R u107 Z513 107)⟩,⟨Z1003,Z2483,Z4133,Z1003⟩,⟨(R u124 (R u91 Z1408 91) 124),Z2887,(R u124 (R u91 Z1408 91) 124),(R u124 (R u91 Z1408 91) 124)⟩,⟨Z1701,Z3384,Z1701,Z1701⟩⟩,⟨⟨(R u70 Z661 70),(R u124 Z2268 124),Z4032,(R u70 Z661 70)⟩,⟨(R u6 Z1077 6),(R (R u115 Z2645 115) u123 123),(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1483,(R u125 (R u121 Z3137 121) 125),Z1483,Z1483⟩,⟨Z1869,Z3591,Z1869,Z1869⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1952,Z3762,(R u70 Z277 70)⟩,⟨(R Z787 u72 72),Z2359,Z4079,(R Z787 u72 72)⟩,⟨Z1181,Z2755,Z1181,Z1181⟩,⟨(R u63 Z1538 63),(R u63 Z3274 63),(R u63 Z1538 63),(R u63 Z1538 63)⟩⟩,⟨⟨Z425,(R (R Z2059 u72 72) u100 100),Z3830,Z425⟩,⟨Z889,(R u107 Z2413 107),(R (R Z4105 u36 36) u100 100),Z889⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u63 Z2815 63),(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,⟨Z1613,Z3331,Z1613,Z1613⟩⟩,⟨⟨Z590,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3886,Z590⟩,⟨Z1022,Z2487,Z4142,Z1022⟩,⟨(R u124 Z1416 124),Z2910,(R u124 Z1416 124),(R u124 Z1416 124)⟩,⟨Z1727,Z3441,Z1727,Z1727⟩⟩,⟨⟨(R u70 Z673 70),(R (R Z2297 u41 41) u61 61),Z4039,(R u70 Z673 70)⟩,⟨(R u70 Z1099 70),(R u115 Z2674 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1490,(R u125 (R u121 Z3150 121) 125),Z1490,Z1490⟩,⟨(R Z1901 u69 69),Z3619,(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u71 Z1991 71),Z3776,(R u7 Z295 7)⟩,⟨(R u65 Z830 65),Z2367,Z4086,(R u65 Z830 65)⟩,⟨Z1269,Z2767,Z1269,Z1269⟩,⟨(R u63 Z1550 63),Z3284,(R u63 Z1550 63),(R u63 Z1550 63)⟩⟩,⟨⟨(R Z443 u2 2),(R (R Z2140 u41 41) u58 58),Z3868,(R Z443 u2 2)⟩,⟨Z898,Z2435,(R (R Z4111 u36 36) u100 100),Z898⟩,⟨Z1375,(R u115 Z2844 115),Z1375,Z1375⟩,⟨Z1637,Z3341,Z1637,Z1637⟩⟩,⟨⟨Z607,Z2236,Z4019,Z607⟩,⟨Z1037,(R (R Z2588 u113 113) u122 122),Z4149,Z1037⟩,⟨(R u124 Z1421 124),(R u124 Z3097 124),(R u124 Z1421 124),(R u124 Z1421 124)⟩,⟨(R (R Z1743 u66 66) u100 100),Z3510,(R (R Z1743 u66 66) u100 100),(R (R Z1743 u66 66) u100 100)⟩⟩,⟨⟨(R u71 Z714 71),Z2329,Z4046,(R u71 Z714 71)⟩,⟨(R u7 Z1113 7),(R u115 Z2680 115),(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1497,(R (R Z3180 u58 58) u61 61),Z1497,Z1497⟩,⟨(R u6 Z1921 6),Z3689,(R u6 Z1921 6),(R u6 Z1921 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u70 Z1941 70),Z3712,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u71 Z730 71),Z2340,Z4055,(R u71 Z730 71)⟩,⟨(R u71 Z1150 71),Z2700,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1513,(R u63 (R Z3235 u61 61) 63),Z1513,Z1513⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z2002 71),Z3806,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z860,Z2379,Z4094,Z860⟩,⟨(R (R Z1294 u25 25) u58 58),Z2783,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,⟨(R u91 Z1572 91),(R u124 Z3308 124),(R u91 Z1572 91),(R u91 Z1572 91)⟩⟩,⟨⟨(R Z468 u66 66),(R (R Z2166 u105 105) u122 122),Z3877,(R Z468 u66 66)⟩,⟨Z973,Z2467,Z4119,Z973⟩,⟨(R u91 Z1402 91),Z2880,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u65 Z1679 65),Z3378,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨(R u6 Z642 6),(R u124 (R u107 Z2259 107) 124),Z4027,(R u6 Z642 6)⟩,⟨(R u6 Z1063 6),(R (R u115 (R Z2641 u113 113) 115) u123 123),(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R Z1475 u89 89),(R u124 (R Z3103 u123 123) 124),(R Z1475 u89 89),(R Z1475 u89 89)⟩,⟨Z1852,Z3568,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u70 Z1949 70),Z3756,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z752,Z2348,Z4061,Z752⟩,⟨(R u71 Z1156 71),(R Z2749 u113 113),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1531,(R u63 Z3268 63),Z1531,Z1531⟩⟩,⟨⟨(R u65 Z405 65),Z2019,Z3826,(R u65 Z405 65)⟩,⟨Z878,(R u63 Z2392 63),Z4100,Z878⟩,⟨(R (R Z1320 u89 89) u122 122),Z2806,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,⟨Z1610,Z3317,Z1610,Z1610⟩⟩,⟨⟨(R u107 (R u91 Z516 91) 107),(R u107 Z2203 107),Z3881,(R u107 (R u91 Z516 91) 107)⟩,⟨Z1004,Z2484,Z4135,Z1004⟩,⟨(R u124 (R u91 Z1410 91) 124),Z2906,(R u124 (R u91 Z1410 91) 124),(R u124 (R u91 Z1410 91) 124)⟩,⟨Z1710,Z3386,Z1710,Z1710⟩⟩,⟨⟨(R u70 Z664 70),Z2278,Z4035,(R u70 Z664 70)⟩,⟨(R u70 Z1089 70),(R (R u115 (R Z2646 u113 113) 115) u123 123),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1484,(R u125 (R u121 Z3138 121) 125),Z1484,Z1484⟩,⟨(R Z1874 u5 5),Z3613,(R Z1874 u5 5),(R Z1874 u5 5)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u7 Z1962 7),Z3763,(R u70 Z278 70)⟩,⟨(R u1 Z798 1),Z2360,Z4082,(R u1 Z798 1)⟩,⟨Z1207,Z2758,Z1207,Z1207⟩,⟨(R u63 Z1543 63),Z3278,(R u63 Z1543 63),(R u63 Z1543 63)⟩⟩,⟨⟨Z428,(R (R Z2060 u72 72) u100 100),Z3854,Z428⟩,⟨(R Z892 u66 66),(R u107 Z2415 107),(R (R Z4106 u36 36) u100 100),(R Z892 u66 66)⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u115 Z2833 115),(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,⟨Z1617,Z3333,Z1617,Z1617⟩⟩,⟨⟨Z599,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z4015,Z599⟩,⟨(R Z1025 u5 5),Z2541,Z4143,(R Z1025 u5 5)⟩,⟨(R u124 Z1417 124),Z2911,(R u124 Z1417 124),(R u124 Z1417 124)⟩,⟨Z1736,Z3446,Z1736,Z1736⟩⟩,⟨⟨(R u70 Z676 70),(R (R Z2299 u41 41) u61 61),Z4040,(R u70 Z676 70)⟩,⟨(R u70 Z1100 70),(R u124 (R u115 Z2675 115) 124),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1491,(R (R u125 Z3155 125) u127 127),Z1491,Z1491⟩,⟨(R Z1902 u69 69),Z3632,(R Z1902 u69 69),(R Z1902 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1993 71),Z3778,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R (R Z840 u89 89) u113 113),Z2368,Z4088,(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1290 u25 25),Z2771,(R Z1290 u25 25),(R Z1290 u25 25)⟩,⟨(R u91 Z1561 91),(R u124 Z3301 124),(R u91 Z1561 91),(R u91 Z1561 91)⟩⟩,⟨⟨Z453,(R (R Z2141 u41 41) u58 58),Z3873,Z453⟩,⟨(R u115 (R u91 Z933 91) 115),Z2444,Z4114,(R u115 (R u91 Z933 91) 115)⟩,⟨Z1386,(R u115 Z2845 115),Z1386,Z1386⟩,⟨Z1639,Z3372,Z1639,Z1639⟩⟩,⟨⟨Z618,(R u107 Z2250 107),(R (R Z4020 u36 36) u100 100),Z618⟩,⟨Z1041,(R (R Z2589 u113 113) u122 122),Z4151,Z1041⟩,⟨Z1430,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z1430,Z1430⟩,⟨(R Z1744 u66 66),Z3519,(R Z1744 u66 66),(R Z1744 u66 66)⟩⟩,⟨⟨(R u71 Z717 71),Z2330,Z4049,(R u71 Z717 71)⟩,⟨(R u7 Z1124 7),(R u124 (R u115 Z2682 115) 124),(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨Z1499,(R (R Z3181 u58 58) u61 61),Z1499,Z1499⟩,⟨(R u6 Z1923 6),Z3690,(R u6 Z1923 6),(R u6 Z1923 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u70 Z1944 70),Z3713,(R u65 Z31 65)⟩,⟨(R u71 Z732 71),Z2341,Z4056,(R u71 Z732 71)⟩,⟨(R u71 Z1152 71),Z2703,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1518,Z3264,Z1518,Z1518⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z2003 71),Z3816,(R u1 Z373 1)⟩,⟨(R Z868 u2 2),Z2382,Z4095,(R Z868 u2 2)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2791,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,⟨(R Z1584 u127 127),(R u124 Z3309 124),(R Z1584 u127 127),(R Z1584 u127 127)⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z2167 u105 105) u122 122),Z3878,(R Z469 u66 66)⟩,⟨Z1001,Z2479,Z4121,Z1001⟩,⟨(R u124 (R u91 Z1405 91) 124),Z2881,(R u124 (R u91 Z1405 91) 124),(R u124 (R u91 Z1405 91) 124)⟩,⟨(R (R Z1687 u105 105) u113 113),Z3380,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩⟩,⟨⟨(R u6 Z647 6),(R u124 Z2261 124),Z4028,(R u6 Z647 6)⟩,⟨(R u6 Z1067 6),(R (R u115 (R Z2642 u113 113) 115) u123 123),(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1481,(R u124 (R Z3104 u122 122) 124),Z1481,Z1481⟩,⟨Z1860,Z3569,Z1860,Z1860⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u70 Z1950 70),Z3759,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z758,Z2356,Z4077,Z758⟩,⟨Z1163,Z2753,Z1163,Z1163⟩,⟨Z1533,(R u63 Z3272 63),Z1533,Z1533⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2025,Z3827,(R (R Z417 u89 89) u105 105)⟩,⟨Z880,(R u63 Z2398 63),(R (R Z4102 u36 36) u100 100),Z880⟩,⟨(R u91 Z1353 91),(R u63 Z2808 63),(R u91 Z1353 91),(R u91 Z1353 91)⟩,⟨Z1611,Z3319,Z1611,Z1611⟩⟩,⟨⟨(R u107 (R u91 Z519 91) 107),(R u107 Z2214 107),Z3882,(R u107 (R u91 Z519 91) 107)⟩,⟨Z1013,Z2485,Z4138,Z1013⟩,⟨(R u124 (R u91 Z1411 91) 124),Z2907,(R u124 (R u91 Z1411 91) 124),(R u124 (R u91 Z1411 91) 124)⟩,⟨(R (R Z1716 u2 2) u36 36),Z3415,(R (R Z1716 u2 2) u36 36),(R (R Z1716 u2 2) u36 36)⟩⟩,⟨⟨(R u70 Z667 70),Z2280,(R (R Z4036 u36 36) u100 100),(R u70 Z667 70)⟩,⟨(R u70 Z1093 70),Z2647,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1485,(R u125 (R u121 Z3148 121) 125),Z1485,Z1485⟩,⟨(R Z1875 u5 5),Z3614,(R Z1875 u5 5),(R Z1875 u5 5)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u7 Z1973 7),Z3764,(R u70 Z279 70)⟩,⟨(R u65 Z821 65),Z2362,Z4083,(R u65 Z821 65)⟩,⟨(R Z1210 u72 72),Z2759,(R Z1210 u72 72),(R Z1210 u72 72)⟩,⟨(R u63 Z1544 63),Z3279,(R u63 Z1544 63),(R u63 Z1544 63)⟩⟩,⟨⟨Z434,Z2117,Z3861,Z434⟩,⟨(R Z894 u66 66),(R u107 Z2419 107),(R (R Z4108 u36 36) u100 100),(R Z894 u66 66)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u115 Z2838 115),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,⟨Z1632,Z3335,Z1632,Z1632⟩⟩,⟨⟨(R Z601 u5 5),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z4016,(R Z601 u5 5)⟩,⟨(R Z1027 u5 5),(R (R Z2562 u49 49) u58 58),Z4145,(R Z1027 u5 5)⟩,⟨(R u124 Z1419 124),(R u124 Z3095 124),(R u124 Z1419 124),(R u124 Z1419 124)⟩,⟨(R (R Z1741 u66 66) u100 100),Z3456,(R (R Z1741 u66 66) u100 100),(R (R Z1741 u66 66) u100 100)⟩⟩,⟨⟨(R u70 Z677 70),(R u125 Z2305 125),Z4041,(R u70 Z677 70)⟩,⟨(R u70 Z1102 70),(R u115 Z2677 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1494,Z3158,Z1494,Z1494⟩,⟨(R u6 Z1912 6),Z3661,(R u6 Z1912 6),(R u6 Z1912 6)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u71 Z1997 71),Z3780,(R u71 Z311 71)⟩,⟨Z845,Z2374,(R (R Z4090 u36 36) u100 100),Z845⟩,⟨(R (R Z1291 u25 25) u58 58),Z2776,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,⟨(R u91 Z1565 91),(R u124 Z3302 124),(R u91 Z1565 91),(R u91 Z1565 91)⟩⟩,⟨⟨Z454,Z2154,Z3874,Z454⟩,⟨(R u115 Z937 115),Z2456,Z4115,(R u115 Z937 115)⟩,⟨Z1387,(R Z2856 u127 127),Z1387,Z1387⟩,⟨(R u1 Z1647 1),Z3373,(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩,⟨⟨(R Z627 u69 69),(R u124 (R u107 Z2252 107) 124),Z4021,(R Z627 u69 69)⟩,⟨(R Z1051 u69 69),(R (R Z2591 u113 113) u122 122),Z4158,(R Z1051 u69 69)⟩,⟨(R (R Z1450 u25 25) u61 61),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,⟨(R (R Z1745 u66 66) u100 100),Z3524,(R (R Z1745 u66 66) u100 100),(R (R Z1745 u66 66) u100 100)⟩⟩,⟨⟨(R u71 Z723 71),Z2332,Z4050,(R u71 Z723 71)⟩,⟨(R u71 Z1139 71),(R u124 Z2684 124),(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1500,(R u125 Z3186 125),Z1500,Z1500⟩,⟨(R u6 Z1925 6),Z3707,(R u6 Z1925 6),(R u6 Z1925 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1825469 ok1825469)
