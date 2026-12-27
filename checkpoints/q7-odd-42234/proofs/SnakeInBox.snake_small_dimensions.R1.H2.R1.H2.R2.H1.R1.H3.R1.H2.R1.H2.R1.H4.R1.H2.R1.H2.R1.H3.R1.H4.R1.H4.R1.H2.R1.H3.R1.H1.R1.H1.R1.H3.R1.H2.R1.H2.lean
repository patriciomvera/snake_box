import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2461640 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16175194321) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 10201636888) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691405495) (lf 136355548954736) (lf 106115691405495) (lf 106115691405495)) (lf 66526426882073)) (node (node (lf 9961593105864873607174) (lf 8120967233) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 15704580202) (lf 4094009381) (lf 4094009381)) (lf 125907571876035) (lf 9298167940976811344028)) (node (node (lf 87421443301523) (lf 3457321) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363464596172608782372) (lf 102265856147496) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 8117414157133615939732) (lf 3539287) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288703145) (lf 131954281152576) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353741) (lf 68726792429645))) (node (node (node (lf 1089541) (lf 2089213) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 14362386518) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751548574) (lf 136904298930391)) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 12215001142) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 140202833862871)) (node (node (lf 48932092846103) (lf 3359031) (lf 48932092846103) (lf 48932092846103)) (node (lf 34638307680279) (lf 105565196386356) (lf 34638307680279) (lf 34638307680279)) (lf 7315497029) (lf 13208364209366475784230)) (node (node (lf 12819095703) (lf 3506535) (lf 12819095703) (lf 12819095703)) (node (lf 34638576115755) (lf 14631469140) (lf 34638576115755) (lf 34638576115755)) (lf 51132995625029) (lf 139104127590573))) (node (node (node (lf 1630343) (lf 16980484317) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218145828) (lf 16912523388) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691389089) (lf 9150593986187843240088)) (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 15302008932) (lf 1450033) (lf 1450033)) (lf 8486430125394151096454) (lf 6510338141)) (node (node (lf 119309428007061) (lf 3547567) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515577) (lf 116560447045686) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 16175112393)) (node (node (lf 123708011454621) (lf 3473779) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570810925) (lf 138552827412566) (lf 68723570810925) (lf 68723570810925)) (lf 990910679573102740) (lf 69826438291535))) (node (node (node (lf 368669) (lf 8523849825) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 12886007872) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97322144410151951708749891) (lf 123709890978005)) (node (node (lf 117110136316053) (lf 3244315) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 102264782405656) (lf 3691421747) (lf 3691421747)) (lf 14027399365) (lf 1013431976714764496)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (node (lf 66524279119897) (lf 123157785346106) (lf 66524279119897) (lf 66524279119897)) (lf 16040845519) (lf 13355938164705535475786)) (node (node (lf 29140078370853) (lf 3441021) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697964) (lf 139653010145376) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122609976533143) (lf 140203773452463)))) (node (node (node (node (lf 548899) (lf 16175177905) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 12080685108) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691372719) (lf 139654620758136) (lf 106115691372719) (lf 106115691372719)) (lf 66526426865737)) (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 16644104312) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 1826911)) (node (node (lf 118208171548823) (lf 3260715) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608667668) (lf 117659019165736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053955576194228418) (lf 13134568224772871192612)) (node (node (lf 6375612447) (lf 3342687) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280873) (lf 116561655005256) (lf 136901614280873) (lf 136901614280873)) (lf 8855446076609906966672) (lf 139104396091627))) (node (node (node (lf 565253) (lf 2089195) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 15033475168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356162593) (lf 136903762043033)) (node (node (lf 1204243) (lf 3178761) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 12886089792) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 122610245099727)) (node (node (lf 84628054252200188107194376) (lf 3506487) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11437260579666835947542) (lf 14631206964) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738507) (lf 130857387475110)) (node (node (lf 1318945) (lf 3441003) (lf 1318945) (lf 1318945)) (node (lf 11584825526706189451290) (lf 128657088397396) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 48933972254741) (lf 9298226494919463764140))) (node (node (node (lf 79791760533807327459983364) (lf 2089087) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218129416) (lf 1187975) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115557105825) (lf 14967087323)) (node (node (lf 29139004497941) (lf 3178773) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491191824) (lf 15704662122) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 40136939708425) (lf 6510321697)) (node (node (lf 7969822186296669536392) (lf 3211591) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279136309) (lf 125356540198966) (lf 66524279136309) (lf 66524279136309)) (lf 7449731143) (lf 15369576617)) (node (node (lf 2617548835) (lf 3375481) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187757) (lf 15436824678) (lf 106115557187757) (lf 106115557187757)) (lf 990910679573102740) (lf 140203907735787))) (node (node (node (lf 1679505) (lf 8523817025) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 14228185172) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 121510733455565)) (node (node (lf 7822230220957683957892) (lf 3244321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959873587) (lf 117657945423896) (lf 3959873587) (lf 3959873587)) (lf 7969930299079227113608) (lf 1013431976446263456)) (node (node (lf 4093878293) (lf 3342675) (lf 4093878293) (lf 4093878293)) (node (lf 66524279021593) (lf 131953878499386) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192783) (lf 1941613)) (node (node (lf 88253503491431971867082756) (lf 3408255) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 136354743648356) (lf 1564735) (lf 1564735)) (lf 999917878962077846) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597573) (lf 811091) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 12483338298) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117023) (lf 53332287234073)) (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 17046757502) (lf 12685025453) (lf 12685025453)) (lf 7822338331541218279556) (lf 69825364418591)) (node (node (lf 6715326495144419672198) (lf 3244337) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103366442524836) (lf 126455112319016) (lf 103366442524836) (lf 103366442524836)) (lf 5436448843) (lf 15369543845)) (node (node (lf 6375596055) (lf 3424613) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184537) (lf 125357748158536) (lf 136902151184537) (lf 136902151184537)) (lf 5704933395) (lf 139104127639757))) (node (node (node (lf 1613957) (lf 1925307) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 15436128358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4362575921) (lf 136903762026697)) (node (node (lf 5570207763) (lf 3195149) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 14228267092) (lf 12819243183) (lf 12819243183)) (lf 118210990497987) (lf 140202699579551)) (node (node (lf 119307280507029) (lf 3391803) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091735) (lf 128654940913716) (lf 105015777091735) (lf 105015777091735)) (lf 15906513101) (lf 15504023721)) (node (node (lf 53330676293657) (lf 3309935) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026805) (lf 139652204838996) (lf 35738222026805) (lf 35738222026805)) (lf 12544182333624451366932) (lf 69826572574823))) (node (node (node (lf 7379382255801213173892) (lf 1720444884026638398) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879653541) (lf 11275395112) (lf 11879653541) (lf 11879653541)) (lf 869299194305118368) (lf 1810525)) (node (node (lf 83417800140907063963435012) (lf 3277079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849705) (lf 16644186232) (lf 132503030849705) (lf 132503030849705)) (lf 12101460473106039095364) (lf 123710025212065)) (node (node (lf 32437539397651) (lf 3424585) (lf 32437539397651) (lf 32437539397651)) (node (lf 31339772715033) (lf 136351656640566) (lf 31339772715033) (lf 31339772715033)) (lf 14027448519) (lf 16711753897)) (node (node (lf 11208532131) (lf 3473785) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 16913219708) (lf 139100906021045) (lf 139100906021045)) (lf 47834326425623) (lf 132507192058063))) (node (node (node (lf 1417373) (lf 8389599345) (lf 1417373) (lf 1417373)) (node (lf 1053944579064430763) (lf 1785991) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042021443) (lf 139103322218709)) (node (node (lf 30238650343447) (lf 3522851) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 126454038577176) (lf 1482805) (lf 1482805)) (lf 1486246156383649867) (lf 6778806339)) (node (node (lf 10537361557) (lf 3473749) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974297) (lf 109964048269376) (lf 101717107974297) (lf 101717107974297)) (lf 114912858317001) (lf 59930565189709)) (node (node (lf 125906229436579) (lf 57349) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638576148527) (lf 131956831289446) (lf 34638576148527) (lf 34638576148527)) (lf 48934106603593) (lf 62129856946257)))) (node (node (node (node (lf 1335443) (lf 2039929) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 13422862408) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 119311441764553)) (node (node (lf 139273) (lf 3326211) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 11275477032) (lf 15906349229) (lf 15906349229)) (lf 8412670172896167501956) (lf 123710025195727)) (node (node (lf 31337759301653) (lf 3424565) (lf 31337759301653) (lf 31337759301653)) (node (lf 846777897163456660) (lf 138549740404776) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448837) (lf 1612349146651181126)) (node (node (lf 12819112095) (lf 3359079) (lf 12819112095) (lf 12819112095)) (node (lf 9150449853405433495704) (lf 136352864600136) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1744981) (lf 132507057823917))) (node (node (node (lf 581639) (lf 8389501021) (lf 581639) (lf 581639)) (node (lf 31338833174537) (lf 16107217008) (lf 31338833174537) (lf 31338833174537)) (lf 106115691421881) (lf 123709622395033)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 1786001) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 9371954918371161129118)) (node (node (lf 119307280507017) (lf 3277119) (lf 119307280507017) (lf 119307280507017)) (node (lf 104465954168982) (lf 139650057355316) (lf 104465954168982) (lf 104465954168982)) (lf 8707854109071898132676) (lf 16711999689)) (node (node (lf 123705863954585) (lf 3482023) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860085) (lf 126458199326806) (lf 68723570860085) (lf 68723570860085)) (lf 121510599237781) (lf 61030076833871))) (node (node (node (lf 630801) (lf 140203773386943) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 12214919222) (lf 58827831877675) (lf 58827831877675)) (lf 1597507) (lf 68725718556749)) (node (node (lf 99516339626131) (lf 3490073) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 17046839422) (lf 132504104607917) (lf 132504104607917)) (lf 13490512069) (lf 123709890961617)) (node (node (lf 120407060603027) (lf 3162443) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953542169) (lf 109963645616186) (lf 35737953542169) (lf 35737953542169)) (lf 14966972619) (lf 1117019166727536808)) (node (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (node (lf 139101174472877) (lf 128657893703776) (lf 139101174472877) (lf 139101174472877)) (lf 12617996333166656798742) (lf 131407411994831))) (node (node (node (lf 253969) (lf 8389533761) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 15301927012) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 139103053717709)) (node (node (lf 47832447049751) (lf 3227943) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834773) (lf 138548666662936) (lf 33538661834773) (lf 33538661834773)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 14832378013) (lf 3408215) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184567) (lf 123158187999296) (lf 136902151184567) (lf 136902151184567)) (lf 132505178595529) (lf 68727060930661)) (node (node (lf 6641602578041397330052) (lf 139269) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705567) (lf 131957099724906) (lf 69823216705567) (lf 69823216705567)) (lf 66526963769431) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 286725) (lf 16175194289) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 11274616837) (lf 1368103) (lf 1368103)) (node (lf 106115691405487) (lf 138554572243056) (lf 106115691405487) (lf 106115691405487)) (lf 53332287332425)) (node (node (lf 1302673) (lf 7584096321) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 16107044871) (lf 7315234853) (lf 7315234853)) (lf 117111747289283) (lf 9298167940976811278492)) (node (node (lf 100615582834835) (lf 3506473) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464596172608782356) (lf 105564391079976) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 1603340847750594628)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (node (lf 106115288703129) (lf 136352327729216) (lf 106115288703129) (lf 106115288703129)) (lf 132506252353737) (lf 68726792429613))) (node (node (node (lf 73733) (lf 2072811) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 1785861) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751483038) (lf 123709622509721)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (node (lf 7449485359) (lf 12482723857) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 123710025162911)) (node (node (lf 84628054252200188107210772) (lf 3408183) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 30239992635415) (lf 109963242962996) (lf 30239992635415) (lf 30239992635415)) (lf 7315628109) (lf 16040911047)) (node (node (lf 14966579351) (lf 3539303) (lf 14966579351) (lf 14966579351)) (node (lf 32439015923739) (lf 123159530176596) (lf 32439015923739) (lf 32439015923739)) (lf 51132995624981) (lf 9298240007368016167116))) (node (node (node (lf 1122313) (lf 16980484285) (lf 1122313) (lf 1122313)) (node (lf 10920688686960707141640) (lf 17046683653) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691323553) (lf 9150562459341049888920)) (node (node (lf 46730922074131) (lf 3293455) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416622121) (lf 15435874321) (lf 35737416622121) (lf 35737416622121)) (lf 8486466154191170060422) (lf 6510338129)) (node (node (lf 6789122479188201341064) (lf 3490115) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558581) (lf 117659958689846) (lf 35737953558581) (lf 35737953558581)) (lf 5302214727) (lf 16175112361)) (node (node (lf 123708011454617) (lf 3506547) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570810909) (lf 139652339056726) (lf 68723570810909) (lf 68723570810909)) (lf 120960776315028) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 8523849793) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218878664867) (lf 13422362631) (lf 96218878664867) (lf 96218878664867)) (lf 13356277955) (lf 123709890977997)) (node (node (lf 117110136348821) (lf 3277083) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 105563317338136) (lf 3959857203) (lf 3959857203)) (lf 14564270277) (lf 8302034753247350751392)) (node (node (lf 1946378261) (lf 3359055) (lf 1946378261) (lf 1946378261)) (node (lf 35737953443865) (lf 125356808634426) (lf 35737953443865) (lf 35737953443865)) (lf 8781650092566125297862) (lf 13355938164705535475754)) (node (node (lf 55528357437477) (lf 3473789) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697948) (lf 126459138850916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122060287959238) (lf 9372026984762366017742)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057660081) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 12214255621) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115691372703) (lf 139654889193596) (lf 106115691372703) (lf 106115691372703)) (lf 48933972287513)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 16912449543) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 53332690001999)) (node (node (lf 118209782161559) (lf 3309867) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 14631108648) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173398221003) (lf 1603340847750348836)) (node (node (lf 2080595991) (lf 3514795) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280857) (lf 117661166649416) (lf 136901614280857) (lf 136901614280857)) (lf 8855446076609772716176) (lf 132507057873101))) (node (node (node (lf 1122437) (lf 2089179) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 15301640197) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4362592305) (lf 123709622493385)) (node (node (lf 1543675923) (lf 3211529) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 13422362641) (lf 7449600047) (lf 7449600047)) (lf 98530627489893313900199942) (lf 140202699612375)) (node (node (lf 88520954929301) (lf 3522871) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437233557518980268054) (lf 123157382692916) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480331) (lf 16175128805)) (node (node (lf 53328528793625) (lf 3457387) (lf 53328528793625) (lf 53328528793625)) (node (lf 11584834533905444192282) (lf 131955623329876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51132995510293) (lf 1957999))) (node (node (node (lf 79791760605864921497911300) (lf 8523735135) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342766245) (lf 10200743943) (lf 11342766245) (lf 11342766245)) (lf 106115288670369) (lf 14967070923)) (node (node (lf 46731190542357) (lf 3227925) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 16107044881) (lf 106114751783085) (lf 106114751783085)) (lf 48933703852103) (lf 6510223393)) (node (node (lf 7969822190145161576584) (lf 3227975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953558569) (lf 126456051843126) (lf 35737953558569) (lf 35737953558569)) (lf 7449862223) (lf 16712081609)) (node (node (lf 2885984291) (lf 3408249) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187741) (lf 15705260138) (lf 106115557187741) (lf 106115557187741)) (lf 1761367) (lf 132507192090831))) (node (node (node (lf 1286277) (lf 8523751521) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 14362001415) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 139103053766869)) (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 14630977560) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 1013430876934635680)) (node (node (lf 6241361941) (lf 3375445) (lf 6241361941) (lf 6241361941)) (node (lf 94300641436780481776779288) (lf 136351925076026) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 53331750395977) (lf 62129722712165)) (node (node (lf 95119098552483) (lf 3441023) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738356244535) (lf 138553766936676) (lf 35738356244535) (lf 35738356244535)) (lf 122060220711062) (lf 9372022478413690945710)))) (node (node (node (node (lf 1204359) (lf 811059) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 12885426181) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 66526963769369)) (node (node (lf 1695919) (lf 3260675) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 10200743953) (lf 15906250925) (lf 15906250925)) (lf 8412634141899923931268) (lf 12913153249393488019486)) (node (node (lf 7895918115861830975622) (lf 3309873) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366442524820) (lf 128654135607336) (lf 103366442524820) (lf 103366442524820)) (lf 5167996997) (lf 129757741613220)) (node (node (lf 6375858207) (lf 3457381) (lf 6375858207) (lf 6375858207)) (node (lf 136901614182553) (lf 126457259802696) (lf 136901614182553) (lf 136901614182553)) (lf 5839151171) (lf 139104127639725))) (node (node (node (lf 73735) (lf 1794235) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 15704342533) (lf 1384489) (lf 1384489)) (lf 4362575905) (lf 119311307448473)) (node (node (lf 1812127763) (lf 3244301) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 14362001425) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 9371954918371161194702)) (node (node (lf 88520954929289) (lf 3440955) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (lf 14832738501) (lf 16712081639)) (node (node (lf 87046201075363972919820304) (lf 3342703) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 68723839311931) (lf 14631485526) (lf 68723839311931) (lf 68723839311931)) (lf 12544200348022960848916) (lf 62129856897103))) (node (node (node (lf 7379454313395251101828) (lf 17114718431) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416524453) (lf 12080021511) (lf 12416524453) (lf 12416524453)) (lf 869299194305052832) (lf 68725987057749)) (node (node (lf 83418980732527781374738436) (lf 3375385) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607919) (lf 16912449553) (lf 132504104607919) (lf 132504104607919)) (lf 12101460469257547055112) (lf 123710025179345)) (node (node (lf 10404224882845128286226) (lf 3457353) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279136297) (lf 138550679928886) (lf 66524279136297) (lf 66524279136297)) (lf 14966989007) (lf 1117024664420122824)) (node (node (lf 11476967587) (lf 3506553) (lf 11476967587) (lf 11476967587)) (node (lf 106115557138605) (lf 17047437438) (lf 106115557138605) (lf 106115557138605)) (lf 12617996333166656897094) (lf 132507192058031))) (node (node (node (lf 1679517) (lf 8389599329) (lf 1679517) (lf 1679517)) (node (lf 1053944579064422562) (lf 15033171975) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412161093) (lf 123709890928797)) (node (node (lf 47830836387863) (lf 3178789) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538930286643) (lf 128653061865496) (lf 33538930286643) (lf 33538930286643)) (lf 1486246156249423938) (lf 6778806307)) (node (node (lf 12684861595) (lf 3490133) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297269) (lf 116561118134336) (lf 136901614297269) (lf 136901614297269)) (lf 123709085573325) (lf 59930565189677)) (node (node (lf 99517413531813) (lf 1105925) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148511) (lf 136354877866086) (lf 34638576148511) (lf 34638576148511)) (lf 66526426882133) (lf 7584211025)))) (node (node (node (node (lf 1597587) (lf 206716306915384) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 14227767301) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 136903762043093)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 12080021521) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 140202833862875)) (node (node (lf 18143619768329) (lf 3473717) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 139649252048936) (lf 1499191) (lf 1499191)) (lf 6241787981) (lf 1612349146651181094)) (node (node (lf 14966595743) (lf 3408231) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (lf 51133264076883) (lf 139104396091597))) (node (node (node (lf 1122439) (lf 8389500989) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 16643981317) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421873) (lf 136904298930329)) (node (node (lf 10403111059) (lf 3162383) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 15033171985) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 9371954918370892693662)) (node (node (lf 88520954912905) (lf 3309887) (lf 88520954912905) (lf 88520954912905)) (node (lf 101167352037526) (lf 102266795671606) (lf 101167352037526) (lf 101167352037526)) (lf 1695823) (lf 16711999657)) (node (node (lf 123708011454623) (lf 3359091) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860077) (lf 128657222615126) (lf 68723570860077) (lf 68723570860077)) (lf 119311307415701) (lf 61030076833839))) (node (node (node (lf 237573) (lf 140203706269886) (lf 237573) (lf 237573)) (node (lf 58827831894059) (lf 12482723847) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 117110136283283) (lf 3522841) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607913) (lf 92369177608216) (lf 132504104607913) (lf 132504104607913)) (lf 14027399367) (lf 123709890961569)) (node (node (lf 120407194820755) (lf 3195211) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023605) (lf 116560715481146) (lf 66524816023605) (lf 66524816023605)) (lf 16040714443) (lf 1117024664419893416)) (node (node (lf 29139809902627) (lf 3375485) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472861) (lf 131956428636256) (lf 139101174472861) (lf 139101174472861)) (lf 122610110881991) (lf 131407411994799))) (node (node (node (lf 385041) (lf 8389402689) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 15435874311) (lf 3288703013) (lf 3288703013)) (lf 97926090784102505085681668) (lf 139103053717661)) (node (node (lf 84022336846697872777953286) (lf 3375401) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 139648178307096) (lf 29140480991253) (lf 29140480991253)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 12684861589) (lf 3424599) (lf 12684861589) (lf 12684861589)) (node (lf 101717107875993) (lf 125357211287616) (lf 101717107875993) (lf 101717107875993)) (lf 132506252353743) (lf 62129722662989)) (node (node (lf 8412490009117514285188) (lf 1187845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216672815) (lf 136355146301546) (lf 69823216672815) (lf 69823216672815)) (lf 53332287348761) (lf 16175194349))))) (node (node (node (node (node (lf 548869) (lf 132507191877809) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 11275378728) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115691405471) (lf 139654083887216) (lf 106115691405471) (lf 106115691405471)) (lf 66526963769429)) (node (node (lf 1433745) (lf 14167666970339222224960) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 16107233392) (lf 7315365933) (lf 7315365933)) (lf 125907840311491) (lf 9298154428528259072156)) (node (node (lf 118207768879251) (lf 3522857) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363446580124630417428) (lf 109962437656616) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 1603340847750594596)) (node (node (lf 2214846487) (lf 3277151) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184565) (lf 138551351017536) (lf 136902151184565) (lf 136902151184565)) (lf 8265082710607389065360) (lf 110016824881924623630434348))) (node (node (node (lf 172037) (lf 2072795) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 1785989) (lf 127005875298467) (lf 127005875298467)) (lf 9371806279240076607646) (lf 136903762043081)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 3154468903) (lf 12483436602) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 140202833862863)) (node (node (lf 84628054252196339615170568) (lf 3424567) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638307581975) (lf 116560312827956) (lf 34638307581975) (lf 34638307581975)) (lf 14027432139) (lf 16040911015)) (node (node (lf 14966841503) (lf 3359083) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455804051498) (lf 125358553464916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 46734814781461) (lf 9298240007368016167084))) (node (node (node (lf 40134926082057) (lf 16980353213) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 17046741118) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115557171377) (lf 9150593986187843141784)) (node (node (lf 46731190509587) (lf 3326223) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446953) (lf 15436226662) (lf 62126769446953) (lf 62126769446953)) (lf 8486466157489704943750) (lf 6510321745)) (node (node (lf 7969714099905612644488) (lf 3342661) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772813353) (lf 14631223350) (lf 31339772813353) (lf 31339772813353)) (lf 6375989323) (lf 16711983305)) (node (node (lf 7084274890716363292816) (lf 3539315) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 95509714830349899919622172) (lf 15034171488) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 118761551593620) (lf 110621361578709332567638062))) (node (node (node (lf 1286289) (lf 8523817073) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 13422878792) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 139103322218715)) (node (node (lf 6641530511650192507012) (lf 3178785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187619) (lf 109961363914776) (lf 3557187619) (lf 3557187619)) (lf 13490495625) (lf 1013431976714764448)) (node (node (lf 4093911069) (lf 3178833) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023593) (lf 126456320278586) (lf 66524816023593) (lf 66524816023593)) (lf 1712209) (lf 13355938164155175485482)) (node (node (lf 55528894308389) (lf 3359103) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401632412) (lf 128658162139236) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122060287959190) (lf 9372026984762366017710)))) (node (node (node (node (lf 1204357) (lf 16174948529) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 12214902838) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117047) (lf 66526426865689)) (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 16912539772) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 69825498701911)) (node (node (lf 118209782145171) (lf 3178801) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 123156577386536) (lf 101716973625493) (lf 101716973625493)) (lf 1053962173398212802) (lf 15906676933)) (node (node (lf 6375596059) (lf 3375461) (lf 6375596059) (lf 6375596059)) (node (lf 106115288604825) (lf 14631370824) (lf 106115288604825) (lf 106115288604825)) (lf 5839167571) (lf 132507057873069))) (node (node (node (lf 1220741) (lf 2089147) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 15301910628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4362592289) (lf 136904298930389)) (node (node (lf 1812111379) (lf 3227913) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 13422960712) (lf 11879702699) (lf 11879702699)) (lf 98531217821735768159698950) (lf 122610245099679)) (node (node (lf 84122774184073) (lf 3211577) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437260579666835849238) (lf 125356405981236) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 16711999717)) (node (node (lf 35736342732825) (lf 3342701) (lf 35736342732825) (lf 35736342732825)) (node (lf 855787295844155546) (lf 136353669906516) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200349672429731908) (lf 62129856929895))) (node (node (node (lf 110512261243017) (lf 8523735103) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653543) (lf 10201653272) (lf 11879653543) (lf 11879653543)) (lf 7121298999747529801888) (lf 14967070875)) (node (node (lf 46732801155093) (lf 3162391) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 16107315312) (lf 132503030849709) (lf 132503030849709)) (lf 44535120453641) (lf 123710025212121)) (node (node (lf 7969822190145161560200) (lf 3375433) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558553) (lf 128655075131446) (lf 35737953558553) (lf 35737953558553)) (lf 100949364644900102929465414) (lf 16712081577)) (node (node (lf 2886000675) (lf 3424633) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472891) (lf 16107913328) (lf 139101174472891) (lf 139101174472891)) (lf 52232775721031) (lf 132507192090799))) (node (node (node (lf 1417349) (lf 8523751489) (lf 1417349) (lf 1417349)) (node (lf 129205167055019) (lf 14362402902) (lf 129205167055019) (lf 129205167055019)) (lf 46734143692867) (lf 121510733455517)) (node (node (lf 30238247673875) (lf 3391779) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959840803) (lf 123155503644696) (lf 3959840803) (lf 3959840803)) (lf 58829174317131) (lf 6913040483)) (node (node (lf 6241624093) (lf 3391829) (lf 6241624093) (lf 6241624093)) (node (lf 106115288719541) (lf 138550948364346) (lf 106115288719541) (lf 106115288719541)) (lf 62128917192777) (lf 68727060930667)) (node (node (lf 99517145063587) (lf 3473791) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823350956091) (lf 139653278580836) (lf 69823350956091) (lf 69823350956091)) (lf 1777753) (lf 1974385)))) (node (node (node (node (lf 1335431) (lf 679987) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 12885991488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309471) (lf 66526426767385)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 8412670170696942895236) (lf 12913288357932668928030)) (node (node (lf 7896026205551422750854) (lf 3375413) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101167217803412) (lf 131952670539816) (lf 101167217803412) (lf 101167217803412)) (lf 6241755211) (lf 1892455)) (node (node (lf 10805829787) (lf 3506533) (lf 10805829787) (lf 10805829787)) (node (lf 7084382990303170461848) (lf 128656283091016) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5839151123) (lf 139104396091621))) (node (node (node (lf 188423) (lf 1144052859522465978) (lf 188423) (lf 188423)) (node (lf 31338833174565) (lf 15704563818) (lf 31338833174565) (lf 31338833174565)) (lf 4362477601) (lf 136903762026649)) (node (node (lf 82814444134824463330082835) (lf 3260685) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226795) (lf 14362484822) (lf 12819226795) (lf 12819226795)) (lf 127008023060679) (lf 8265145767599913156766)) (node (node (lf 101715631349911) (lf 3522875) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642742935) (lf 136351522422836) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325) (lf 16175128777)) (node (node (lf 106113677910173) (lf 3408241) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064504365) (lf 123159664394326) (lf 33539064504365) (lf 33539064504365)) (lf 12544200349672429617172) (lf 62129856897071))) (node (node (node (lf 237585) (lf 17114718399) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 12080701492) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194036617376) (lf 53332555767837)) (node (node (lf 99516071190675) (lf 3408153) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766697) (lf 16912621692) (lf 106114751766697) (lf 106114751766697)) (lf 12101460473106039095304) (lf 123710025179297)) (node (node (lf 1270031589472165906) (lf 3490121) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 66524279136281) (lf 139650191573046) (lf 66524279136281) (lf 66524279136281)) (lf 16040730831) (lf 1117024664420122792)) (node (node (lf 11476983971) (lf 3539321) (lf 11476983971) (lf 11476983971)) (node (lf 106115557138589) (lf 125359358771296) (lf 106115557138589) (lf 106115557138589)) (lf 12617996333166656897046) (lf 140203907735759))) (node (node (node (lf 1679533) (lf 8389599297) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 15033491552) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 139103322218701)) (node (node (lf 47832447000599) (lf 3195173) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638579237) (lf 131951596797976) (lf 31339638579237) (lf 31339638579237)) (lf 113813212455107) (lf 7181492323)) (node (node (lf 10805813397) (lf 3539285) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719529) (lf 117660629778496) (lf 106115288719529) (lf 106115288719529)) (lf 132505178595533) (lf 68726792478797)) (node (node (lf 125906229469349) (lf 1089543) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216705591) (lf 138553901154406) (lf 69823216705591) (lf 69823216705591)) (lf 48934106603545) (lf 7584210993)))) (node (node (node (node (lf 1597603) (lf 16711884985) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 14228168788) (lf 127005338443943) (lf 127005338443943)) (lf 7084410014100092207262) (lf 119311441764505)) (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 12080783412) (lf 1433647) (lf 1433647)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 31338296188951) (lf 3506485) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638441930775) (lf 100067638165556) (lf 34638441930775) (lf 34638441930775)) (lf 7315529805) (lf 1612345298024710182)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (node (lf 33539064487963) (lf 139651399532616) (lf 33539064487963) (lf 33539064487963)) (lf 48933972369477) (lf 139104396091565))) (node (node (node (lf 1237127) (lf 8389369917) (lf 1237127) (lf 1237127)) (node (lf 31338833158153) (lf 16644087928) (lf 31338833158153) (lf 31338833158153)) (lf 106115691421857) (lf 136903761928345)) (node (node (lf 84672462880915) (lf 3211535) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040583343) (lf 15033573472) (lf 16040583343) (lf 16040583343)) (lf 127008023109831) (lf 9371950412022486253726)) (node (node (lf 101715631349909) (lf 3350935) (lf 101715631349909) (lf 101715631349909)) (node (lf 855785096552431766) (lf 105565330604086) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465227) (lf 15503794345)) (node (node (lf 106113677893785) (lf 3391859) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860061) (lf 131955757547606) (lf 68723570860061) (lf 68723570860061)) (lf 121510330671253) (lf 69826438324303))) (node (node (node (lf 368645) (lf 8523849849) (lf 368645) (lf 368645)) (node (lf 58827831861283) (lf 12483354682) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 12839366271999003951132)) (node (node (lf 99516339658901) (lf 3162395) (lf 99516339658901) (lf 99516339658901)) (node (lf 7084346957107568115856) (lf 98966247473176) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14564270279) (lf 123709890896033)) (node (node (lf 837756402579759250) (lf 3244363) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638497305) (lf 117660227125306) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 1117024664285675688)) (node (node (lf 55528088969251) (lf 3391869) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905971885) (lf 136354475212896) (lf 139100905971885) (lf 139100905971885)) (lf 122610110881943) (lf 140203773485231))) (node (node (node (lf 647185) (lf 8121098337) (lf 647185) (lf 647185)) (node (lf 4094042157) (lf 15436144742) (lf 4094042157) (lf 4094042157)) (lf 112713432342723) (lf 9298167940976811344076)) (node (node (lf 84023517438318590189256710) (lf 3408169) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 98967321215016) (lf 31339638464533) (lf 31339638464533)) (lf 129206375243971) (lf 1876069)) (node (node (lf 14832345237) (lf 3473751) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297257) (lf 126456722931776) (lf 136901614297257) (lf 136901614297257)) (lf 123709085556937) (lf 62129722662957)) (node (node (lf 8412526037914533249156) (lf 1089553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216672799) (lf 138554169589866) (lf 69823216672799) (lf 69823216672799)) (lf 66526426882121) (lf 132507192107217))))) (node (node (node (node (node (lf 286739) (lf 16175177937) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 12080021509) (lf 56627600613411) (lf 56627600613411)) (node (lf 140200686117051) (lf 138555109113976) (lf 140200686117051) (lf 140200686117051)) (lf 53332287332377)) (node (node (lf 1695889) (lf 14167657960940944228416) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 16643981319) (lf 97318390292645) (lf 97318390292645)) (lf 125908377182403) (lf 9298167940976408625308)) (node (node (lf 100615985504407) (lf 3195179) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464594523139899412) (lf 116559507521576) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 981897982156300482) (lf 1603336999258325028)) (node (node (lf 4228128799) (lf 3318163) (lf 4228128799) (lf 4228128799)) (node (lf 101716973658265) (lf 139650862661696) (lf 101716973658265) (lf 101716973658265)) (lf 8855378520966094717072) (lf 132507057873125))) (node (node (node (lf 303109) (lf 2072763) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 15033171973) (lf 127005875364007) (lf 127005875364007)) (lf 1581121) (lf 119311441666201)) (node (node (lf 1712273) (lf 3383707) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 12885426193) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 140202833862815)) (node (node (lf 84628054252200188107210760) (lf 3473719) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11437260579666835947558) (lf 117659824472116) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13758980293) (lf 15503777959)) (node (node (lf 8191210140627843104918) (lf 3391851) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455804051482) (lf 126458065109076) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 51133264076821) (lf 8855504637150434525356))) (node (node (node (lf 79790579942186610048679940) (lf 139104060407996) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145800) (lf 1187847) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115557171361) (lf 9150593986187708924056)) (node (node (lf 46732801122323) (lf 3522835) (lf 46732801122323) (lf 46732801122323)) (node (lf 91880723694654925561987088) (lf 15704342545) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1646665) (lf 53332555735073)) (node (node (lf 7969822190145161576596) (lf 3162439) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772813337) (lf 123157516910646) (lf 31339772813337) (lf 31339772813337)) (lf 6375989319) (lf 16711983273)) (node (node (lf 8264866511433774596240) (lf 3252619) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557187765) (lf 15302606948) (lf 106115557187765) (lf 106115557187765)) (lf 120960574849172) (lf 132507192090855))) (node (node (node (lf 1417361) (lf 8523817057) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 14227767303) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 123709890977949)) (node (node (lf 7822122132367603810436) (lf 3211553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187603) (lf 116558433779736) (lf 3557187603) (lf 3557187603)) (lf 14564335817) (lf 1013431976714698912)) (node (node (lf 6241394717) (lf 3342673) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023577) (lf 128655343566906) (lf 66524816023577) (lf 66524816023577)) (lf 53331750412361) (lf 1071986469458493610)) (node (node (lf 55528894341157) (lf 3383707) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298010295745849426076) (lf 131956697071716) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 118761685827734) (lf 8855513644349823500462)))) (node (node (node (node (lf 1335429) (lf 1085498367919390896) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 12482723845) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117039) (lf 66526963769417)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 17046683655) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 118209782210711) (lf 3211569) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996881045) (lf 125355600674856) (lf 103915996881045) (lf 103915996881045)) (lf 1679437) (lf 15906676901)) (node (node (lf 4228112407) (lf 3391845) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184553) (lf 123158724870216) (lf 136902151184553) (lf 136902151184553)) (lf 5704933443) (lf 139104127639781))) (node (node (node (lf 1351813) (lf 1925339) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 15435874309) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738221944865) (lf 123709622493337)) (node (node (lf 3422724115) (lf 3178765) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 14227767313) (lf 11879702695) (lf 11879702695)) (lf 113812943986883) (lf 140202699579599)) (node (node (lf 101715094462613) (lf 3359035) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437260579116744491030) (lf 126455917625396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832771277) (lf 15504023753)) (node (node (lf 53328528777241) (lf 3285391) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548349) (lf 138552693194836) (lf 1548349) (lf 1548349)) (lf 12544200349672429731860) (lf 69826572574827))) (node (node (node (lf 6198790635083801870468) (lf 8523604031) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416524455) (lf 11274616839) (lf 12416524455) (lf 12416524455)) (lf 869299194305118384) (lf 999920078253801626)) (node (node (lf 46732801187861) (lf 3211543) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783081) (lf 16643981329) (lf 106114751783081) (lf 106114751783081)) (lf 48933166964745) (lf 123710025212113)) (node (node (lf 1269787) (lf 3408201) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 131953610063926) (lf 66524816023607) (lf 66524816023607)) (lf 14027448523) (lf 16174882985)) (node (node (lf 87650737709102135901454371) (lf 3449251) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399665309) (lf 16644784248) (lf 103916399665309) (lf 103916399665309)) (lf 52232641470487) (lf 140203907735783))) (node (node (node (lf 1679493) (lf 8523620417) (lf 1679493) (lf 1679493)) (node (lf 1053937981860438178) (lf 1785863) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 123709890928845)) (node (node (lf 47830433718291) (lf 3457315) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840787) (lf 125354526933016) (lf 3959840787) (lf 3959840787)) (lf 1486230763086635074) (lf 7181475939)) (node (node (lf 10805813403) (lf 3424597) (lf 10805813403) (lf 10805813403)) (node (lf 101717107974313) (lf 139650460008506) (lf 101717107974313) (lf 101717107974313)) (lf 101553901350691461298487312) (lf 68726792478821)) (node (node (lf 99517413499043) (lf 3211649) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823350956087) (lf 128658296356966) (lf 69823350956087) (lf 69823350956087)) (lf 53332287348821) (lf 7584211053)))) (node (node (node (node (lf 1597575) (lf 203416228479026) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 13422362629) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 123709622509781)) (node (node (lf 1187857) (lf 3293443) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 11274616849) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 123710025195735)) (node (node (lf 1253401) (lf 3391797) (lf 1253401) (lf 1253401)) (node (lf 103366241058964) (lf 136350717116456) (lf 103366241058964) (lf 103366241058964)) (lf 7315497035) (lf 61029808365607)) (node (node (lf 10805829783) (lf 3539301) (lf 10805829783) (lf 10805829783)) (node (lf 9150418326558640242840) (lf 131954818023496) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 12470386349580669698066) (lf 132507057823949))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 16107044869) (lf 22542605918217) (lf 22542605918217)) (lf 96716463925156082222497824) (lf 136904298930377)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 1785873) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 9371954918371161194654)) (node (node (lf 119307817394327) (lf 3277117) (lf 119307817394327) (lf 119307817394327)) (node (lf 104465954168998) (lf 138550545711156) (lf 104465954168998) (lf 104465954168998)) (lf 15906611405) (lf 16175128745)) (node (node (lf 106113677910169) (lf 3441009) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504349) (lf 125358687682646) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237829) (lf 69826438324327))) (node (node (node (lf 368657) (lf 17114587327) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 12214255623) (lf 1400875) (lf 1400875)) (lf 869298094524989600) (lf 68725987057693)) (node (node (lf 117108257235091) (lf 3473689) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833321) (lf 17046683665) (lf 132503030833321) (lf 132503030833321)) (lf 12101460473106039078920) (lf 123710025113761)) (node (node (lf 120407194837147) (lf 3539273) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953542185) (lf 105565599039546) (lf 35737953542185) (lf 35737953542185)) (lf 13893198023) (lf 1080990369708572840)) (node (node (lf 93469629776035) (lf 3187075) (lf 93469629776035) (lf 93469629776035)) (node (lf 139101174472885) (lf 126458870415456) (lf 139101174472885) (lf 139101174472885)) (lf 12617969311018801217558) (lf 140203907735727))) (node (node (node (lf 918828892453732484) (lf 8389533793) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703019) (lf 15301640199) (lf 3288703019) (lf 3288703019)) (lf 55531042054213) (lf 139103322218653)) (node (node (lf 47832446984211) (lf 3211559) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579221) (lf 136349643374616) (lf 31339638579221) (lf 31339638579221)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 12684894365) (lf 3359063) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719513) (lf 14631305280) (lf 106115288719513) (lf 106115288719513)) (lf 123709085573321) (lf 68726792478765)) (node (node (lf 125906229502117) (lf 1106053) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705583) (lf 139653412798566) (lf 69823216705583) (lf 69823216705583)) (lf 53332287348809) (lf 62129722499121)))) (node (node (node (node (lf 873787397950718084) (lf 16711876792) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 14362001413) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588751548590) (lf 123709622509769)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (node (lf 3288719399) (lf 12214255633) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 48930482233367) (lf 3522869) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339772698647) (lf 102266661453876) (lf 31339772698647) (lf 31339772698647)) (lf 6241755205) (lf 1612349146650951718)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (node (lf 33539064422427) (lf 117661971955796) (lf 33539064422427) (lf 33539064422427)) (lf 48933972369429) (lf 139104127590605))) (node (node (node (lf 1368199) (lf 1711436585126035516) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 16912449541) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691389105) (lf 8265118743802991411352)) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 15301640209) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7896134315035445444742) (lf 1843297)) (node (node (lf 119307817394325) (lf 3408193) (lf 119307817394325) (lf 119307817394325)) (node (lf 104465886920854) (lf 109963377180726) (lf 104465886920854) (lf 104465886920854)) (lf 5436465223) (lf 16712081637)) (node (node (lf 123705863938201) (lf 3424627) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311925) (lf 136353804124246) (lf 68723839311925) (lf 68723839311925)) (lf 120960776315076) (lf 69826438324271))) (node (node (node (lf 630789) (lf 8523849841) (lf 630789) (lf 630789)) (node (lf 10994520702001000833058) (lf 12885426183) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570601027) (lf 12839492374438441746460)) (node (node (lf 117108525703317) (lf 3195163) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855234388183685070992) (lf 100065759117336) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13490512009) (lf 123709622460577)) (node (node (lf 981871590655615122) (lf 3260747) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279119913) (lf 14631256122) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 1925227)) (node (node (lf 55528894275619) (lf 3416479) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905971869) (lf 138553498501216) (lf 139100905971869) (lf 139100905971869)) (lf 119311441649815) (lf 140203773452495))) (node (node (node (lf 385055) (lf 8121098305) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 15704342535) (lf 7315267629) (lf 7315267629)) (lf 117111478853827) (lf 8265136760400524181660)) (node (node (lf 84023517546408279781031942) (lf 3424553) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93089501971846011145191444) (lf 100066832859176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 129207314784459) (lf 59930162520133)) (node (node (lf 14832607389) (lf 3490135) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297241) (lf 128655746220096) (lf 136901614297241) (lf 136901614297241)) (lf 132505178579145) (lf 68727060930605)) (node (node (lf 8412526040113556504708) (lf 1187973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96114251527134608856825886) (lf 139653681234026) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 48934106505241) (lf 132507192107185))))))
set_option maxRecDepth 524288 in
private def p2461640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x283c0a988dd1116239417f8a1303660e041e3887d198e115a47bc32700bf017c490443385b6115a17fc8f710ea3302002c0eb023a047c00282ff01ea10ca664c3af08ad10ce5058a03040610cc51d837d067510ce5058a030406206c4e5889d122e009c0128cb30676281c1ba8432923f229448f4cc785b628da662ca271987219c4398a431983208451f4cbf87b201da17fc18b00b600044f882ff194132f64ef8917060932ce1b7833a85ff287c0028a03023e04740c580eb05fe28ec3a887470e9a1cec50b8a2b146e28bc3768cb91966289a65dc8a312e532e60148027004615b465bc4d7129e227465ac98f0e0d32ce3108cb18052009c0118707131e22744a784d30936179a657c707195b16c4654c993137225c264fc973193b262c48e4c97929e323e4ef896c98fb312c48d49638bca1a5c51148f790d2290a1cfc9e713c90bfe50f8a0300b627e400089f105fe0e7c517821119390e7e014802500461cc41cf87371456285c51b88f7103620444e589d1113a22844b689530b62134c26b8a1b093615b464785e692bf1c6447ccc73139123de01480270e0e153662e881a85ff0bfc2a68a2e91c7128c38c454d8052009c40d89cb13a22274450898f12a631fc50b87491456104e376870685ff0e7c50b8c7f1036254c4dc89d0842b209c51f400393f2000c4f88081042a22fc130c9c711f100161308203023e04740c580eb004e009401182ff01ea282c0028a3b1916281c209824911fa227448b833b06f210ce5098433061113ce17183048827282c101805b13f200044f8829f08263272214c8a7125d104e29d84130852283a209c413067d10a629d84f3142610bc2148c8b140e0b8c64b89e7195113ce4fd89f306f20cf420584090129001608f811d004e008c0028249082b24044508c94882727ec4f9841508260252002c29f05fe03d408f811d0316016c4fc800113e232740c58c9f086a001402fc8a71392206a002c29f0316017c02e805b13f2001400089631332055446e88df11c6222c447889511ca243446788f712be06cc1648c7d0f6613cc2a64c9f853e016c001800113e2327a17fc18b00b600044f882ff194132ae1bc881e994f0b040d48ca699530b040d4892f074a329e1d7842f1426252e1bc8456895b134c63d890285ff098408f811d03160c8c192820d041228bc256894b14761ce450b8a2f00b627e400089f105fe32760408c9d11790bfe16081a9004e009463f894d129e229c44e892f122e329c1d282ff141e281c6448a13078e0e1422b4ca7858206a40138025075e10bc5098457194b0e1464dc305140d252e0c5811d023e0824106894b095932564e8881a991b274c641c4d318f7228c4aa494b8412062c02d800119060e8e44588dd02a90e7e0148027004a326c25a89cb1922227450d896d131e16c440887071919098610182a504c2252c1068a0b031631ec1cf83a3023e04740758027004a008c12488fd12022274450891713a23252651c4a90ba6152c38c4ca181fe3274467494b84c2062c152805b000600044f8894b193f085447b8c9d911e237c0aa494b823e047407a84ad945e27e40148027004600144f882491202240c45088a313a2255464d8a1718fe134c04084ad117e271c4a54c9b8e72324a130c18b054a31ec1cf83a300b6000413081549933285c25284d2992f009c01289151392325617f8a071916324e40d8a3a992318642f34c8f8c2e289a646c72f1455321e30f86a10dd1321640d8c8198b6245a63fc029004631fa484c3d708ad0986152820301d601744fc800313e2237446f88e31116223c44a88bd119e23dc484808104c232045038c8714163214645c3730675321e48688e5041a28bc6428c8719130b143998a36990f0b040d4805d00b627e450981b305920e1443b845707ae28fa642ca3b19072434472805d00b627e421a81b310fa0b22640c11f023a00a4013802500460bfc48a8917114e22744cc894f139631f41068a2f103628ec39c8a1718ff134c29f84d698fb000c00089f101fe085425486f50f721c6263dc05d00b6000c000815304be238c4d7890898f30b8c1dc830098ef0b841a2820d060a1c7463ac91518e7279c4cc4c7188ee1c1a637c6ed0e0931b631d881e98d7036c2e14c69891e16ec18b83d518cf0f4c03b4c658c361792631c6ef0ed61d8a630c6ef0ede1d824d2c9e71349317e4cc89e711f531764c78c5b93be272a62cc0f901ee314262bc3270e3631564938c539372267a628c20f0422307e60f800a989f07643894c4d88e21c0a625c8a1132531260f28b0c988f03d41944c45841a0c9a61fcc3f12ed310e2f685e31819310644e8917060530fe453896a83f31c4c3a381f8987b002c0f38c2a987722f461cc063186f223c4584c358f5a1c6a619c889001530c60638c2f819e30b60058c2b80c622244eb88ae9853002c4b289d71111309e4f389209847308c45d4c2592b2308e4eb89648f27229c25289990e311e463c9879100ed308625a85e2983f020444689d91179307645e80809837227c4f04c199376279c4e44c178216179a345c0e10b8915a607083148a9b12a434585690a9930561ad8b3c9827304c5da860f1715304e2fc85fd171d30466078b3d06b62c72607c349069e2c82606cc0d181e2e7c2fc8ba2981f18142f98bb4981b2eb45df85ef17b9) (q (ReplayFast.packedGroup 6 0x94648881f093612d43a88745070a28bc5018a2b140e1bb463b49f993be245a18fc00501d600940118cb7063e0c8c67d812911aa235c46c889d1142228c48b895313a6342c5218c930052008c6448a1713f2134c513849b0d4218842f449f98052008c4fc84d70ada28da685cd0b1925344634b85e49a1732943108a2710d627e451b4ca5804e0094652881e99f733ec52183a3023e28ea67dccfb1476183430a8a1b142e324425a8a2f041a280c432874f146d33ee2f68cf51436182c6448a1699eb00a4013802518ca1a2440f8385071e27e45038a03146e0834517872d14560c1448a891b114e22844f2899310a21fbc3854cdb8bda33ec2f68cd10bce289c25a8cf4996f001401480270046336c685834106a20d545018a3b103e1cec3a887470e9a18845178a17145628dc513856d0dda32da687c94f1a1b277c4c74d0b80520094011812911a62354453889d124225b4193881505d216c45078a1b1a1628ec686882d1485343601180250252234c4538921064e0ba410aca0f10ba0852685c61b1a0d336e07585ed0242341c51d860d0c26185450d8a27142e336c1d18a4299b717b46838a3b13f6008442e8865147e28dc66d86710b06281c37585bf07ae070424488471a131e7403b4d07804e008c40f8385071e281c50182e1048a0c9c61388fa9a0b274c680c98b11b1017650f80eb00ba340450f4cfb9436181c3058a27142e1a8467d4d018bda34045218d031436181c6678a269a070e8c51d8cd1144e184450b874b110628da680cd0110d228ea680c5ed19ff33fc50d860b142e21b43a58a3699ff27cc63285e70aba33f6431886d10de28fc51b8a270e961ccc33884c108c616fa67dc4b50bd11c863db872099f312242df4cf58c22285a08fcc89142e1844305811e99131ce464449cd913e273246ec9d711b9326e4368a3693f31ccc3a689f9145d3226517875113f3083450143a38c1a184c08fca1b19a2289a02eca0b069a0014012802300ba04a208ec8251445017646988a7124203ac02e811d1042290c1f7832705d232e202ec0eb0646017408eca3f10ea218c43d8a3b14863354513405d9042290c4348a3b00ba18844378a2680bb235c450890111aa227448b8027004a207c02e8a030712326a02ec027004608341248c89145d00160c580eb023a001402e80f5023e284c50581a90746289c4fc840d081210045218a0f10ce28ec67a8861147d33760148027004633cc40f8a1b0c62091450b8a0309a6129466e4cf78ef231ba67ac027004a331450382e3060a009c0118917113a23f4122886b14061d3451b4cc586f227ec01083d719160c4422b81d104960a3c16f873f03f527e65098a0b198a28ec126c379067108fe126823e886b1ccc11543a380b627e400086bf03660e8c472423f847e280a08fc1b1144e017407a8a0b000a047c08e80eb004e009417f8a3b086a28fc6788a0719ea0efc1844cf5804e008c48b891d113a228c47e897319e6286c316881f06fa054a679c029004a23da21ac0eb004e009421a8cf1140e0c141718cb899e300a401380250046322c1b9881f0c5a18dc50d8a170b1a16c44b6889d11fa253c1228cef89a6280c252821f145d33b63ea8ccd8af6203a661c48f00ed32e64138a0e886b00a4012891d114625cc21a8a0306fa207c3168a1b11ef16342d84435922e227447e8027004610d411f48cd86e60ce23d0c91b048a10b6450890087f7205c48a89e713750a1e24185be81ff1e8403b405d91ee062c02d800113e210b407f8ca114260fa4002811f023a06a40c5814f004e0094011832100ba28bc6738a4307ea283c1438a07060a245c44e88fd0e76054e1228a0280bb284c1f481a9029e017402d89f9004e0094011800119ce290c1fa83fb141e054c46e888b11ca24340d988cd14060a1c5038305122e227447e823f10d60b22143c385078e11341d6831110620a1c15688df83a609ba466ca1303520e3c22a82db146e1d443a38a1714561bb465c40ff943e03ac0d88a2701fe335452140ff8316016c00089f107da0fbc0a980ff11be2764467442d91ee001408f811d0316016c4fc800113e228ec2168ccd01fe233444588e5198606ca666ca3b199a28ec50983e90352339c52183f510ca21745078a37147e0f34675c2db08a533a616d845499cf20ac5114cb193be277247bca1f11ee28ec002811f023a062c075805b000227c46588ca099cb0df466f4ce386f227cc0108c8b19a60ae4115801903a20c4418a83d501ce338630d881e99bf087c19d4cb19962280c66f8a2f19c20c9c4098029004e008c12288fd113a263c383872d145533860138023199724844538cca99bf00a401380250046091447d88fd114e2274490899912da0c9c40988150e3a16c424d8a1b0c36179a658ccb119bb1cec5174cdb804e00941708305064e336661389149963336451381b114260e3c658881305c20ba45038a0f078e0c440fa87510e9a28ac50b8cb9146d32c666c8a27005200941938cb11242186c4538a1b12d61b242da4cd98c4232c266bc89d133532c63a88747142e28ac3768cb099ab188466748f7800a047c08e818b00b600044f888f71941334e1b6833899a3185c667c6a10bc923de47b8ccd9406009c0118415882a0912665c8fb0489331e35685ea91ef06a402d89f9000223dc17082e9140e) (ReplayFast.packedGroup 6 0x13ce25680f5141603ac08f80f3000601745098379004600946898a0f064204a40d48117004e334c64587f7081a102410188a7148633144cc8d1f147e280c1228903114625541cecc99145e1ccc42f8a368643009c01288d511ae227445089171202254c67784f3140d01760138025064206c4513862d143632f45038cf312e6228c48e8309077e0172190c025004604a446b88a11202254c6778a0706421b2402ec3b10739000e50580030f2e06c402e8a26885f247c184405d835208545038029004e0094011881f00ba0df450b8a03085e092447e8903113a228c48b896d12aa0c2426b83bf0aca28fc37586510ce216d450d442f804e009421782c5061228dc48d87330e7e22845178a2b132632ca001ca0b00061e5e6558a128007008c012812911ae22844a98901141600a4013881f00ba0df450b8a0318fe134c12282490586129400146c9877e0c82256ca1f023e03ac25687970c4a285c3108a270052008c3648a0706ba280c39d88a48d93241450987970c4a285c30d8a1b0c42289c08b8029004a008c36485b512da22744a784d70ada28dc3a687331406338c1a88a0a920b1e5c3128a170c42289c0148023069a0d8c5058a0319ca2296517874d0e8e28dc515856d1966343c26b47978682207a256ca1f023e12b43108a270c36286c3128a170052009401187970d921b2c2da896d113a253c26b479780520094011812911aa22744b685b50d93194c08ec11d147d12b650f811f01d600a4013802500461e5c5098cb71956281c50582e1114a290c3648325095a286c1828917123a227445188d511fa253c4b981291a16258c2da8a17144e1b1e36384d6895b32ac5058029004e008c64985e7103e285c24d838f140612b412248a594461aac2f246c9996e281c6558a0b05c200a401280231a0e33d46528a1b122e247444e88a311aa25cc09489630b6a1b24513479781d6047c50f8797143600a40128023114a290c6678a27036204a444188d511ae28dc44e88a112da254c2da874b0d8a135c50b48a590de258c5134797804a008c63285e70aba229445088d7025206c45138cd10f2e290a452c5e7093600a4011890112a6134c50b805d1a163224505479793e633f21d1c4630981054e1708304823f328450f811f02a628ea17fc79700ed054e07583a31486184c5138615142e183450d85ed1922217451f867109b216fa090c8a51209047e50f81210bda047c5098cb7140e32ac50582e105fe0c940a988fd113a245c65242ff8bda03ac0908cb7140e0b8467d8d06823f287c09080eb023e282c17f89f114850bfe66d82fe93e321b451b873305fd23fe4e788fe85ff0bfc51385ed042a045c4f9802100ba285c3058a1b18ca179c34f84c10036118c2e285bf0ce6039217fc5ed0c2227c208fca1f0bda03ac67f8a43023e336c6818a2f1436181c3058a27142e1a843a587450ea217a451b8a2b1406126c37682fe99ff17b40758cfe85ff009c01182c5048608fe62f871c800b32b46384001800a03ac00080f51416328411f82ff147532ce014802708250bfe17f8a131a460d041b483611406281c6698cb3081a290c42e8a3f07ae092c1884d238046009409488d91146345e4e9881a9a131e6c6844cb9881a334a1ceccb9147d08fe00080f51416001465080eb047e0d041ce8a431a42284c2068cc1119a0cf44538a0713320d7468b8a029a4300a4011835906c6281c5018c8b043e28bc3a88a171a2e1294641cc831341346660d896e873b03ac002800101ea282c650823f0682045c1ce8a131982229c4cc8d19140e0d745018d1f8e761d443a68747145e285c51b8a2b094a1ec468ec6ed0e31346607580211916233410a84091a2e3464517872d0e66089451b886b10be289c51f8cc507ae1b6c18888471a370a5c0fd4d1993e6008438a822b00320744188831507ae0f5451f80e710c218b45134d178406087c3a88747145e285c5158d15894a33c6376871c99830d0408b894d0fee281c1ae8c9b14051fde4c6894d11f600a401380231916233410a82030812326c5018243193228bc39c872d0e66285c5158a3709ae1fdc3854c9993e600a401180210e2a08ac00c81d106220c541ea80e70c62326264dc02900461cec3a88c99145d0e761b18a030e9a326a11fc027004a008c09488d7114224044a98cef140e0c841d7839d148633045098379081a113c19e82c1040608fa1cec023004a04a446b88a11202254c6778a070642235444e8917004e33c450983791a26283c1ce83049a27100419c4cef8052009c0118c8b0406342c1228cef142d33064168a0f07663302678c86310de28fc5138827141e32f450383b1064132f6645820319e1328607a8a0b0bda18042ff8121147627c650b805d8052009c011881f06fa0de43a587390e8a280c5098a37145e28ac16286ed04921c1c02dcd0d11f900060c5805b000227c402e831b19410c860138025004604a418489f911a90c7e15c8094842b0dcc40f405d943e0014505805d14260c7c18e8325064232f451d821519cf339c521421587ea085265eca130052009c0128023197a04a446b88a11202254c6858245142e280c26b838f0e9a207c51b86210ada289a65eca13004e00942f68cb7140e054c65e88fc82a717b40138023103e0e3c0a94d0b804e008c3a88152996f0e1440f4c93804e))) (q (ReplayFast.packedGroup 6 0x2af45588d610b1a1bbc52389fb012e1dbc3818d2308e22ab431c8a951a7216bc32d8063115e22c4445888f1112239c00580ef0baa048c0c48875036505065688ab10b1a172c0ec85ed0d7e19040a085af017e0c541c18d3682831bbc2c685ed148e27ec04b86530caa2b5403188af111622240a08d51062211c41e8800b154a355e1778816828305041b883171aae2a826a0cab501522b444c78ac90dde35045588d4915aa1dbc6918aad0c3e34926a0cab515a2185c55e886710e635026b5c65108d6171a6b4c20d0e39359e4338d3e9acb163c2c88c2c9ac70f5c69b4d618dde1dc423c87029abb346c37340a9931e2b2437780a91ab9357e49089e711a535763818d5b8ed21dbc3b58ad51ab335645664d518b1a16c4681c0bf062902a667e8a9903ca2a740ee81e3137a25b40ec8ac90dde17b452389fb012e01944ff8d4b156a340c55686310c6e18f45588abd152a11e4238858d1a7216bc32a8063115e222c444800b0152039c18a837315420bac40b4d39948e27ec04b80c3019630b2681cd4b0e0233f454c81e5153a07740f189dd137a076423b847508de2ac46a88acd103a18b455e8ab50dfa01a40338d391a062ae441287a89a731bf456486ef00d2019c69c87a910860c42681ca4713f6025c2ca800b1112222c45780631a06356456a4d03814a028c32b883f10f6340a69cc62d157a18d40418a49062a036c0898d5915aa205c43d886115522b641ce8cb91a71356605380a5010e021440788210e661faa6a8c4771aa22ac26abc3d1154a355617488169aa721dc56a4d518c5a353e55e8ab90fda20ac6534d3d91062aa267eccfd158a34f46a6c73b15a1352e312861b155a11dc5584d49904a2ae269eccfd1a7a2b126a3c5d7099204926a2c9d9111930ee61d80809a7b350c39b8acc99fb263c56486ef19fa2b343b587031a7a2b446a1c87110ca350656a8d3f90422b6269ecacd0ea22ab423b8ab10c5a2af443b8ca71a77208456a476585c20ca228bc7650ec6145c2774cfd8e2a2b2405380a5010e021467e87690ede203c56a88210fd5341e05280a306b60d246838aa89a732a841748aa49a6b032418148f7819a23da67ec98f03b22b2437780a501461c0c3a78aad08ee2ac43a68ad11a6a0d0469c8cfd153a0d841ad8a95155218bc22a8abd081a219c56c4cfd8682029405183150622038454a8367155211541eb840d19fa2b5269cc34115420d241aa8a9d0ad22a5269acac90dde07643a68ad10dfa17b405380a5014201a4033881b1392229c4cc8d3504aa080c69c871a9a6b17b456486ef0e9e2ab423b8ab10e9a2b4440d89d3114623644e488a71332248423786fd014e029403480671a6a34e63d587b7101e2b6441087a89a6b17b438c871b094a13242518ab50c2e187455e8a951a6a2a841ba8d3791022aa269acd37024e34d40d88a9d07022aa269bca4713f6025c07680f118a134d61708a4713f6025c1948127024a061c0608c508d571aac55c4d33915e018a698c6890dcd34be0f28c709a5b1a244284d2b90e62b42694c8771599349e2c680cd0b5d34964398abc9a4711dc3814d21995a1c0a68fc6e70d362ae2619c88b1865346e34b8ab89a1712942e94d0799ea2a82681c3af08ae2aa267fc9d3197616ba67ec85d15b133ee5508ad919eb103422a4cef819a0c0a673c81b0682115a672c4770e0632a42d64ce398fa1c124acc9d712b10f8e2328527092d0f861f1807107c10cce0e883330629332618283070682332265fc3db197d33761ba833699b7070433b86e4999f055c3274cc58a661242660cbd50c422eda65eccbd171e18845c54cbd8c4a18dc5da4cb58a66125a659c0a3014e2ad455e86210dd1329e566886b15b132961ae8ca1808a04a264dc2e105c62cec4168b549933065c0d08452992721dc4358c0710423022648c38d0386052a644c6390dd1320e1eb831298b7316c40d4c7f8d3e1b82219c1c30865317e070862f028d283e4dc895294171a7c25985e8940f126c3944a03991e272a4f9c9730e12228c4ca49f199061c624f2cc8f0b6926164c687b1114e279442848958e8a1ce444a497b914e266438e496393ce26324aac9cf12f524e662f8244925f0834122491793ce25da482c38b103d240e1c588c58c52207a452cc731319226e399873f112b28bc6598a2a8fef23044d789388f2f159437346c9894a1c62000c00119cd1a4e1c08ce8895b160c6434001800212b451d44f3870210ca256c85d02390e761e383108643020444d88c4823f230444a89850d250006256811f00020c84503835d140600a40138c9b0e761d1c4a78a2f145622743768cb4864303ac25680f5141600041a0811f1a42284c66088a7103e266408b8021119a322c204840d1486347c1908a27073a28fc1eb8cc506221b6c0e888470e1e346a1cec0eb095a03d450580010682047c6908a131982229c40f81170642289c3168a1b133223342068a431a3e10246458cf312da22744a7839c864323342068a43081610244fd86bf10c228fc1eb8cc5062605d40e3405d87720e9a001c99913ce2532000c023004a047c07584ad01ea282c00080f30006017450983791a26283c190812909e6281c1bc8d13141e0b8c013802500460c1448a8917123a229c44e88a3125e23f44a7897319ba326c1018a03067a09241f48ca7074d) (q (ReplayFast.packedGroup 6 0x32a42da411b8c42046c55a46cd882e1da4564876f15aa1dac5668821022e029c0528087010a01a403289ff101e211c3f588250b721cd439987230cfe039c32186cd016e17aa20bcac9082e2b4442c876f15aa227c1eb8aa910d234fa44fc41715a20ebc05f80a90bda2a741b08c85061122764e5881a90b3105c56883af017e02a456486ef0bda216454e836119c60c22445c867157921661d78ac90dde0c2c382898f1322227444f89cb13c2222c42c8ad50ca220fa445c3d715520d9c40d45699a4611dc6564417817e02a456486ef0bda105c55a86210c36352c55e8ab10ad21c244c988a112e216d432989768ad3356c56444179592105c2b487690ed635622b4c0bf01522b24377856902362af22b4c117082e02a456486ef0e0a263445389990ad22ab44458ac50e662084653488b894a1c643db8d3e8ad320740428a4900ca27fc31887510e961ce40738a99159a2b1400c80b70f5a1c6c115820d06762a8221bc4a5086b1edc38c4417817e02a456486ef15aa1dbc08d8abd10c208ee56c814190562ae208dc5ed0c6e18b45568ab10b1a11dc656870881532b2437781d90152227446a88fd127e266c0a08ad111b22aa44a9888b1532079454e811b062a0c4405f83af07a2339c56a8ab50ede08ec54a8363120203ac07a8aa10672105c4318ad8847717b431a863b0c7a2ac455e8aad0b1a11dc32985b11a3220fa08dc6ef03b2222c54c81e5153a2aa42f680a7014a2a9460d80bf19ce2ad408d8a950c6a18f40988ab1155a163423b85b112d625c445388a11376264c6aa870315421da43b58c8b159a080c40787ab0e4a15a208dcaa91532306c05f8ce7156a07642f68085149201944ff811706c6240407580f506222a841d78c8b0672080c1f4823b0362046c55e82470c5a0b140738acd003210d211dc363025208ec21b4ce78bda18843128629157a2ab454a81b1008a0d8c0944c1b83b20c524a9c141103a2b42480c5ed024a048c02281b1155a18dc55e48d982822b4446c838f070a2a640f28a9c91b32b240ec86ef015222744cd814115a2222c54c81e5153a0e7455289230dfa0294051806900ce115c22a83d715aa1ea446c8733159a0fa448089531542103442f8ad892a70ba41938351152a21dc31d8abc92030fa411a885f10ee2b6455e840d0c4218ec5508ab5152a03d4174832891b305045688a99015222744cd8ac90dde029c0528087010a2b1446c8acd101e1eac3f5871b081a083455048d98dfa1fb43ab88bd8c6e228e43b8abc91170294050825504061d3439d8acd186a2b12440c83f18362642161c373062105062f680a9113a266c4e581411552076456486ef014a02841618ac510360d041b3836511022a5454c8abd04aa188c31c8203156a2ab41a7c4a50e390b0e40d8341069e0d945508a99014a028410f825482830764564814105862a64377888b0682206a446c3e907ea114c1e68aa49117029405180a104aa080c40d845707ae2a741a48d0715422b6410f8ac511131edc38d42c3814a028c0f28a9d07ae339a0d6c36d08ad05060ec8ac90dde1bf4034806715aa1ea40a08a99014e0294050881b068221c412a8acd04061cdc4078ac50f561c6a0a0c0a50146206c1a0835310ba33ea054cac90dde263c4ee8cfd1532079454e8141058606b41d7830b01522aa41eb8ad50ede1c0c6b5883e815302a45688141014e028c43a8ad510d2220456c8abd0ce2347a2b4c71b158906b667e8a990282079454e81d9035a2a540708316835b33f454c81e5153a076418b80a915a217b46a08cfd15320b0c1a0881b13a6228c46c89d11142254c4e488a7124205040f28a9d03ba078c4c78ac90dde291c4fd8097017e15a407a80ef15420db4554888d025206c40d68abd0c562ab4447800b1112222c45780630ee222c623a8702911f11bc24e84d2911b33f454c81e5153a0b0c6a080a915a205042f6834110362724453892113a6228c46c80bf0ad203d4550836d15520114556862b0c83220455e4569868217b405280a3024a048c0228237155a18ac55e81b115520db4550832d07d2114a161ccfd1532079454e81d9062205046a080a915a233f454c89dd137a2b241d78d3705862b543b7883e858717b40ec81e5153a172c2b48a9506d2206c4e988a311b227444508953120207743778a4713f6025c0418a4907ae0f445548aa51162358c55e862b155a011418a80bf01b604a40928113030a03d45508641093a1284005888d0676223c10188bd048e0b0c0404641808a17b426984d50a3219026a8c0f507d60ca269bccfd1532079454e8d410b9602a4568865110b234dc6b18abc9a6f029c051808701061b9c4108c2b904a1af2458c5951aad216637e80a7014a028c034806715aa1ea4439887510ba21c455e8aa915b22b34373845510b2203a320c36903ca2a740ee81e30bda291c4fd809707ae358c5548abd0c562ab4022846f0252002c0d68c2a828302a45688d4119fa2a640f28a9d03ba078c4de898f12da076456485ed156216346b08141157a34dc6a88315062211dc05f8aad0b5e18e454a83690c822b541eb88b1155134de564896d137a33f454c81e303ba079454e80a91a82263c5688ab11ac205041a0864112ef352456a48b18ca2029c0518ab910d21b9c34d8ad88c8317b440d89d3114623644e488a712ee) (ReplayFast.packedGroup 6 0x372e415883316dd37265e9882d16bd33963768ce49b8f0d2c17483eb064d26f64de88169b8b083462bc6f518ad27c602289f09b87343c2694dc1841a267c38c431f807e0c7a6dfc477171936f601680310b8936ee53880949b730b8c1708b3a9b6f186c2e14db383ca36944b14db18dda1bbc5f74dab80b6091245dc9d71175369663e83008a1311942844d678e3222943814d07902e341c2e94d39805a00c42e34d259572359c69c8ad50efe349269cc77f1b4a2b42468c08101f623044d788d0992f0b8c1804a498b5a277665487068eff2ae4412877e933f3154193499388ee134464b85ac8eff2ae456a877f0cc236ac55e496d8772228e4f0883e8eff2b540a088a3158a2ae411f80a701460194034865115621a1c2c686e90bda18ec31b8a95155a12944c98ac11b622b344cf8a490e321bdc37c877f13be25e42eb885f1b662b623bfc0a5014625b44ee85ad0b5e21e423980cd1a722aa454e877f070a115c6dac3af107d36ce07a8aa119ce21e45544a498f5a20bc564499f8b1a0214524899b133e277c4dc896d12fa16bc2eb80bf019a03ac07a8a9d1542322c1b983150e8e07c41154db1958a163425289931b5f1cfc560499388ee16b44b6897113be26e44a7899309a6366c0228acd19671d3454c48a3957220bc451496f939e25ba451c141157219445648cb30e5a1ccc39c8ac1159a2ab4377876b114619943358abd156217dc2c68ce4914708fc05380a315aa1ba44514cb3996605024c8c9cf132136b64308ad499671cb421b8ac082832ae4412814115a22ae411f8ad5196636ae4308d6790562b62615c6ed1acd25464e789508283050456c8da5185536a637a87b71a35369e18b8a9c9b4b050456c8ab90cca222a495c9411255368e4398ad49b4307d412a4d9f8f5a1c626cec37508ad366e37687791a45366623b85b49b2f0b840f283049b2b174c38c8d9398a625f264ec0a7014a1eac3db880f0f122b22446c74d1939105e05280a307d2223420b8454911b0294051888c993b33f438d497392e632741814c5b98b625b26c8c76b1b19363e68c8328921302940518385121136363778704864b0c9438f48bf917e02026c5c4a50bad36263e78d87881a216a6c2c7ab101d35f605180a1071618d46c04d7783b21c12673c0a5014610341bc84548d6b2b243e4880e8d571f3c3e48ac50dea2b2211fc6ab047e021c0418ce710561ad2673cce71ae3198455c46ab847e339c04380830d76198435e423f99ce1aac56c8d7715aa35f4550886110ba217c4318abd15a22b34554862d0e9a1ccc3a58cb7103e1cfc54c8ac5155a2a741a083911582083437681e5152a35c402285e7048a126c11f4d838dda35a26c0c0e1029935f63558ad91aee2b546928ce70c3635f440f4d7f88022a926bec6ab15b235dc56a837910c62aa26bdc121049135e605180a102160dfc0a54d7799ce021c041866b0ce21ae26bac7ad1ae71bd438c4d718106292403489ff0222006c05b84930b8935be17083009ad702fc6b54d6d81b60c5a6b5c46b0b89258e0f28c6e9243258c4904ce780d2019467386490cfd359e0f287069ac71da43814d5b98e625aa6acc0cd0609346e106871a99cf346c6734cd7841a205c38d8cd71379355e4f58925939e24926aac9eb133b273c4ce4d4b83ca0c0463e8c709a830fa44284d3782160ddc0a54cff8c1a033467f881a9a4b21745684d1f90fa2b3268cc97f131624a2683c97913be26f267ec20d153133ee4418acc987f163425284770ba630fc2d64ce7810e020c03480650c921a1441086bc9857217456a4c1b83ca0c224ccc2c5048d25de24d84e8927f20b455248bd86d2206a453c0f50ba9228649f83028d9b029c05287c90f12203a21bc0a915921bbc45e8ad911422af44358acd0e961b345568705114a10da450c8a7117a172c0548ac90dde17b405380a3010e020c31b862d155a2ac42c6847718e2264c45089710b5a194461586e6914f22f456c8ac901521bbc56a876f0e0a2634453899912ee217c56649f38ca21b9a45ec0a915921bbc4108ad50ede1c144c688a7133225dc56689f3117a2ab24f9cac90dde02a44108ad50ede1c144c988a112e217b405380a313e62ac42c684770b5a19443298d1f1579306634d86e693e72b2437780a915aa1dbc382898d114e26644bb8acd0c5a228a4bbc74b12ee2ab24a9c58d0b5924fe48b89148d9b029c0528087010a1da439987eb101d105e1bc8aa0823702a456486ef0bda02fc20b8a950d9a2ac408d86290c7a24fa08dcac90152105c54a86cd156202fc37785ed02362af43118639127f2ad4556858d08ee001208dcad1159202a420b8a95017e046c42ccd6715a91b3605f811b15aa18d43178ad11ace2af208dc6ef0ede046c55886350c5e3494568411b8bda046c5688873157a188c31c8ab5155a16342b4411b8bda046c42c863d157a2ad4556865308ee27cc4c74417817e02a456486ef0bda105c3668d49127e2b4408d89531579263e2c685ae90b3046c55e85ed0c36352c55887090ca621624bbc06900ce1bf43d48ac90dde029c052880f0e661eac3648ac492a72b5405280a310f62aa440e8456927f2b5456486ef014a028c43a8aa90e0a115c4c7834118b522be03184ef12b222ba480cc5d0e09236640b8c19103510de39984371589227e112872890b3)))) (q (q (ReplayFast.packedGroup 6 0x6a42294e4b8f5e2f32724c10b0671391e1da81e1060139165b88379167d390e2b284d09c8339045d185f1171d39062f785f7171138fe2528d949c7b0fd46224e3b87ea0ca271cc823172938de1fc83f7187538d640f837906fe2b8a719c6351c630dfc40f4e2f81d60ce2716c6351c4538ae4118bfe9c5315b426a4dbb957236ea713c92b064d389617189409c470e4440f4e2188f216b270fce1f06ca0d6c57e4e1f96060d7c5904e1d9c3a0d4c1af8b1c9c3b2bf41a48afe93ef0ec44fb4e1b97a62f143468bb29c330ba41934e1781c60f541894e1581ea1762709ce1315fe0da456f4e1386aa0d4c56d4e11969a1dbc5a44e0f86d201141244e0d8336071a69cc2ff00ee123c3894683856e0aec0eb422384461ca2037c06f00d61a0c69c4e0b808200f42f3450d8ab21432261c55d0985222637a88889b070fb41fa8b3c95232a4461fcbff0ede2fb2548cbff150a2fb208dc11b15812a366d88a898ede1c0a542c6ef0e0529b65368bf90ede2f9a540c56d008a135253ecbed16362fdc6c18b548d6f00bc01683148d671adc04886b294f3068c0894a7594ea29e4307861515d929e65c7861315c929d65ee8af70c222e6201dc0a10075073e17486ef040a077412e832b039e249a538ca7115fe0d3456d4a7186c60d2c56f4a6d8eda1de45f24a699692293458e4a6595d603d45a24a618b8a05f42df4a5d821a0ce2520c01914812966039815c94ab010401f87288ba317441954a5195ba0dfc58e4a4d83ca31e2520c0db14630c54189829503f527fe24985be93ef0b8c1ab81e50601279e0f18c6e93bf17c461f401f9472007a4ecca2113b1273e50e89ce938f28544e349c5941a27124e1ca411385270651489c0937f28f44df49bd948a26f24ddca35137526e650c89b8935f28244d7498b9402262a4c3ca31130d25fe516897e92d328144b4495b9422256a49eca25127902564ff8094807700ac01d404f8056013a028c02b00a1012604c8048808f0264023404b8132012a024c0330091011e0198046809700cc025409593ee025200bc0170129005600a80948027004c04a401f950a007a4ecca6d003d273e534801e938f298400f49c594b2007a4e1ca8d003d270653a801e937f2a2400f49bd9522007a4ddca81003d26e6532801e935f295400f498b949a007a4c3ca7d003d25fe53c801e92d3294400f495b94ba007a49eca71003d022e045801e8113022400f40418082007a01fc03f003d0236046801e807b00f400f4063927a018a005c93d001502064c38080912f261c44b48b5935e22d244cc9af1131224e4d788929123271c44848cb938e232a456c9c71159250e4ec895a920f276448348f593b223d2476c9cf11d925064ef89bc9183277c460493193be24c2463c9e7118d22e64a088b8816b250405a4935928224d246dc94111b511864c5846091e3262c4bf41cf9372073a40bc9c5102d23be4e1881691db26fc40b48c79376205a461c9c1102d165e4b4859688c3250c23041cf91de073a460c8ed039d22e647881ce816b231c05a40819186020245ac8c10101018e45c8062916722cc0314899916a018a005c8990015225e44b800a9127224c00548919122002a634c03118d11ece3d887b29acf1bb46b34c59806a3162628c03718a133fe1b08cfe8e431bd439042c986ee373207ec03501f906ce04e82c88137026c0d940d3804a034a0f4c02703d103ee01a80fa842700dc10944ab807212aa23dc02908f501260118048808f008c023456f813e15ba025c0230095034601280d09af30e141ce4cc58c5235e21d1c041074532d60188cc4992700c465a44c590fa324a261c041098912fe02084be89830104261449580821302029c031092900ee01d80528b17029c2c54585814e16122c4c0a70b11161e053858681cb00b407240e7805a039a074c02d01d10b7e05282de85bb029416e41c581460712027c03b009d014601d8050838f028c0e34111807a0442089c03d022508be01f822e845300fc1144115807a0452248c031092108060178200845b00fc1164231807e08c2115c03f0455125e0188496892700c42494499806212620ffc02f03fd07ee01781fa83fb00bc0fe4ddb8146376a284c5270a1137266e58dc887c700c41f14e098c02229a703c04d029538162b884e89c0712f43944e0183861baa6ffc6e70dc2070c3214dfd8382115a6fdc1bd08ad141628285629bf30d1c6234df790c22e8a4d5c9b9135537d6026814c9233273c48c49a793be269a6f9c16f08a137c62c086e69bdf1e2c3c68076917722ec04047a5894a1e926b9c4a51ae50aae15582a9064d37b605c83129bd703241e183029bd32054195411f823e020245bc063130e22da6f3c8110e05379617080f5068e0cac68c85d89bc707042294d459a8a002a163c2c7186f018c61b890e9bc321ac5d14ddd817e0c0a3fbc1d91bb91ed610786f90e351ece3d987b501021fdc1ff4c23984602026efc53109d1377610182549bb706540b781c68f4b1e9438c49d790be2eba3d2c8110bad1e6610180eb06790bfe3cc82fe8f471e8c03a87a4928f275c4a3421f843e0cda6ecc2e907ea0e9a6ebc225067d108603980710f4d107e210808f083d375607a85ff0bad19ee33d867900ed374e33a867700ed37462f789529b9f0c54188817b01cd373620581070671) (q (ReplayFast.packedGroup 6 0x24f27f0c7ad0dea335a7efc5f3131d146e28c851b12a53f760b68169131d3f6e31385e49fb3086c204833c9faf19ac2e34fd587de0c9a7e9cc8f12821bfc2d64fd18cc224f27e7c1c308a93f3635380949f971f5c3ea80949f93188465b4fc78dda083470c8923124e34342168a0f18a61c0c12384d70e361da416085651b093bd60f289fd13ea008477a8fb318e13f1637886f318651b1e0f286c706093f0e0f28f509f8321bc5224fbf93ca266a78fc47718e20c144088f1e98570044007800d0e661d344c38c2b12d139fe73f881e9f7b25cc2da4fbb8c523ee61c9881e9b4b36947344fb79b36261a75cc02d00563ae27dac85f003d3ece37886f318593ec62528045019a17d42c6891b122a247450789171976340426a8d0b0b5e32942b286890ca206a43734eb79d6e0c127d3c73f1f4e28b27d7c4a51ae922862c685f5019a22844534fad8cca24f27d5c1e514913ea638e80f31ca13e9e008800f001a1ccc3a6874b130e25a47538a189f4b033c7d1c47908e230b27d0c86f14293e7e435801e9f3b1bd46ca4f9b904a24f27ccc6170b8536360f38d8c9f2f083437b832b01ee22427cac38b1f2703841894f9180e601c43d44f8f8bae3e366c9871c9f171294022871d1f13000c26a4f87894a17fc0228dd51db613527c2c4a70952307a1efc3dd07be01da7c1c3291f0324ac40b4eef8b1a17d47774f7f8b1a17d406689730b613df62c186ea9ef7266c38d4f798bea349a7bbc3291882248a3d9c2e10dda258c6d9820d131a0efc6398c270e360cac193818f0f653dd615281cd04bd3dce3778f191b213dc64c889191edf1c147b6c81306013dae0cd81c49ed33c6438149c1957a005400989c0987b077c61e4f678de60b944a04f6586e60cda64fc303193e16ba7b1c19d02210a9e19482a706553d8606082e70605330e2e185c502fe330a633ce1718cd30d637a8c349ebf1c3c38885389ebb005400b803c9eb7070c0a64f59805a00c42e44c7f8af631fa7abc5e70aba0e8a7aac6150bfe2efa7a9c62d19553d461828c7d08252ae640386ea944b199455c8a249e9f027c04c84d71555374e33886750cca2ae450e8cbf16e528965128dd29e9b16043754f4b83860ddc0a64f4985b2114a7a3c0b701c93d1616c880e9e8719c43308bd09e8332041814f3f8be639da79ecd0502453cee46d8980816702cc73b4e5d8386397279cc65b0cb238da72ec3771cb93cde2d88f35997623ba799c1c30dc93cc63058ea09e5f36dc2e2866f1e5b136423184929e5719842e1416782ce026a794c66514493c9e3778d4a9e4b1b94791c6eb0aa6161a776c99d12aa17fc7764d9183ca3642790c35d1ab13c7e64f85b09e3b18b440f4f1b8d461a7c7374f199896230a66dc61719b63c242f2810d01c93c5e019803714ee3c560f282449e27028c05381410dcd03fe3cf80fe9e233a240f28abe9e1f070c1bb84509e1b208c4128bca9e0f11cc268478f8f1e00bc0188712847f08fc7834f0b805a00c450e86710b9108fe05180a7047e1baa784c6710b8534de0e186231a6d3c1e05180a70dd13c164128a249e0700e401a85d69e0322a40244eff8492091414f81b29dfb20945e64efb8dea250277cc6650d2e1b9277bc5650dd53ab617183b71d593bd623c877b1cd13bce3b587029de30d7c1ab8b829d6b19c475a4eef819a16c2610c61f18413bb62528eeb8e3220442e94ee9841a3862773c6f9040e1c6a772c4650a4e124a771c4a509a122b645688b29dc33b6c2684edd904a2f4a24ec49d1db90a8615082469dbf1c4c3a2849099df0d746774edd8b26174a76dc91712993b662c685d29daf0d7469a8e4718713b565fd86ef17d13b4e1fa8c469da301142694ecf844e1ca2766c221066d3b2e0b880b901c938a601c80331c52298a71ecb451c7a2f2269ac2e3076e34d2764c3f907ee3072763c56709421352762c78313cd38ee1748e3a953b2a740098017002a26ba0c5c653174102ce0c580b302a9197632e889913053b0e00a89689d8300544df40ab815616542ea4ebf85b2115275ec7b717e53aee52f8a671c5a292a75cc10b02913ade48e8d0102493ad624685be9d67325c72381db83b630b2758c4870b7d3abe4fc8ddd0b853ab606783069d57164406385ae9d53314c4614ea78dda352a752c5490ba53a8e3c1878118593a8623b84d29d3f1bb46384e9d8de61bc46a24e9b97ae1edc5ec4e998b1e16446a246c7923a340465d891b141e312c0668607008a11dc74386c719493a5e2c68bc29d2b2e1c1f58b549d2725cc4c74e91918e26343824e8f8c5238c2746ce8b044a17ac3548e6e9d17089425e8e6e9d13026404e82489d0f11dc2d6881118e10a8e15182a9048133165508a95198a2ad2742cbbb1cf62bca741c4770e153a065f387af17c939fe3148a009cfb28845008e7b8722231273ccae30c5238d273bc58d0ba939d62c688ec9ce70b8c1db80cf060539c60cd84529cdf005c009803e9cdb01141234e6b808a135a734c1e50e15399e1af8e4785c6391a732c3050b4b20442d287069cc7049446d89a299b333644fb4e6198fa0c1272fc58f0b2230ca72ec10b028d26b60758c648f0b1e1403189ac918309744604e5b958629ec61d4e5983ca395e68689f90e0e35ac1824e55817e1712729c10b0bc939461058207183d393e30e85be9c9b) (ReplayFast.packedGroup 6 0x31c273fc1e1145a003c00680110d6e26bc40a858d0d8e39fc4ec5039832e115281bc46f0de21c1a81ac9f500420b9c1728c329443261c5108a18a0670f443148eb89443078451686ed07a20ce419b80eb0216080c510858d094a3e3a803c4770ca6254a7e0c58d12813ca62c685d69b3f0ddc0858d128f1f042c3118d1083c30044007800d0f1e26fc6cf89c310ba07826cfc011001e00343c789bf006200bc3cb8fc114711e5e4328ffc8f1f0f44008800f001a1cfc00f90330f1e0de46cf478f8022003c006873f003e1cb4819878f205226bc3a3881f0e8a25a450c87971b3f401c50a4797946a0044007800d003e261c3cb8a2910d63ff23cbc5ed0f5a1bd4008800f001a403c785862113160334510835d008a12942c68d9f1b2a26843448d0118f63ca409484d503521e5a819c011001e003439f801f0e5a0f444e1887910be21dc3a389c7148a28a41bc8cab18da10343108337067208ac0478112a063364c2eb502f8c4218ec089502d857208aa815c2bb045540a61e8802d005e0dcc18a502784560cfa812c5dd14f1408e1e8802d005e0db418a500383761b8a7e6c0cd13153f063ca87129d470bac2c889409a8f14fc2b74d319f9a216a506c01f10f2400a504c1a91a610f466a38a091d4628545068011001e00347e082e912b60f4481289c287a300b401783d1062d3f067e0800d0022003c5068ea3142a0fac4ad83ef20453f066a38a091d462854036806b005a0044007800d005e0c5c7e089c307ca40964319023905a29127e6c6a51f9940864378ffc9f830044006800f1d4628547e0801f200f21b47fe4fc1a00e28f46a38a09005a00bc7e08011001a003c18a838912d228343998987041a0c9c4938c5310422914444901f904626ea80ec5f5114d401e7519006a01b21a47fe4fc19a8e28241a086b69f5b20b44ad4d479a8e28a47518a151f8220847d64fe3919e03f27d6cea31a8e28a450a8011001e003443d89c29c4f08347134f059f5a1b826a3cf05148a2084008800f001a270c7518a15077e40346a38a1d141a0b841a18fa790f23e9c51c4f058022003c0068ea3142a3c1443189c283c33f8c52241db83c2076a80dc68f0942174a806cea30022003c006900c9f433e8450a4fd1948a20844e14f599392245c4e88a0f094a342c26886890aca1b8244cc8991306197a6a3cd4714020044007800d0c5e3f447ac5013832e04526a3cea30022003c0068d47201b26fc803ca15200b0044007800d1f4321d48014d479d462854006800f00223e844e18d4710f628a27d0cfa11ffb20845224fa19a8e28a47518fa09f6f186c6de4d47941a0b847518a1506860044007800d1f6e288407a90051e1603342fa9007114225cc1818d470d12194448e89b91a0218dc7fe50079d463ddc50a4d478b1a17d40668d46a00b28347db8a2101ea0b847518a1506860044007800d13860efc80285ed0c5a18dc50e8a19019a16346a3cf7f0606245448e89171a02351a802cea3142a0034007801113860efc5068fb714420b841a1802d200a19444b98f5b9eb6273a693c74d072925ce06685f512e6349a802cea3142a0efc5068fb7144203d41708343006200b42e48a1d019a17d445083030d1224746808ffd824606a43724fb78c4236f450e80cd141a0b847518a1506863ddc7db83029eef0044007800d077e0ec47bb89c29f6f18846de8a1d022e0044007800d1236312c7828fb7138536663058d989f6f3a8c50a83bf141a0b841a182f10022003c006881f072a3e9c3a387510e76007c5168fb714313dde413895a9d473ddc006800f00223a8c80246c7819a1b1a751c00f001a00448038a3d1fca291475189cf1ffa00b4008800f001a18b47adcf2b12793a8e8038a3d1fca29147518011001a003c7ad900d13713d6e2f686030c1628a47ad8a009d47401c51e8fe5148a3a8c8098a2ca03304946af832a9ef708347bd5017841a40562528de4a0270044007800d0e7e3ed2751c00f001a00440178f77200e28f46bc89af1fca291450682e11d46265c48f901112d20d140f28305019a28048078ffca0230044007800d20213a8e007800d002200bc7bb9007147a35e44d78fe5148a28348068a191d462814808c74d1f69403e31d8f5a9d4711dc17089fd13ea00841a281e518e23c7c73486f30de2033c0638ea2a01b0044007800d0e963ed278fc1e51e3d402e3a68a04a01308a439450079fca291442e900687fb0ff40788328a00f3ddc008800f001a401641389c29faf273c49e8031005a3f5a49bc0cd0c1a27f40108cff0b6205b428f83c5878a226449b50039e0a270a7ffc865003d3dde006800f00223ddc7f3cf9b13853d6e1c88f5a9e170044007800d139e18b47854f7794223f945068fff1eee28248018fe71479400e7f2885d14893dde5228011001e00347bb8ff590ba26fa7bbcff5077229141fa82e90022003c00690030c4218b431d8a21143a262c07a80cd1eed400e5228011001e00347da8ff505d20ee4018802d0022003c0068fa70b8a273a7adc02d00563d6a800c63b1eb53ffe7f28a451ffb21845144ffb862a10e418b4ff988ba13ba7fbc92b06553fd61a48347147a28047f9c39118d93fc62528dd49fcf00b40178fe69fdf231c4e44fed805a00bc7f5c3d7062d3fa62f6881a9fcf0e1418a4fe58022003c0068fe39056))) (q (ReplayFast.packedGroup 6 0x403450a402b8022003c006806d137e1adc0f08a2d012a11dc2c6806b1b7a3fb44d7802b13160d84066881b005b280c2d8402b801e0034008806b1fda26bc514806d137e1e5c51c8dbd005a00ac0e18143005e25a41af854d0cbd00be1e8802b005e0b6c12a833508a9197e0f08a2d0022003c006806d137e025423b858d00d620dc6de89f5004207941af8e69206e31c4656881b10261bcc06380cf1396224c7e989830a46197a35bca3500d501b60f08a2d08ee02542c68dbd07a20044007800d205226bc0368a011c6218ec5148a05147230ac399898d132a261c48b8c7b094a342c36184d080db003c0068011205226bc0f08a2d08ee02542c68dbd019a16c4036896906ba32b2036c971189625ac63981e1145a11dc04a8011001e003439d89870dda12943a687030e321fbc00f406b8022003c00689c300d6285443a887b147a28a435b862d0c6e28740368a188d6f003c0068011138601ac50a887b145200b435b8a191eb601b6008800f001a0f444e1806b142a21d451e806d06fa25a41b989af06fe262c1a080951b7a0784516858d126f033465646b7801a003c00889c300d6285443a8a3d10f201be3a58a3880db00340078011138601ac50a8875147a21e451c86b7135e01b41ab900a80db003c0068011138601ac50a8875147a1adc4d7887b1452218c522882d14220b8c1df8f1d1f4e2872035c00d001e00444e180951b7a078451683d100d6291442e885f10c228f451c8a291ea60de4808900f143a1adc4b4898b0b1a26bc1ae80cd195a1d2c4dc406b87a20044007800d00da007c49b8a3d06f21adc035406d80de28a41e8840d001a003c00889c31b7a07845169023135e28344df806b06820dd44b481e51036272c4fc8c791f5901ae0378a2907a2103404a85cb00da01ac0068339105a0f9c2288f0f032e044a506c0950b960f441bc900f0e9a0cdc80f833880df0f44206800d001e00444e180950b9636f435f887310ee28f451c83790e9a0cdc19c882b00de1d2c399901f1442287204ac3d100da01ac008800f001a276404a8a29141a270c439887b10c228f44e38a4506f2103435b90331d72071c228882d07cd28360068011001e276404a8a29141a408450a4a0d801a004400789d9012a28a450689bf146b219c7fe4a0d801e00340088fed135e27645068a39012a36f41e88fb706f228743a58e7d0e9a286473f835d12d1283604a8a29140b0044007800d10ee21ac7e84095801e003400883d1012a007c49b8a3d0c4232ac5068a14926f0044007800d10e21e5c4e1409587a20044007800d146a271c49b8a050e9a26fc04a840d148a21747f34095801e00440068a35138e0f4449b8a0506ea3ae4015802f05b6095410d874d137e02544e1885d148a3f2c6984095801e00440068a35138e0f4449b8a0506ea0b6c22a81a9067203ac015802f04aa086c75c80950d3e1d344df8d37131636f47f68cdb135e28741b0881b019a3cf275cc3d1081636260878338926f0044006800f00560f4451a89c71a6e262c6de81e1145a08cc75c89bf06d23624522885d126e270c40d86170c3e3fb44e58a1d143226bc6868f0b819a3c7a6c4c00f0022003451a89c707a21a842068d89208a3f2c42d493780220034007802b07a2271c69b898b06d207845168dbd005a21744e1881b1fda3c244e589af143a343464789f903ca03341828309102620541718705050a24da6c4c00f0022003451a89c707a21a846c44eb980220034007802b07a228d44e38d37131636f43a583791f9226bc1ae903a946b0f440f08a2d0022003c0068eb9138621d44318a3d148a3edc310874b143a085450c8829135e28d41df86ef0e9a25a41ab8d4b05c63eb275cc3d103c228b4008800f001a3ae44c58821148a21a451e86210e963c2c10a8a19103e26bc23b834106fa0334615896903ca3dda75cc3d1005a00ac008800f001a042c311814906fe40344df4dbd87a20044007800d0bda41545009057137e36f44ec8eb906ee3e826dec011001e003482b89bf0be636f44e75057a0aa28042f68e3107a141562f683d10022003c0068dbd143a182c30689b9147a1d2c5068cab138d2836008800f001a28327bbc997123e3ddc1844dbd8bda36f2829c0451cd6351c2695051833a044a825c7fd0dcd32b623b8cad1e3d00c60f080310056412a827c4a508ee3b42826c9cb1a1a31c2825c4e90b061d52824c3b1208f0b8c6d9504587a2003c047810f204d410e087833ea0830f0c0648308a07f0abc22a501f87a201b4007800d02260cd404781970456115439982de9deb102c0894e7f94520784516800f001a004435b89af08ee407c4b48e7f1dea265465d903f0b593bd60f08a2d08ee0044007800d18563c7c734801f019e031c3be8ef4a03f078451684771452003c00680110e761d344c3801f0dda15b480f81e1145a11dc007800d00221adc4d78995197631ec26884a513b240cc4c580cd0b6a40fe3298fe6a07b20944e1503b83c228b4007800d00221adc4d78a1907a2403c4c58f53143a11dc066903b132a265c65d891f0b6a16c432888150b1a0c1449e89d903ca1a5c3108a050bc61b8439d8551092940ee008800d001e403c4c586b7135e0f447a98a1d019a078451684771856007c78f8a050e76261c376901f9b361c0c4e1876b203d3c7e0f28f1f1026) (q (ReplayFast.packedGroup 6 0x1a454e80e50b8e124c00e846503fe28641bc8d1302ba193c6dd4a19958a021455082311bca286467e4df985c237e24ffcc9d0dfa3e1c554841715621dfc032806913fe170c7e9ce2d196e03924ffc01b13fd35fe3bf806500d236dc30d8d091cf632dc2498cc580360392659ccab1cf6044264ec84902822af43a58ca6882f105c56287331939105e20b8c9d909205046538abc882f021c04280831f0e2aa47e98ad512122a7420b8c9d0dda212405280a31966115422b8d7f075e0f34212831b0e9a1d2c54c8aad03ca352c638835d131a33142c688c699670d041bc8aa119660b844cf8f0e9fa705044308abc993b050455e8c9d1b593f460898e7c9f0f05044378abc9e1f1bb438d4eed83a207ea774c77d1a6539de4f589551ced32763d88c9d1599119e23384949ae31a342fd8c471a93346470a47b39dda27aa355cc27188d08fe00c815c82831aac0a08ab11a922b540428083010e08fc3168ad110ba1ecc56c46ab828235c455841419a922b540a086ab15b2217411f863b15a111ce32c84730b59028605180a100ca05340a580b701d1369e05f8ac181d60512355c1411a922b5411f863b15a21aac4388acc8d57352405380a500ce01a43558ac50f9e1cac4c4c80f10521ea2355cda7028208fc31c8aad0c762b44787858d0bda352456a80a7014a1aac407876919ca262456086f50f0e2b226d3cd4915aa029c05186511dd21b9a4c4c0a5014e203c3b484a50b1a339456087870e861c3c5648a99131225e44cd89cb1a161c7440d8689041a0d9442d8aa1081a2aa24c4cc8f19623bec2d7883f017e0be41d78da68d57050411f8639155a3c3c252863b15a216342f680a7014602843d586ab1b2a1c64344899b1342314c3738c8f11e2274432885d7103616bc0758341017e050a0a0cd4915aa050411dcad110ba08ea0a0c23f02822a546a48ad5014e028c3bf86370dce2ab43448f8715b2217c4c48acc9f0f1a242c685f51dd23f4455088a712f225f46478c530b5a11dc5608f870e5a2b127c3c4a50e7e1d1c5668a99041a3e1c3f9871e9fa3339c5548879159a1ccc56289df1b5d26260a08a950bea291c04b89fb0c6e1cfc3a68733155a2b0454c8ac5209e12946e7894c8d2b0c844c486949f9b03cc34885d49d4b152c7524d5d83e20c5a0a0c141156a029c0518d5c9f971bd469c4fb7862a02dc4c14fad867e093c19c4fa98ede1c127d3c47715593e8610388909dd3021404180870ca63ba455e4e3f8bfa38fa7cfc58d1c7d3dde34489171a151ad605380a50ed21dbc35a4f5d868a36ca7adcd0d12f13cf6171835d1b653c6e62e8d229e270ba47544f0f956a1a847894f0592823bae4918c46996708346594d7f85c20b8c6bf8aa09dd31a6c6dd4eb9829a052c05b81149d1b03842e148df88020db40388e8b02e205d41d6844d10620ab446f83109d170db41894ce383ca338c4fb45d1902a174273fcb3b16de36a45b34e7d867640b419c4e6f82fa32d4705c01b01cd37be18a831102f60a6403b4dcf98e6245c6de85d30bb21f0440885930b2a3ea26decc73122e3baa6d0c2bd084a02443f44d398bfe38fa698c76b1a45342630d85be99b714dc0bf807682df193c419819502de0572661c7d10d3e158a65fc99112323db43834c678b0618ac37048b18f0222c20dacc3d08a206d403b4c3d85b2113a4e2caa1002a004c00b89c4985719847cc4c1994aa2e144348c0a94ab217443a8b86948b0684088498b952a005400b8013131528f61708343064d28e60d08112946b05ec0724a2d8f5a2cc2514ca21064e0ca410680f515e128865dc8ee916b928762718cb494330294050881d04a900360068c6687bf00341ef4a15801a3c6a508c00d1eb903fe00680fe941b00346614a09801a3a2a502c00d1cdd280e0068e8c9403003469c408b801a022a044c00d011100f6006803c811b0034046403f801a00fa4fec00d1c150106006804093eb003452a467b801a19ea17fc00d05fd26be0068dee930700346e74969801a3422449c00d197d07e600681f880ef003403b4791801a1e423d9cdbb014e028c60c4797868a1eca35bc5350925197e0b9815c89e30f5c22081750625130e0ba845288c32084413842487a305e40e342a3870236820f0c313062e0e240fd409588f211c461e406f9946129c2788460805f31bc4f3802e80db082c151871a80d7175450481228063078c017c1dd185900ae2c685b103ca008423883050612204c1738fdd0e0a224414288b28043077c172830480230dd419e400f81ea048a006c00d001e0044035802b00da26fc3cb8a390e9e003c006801100d63f94522806d137e00ac4338a290f2e28e42c1802f012a172c4b480210062130c7824021801e0034008806b1fca291403689bf10d2271c7f689af03c228b401789871b7a0d7c40d89cb1a1a258c0f284130a4227e46478867145200ac04a89fd004218ac31c8a1d131603342388305061240d47ee82851a6501b67f28a4500560f44008800f001a01b44e38cab0c6e1d2c7cf8a2880db3f94522802b10da01ba017c02b005e1ce451e402f805601ac3cb8735147100ae0358011001e00347eb8a1903c228b4008800f001a01b44df809508ee16340358dbd07a200ac1a0881b1396323c2d89005138e3fb41bb8fcd135d00ae0358011001e003403689bf0056) (ReplayFast.packedGroup 6 0x363e106820f03d136360e186e8859b0b344074d7f8dde23626bec2d908ad35be1748fee9aa706943734d4f87ea0ba46c74d4d87ea0ba41974d438b0e1b8269fc1bb0dc934f64308b389a771f743e68ad89a63217c5994d2b80ca1b5c0e089af101d34a610d8cdc9a4b18842f14d1f88ee359a67ec94113d2214267dc4a519cf1edc6b34ccb844e0de419b4ca790be1d2c5994c9d88ee17c42c686ed1a162b344bc4a898dde2a2256ccb3315ab217c59c4ad188ee17c42c686ed094a2b344bc899b1a16212c38c4acd9a1a323c38188390b592b26252876f1acd2b1623b8abd894a359a55ac4410dd12ac62c685f119c9296e58f82e916390bae5b48b6316022d945518b3b14b60baa556cb6303ca2c02534ca6915fd2aa61a1835715fd2a9605d815c954301940098a10953307940a04a2d966628b4597418b83162f1254ac58f03be30ba2c4c54f0a4a1622546c1090bc9291e7548d74947b086c19b4a2f85c2163407a80cd0bea0d1c62389231252323c68088f10b5e19440354a1980ca005400b80131385281e15d86cc940b043c2f246cd80ca1b32363c35d0d8d228617088a08fcb1d7c54647e38ee63632340c7e301261f9233ec67d00e61a02018c02700610256013809493ff00e47c249fb806e39424fac7ad1f95271e2fa904e931317fc7c548a1868e22824c3ca2f1cb5252e1ab9048927f17dc76344358dea10d249dc6ef1a6124261ba8fd891b7185c78444678aae119a446c0bb1ec5216603280150026005c4c347a180ca00540098017138d1e5e05d90508eff01940098017002a27d218fc065063d1b3600a8a048d97236c4ba46b5939627e464b464185d20caa2b5c3f51c3110de3298dd087ff00640f8898284770efc0a0c3431add029e63d84d080cb050405380651b5d05060a08abd15a208ec42c4281808a0d8c12440a7814e2b3213ec10b06e20cea104c01901c9029e0a08d4e8143260c7db80191cf9021e0668347060502161f78a3c81070a0413e824080cf3fdc4d1406580ca029c0338a9502822af40428083010e082456a83ff153a24fc399874d0e962b1454c8aad12c6265465d80a10bda18d43148ab1200e2ad2050c0a704120ffc56a8067152a050455e843701420e4443d8aa8886f0194043808501060ffc54e893f014e1d3454c8733158a258c4cb891f03ca1dfc0338a951c66170c40f8aa1017e0d040a943ff84122b5403280a700ce2a540a08abd1afa241455885ed0c5218f43298ab5155a16346728ac50e6634a2032c06515b20ffc69d4417868a07947348c7d192d02a60e981fa814f2b440a08abd0412368a052cc8f1a1a02a2051c219066d025e00c80e880d334344fc8f6e80cf019456c8141157a025c56280a304122b544398ad1131a31cc37686fd014e0294033806910ee21ec5668aa919ce2a8444687ab13110ffe0328ad90ef21ad456642eb8ef21e5a051c06515b220a41048ad50146050455e877f1a55028e1048ad515921dbc37e82eb012e2b14376870308d6028a175c06515b220845588641159a025c56286ed00ca2b6456a823b0d6a1d2c7d38702843f20ac6dd420980ca34fa102c01903a2260a054cde70b59025e04b8aad02822af40548ad110fa1cd4566411b85c20caa054c0970e722ab204bc141157a02a456680971a79028e2df811b0b8d025e1028ad101522b3404b806515b2339c55084370e762a6402282090e762a640328ad9014a028c0428083010e20a422a8ac9070a2a740f28dab1b2108260328ad901522b340a08abd080e2a946a9806515b208145688ce7154210dc04b80850106021c484873b153a2a6402281e50f4227fa102c141157a02a468f41af9a6603b461940a98e662b440a08abd0c221cdc54c83690a9a0294053806515b21f3c4078769035e1c143818d2308d602a455841af80ca2b643998ad102822af43778ac90d9a368a054cd2500ca2b642df88290151025e10f8aa1086e050455e8417155a184410186cb0e52126c49f87370e662a6456882050412011440d89d113a6283c68084d509a6159c2b5846f012e06bc0934097948e025c4fd80f101da307a0d7c141157a184440d89d31a02272461389d1085a272c498804500ca291c04b89fb036206ac0d78c1d010230e46a2893b03c603b41758e0f024a0ca413e8277015a0ea41ff493f959a1906032864115b11b2e0328ad90f9e2b34320c141157a21dc69d421f843e2b440328ad919ce2aa40a08abd0e6633ea10fc06515b21904554840d082e2ab44a58045043e050455e861104060cfc075893f11aa253c093887d0d962b3426a87cf140d24fe4a58087010a020c3208aa90406019456c840d066e0db454e821f13f224fc4ffc06515b2293469d494b9532080c0328ad90c822aa4445c40d19b919060a08640843f0d041b4836715322aa4206821e886f0d441aa8d4d1531105e20b873915a1105e39a8d43159901960328ad10282222a0ffcccb065501960a08abd00ca21243998ca680cb3274556841715621dfc7c38aa90dfa050455e80a501460214041806700ca021c0348ac51afe2ad434685f7094a27fc31a8437152a33f400c801b0926171c06d8a9d03fe20c44118a1907ce252a67eccfd02822af44848dac99fb18d46bf808302262b1455a8141157a1a3455685f7094a2a5442480870d761dfc042806700ca))))) (q (q (q (ReplayFast.packedGroup 6 0x12442718741104a436a89ac6f50e35449e5d5858d177944868038b0ca237447c4198093012220ac212912122361cfc893869922672094898c73f225343c47e5511b9066447c04880931056109488d91290d3220947f6512fa0b244b61b68310a2572d742c68b5aa2534484893c091003a0064417864f0d020574039849109b213842b15125803a0064327815d00e61244891c4e309b2178a890c71101260074417872f044a12440eb807504e1446e419882b223e00743a0849101220064039815d2235447e41980930122007402984e3105610942118cab106602441f18019003a125c039815d1056446a88ec8252201446e412910b0c9d44661a89117808a36aa74dce9b21e626444ce8707221d44565ce8b1b17fe302c5f68bc317ee2d5457d84a50fca083407a83512016263274dc9eb10a2218474d5113932226748879111a1e64432887cbe5176e2f8c5c884a50869443638387e5166207945894f5b973a302c5e18bf717c2129454885f71eb61762885c6992201442621f880ea20f0e0c7c9510598ba2a4275ecebd17f5440e5f287b717c53e1652a8f84a203440487fd0ff180e219c5ef510197c230244398c0aa1ff21744308bdca1fb2fec3f28be8a1f70b7440750ed9f9643b4673ca6d180a2fc45fc8be7177a43d467350efa1de300a87ccc0b21ef2f043468bdea1cf439c5db4f9d977a30145f88bf921ea1edc7ce49f59736300c5e08bfd17ea27d457c50f597e212945cb4fcb9f96300a879cdb117ca1bd45f150f1a1da3014877c86117b543b642f90eb90ee2f82874cc0510c62e0221bcbc317c210dc5d850e78d1a2f52872c311062e0e1c07350e39806302c4328c06a1c32ec45d588651759437e6018b8511062f7a86ec87910ee2de286dc6e11fdb3fb46018c0710fa2f7a86cc52d0921435e6288326a1ab3ed450c50d38ed61bbc7b450d1894a16342688c7b11dd433e039807507cd43360a690cb8e8e00ea864c1e506ae0912863c6050be62f8434b8bc2a18b0d0440d8c190c1a0e0c57d50c387e20fcc60e50c18ec6269c4cd50bf86c2206a85ec20b0f761c6a845c1c30c460e0c845845709e60b4c16c90bd0dca1ba46448581007601dc0be814ca17b1a8c34f908ca1170e0c31181c320b20f4c2c08f4d0dd2336c351869f211a0b4c22a908b101d423600a908ca17714b429986ea948f1bd452350b9859e42de2048454952b11dc6868c8f1ac231c475585b5152a16b252aca55216b2e0c4318c08a1671494234505b80ee416482d50b1877a20fa857c71911f2206a856c53320b132262c18c88a1570bbc46350a983e60c62853c5e30bca12f40848aa0a14b038480f50a386ee0cf230cc6191ba142860288254a13f171453080e4a13b0b3c12a509b8976010284cc60d0c122b92847c41b2085422e845908ea12f043c205833ea10712f42058409210542561ba8cdea127224c423509190e23012847c1a50ac20af4846c013002e26f2845c561034a0af400a5089821a17aa843c2d504e14216205831f06da1024550833aa107005483e50818fb61f64550487f970e21fc602507f8f9e216a83ec4bb097a004c020507b82ee07124ecc017002600544ec507990ea2fd283bc7d5140d41d627a85630a5a11a2838d07110b541ce0be80e6a0e31f5c3ea8a109a8f134c6a384d6947b0dbc51e506f80ee123c2df506d9306039c03881fa9a0b3414092506b851e0b7a834c62f1fb2170a833c22708320cda832c315062628c47af9058a0c700ec0a54def83ee37bc3895061871a070c0a3505f8692206a82ec58d1a0d3c1e15782de8a37146c7834e3f8f6e1bd471f505b81ba0c4a505c63904fa042c72482c914160c7a82cc3d507a601da82bc0df00ed415630d85e29ed71bac7b586e0a0a336441d5cc7d149906be1748429184e0eac1948259035d413e1c28f1ca09319cc4d743fb93ee1bb41fd5045809e13a2499c933074940ee11282190eb540d61e583c900ed40ce2528d06836b0d0418a8e1c80cb01940da4cdb80ca336a6f7c0651bdd0036032800c87bf01941ef4a1580ca2852508c065142103fe03280fe941b01945064a0980ca2822501c065140528060328a00802b019400a401380ca004a00bc065002d19ee032867a85ff019417f49af80ca26ba4b4c06512d1224e032889298d30194634404f80ca013a028c06500a101de03280768f2301943c850298b1e1644628502383ce31bc1428300a0431bb4381466d80ca19b43348076a03f18742e2501182ee3e4a6c5c5fd1b15403e4108edc9f531bbc7d44ec180ca005c760500d8aba158444f500b98e6309c6b488130655401e5a3820d17ad14be37286e90a5e161a6bacd7518aa0ca2802c299052e0c627fec0dd07060c4a7f7c5e30bd6189c0884ec380ca005c7614fed9fda21c44398bda9fdb2f7443b8c009fcb17947eec0b7022136ae6d584128acf128c2b384d49dc33b842eb4fd980ca19bc33980769faf00646458373016e28c27e5cc0b10d62f7a7d3c86d17093e2e2fb8d0a9f0f019400a8013002e256a7c2cc19180d3dbe42e8823166d3d8e1c7881e82a312942ff8faf018b364c2ec40b598723514062815101693b1e00d8112954b06745524cc3897a15ec6614e5b82ea0712728c85d166d379e304847709a1374625985e29b5f1edc5984dad8b3a1c1a6d1c3551639) (q (ReplayFast.packedGroup 6 0x12fe23184bea2eb36dc31a881d22e70cec8b8c0bb022506be272808f0272170c27185ed029e0ac415c82bd012620ac1f4846b22e210248b6862d0c2e203c31785650a5a1b7c249801b08b2118c0ae872902c205cc879875908ae13cc1a08ee322a243f45b68beb147e2a2c5698bfd16a62cdc6038af90e061c1c0ef881b0ee206bc4e450fd90ba43f2771c995189631ec4e8881b17322efc7718bf2a2e3139404781390b860ac415e8093105645b43168f84a2df2ff43db8bf4a2db161440750dda1ba2e0443d8bdaa2d72ccc43c8b208b0b1384296858483fb07f414d51698b1a3652804c73b2011459e3018bb4a2c321848b08ba29fff42340098a1910ba3b0260ad08d002e004c7ff8ec0981f083461a44e5906613921a1cc0f16a20d0c5c14c0f981e30528b2cbff180a45445e18bf7173a26346398faea217219c5ed4f5b980a2f8443e8c0894b31a64885864d8e9644a2272c82509ca45348a283e310563d6c0cf864d229e138c52c856322ca1d2c39c8680a2cb19348b24a59802e004c52c8496a2cb1b8488e515f95421fac884833a9eb720ac27283e3025a193c0d284250846457c7ad84e319553d6e272882b07c6193c0d28423084a04b48af8689229a11ac0298499002e01d435486990ac23d6c89450eb981643ac6024f5b86f21d34399880f195607ec8798e7d087617b407583111eb637de8b28df7175d45968b08b6d17362f045fa8b3705c6458e252905ca2c321845c78bd717aa32745da515f905606947fad10b002e004c8468ff514314476415911ca2b716347b9515390be447c6534139817204e2817c58d1fc1139615c82bd011e45348a2846b10562094394915b22a61394204902f0d1244a434b914109c6457640f914788821baa8a0d1290eae0e3c40f863b202e339c42f8bed17622e745fb8c9d178540be8a683e30c9e453c271914089cb451415c82bd0e522094415808f08d6107c8ae84e50ea2451c11144e58572023c029875700360df419d881f205e13928aed14d07c6193c8a784e30dc240ec7e54ef397d62ff47798c0289cb023c04984e50bba1aea8adc82522b320ac8a990e3a1c628b65168c0922af217c600515590563e128a9c2bd0562453440751519522302a8a7c0530932006c52c514d89c214b424c514b85620af482c852d101d0f96039807507c9451626c846300a504b6419812ca12340ec8a28c0aa07743a481d41eb97da2ce45aa8b1b17ee2e1c61f82e1068a0efc6d9412d825a094c00a82b5063e07ac38881d6a02f2e6c5fe8bf51782300c57c815116a53a6e5f88b15172e2d3c57a90171779176e2ed8a2d90ba42420a8c0f502a1176e60588651805094e0d2819f1d36193a0f5c82f10560ad415c8a2d0032094c27181d703d61d442e1881f061a08040388fd301ca0dfc20f44e58662207a111d0c7081243b20f5ca2d05720ad412984e303ae1224270822310560ac415e88251f0a203c3aa8fed03d61bac0e0807684a7088c096850910560ac415e808f145a007400c849300e614b40ae864f09ca176c407875704a6207c30d862d0d75176e15882bd101e1d4a111c2bd0bb6136411145db825a142415e808f145a007400c849300e601d429684e502ba193c11184bf0d2e176c2e1914b0e760804186881ea28729b48a18beaa29720947f6914985620af44074a2d906628b28a3d0e9228b3e9c60150e990be43a28a1cbfd0ed6300a8a0c6e1225144f66aa8da8a1db2c6c6058bf717fe30145aa8a91041a26346398c34a1c3302c5f68bb1187e3482516c12d145a1c442728e9b905e1422516c12d1d36138426c84e3003a11ac24b83e30ab201cc272807500320574327882f105628b2863cc0b20772e1c43c8c04945b005415882bd07d2209481d841f145a1d4465b8200945b005411190f303b2431c407875521c207b45168beb17da21745f44a2d8d121c1c4c6839f21da21445168db9118e449c2c68865177d43b660590911811431e34b880f1fd9421e8638bb0a0770af411188250562102481d82010ea23e1281dc1ed042a203c3aa4e9b803a014c24887110a4e13962728559834a067c32744e5802a0c7c15a81d6825b20cc2ac882b025a138c27284d9091a12244178091012610942118093012200642e181391d3640ec34c8cab223940ee2e185e3210e32ac81d8754a10f006410c83750676421c0f59057022540ee633911ca01b44bc07181ef00ed3a6e44f900d0ab6193a09cc17102b904b6419882b0ab23a6c3888825025a1a648989100825b20bc0488093084a43b42118019228204b47a99128825b1d6c81d913d06ea0cec028812d0272170a8a0c0930122108c39f91010af61b9c0b78443227f156c407513d8eb640ec1ba908783ae421c12a50ed8126024400c882f044a075c806827100e2057432785570ab6227a74dc0911066024c41584250846156400e801908d6124c03985270a5a0574327882f104a1a2435486990ac2403488090ed07d211ac884874d101e38b440f843b022616ec19d831304063a6c5cd8beb16322cdc5fa8af903ca0d7488b4e9ba1e634f489d898d18e60d3c624c8611d363124887434f97862fdc1a78b9ca2772a44888913990c22f5269ecd3d165544de171805ca23f2fe45b48be718062c545a7911b8ede436e1dc84168ab3007488f8711223613dc2a785591dbe) (ReplayFast.packedGroup 6 0x354894869721b3054480b918910be449c7ce50d597fa2d4c5fa8da91631122e2ac842501260e8c28483e90c9e04e47fd848b1eb341f486a885f16da2ff45a98baf17822fd458c8f59166d43565fc8b69177a2d3c5f88b15166643d417186f50f6e0d146e0507d96de2ffc5d88c0516362ce45fb8bc316aa3d66171902e891717ac2f1862911190a8e41581af0ab2109415882bd231e0174235907d0546438c34487410e56440434b880f0aca122c3ad8bad17322efc2f890d88eb721748b98bfc8917466c86a42a3825a01748c7882b035e41f42ac842501261c448cf8f590546138c270848b2212416435d914706210a8e15882b90e221d6c1c082a30622014482c8485011603547fd51098e22138c26c848113fa179c05b8ffa9eb31a244158559035e109404982bd231e0174388846b0e821d0c8a58311070644242b285850da61a5c8af8f5917fa302c8b9cbaf17822fd45cd858d1c7d457e5fd8b9917e62c5c5a88bbf15ee139637a84e49eb321745d88b9d17ee2f0c8cd858d1eb2431283ec559084a024c28487110c9e04e47fd919f21c6162e284864f08d61d041d1858b220237fc2b2852d0922006c0b786e50bda435486c885d16da2ff45d78bc117ea2e6c83e8b36a1b32eb45b58bfb17322fcc5df907d166943565b78bff17622e7459c8bf7178641f617186f521a139fe5b28e7f1601162e2f585e3111a188c88041afa31e1024415855900ba04b40d7873f0e8a46642c591310d32423400b801321a9162e396874704561cfc34083790e8a193c2c59131195618ec8b9458b8c9e41f425b86211cfa2a942ef80730b16158a0d7c82b21c601748c7882b035e04b420487410e861cac11585590812440434c801721b2457a8d0c697220106be8c784091056156402e81af21c61d048808dff0a5a15ec00b8490a33f1cac871519d8bfa17cc5c4519ba3162ec20d7c05d231e04b4204882b035e465c87151998a4e119424844b78bca12dc2f1519780ba15648c7812d081220ac3a0874320fa44042bd86e708860704220880f1cfa156c844caa50c9d41f655083a30bd506be39781ae8c8f44bc1b68527062a04e432741af8ab241f484485eb0bc606bc5508335021605bc39486470aaa1b9a510cb4314422c228cad059062d464e79a8952a31f20948c7519196d62cd417183a6a31f20ac02e9155231b1cfc848518b973a17c45e1518997fe2e746028bc317ee12942c686f50f5a36528bdc4a51da13ffe7db833a9b432ffc3b68c0482a32ea45cf8b4117122e9c57381511755343e5ba8b7116fa3ebc5c04559812214242ac4c158c4244a23a9c09308390176419805c89cb08344c444bf8f6e2142129c8630f4106be28484650119017641284e504a604b4415917b00ba1d4c2128da101260ae40d791290d2e12fc871862d0e52207c1c7914709c21d5a3a9c25308121d4c8948f530d323052556caad163d1d766878e6a8ea7102412991291ea63ffc8ba84e30c5e1d74772864f22e242543a9517584a61dfc887c5090a9e1b827ffc617230533264c8899d0e06443a3d9c0b71cf91dfe3bf864e80bb45ec41584e504a60fa423587b300ba109404982bd05720ac40d7880f22f21a2434b84e10dae45dc7ff874d0b8602fc7168cb7103e44541a08d57222627ac42891032222265c48f8daf1b72332418183b9155936be6d78b2e9fff1394129882b00ba109404982bd057206bc3d982b122f21a5c8bd880f09c245dc36b85650d120fa423587591e5602fc7ff8457075e452c8ba917f230f2fa45fd8c0717322efc5f98cfb8ede33ea8bfc85d16da2ff45a98b3717822fd45cd82e906921edc2fe84a522fe0c0a8bacc09185623e27ffc34107020e3447c8d5710ba43f45cc8af71eaa3b8a6abcbfd16a62cdc5e08bf515f21edc6fc8d5710a130ae5aa8349167123e65e18b9d181245442fe8ee28eff04e42e1405d8f6645ec41584e504a610247a9805d0d323ffa02ec4e522f61ecc7a984091056094c1f4846b18ce3b94327814f02723cac61585ed0c5e1dfc3ac82db06ea45d4373880f02de10f43d580bb06260cec101918500ba2fac59b8c0717ea2be478788f9217d017642e90fd16d62cd44c682e3085201728c2cbed18162f0c5ce8c3f157a2fda8bac52d0af6005c249477f8efe1b9c0b7844300261f44407477f900215ec3bf516d86da28c23d9c82b04a61ecc2128093057a0ac48b647b3a2f620ac2728253025a0fa423591750d12461427185bb230e1aec2b08553221244043a687330c6a203c21d831318922ff46058bc117ea2be45cd87b70f662142624d13b1a7a26344cb8c73123e31245f68b6f15f62c6c1ae8a4ca30f186c8805185995644028bac25322021d2c3a687331dca40b4655864f0b7645d28c1c5e50bc62a8425bc10d096e01028bdc82b22f6424225fc4d9097d46061be881ea2f71394129882b084606bc34482b1057a024c20f83e908d645b434b917922aa1d2c3a68733042a38cc8bd8b6d17d62ff45c28c0b166e2f045fa8b1915f22e6c4fb87b70bfe12948bfcdbd122945ee8bd917d96f6218c5f6517ba1e644444c6839f1b96218c4288b7f0f6e2df26e5cdcb170e2ce461f8ce3163545e6369880ea2ef1cd48bb42538122094a0d7c82b09ca024c04782bd0572142432781390b86138c0d791290c5a185c3a991778e52))) (q (ReplayFast.packedGroup 6 0xcfa8ecc7d3044e45da8ebc82b2201473635486ad0bce29745508ecd13f9472e5ee8af70c0e2eb28e3cb6d07ea2d4a809d1cb07ea4732564c14d1482404c0a4424f9056093c8de9100849f4554415805d08d644048e78ee50926014c127864f00e614b455291c9238e17b431791d10d561cdc16d90f3101e1eac8ea885d17d22fec5cc8bbf15922fca8eacb6d17362fd46038b5317822be417483f50d920d5462a8c468d57474c42e8a8916d62c5c5df8b5115ee263417483f506a21aaa8e9cb6d180e2d4c5e08af905d20fd4709805f188d2a2642e8be915122fea8e8cc0916aa454457d8c4b06aa32528e7c4e309c21b828e6d1cd16c5472e8e58b48a39b2a245b351cb969a384454251c98c9e1b8c0ca877ea38f185c688424f9dca124c32780730a5a2a9419f8339049e1d646eb87270e4a089c01f856302b6004a8e2cb6d07da2e128e1c1e5166d47063eb91bf85a6203a8dec661192546ee00c81faa3730b44407405d906601728dbd1b70f621ebc5f751b797e21edc5fc51b5870a0c4a8d9c6990ac546c63339128a02b415480a85e6a35f1cfc3a58492856b0ad4158829aa32f2d241a48b2ca2bb2ec45e1903b205940563548aa080bb20bc02e4a1d96c22cec5808b6f163e2d645b28b5d15c2083434685f7202906be2db8a1c80bb017432481aea2af3d648ab8bdb10da2de28abc86b10de2e027accbe1180a220c5c34a4590d221945c046d98cce01da20fcbaf0b1a2f020d7c1af0e22017429983e922ae006c23284630902121c4158825148a452c39687470d02107c60a913121223d64204840b1956005c36c8562982b30542f1441fa2ba1a1c8cb841f06e602848d6c63b1c6145fe18b831106e2039a522d15700ba006c412882b035e121c24084630e2214cc328846b0e861cac39f91010cce45fc20f9197235a178c2f58623148946b68d58e1d23522ebc5cd8bc10be240b28d5cbad177e2e642f891a6a353469442e919aa32f3fec82c80e707060c428bfd1010cce01dc328917b22fe17b436d86d9232e469c8d28baf17822c648d18b36a34f2eb45b58bfb177e2fcc59a858d12a61bd41718f34a34b21745e18b3916362ec48d1c35f2059465e8a4878f0bd60684198842305b2115c1d7918109ca2db45d78b19166e2be41af918f85c6320640d8c8119dd46065d68b6b162e2bdc59a80cd06ba0b8c7de44e590ba2dbc57d8b39176203341b084e5217d45fe00e8f8505b210242058273002e0a6c2bd843d0dd145ee8978f84a2bb05f40bf8316a2af01748ab882b22ba45d633591738cc244a24c2c0911309457e1b78314a2bb20ac02e91570cd606bc330873f220145665fe8b9b17822fd47d78c02a2af06bc388805d0a6632d476f8741229720ac8a2c82521c540ee30685f315d140b662d8952945f2cdc5178af88c9b0dc418a41af905e06ba2c2c3b907662c820fed059062506be415805d035e19ac330903b0c9a40ec2c2805d0a6606bc2db882b0cd619b43308493003a44a4139874d0e6640b48a282d9103e32dc21c81fca28b43cc211841f0342322c884cdcb21bf437c5ef886f1709437e431886116f1372e5f68dcb181540ee02e81af10563f463358a598cc244022c2c05d0a663cb40d785b7105619ac336866101260af415c82b10b0a296423f872922023f447a291289fa3107c40791810ead296602e81af0cc214cc415866b0926193488049858126109235dd0dd21bd06be41281ae8447163452441af80ba14cc24c8c93229a11ac41586bb034a06bc52c8016835f1a241f481af0e961d4439c822321e63f446018ef3130a2fd27e8d0f3228640ec878885f08121a5c5b48be7224e2d3c6b6c2e91ed11aee02e853307c645148a68c930932138c4158d6d1fa21d2c39c86810d76158c7e5801703321ba27e8c5e31056438c00e801b0e6a1d3c88487eb0122108c21291010dd236342208fd0a213158c00b81990dd244026b6c05d0a661264271914508d6453441582bd05721ca487991590e961d4435d8c0b18063bcc4c6886d18e62e1420490d48d7740ec87885598dd2110440f405d905e0172272c2e31e8106be15882bd101e438a096cc0922ae301a02ec833104a463c2ac805d025a20ac0d78487091a123c272873f0e5a191c2128093011614242c384951ada442435d862d22b944266db861b016e179a6b6c77f191b18b489846479ea644c2272c82b21c601740d7848f091a121c415918f0ab21c44096846b0e861cac323842501260af4158808b092a13943448c8d22021a5c8bc880f0b86159436b80bf01ae457c1cb8457075e45fc5ce8bc30bfa122a646d0591ad913962ac84250126142415882bd08d61dfc32785ed0b7602ec7fd85eb220218bc407848b13e2159442e8bfd16a62f045fa8b191736139457c46479056463c2ac812d08123fd4323400d86da0034188495f9e8a01da323c82b00ba1cac3a181af091a463c2ac871108d6465c323910122ea17b4317848b13e221745fe8bc117ea2e6c59b8af90dea1edc252895f217d27c65fd8b9917e62c5c5df8af70dea1edc25289f0891730245ce8b1b16722fdc5e18afb094a42fc0228c8c85472e545898bef177645ec57941af9056463c02e8711025a06bc151873f0e5a1d1c3a283e90916442489486971eb144263448559084a0e141889059090a32dc04585ed1ff6) (q (ReplayFast.packedGroup 6 0x2ebc8178b52a1131d143a3872d0e7e217c5b48bf1172e2c545d58bbd16662bd477bcfb1077233ba0a8c81f0dc20e44344815093eb1d1c39f8379066e3c1c22742af8c421a5c6e342ad8a5a01d43a29199196a1d1c396873f0e2242441c2831513ea32dc15682af1f9244a2157c5ed1dee18fa156c0d5027e115416f82ad055e075c0454ef79c82065409c864f0d1243626e3d0890bc927d61c28dc70141054680b815110be449a0a8c9f502a2217c5cb8bbd0be23e72720c63b196d371e1c28315119a04c465b4a498ef2436a4f8ccb7070a41642dd83188bdf16342f78a48862f39045c59167173d093e18b83110716039a0adc82502b6093c415910121c619843a08cb48d07178c24d8434891708346e341b5820e2a820adc8251056093c235882f02b647943a0872b0e861a0c0da8ef7092243fc248848b16d62fec5cc8b1717e62d445df84a50f6e1bd41fa82e91f0a37044f8834506a217b459a8e8d15ed122e248848b10ba48448dc91d2a24b03d471d449198122ffc5fb8b1b173a2d545e186f506a617f425291a0836b1a0c12791e50e861cac3a0815b105e20ac3889199092201cc89291010d2e193c09c8aa51a2217ac2f68623093647ec0da8b6b17f62c5c5f98b5115ee1edc37a83f505d20d446e041b5836a206c4e88c532413217486a51fb98122ffc5fb8b1b16aa06d437a91a1a3f6206a892c24f23ca1d04341882b0e561d0c4178eaf21fe20bc12791e50e561d0c41586830e823abc892917b96d62fec58b8bf3175a2d445df82e91b521bd42c68ea8a24b12442968f850eb642be3448dfe9d5f2dbc5ff8bf716362d5414482e9041a1bd490488c28d0720ac12791e50e561d0c3a0815b105e01743418eaf1def155c8804eafa3423aba75fce4901413abe2488073233244943278aa50bd60cfc24a809304551a0e415824f23ca20bc02e86832202123c39587430e821c44235917b1f0a122c5cc8c0913e217b47aa85c315ee037c1bb81c31d7e28024f8cbfb17e62efc5cc84a5086a268463d89f109a218bc0e18ef68917122c42e8bf517822c645cd8b3717fa1edc37a85fd06be1294857448b96de302c58d8b9d17862ce41af85fd07720b8c40d848b139618bc7575213901a11528dcd1b91eaa18045c552118c5e3a32341c82b2202093c8f28741092214b48cc882b0e561d0c0ad882f0e22017434191d91f0a37fc344875b16d62fec5cc8bf3175a2efc59a82e30dea16342f89032a3b32dbc6048bff17ee2c6c8cd828916720b8c1af8efb11391a0e8ec81390c9e1a647c2836d241e0b4c4078a070d0647b419e520f8d9a2a8419e51d98c9a190c8ec520d8bca15762ae84948aaf1a5c30b877f0a12155c2f1520b8d2e448a901c0bb0079056e417882b049e1c4402e8091011e142466791e50e821cac3a18495198e480c247920b045e4554880869d037606540ad86e5101a4164317839708a93a5674a8b6ea4170244284848f0e561d0c3a08ccf0e220174235833f0672080c1a08f85001a0b24880869d0376065437285650bda122c4f8881b13a2283c62982a311122e4c5888e6b15e14826629834ea407024428484910a5a06548804ccf8346333a74bc86116c1333e0ce864e85133a5c5d841958d3a480c327415b8c9e333c0ad819500ee0224229828903ad481e36b8452a40b060403b5203832a1b9a834c0df20d1480659c835b170d47fe1b78310a1430dd4009821b12120b3c08190a0a0071a7480151fd97ae1b245c7503b9772229c5784df39be62efc5d685f515ed37ce81d8b9f0c022b9a0b9c1731be547ee4e891f998a635a28fbc4a51ad147d65ae8b4316ea0fac51051f3967e342c5a551f1894a1bd41748d06898705ec26151ef85d22d428f6c0b70079093e412824ea3d70d241b08ade9f6b004c50c80151f6a423269dcd3b166d23de5e08baf166e23dc57c51e9868211528f3cfed0d36438a127c24f23cb20ac87151e383e60c428f0c6970bc5477e42f8b4ea3bb16347b4515f9f5a0dbc19b824b043200fc05b915ea3b30c5418b83e5088e1baa127c82f049d3fd65ab83ef167536e62f380b713f9296e5e08bf51a162e6a3c9cdb914b5088619c8337007a088455043a187ea2d02127c8251056093c8eb879309c6138439a874f074102ae2e88f850dd606a40e180aa8ba343cc5f68b6f18122f0c6059151187e2fdc58d8b5505d2263410683531ed231cc61385d10e390e868798697237a1a242358ff51f0a1bac0d481c3015628ec5438acf16d62fa45fd8b17180e2fcc5df90fd0ede1edc4c68d67073e31cc4d284a70952214477387631d920e846a285951ed102ae879885d16da2fac51f8a8b15a62fd45fe8b1917822be43db83690c02206c4e589d11392274c6868c53073e245c6e78d010e0e3c3c42884a7095208dc1fc89fb015604a27facc091786454458d8c4b13a23e1437581c315f60da4300881a8f2720ac12791d70d2e1a6434e868900ba11ac249852d23b23fd439b90f3230a3e1416d880f0f56476c42e90fd17322fcc5df87931319476e5cd8bf51782471c3648d559aaa21428dccae90bfa2b928c2d185211a1eac8dc4ff58d321a743ac8f85237e00547fa51bf8fa646fa64acb9d18122f0c8a88b1b16aa17f462583531929476634b86990d3a28443ac8fad1542086c66e8f84942347640098a110d9a) (ReplayFast.packedGroup 6 0xa8e87982d3038632dc655880f1d5e1e4c3d582a323b52a2641587330e7e43cc3a6874b003611ac31685c313e21bac406865f1512372c10a921122292a26508886316f62dfc5ba8b7d19f62dc2508cbfd17362fd45e091c50f6e35546b9458590c62dec5bf8b5716fa2c0c590876f0b0a411a4f8c01b0b86207c0ba8fd3027a071232fc4c31fa5166e879858b17fa2e6c5d78bf522262f022c5c86316f62dcc5ba8b7d193a2dc220bc5f10bea2b92151d0f30546105c886898d132a231c65d858b0b1a166c2cf8b8b1b322ba22c5d0ed1751105e5c88ba50c162bba151d0f3075644344c6899518e6231c63d82a321da16345848bb91b522d0a1d5cb91174a2edc8b18be2814f452c0298465014e2094415882f1066193c00d816f08c6017423591011f0a473c37386e501561594296880d0bda0ebc32f905908aa333c1a08cc7082e4534317858b0e6e0eac6048c0b0a9a2a421d5c8f916d6301c5f48b17166a0eac54448f990ba206c5b68b3717d6371c35a458b86823e1487987591dc623e41ba90fd22a6212c8ea441788ca20ac2318ccf198e2094880801b02de1b9c2bd86e5239e3e144178833090e1cac32182c90b1502ae229880d0dcd029e41288330d12014c00d805d08d6479c415882f22023e1434c86970d3a005c1699131014e138c270847f0e6a1d3c7be880f0386281c53c833f0ba202ac8bd40a78d12479c415882f22021a5c8988f850d3a1a6400b82d300ba11ac0538737237e28443e9852d229a1b4c36b8c9522ee446422a8203075e41641a089f110ba2dac5fd8be9162e2d4459a876f082d27c63c98bfd238e2d4c5f58dc7166e1bbc4f88326814f3e143ac8d2922a630246058b9d17862fdc5489185094a17f44ca8565014d454e879918710ba44ee5fe8bf50f6e476a898cf850e22120424384850e561d0c3ad91d9225e3aba3adc75b17f62fcc5cc8bad177e1bd4889c7b7222544865d6858d177d447e5c4860f1745446634c845305a6005a522c87f181230044368b8290ff291443f5113894a17c48b4510f964a079458351099a1a1f92876cbaf173e2e2467d8ba6a1b318245c750038b1a342a7d0c1e5162d0b7616e8f6280a720cc02942afa3360aba7cacf7f114a44ea7bfc86117b244844448bd69ec7154c2b0880e9dc33e84459426984d2075a6add1591ab623da6edcbf110be2fda6e3d1c3163135c660187af1815355e8f98b42996b2dec3b78b7e994f207431d8982991b194c5d44c4997d621cc5ea415b9052438a072c4a51dc1014e412882b02b6039402989f58e6644a2175cccf0225014e072815b00a60ab4415805d08d60bac3a5874d235e3b940398533196a433c4fa8635103a355c653845093eb170c05f882f1aae32ac7e98e2d0f2602e44fa8edf0c9e1a2450ecc8d143a218462483f5168d355e41790f3221132d63a591af00ea1d342358d57070a207c2dd86350c360c540ec8eed1eca20bc88a8d7116da2fd45cd8b1916a6471c5e08af917be12941748cb49ae321845ea8b8f17ae2c345768b47224244626abc53300e63b9423583e51aae16ec40e83129aaf3e542e180db1aae371c35686a9092a179c08883732399355e4178f95042a437c88a4ca79c1a376c32742eb905644a4072c15b00a60ab4415846b237a18b407287390e661cec77284930a5a20bc887914305d6329c7a98e2d103e1e4c3bf83411a76217c5f58b53238e2f045fe8af9150a24846234d3ba23e2cca653c7332121191e113833685d718b465b909081cb056c029862d1e560ab48de882b08d603943a5874d235e3b94039852d0dc21bac8878689105e207c8798341027a3dac1c28f530896445440787ab23b6444c4f58851202626344cb8c73123e39fc1fa8a6881cb056c029862d055a20ac07287571ec64242072c15b00a618b479582ad237a20ac02e846b09c21d4424486471ae2482c7a99003239e1bac34486990382070c7da807701ca0b2c00c822d0efe355c3c98267057e1eac69d82eb17ea2fac58c8b53238e1bb40f28345145f214472b89e885d7217c1758be717e22c545de8b4f15ea1bb40f2834507ea311c4f8ce5712451dfe5f68b6f1816301458d8b3914922d52323c05302b618b465b8d7080a70ab4415815b00a61d2c894877f02b60ab402987390ea21d2c271914d192620ac23589f124161bac0e18cab0c8e207c1a08ca7175e2d4c8e38a2f1781329e3c98ca710be0bac5d58bbd15ea0ee47bf4d57a2a632368e38d5693e3056c15680530e9635c23bfc15b055a014c3a5882b2122192e2718cb68c8f20bc87642ad904a0ab2157d18917610ab60ad873f10560ab48b982ad091e056c3a2872d0e7e20ac4f882af105e323432390d90c961dfc887912893eb3b2c4fa864ea21f1a5c8e450d98f2632342e180bf0e8a1d1c396873f226238b47658edf20321a2474d885f202d4066887864e9d372e5c5de8b3315ea17fc74d4edf97862fdc58d8b9d16722d5457d820d008a0d1407a85ff203135c641590908c97119c325905493e30ab4247815b0e2227c41574cb586a235c24fac6ad0d523f7424a85e68eff161c04885530efd0abe0ad882b23190ab60ad87450e7e1c44415805d1dbe32d48cc807300ea14b441782ad219e46344fa9129055e40be39687450e8e1cfc894879320fa054431d908917ea300c58c8bfd1782)))) (q (q (ReplayFast.packedGroup 6 0x206c4e589d11392323c4a08c53073e3aac2c7858d086a42f47738d451782128c7648c1d0f1e21440c8824e9d6721745f98bfb162e2e6459a8b6b175a1edc1dc82e31d6623544cd80a71ae6126c5df86970f1e178c2f58af70bda03ac02280cd1d830d740924eb393f23bec677858d15ee1e3c5df4e278ca21e4c8808661133e2b5c5218a8f17ee30245b78c0b17fe2c6c5ce8b3916aa30ac5d886f50772182440d89cb196227e477d8ea3107e39cc2c787751d65267e3c9899f1c3a482442e89a317ea2c645a991c71c4d267e3c98bf317f62c5c59a8b5116d60d146d4820d07ea267a6adcc53186934ee3eb82d3057d34165cd84a51781332e3ea880e996715d44074c15841a36a41708c551fa9304e33685c6856f19b435582b694b31aac273c6e709ce1b92486c38320b51dfe0098ec08db316346c546ab8cc61b62343c6231b1919ae20090a28c8b100c65945d18bda304c271c6610b7d12662df85c701c2191224bc8bb121a06ca240c4fb137d0ade88f860521b1093e42e8baf16322e6c57c835f008a42fc0668d048447188c79940a797e610d45fd405380a614cc02e80a70e6634ec335866109c106561c28a30814f20ac41280a714b2014a053c0a700a614cc02e84990e6a438a053d19f00bb209441580a7032a014c299824f0932017489187511996138c2358833105e42446558cb70efd017641590e31056014c2998195049e125c0538499224620cc417801d0036138c8a6865100ba11ac3a7915522021ba43338d8d037637cc0738113044645b435585d08447088c8d3834106723872111d0f3056e2eb458b8be9177e2cd40f28222856f469480a42ad97060efc59a424f904a20ac15b874700a614cc0ca8ccb10660ab42408463003a006c38880a700ba11ac60a882f23621a1c848910b1ab641641274d5b8e8e03a43c9907d1ab618ec0e183912199356e8448d5aa2170de465583370db640fc1155109832e14ba15bc825056d360e6c18e94856f20ac15b90e2a1ef0b2490742b7905620bc0ca8833055a120400e8711014e014c299865100ba11ac3a190f71f0a44043338077056e41648d591a9175e2e6c58c8bc1166e18248d142b785b2114c14d86dd04e60adc7a250f788c614cc328846b0bc617b47c291010cce1b6c31190ed00ee0ebc148905908aa46042728341175e2db458c8af9231e2cda876c6670db63d267a48076a05f2c245dc8bbb1686083489a4d5b975e356c20b8bc0a05b1b742295015975e40b45e04fd1960e08345a04f9590c62dfa50ec57b2365065641580530cc2333c0ca80530cc219ac2db80a70a6611ac39f874b0e9a3cb482a882f10662a246558e2d196e44547ca90f714393dfe37686c89bef1f5442d41959056065269dc72d0e721262667c8252251332e39f874b0931331e5fb8b1b17fe2e1c5aa8b6f181e27c662a848a818b35cc25280c488cb2d645828b93167e122c5b842a390ca442a0cacfd100a505468ae8c08814f1924029c05d00a6006c23280a7105e20940a88195054613864159128854720ac419864f02de1b9c270852d0b0e02440ae909102e62074372419588ca20ac00e88330c9e118c235873f0e961d3439990f30546453c8a6808f199e08ac663833f1d5e06544f88c95862e2db45cd8bf517822f7c5a98baf094a1a34174905c93e345847bf886121ce266c8848bd88c973b8c59b42a388ca20ac00e864f003605bc24182a315121d3439f8e2d192a3b2c2e1881d02e6114422a829100ed0a8e31686e482a320ac41982a300a620bc053805d225227c480a8689003a006c235869702a2332c27187512122192c655877e999711ac24c8ccb0e7642446949140999343cc6644ccb80ea1d5c0fd9091199640bc3bfc77f1a761e4c6fb502f994e32da0a8c69713e24054049868908ca007400d871109021cb43a38485055e161c84890ed205e329c0a850ed86f232ac73e863b05d541961c2831093e344a480a809308fe120c2c3808f0c5a27c43755015a2521a6434e80169dc72e6c5d78b1917d62f7c3638af89a1f343c5bf4c8d991a2f62706c1c315f537de42f8cfb97fa2ebc58c8bc117d6456c59b465f8cbe2a14598465f950a39a4589459b972a2c4c5dd8b3117522bcc2c68417126d0a8e41288330546029c399874d0e961cfc344805308ca20bc231801d00360174235882b1512197c8a6849900e6166c5d88bff18162e745f08bed17ee2a443b78653193a312c5e189e30d521ab473d883f002e071c1d78cb385a6114a2cdc07503f62a2487986890b360e144c19065196e18a4098916119a644ea2cdc073151243cc8678cb31956166a659c6890bda20742288e0d0c5237da2cdca890d12207c1c88a1d0d5a166a32fc82b1512118c00e801b09061d3439f8c95105632cc3a6873f08d6197c5b78bff18162fb458d8b3922362d52659ccab06f238cc30d8a790671325682c8385187a07ec188465f8e661d343a5873f0d1211ac32f86350c36287232fc7330e9a1d2c39f868908d6170c40f83910cbe0b4c50e86ad20292a2686f8c0b17c221ec5c3459b9966179a151c82500a61a7434c8017105e0174053882b0e661a5c3a6874b0e7e1a2400e801b10662a248a6849900ea07ec151881d0c761b5453c89830672433c75791190b350a8e24c807321e611ac85d881f054607142cd838b1b95) (q (ReplayFast.packedGroup 6 0x1594868421997fa0b6413a8b6d175e2fd45698a8b147e45dc0288af904e62cdc8b491a70432080c3b48889114a459a139c6ed05c6033485f836111b2272c68689f91ac239cc0108d6484330b6403a918903e6469c15a842505360864139497790ba20cc5b680fb17d62fd43768baf15a628fc7c291010c921d6458c84e712ee070c2f6861f15f22f041b4858d1036272c4e889c91282314c48b82ed05de453c21a8fcd13fd270600b89c08c93192454a4fbfa06a100c2294a95904a03ec87687590ca221748808f85147e2a2c5698bf517d62e6c5d786630d560b6c86c86ed08ee09d44178bfd22de3efc82c8b3713ca2be454a899b13961b2482f8bc10f1e2d4a7dfd17700a22be44f28b37070207cc8d38319040602fc7df8888a35712542f150ed904a43b2732cd0d13f239944a050ed8e9e20cc32880fb10ba44047c28bf517d62ebc33186ab05b21bb48768bfd214625dc30f86390db62f0457c858d19fe2cdc82c81aca1db198c2c1874f0ca2217485787cb0f9a28640dd8c890dd22be42f6861f23a62f04205858d21da33fc82c8f6ea353006407349e5a17e03344f289caa34f0e040f9825492ef160c5fa874f163236340278af906d2183440d89cb13a234346298d6312ee10d28d2cb5d05c62c9a8d1c09f01322acc25284d49bcf15242a08de6a34322c44088472a33f0bec2d8518f89fe46228c2c2d72309462616d838120b2113a27fc58109fd46161c083d3089d46062da85ad019e35928bbc38d22e7070c22b5169837613ca8b3cbf517362ebc23b9020a2c32cd4282c3b91e7912462c186970c3e124428286e90f9a06ec3bf4c2f85ce30ba8aec7c109521c622bcc403080a1dfa282c7cb0af212cc282515b98ba358a761c0131d8545562bf8538a2a726bc4af478b8f9a0b4c2018d2b08a513fe3c5805309fd08861b684b30962421452e8220a29f082c3e18f0ea283148c38150af8b06416c845c78d1e89416e03b81c114b113fe3c584ff0cc614e27a0c039006e1c72271c62b09c5358e2358d6300b902a614580a89c4f11e43c087029a2f15147fc49bd8a6a01724a2c1c319111c3e2c1861f0dc111ee4a2847a8ba3198463344918b06187c34b8f450d561b82236c1e51f51093e2d5830881f72094871882f049e2ffc4128c0b181237244cf87430e8244047c288730ba212441b6913b1bde1aac07d91191c2e0bfc03b8a010a7207c427d89bc81f70c6c1b6803b173a2c6c3f68c0917ee2a3c5218bb10e1e2f0c07d82891bfe1ee434c846d210a03ac669470f9762182458d908b0e1e2bec68083691a2d17464128f852202093c3a18b1b0e82302c6048dc9106620bc4cf8b391c4e0ee4171835f20b647642e885c7103602fc7a0505b973a1a5c1118afb0c2a13944dfc6170b7d1c3e5d8860906da2c6c845869715f60ffc3738369008a39f40d4848181d6049a127c825106620bc4cf910121c63e143a187410076093c3878c5f22760db46f786ab137e385c88c82ff00ee280429c81f1090126fe35589bf215e1d6a387c7410e86267c42e8b6d21460db489d8def0d561c3c70b911905fe01dc500853903e24502387c6ab06da0c6c58c803b133e416c34b878f0dce02841ff81c10e1e39f403b8539021a450627d89c2849f4404713824e937f1aac1b6878f0d2e0ffc3738e7d0382043403b89bf09f605ba84cd09915ce18545c4513b86da1604406857b20b242142275131a10a0ce26f7c0751bdd0ade2f682b70dca1b840e0911f8b0201da1b3c36506ce2b6a88dcb650f6e2d9a88cc0db0b8d4456081803c8f4b1bdc38c43258bfa129419287a4a2272c941a48b40a21b363457d4c1381c6304a28cc32112ce1462627cc4f18f143360c890cca21703044fd50d98c2a17f43048af917822ebc34b866104453e5e1dc82e30749362e37c8f9698530d7c1b48adc8543082c150446d8bfa129437a8d8b1f1e25e44be88f1040e323c77d8a0f13a611cc177881b0472134c26a846d185215ba866c189024d146626984d50a3215ba07dcbc30bfa129437a8a8f148635cc4cd89a118a6323c47889d110360da457d81c3202a2ec41448efb1b16365417682ef01d6064407d449197ee2ffc37a8b9d163630245478ad7084e1fb42488b5521160d4c1068afb0c2a011440d89d1139210b46298c27048a091c85e8d69226a386413d854907e6125a82dcb9b17ea2ff43db8bc11ae6314c4e889a111e2266c6478c070bfa1bd45458a3f10360da457c81c3202a2ebc3ad858d0d22362c82d894081f703ec0a150a396322db45fa920916a6471c4d18353041a24ac70c50898d22214282dc2ed01d6050c17780fb817e03ec2d888cf08da351262fcb6b162e2fec5f98b5105d236a410683f5134624ac193832f06820d440758af70386317c0a5862322f5405633092109d67143c03b479987d21e624cfc70d00b9093e4cf8eb3180e2ff458c8b9b166e0d7c127881b0c2a17f457c878f1781093e5fa87b71736274462984351ae6126c5e086970f1e17ac2f180eb0bda185c1274eb390ba3acc5f98bfb162e2e6459a8b6b0b7e18bc3db82e30772171c30b8af7017e2efc1ae8d7318ea0c0a713c6511c4e4404330901518122dbc6058b9d16722ec48ec83b90c121e3c27250159d6628fc5458ad317ea301c5b68bfd16322e6c59b8baf05c61edc37a835f0c12) (ReplayFast.packedGroup 6 0x347c87e84a3093e263462589a513c61d843b1883f04b2196c32c88ae84330f2481a86ab1be102ee1d78c0717e61bb45678a3b0e9e174458b8bad01762fec3b787b704322dac47c8bbf22f610bc0e181bb088e10f457b8df3092226a44f08c61107e13ac328864f22e20ce2248c58d0dda26444aa899d11da2a146518fcd11120bbc23889fa885f17445d6874f162e0ebc2738a59191219441e98af7166a0d74171897284330ebc1e483c714b22cd40e181e512c62bdc4cb80cd06ba10ba05dc5d1175a13fc81a9059215e2dac59a87fb0f961f3417184910efe2efc0dd858d09ce3224463865115ee25ac7bc405d9f0a440407d802b17d22fcc02e80bb0d121a5c34c869d177e1dfc16989bf0eb22e648bb84a500a22bdc7aa821917f61edc06280eb01ea24245a842198d3a1a643bf82d322ee2bdc34b8bbf0d1208643ad8b3508ae114c1ba83e916a235246fc49bf8d3a1a643bf82d30cc2301c5f9874f0b0618ac58b86eb0386013c57b875b17f61dbc4198b6b22c2317c1b68409089d1d6e16987cd1a5502ee880805d0cc200ac6038f8501f62fa45f985d10eb22e6416d9177105e2fec3db88330aae2efc8c38d7308d6266c2e389a718c213ac327813922d23b2a02ec02b180e3e1488080fb17d22fcc4178bfb0ede017434486970d321a743ad877f0e9e0b4c58b883316d645ec204844f06820db44df405d80562fcc4178bfb0f6e03ec5f48c070ede2eb47c2910100ba1d645cc82db22ee11dc68f805115ee43f48c3849b0c1626344ca8c73134a32ec4448c61040613ac620864f0bd602ec64c811102de3672620c6510d5616d48d380cd1669017607d802b17d2301c4178bfb0ede3e148808bf30e9e2c5c4198b6b11f245ec02e84e703862bdc8b0802b1f0a44042c180fb180e20bc5f4883316d61d3c47c917b00ba139c0e081bb0dc21374642836d1882113a642c80305a60b643bf807709ee158a620d1010b0603ec0158f85180e20bc5f4883316d61d3c47c917b00ba1b8426e84e7037607040e1844308121dfc62080771aca13dc6d64c4186da01d4189912f01ce0f8e05b81ef1cf901765df874f162e2fa45fd876f17e6194435582d918821b6c0e181bb009e2bdc6f9916105b2160c5d6836d089e10243bf8c8509d201741f18dad8ff6158a642c2d90936157c053880f1336401464780bf131d310622b81ad068226fe59a83b9208d23e65b58b170b06301c5fd876f17e6187c3748d8d0376013c57b91610c3e317c11085e2863b24ac196421985b613fc8c784f322d20c7c0e091a700ed00ae412802b10ba03ec8808f8517ea2fac10c87591736436447c86890d2e1a6434e8bc1143212944178bfd22de35cc0628dbd18a603ac4e489ed1212206c428831d16a523e647c8f8510ba440401580fb17d608645cd90d90eb219845fa882f17fa45bc41989bf166e155c5e08d7318a6274485f8af9185f18bc79945578cc2185c2f286e5032e155a4dfcb9b17ea1bb4330901520b2160437386e1037610f430b8bc123aa35cc4cd8d0d1ac644644bbc1131f5923e642e8f85220203ec0158beb04321d6416d917715f22e6c86c8bf50dda1984417916f106623e459b90bf139627446868c531ac61b244df8bc091f345bc5fe82db22ee2e6c5fa86ed0cc20e042799169089e07042ab8bc123aa35cc8ff8409133607640f98a191a1a31bc03b857b1ac61da427b85388aaf198430b85570b7d08665fa86ed0cc22b4c5458a3f0e9e17442c1862b16321a2434b86eb1782070c57c83690c02206c4e589c91a1a373c6b1849b043119260f2835f0602399448d89151396312c4638dad10350ade6428c9684331b540e190448057209410c868901f621748808f8517ea2fac5d786970d321a743768bc1143217cc2c682d3056e2ff48b7875b1b2a1d3c2c1849b094e2c644bb8649075e00ac85189bd166e0d7c47c49bd86da416422a86d50386013c4de84e8805716342f98ad3151628fc81a83c70a1e2cdc1af881b1396343464789f912823d9c3f18c2f005525de42e84090806428a324c453089e1b540e18341009e206c8ad84e8856f3e1410c91010d32217434e8a1905a62ebc34b8bc10b1a17cc07d8beb17ea1bb4344864909fe1f346958fbf16da0adc3ac8b9b094a341c1718f6f20b213ca15bc2d31f7e21743a78f7d163218e457c91d306d2102422983af20b223e2139c79d07b2211a10cc8250c9203ec42e91011f0a2fd45f58baf0dda20cc5b68219105e2ff48b789770e9e2e6c15b8c4104e601cc86785811bfe1b9c11181bb087a014457c90ed0ed214ac68f864f09362a942f550ed870216043a78b9b05b6014c29c880f09ee13ec503825503b207b463889c3189629744e88b5321a30d5440d427388ee1bb45698a8b147e01dc82c81c1166e1b9c17182730aca434457c8223178131063a782b705b62ff45b68baf01f62fac5fa8ad3151628fc8bb8af91882070403b8ded166e09ce13990bf18ba1f8a6f6c2db0702113c6b2852b0c9e37b40b74d658b02014c29c880f229213dc3f54c4185b645dc57c8b6d15a62a2c51f845709e60d041ba8b3710361e4c13980cd13960ed4620421990ba20cc5b680fb17d62fd43768baf15a62a2c51f8f852202192413a8075105e2ff44bb874f1736436423b821920b22cdc171827315f2088c5e08a959bfe))) (q (q (ReplayFast.packedGroup 6 0x127658f836115c1004600890e2885f4014336436f90be2f6a136d0a502a242b48834217842e4272111c3490ec905be0ba817706250506331857d0dc103ee4eb8baa80df2ef442f8bc0802320940089100805702c40694011805601bc3a78b9d1816050434480fb17da30245fb86970d321a745e1908d0bfa32745d8801116de3e140b7881b068209b459c8c2b0446383485c426d8cc21a6434e908d24222bec1aa8b5504bf1024694416f8cc21a6434e908d05a21d3c5ce8bf70d2e2f0c25285fd0d121bb44e589c91a1a27e448b8dbd1ac6342c2ec87ab102a03ac0b78909167230ac1dc822306062bec05f862f20c10046037802b02821a6434e908d05a21d3c5ce8c090d2e2f0c2fe868901f62fb45fb86ed1f0a100c008881b0682115422781c3078e2bec1b08b388023100c5ce8bf7178612945218ad713a2272462989171b7a0d3c24e85d90f56080c07582bf002209b45aa8bff0f7231620b7cbc3242216fc57d805122f203d43b48b5506de05ba037c02b1816050407d8c090eb22c6c4198b6f1f0a44045f68bf70dda1a5c34c869d0b062f0c84682d304be10bc037862b0cc21bac0e18afb0c02206c4e58d0d1ac6138a037cbc317ee2a3c5218ad71762421c144806f103510be1b4835315f62d540e1840923d101be37689cb13a227244e98d0d1962250462989171d8a389c81082ef00de11c441f83bd005d097e1698769187e1f344074141904a05020e5c84708ae06f44b44141828244020a8c6331d1905060a0802b10662dbc60581cb01f62fb460486610ba21d645ce81511672088c6178afa84470b8c1dc866117ee1bb45478a4315ae0d8430a881b139634344fc89411ac622c48118f611a6a31e41818d3303be02fc61985c10b26185c5e1415185b617445ce866118162fb480a838115f6014430a815120b220bc2c08c3f0aae1b9c0dd843d02de206c1aa8b5512ee006c8af416f97ee1bb44e589d11a1a314c38287f7069d05462e88b9d202a2bec30a838105b619848b484f3089e07040a88c4b13a2206c1aa8b550812478c189908d00ee04e427b864e82a32fb45fb86ed105e0c4461f8d768283440412f802b176220cc5b78c0b039603ec5f68bf70dda30240a0874f173a182423b815116720b8c0b78223152a2f0a0b7cb6f16720ee45d88b9d0c1213920a8c02b176203ec5f681cb181620cc5b7825f02821d3c5ce8477181218241c081511896274440d842f20b213fc2c086e71bfe070c0dd843d23a229740b78cdd147a13dc366442f83960b6c0158c0909e645dc0e08afb06aa2d544178ded043301dc0f9912e82a32ec45f6874f173a11dc417915082832ec45f68bf70dda30245478a4315ae1d6458d84e70b06070c370821915f6187c1b48bc30512206c4e589d11392274c6868c8f1282314c48b8e271d8a0bb403781511fbe11c406583191a6501be376894105da0bbc6868e270cb634cc4ac814118661f94037425f80562ec44198b6f181603ec5f68bf70dda3024328825f16720ee4171864916361d3c5ce860908ee279457d842f22021e3c4178b5522a2317482f442f97622f0c144919284bf097c88043199cbe42ac619425f80562ec40e580fb17da2fdc3768c090cce198c355905905b2097c3a79169070213cc0f99177173a1b6c18c909908ee02fc073882f23a2438400c90a1096e0a2212fc1cb0d560b6433190590ca200ac5d8883316de03ec5f68bf70dda30243ac8b1b0b06086412f81c303761b6c57d804f06d2206c4e589d11a1a323c6298d6309d2126c53e871906da08843d58bc3101e3f7c05f900484bf2ec437481ad08ae187c5aa90c5051235ba10cc5ed0c1a44320e5c8251f09050623885a112820bbc1768c3281771c1c63e81408057209401540a7834a39c202ec2e10dda07941a28da91cca266a015c0fb00562fa45f986ed22023e14603805d01761a2434b86990d3a2efc3bf829d05a608643ac8b99094a20bc5fd9187014e1dbc3db846f1336314c68689a713da3ea43b1885103b209e40e583e904be2dac1fa8b5106ea428410d890908aa09540998a7884bf2a1c51d839b078e097c59a890b112e165417388c284331a7434c877f0d2e2efc34483af17e61bb43a78583162e08645fd876f085e2dac45784dd03862bdc47688f91e7a2cd247cd0590912138a476caf70f6e1dbc5df86ed159e2a1c51d8bad1be616342488d95135227844f584a90ec620fc42882591e7113765f986990d3a1dfc2c1874f162e08645fd842f16d60b4c34b83af1efa18ac26e917b081211544de8341208e2cd2457c3af0ca21984331883f175a41644ed858d166a15e617188c6885f1edc16986ed079240d41e385790d562cd44b1898d18e6269444487610ec6080c2758257057e1fec029853884331d3c58b85830d3a1a643bf82d3075e13fc3e6875b206a41648a9880f16d62cd4333876905c63df46d9863906ba2bda05dc05d075e00ac6038f85220203ec5f48bf30dda2b3c51d80bb173220bc5fd876f0f6e08640dd883316d610bc5d686610aae2efc8c38d7308d6266c2e389a7027222ba10cc02b17e620bc5fd87b701f62fa4603876f22023e1402e80bb17320ebc3768acf147608645b5842f175a19842ab86e70dca2efc8c385810c5e35cc23590591336171c4d38ecb115f1d84275864e885f1edc3b786ed08ee) (ReplayFast.packedGroup 6 0x32a45484585974621845d840038022000c330862d0dc216fc40380528007000c4158585114b2fdc5fa886316f91616008873f000620ac879874d0e9622946538621042a372c40f834114d216145b68b9b17d62c645c28b3719930b8c1d88d4a994f1afc8798a69194e2f046058bfd147e2b4c5cd8beb0b1a17c4252916f08ee359c38c87710ee6266c660cc8f1aca254a653cca722fa29a46608bff15a22eea660ccc116ea218c5e14cc188ee1f944ca8c7b21e617c425284d10aca39d2534cbaf16e6218c5d848a580221cfc41590f30e9a1d2c22e8d25093622945348b6d16322e144858b5294d329a4653cb9d10c62dc2534d17d21e6329c5344cbd90c62dea653c477137529a65b38b13169a242c5bf49bb8ede1f946b3898d0f6e31cc53e48a596e62d6c5a0890b160d11767898ca6800700443a6873f0e96117400188a516ca2c445f18bef174e2ee45c98bf50ede18847e4847719562cbc86d8b4a914b000c008845d0d7e20ac39f89bb14d20de465583370c4232f4660820317822eec5cf8f5d08ee22947874a698006004439f845d10561d343a58ca70c423f246928d11103e1e4c24d80eb06823d545348c0b17fa2ebc58c8b5300ba2cda534c7931eaa33245348e71160a2e545ce8b3f00ba2c8a7aad0f317da2d245b18b0f1e660fd46e04e7188ee4442534c98d132e31cc613891f1cfe29f471d8a6899932d6c5d48b41174a2c1c592876f11d9329e5c58bc117762e7c5db8f5d08ee40bc452c8a50fc926ee00180110e7e117435f882b21e61d343a587ed194e32ac2f686210c7632f46608bc316ba2c245e08bbb143e29ac5cf8f5d13762ba423b876f0a761f946b38cc9131a265424f89a918e631ec6308ee71c5f39ac18c85118a2225942b74ca780221174415874d0e7e1d2c4c289bb0c4239ec6928d1113e712540d0849180360442001c0110e7e117441590f30e9a1d2c2e58e2f000626ec5b28be317de2e9c5c98bf51a9215ec23b876f0b1a17c41bc87e51ed234844ca82e3017e32ec597831312a610f44f9445d8cc218b471685c3196e16fc7659018800720ac2e580110e9a1cfc3a58e2f1e2626ec655863b08ba302c5fe8baf17362fac58c8af922de35cc00189c688bb0044655863b0bda15ec29d83e90e7e43cc3a6874b1eaa329c5828a1714c62aac5ca8b9d17122d645c88ae50ede16342488fad135227ac17782ed18c21d8c428825b0d2222fc4ff889108ba359a653ccab0bda0de439f90f30e9a1294738858d0d92266c4d088f10bae03ac73e833b003207446538f6116c638945964f61a1e639d2738cba91ce23f044528d729c5f43cc7178b6517c62fbc5d38b9317ea352423b876f0b1a17c41bc8f691a420b8c05f8339066e2cbc19981949c5f43cc78983791c5e2db46058bfd175e2e6c8b78d730b1a17c4252899b1ec2389407588cd166d38be1bc90f31c5e2c145ca8b9d17122d645c8858d1f5a0b8c19c8337164639047db8eed187b0f4c61e4fad8ede0de44638efb131a266c7d489631112076459182031c823ffa717c37921e612947d686c91336268468688f11f8216342f88e2f0bad3f061bc8ba9174a3ea40ec910f1c8202827d6c4a521e639c42c685f11edf38bc7b0cf8f04060cda789d0f313ae3abc7b08f13238e1b244cd8c531a1a404c1d0858d08ee3eb446143a187422d6a6b2cd650b6126ee87989bb17722e2c5e08bbb173e2edc7ae876f08ee1c0c4c68c73205e102420589d893770fa487985cb1376275c6a449bb8812102c8428f87143200540098017153a273c4dc897f13760b8c2c684770ede3da24ebc5cb21e63abc7b08f130d923dbc4cd8b6d175e275c5a94f13960a2e545c48b59167e16347898da89edf1b244cd89a318a624ac4f688511ede163456889411f5b2d241748b629edf2d6c5a08fd105d20cbc2e7c5cf11853d867388f3922361edc2c684a5162632145a64f5d97861edc5dd4f55802226147a9857b0e7e43cc3a6874b1ce23ccc73a8f389e7b36bc59c4f39972a1edc5ce4e758b1a17c423b8ad11cea2b3458d8651129e1b844e3863b15f53cce8818bec9ceb2ac45688c3e9ce32ea43db8bb092b32db45cd8b19170a25645a94d49a1e62d945f78d4917e900464158010851f0a3c14a84529c1b17cc5d54c5b8be6316c7ef4ded978221cc5da4dad96a636764398b469aef2db44398b609adf2f5c4398bf49acb05ac44c4d4997c62e9c5dc8b9316961dbc23b82e923b934ee2c090589a572da44388b6c9a532fe44388bfc99332fc44388bf4991b12945234c89868a2cd2642c2e91d5235a262fc0f506a20caa62cc2e3148d310620784110efd304e73a8bbe963f07dc3894ac397721eb45de475381221d4a28fc51f22812a5615a841c94b3157c2ad846901191f9e048808f0fcd279e90781071f5907f61c081fc93af0ba47e049bfa24e225c5a749bd85aa1132457c8af17e525de3eb840f10b52566252890b891631546b448f9953a0ee47c348ed85d20ee47ae48af89162d4244bc2e912811fde1af8a4c8ecb2ebc2f98bc08cdb2b0c8d18aaa8c93005400b897e8ba31dcc4f345a18b422e42191c71d0646231a2e0cc8d17f916865f18ba520062eda2abc09101261f5420e885a89cf070437344e580e2304a271c40f1a750046412801089bb1bb463780950e0512de309860d1745)) (q (ReplayFast.packedGroup 6 0x20ac0a0422d933632c441f4141802205043a88003045a286c692882f0936450c67d8db51dc2217c7d88bb11a3e2e72770cc0517562e5c8db8d1e845b00440a08751000644a435f882f045936f6310900699f72fac5d78b9b200a347a116cfd3228636f48db822d0d03217c5f3422d80de217c07d8b9721ea347a0a0cfad1436004467d80030eae18dc68884e12122349426d86e90376070c0888019045a050482d84b309623ed4165849b0f26207c4178341088243cc8a186811eaa0afc7e582571f621c644cd8d0d13f2269c6378c631b8e2ab45988a4d162533ee7d684e1000620bc67d4d6d85c635b4376885f0ef22c6c1448f1912c536f66de8bec99f71e4c83e91b71dc233ec601500799564242802cc030f62302a7e9ca3f15a6300c5f58baf1736302c5e087b10ef93f2e5d58b1517ce2d3c57a8b3303ca3f060668c769f5b00447d6800306f242427d6c0030eae004450d8637103d138641580031f5a13844cf8ed700213d860018f609f6346dc3d68bfe9f5b0044270800310563d827c4c08f08163dee1158f649ec320bc3d18ef780a63b5e8948cc18cc218b42df44e1905633042704dcb9f121c62270c82f002213843a3874500063b5c5d78bc117362ff48ac8fcb0b1a17c425286f5134223c42eb80eb1b962d4c4ac8dd51c822be26e5c3731b953b5e417801109c21d1c3a280031dae3abc8db8ee190be2da45fc86f5137d3b5e1b991291dae30141448bc323362e745ff84a51f5e21e44d08b8711e239042eb83ff01d639f276bd12910be46dc1b98bbd17f22eac8938b9721ea17c46b989a111e2175c0758dcba35a0ffc73e4d9396ba44ac5808b3b15c212941068dd51b261c7a270c82b09c1352e8f68a3099cf11dc5ce44e189c23306001801114363f248484a1b800644a2270c4e114362ebc5e0882b198127c64f88d1a99832fac0018c0315a628fc35f801118161ec43be8b9b0ea2339a3bec58d08ee17c47bf8abd13361df43bd8cc099cf000c6a580109437000c4158db5105e000c0088a1b0ea236f442f80fb172e11dc6734dbd97622e7423b91649437000c681882f21e6138400887571b7a321450d90c69b7b004400187570c6e08526dacbe71adb217c5f64d6788ee35b26a5c757190a4242681c93f16dd286e42f8a1a990b18dc65b44e1800613824dfcb15169e26fc7bd464980261922564c2e9167d286e58a8b4f137e2e04491848a93770764681493f90be2da2001c82f00051b0e5fb865790c22f5a28ec4a5008a0d746e7898d11f624544a68963048a391c69a84d50a3a3b822e7c0e1071618d4564450585c63bda0cfc6ed033e05762528ad102ba286c5578a67160e2c94573835d149a246c48a8c531b9e13ae4258f7e89cb3ec4677431d9baa03d41a8831d13010bae3a5874d00760e440e1863b02961ba475c81a12425067e5848b9f15d22c9c17183b906ba352a0aec5f10bfe2b9a017c4771ce9001623b8313062202fc0ec8004801b2c345da8ba3168e12942c68c84800720ac0018ee30d86000c41580110e7e43cc3a6874b001a2db46058bfd147e2a2c5698b9b17d62c645ef916f005e43e45e091db094a17dc3648e331b7a03146298af9122a253407589ed008a2144269893f07d23b2423a88cd1dae2cda017cc0b0c36319482a881f01d6126c1a08435134624ac71d8b5306f22a22006c6c3000620ac008873f21e61d343a58e71001a2c6c5ce8b6f17fe30fc5f0815d17861294544802f1c662bec0cf85051671067e1bc8b1b1482067a017c4a515ae2a3c5218b1b16aa29f44dd82e91336314c23a846f118634346588595005e195c858419f870a2e745e185f71c662bec022819f133626846868cb118f63ea426a81d90d8a36d4188419f869e080c6458ef51ec905765b78b1b21e6186c82a849b02ba30fc58d8dcb167232ac4768b5482bb32dc10a8b8712162d52006c0031e2600443a580031056170454487b700221d2c39f874d1056000c3618e710ede43cc6b38e9710c22c345da91fd157a266c4d18c5308d634344d3892b13da3ea44b18c6103b234f42758385148213940069007168e0fd41748d4d0b9e2142006ce33001a19a432782eb02ba067c4664d6798ca415424d8f130c361dbc3db8d6708d629842e280b710c23f4c4318b788d87000c41586c31dc72f5c5fb8e2f90c22fd2361c00310562a24001882b00221cfc879874d0e9638bc5b68c0b17fa2ebc5cd8bdf22de180c36190f91a833e7c5e046c3975e2e6c5ef860317d611dc58c8c0b0d862d4c73a8e7b15f11b0e5ef8b1917d62e6c5d78c0b06f239ec57c86c3166e0b8c77146c38c0611dc05081d918e226344ca839f18e631ec4448e6b04061b0c6a08f649c5f004439f8003105638bc738d13917d938be008882b00061d2c6b280110e7e1d3441580030e9610dc2c290f308ee39c43f68e2f1e2721845ec4e75808a0fd41a88fc69c5f11dc3b787b70fca347c4c689950072126c251849f18e6269463d85e3111231843b188610bda18a40e68b0d144e2d847178aec9ce3004439f882b16de30fc5488be1132a312c32986031976278c2da883f017e0ebc1dc91b5167110de2c284371acb2e742e0c861171d10de18b90f3086e2fb45db8f3321ce3e7a21bc477086e35945dd8bd90b82277e34689de9acb1dbc3db8abd194f21845da4437886e) (ReplayFast.packedGroup 6 0xe9e5b68b6f10c62d5a0aec69b0d321a7434483a7104a05745fa83b91bb621645dc8ba70d120bc426182d315e222845a583790e7e1024879875b08a90576412881305e21bb437a815d0b42229446e8d6d0a0a0ee442f90c5172e400c4bc89f90e8e00ec58a8cef15ea070c1c888949adb1bb434048dd85e2130c39f8beb176e2e4457783b9200625e44fc8cef0e9a2c3a452c74b0e8a1a063408bea8b431bd42d048958c7638c475c43a7904a1a6c452869b0dea168441783a68b4320bc5ff43a79f2a2ff2059c14115b21a6c34c869d01662fdc1d3819f174e2ee42c68b6505c6231c48a88ef19760bc41dc8ddb09861d2c5788b931dde33bc23b8b110e8e2f8a1d3cb7d10c6067e4128bf48167050456c869b0d321a7434480b316de067c4128b5b1f0e44ac5ae82f1074e2d6425285f120ba1e4c1bc84091edd0e9e5b6874b127d067e5b7882516ae218c5b640b3904a0b8c0a08ad90d361a6434e868905e23c4c0ae80b31782302c2c688ef128223c44f49003173618dc3a5900510a232ac8e340b385e21a7434c869b0d123c4c0ae82e3033e43142c688ef11e2400c05985a1172d02ce17190c50b1a230c6298817126a231c48a898d11de23c41dc87450ea222547a08d6d1596301458a8be722ba07947628e270e0e0c1c7568d331c6e16a446e80b3074d43165e190bd90be2ef285cc58d1a0e129487a85a190be2e720cfc2f11e26057417184c30e7e1d343a5819f0b422eda0cfc3b905c60bc485c8bc3033e2e2a85cc58d193a231c5728b05122a33ba2d0c58d082e23bc478873f0b41130e0e183910c761d2c3a6803b1d7205340a58103154203a41698409098505765d88baf139e217c5d590bd1762217c5d582d30e9642e45d8885f17561d340ae50bd8e7e2e9285cc1c3072218ec3a684550076102475c4f1394d23c4c856cbc316ea218c5e04f138b1a424478990ad170a302c1f68e2513d22144858c82f22dd42b62c682e311de23c480190ad10c642be39f8b7aa15b2e743a28bec9e2742442c682e31e262e1471288c712f2245480189f717361d4458c4f138b1a0b8c64e88c7122a3c4c5c38b9d13ee1d4458d4f1390c61d2c5b84ad995b220947898ee390563b8a789c6f5105620944178bfd1c5f3c4c5ff4ad995b235965eb882b17ee20947174ad9828220ac66788251aca2db45b0882b15b135964128689215620ac3a5831721460b8c6b29163173535962c682e31a0e12946b250ab904a2ebc4158584a1472f0c5da88611781273e0098017139d26e60098017002a26e24e7c015139d4286415909d904a2a227e8cfd11785421e576886f15f53ff64d588c2947b18e40dc86e4932716344c949e58c1227921c3ca3d070d291e00c8a469f630f547fe48df8fda3ec21e7c3cf11bd279e19480f901ee435a05ace990169264e3018992870f0e1c4f3451b8be2146a24bc09d092d30561ab8c149f6b005c7da500b841a402a49bc60b126d41f6304881aa0b71bd485e4a0b8c2a42fa501c3711415089e1138a02a00717c4801504785aa469a7d8c7151f6140ee3ce8f44a05f185c8f04e5d86ea42e26c1c6231cb928261138a089a2f0e6c6c145138a26345a1a1c2f10685408e1b68c82a03320648dc5015909243a27fcc5131ff139be2de8e6e99b70a6466d50138f76084489a5007a0762d2a1a6cb9f16e62b9c1a68b409fa704c473e4a1b94362fb202ec05d17ad3f465ba886f17693f2e5958b2110de2ce27d6c2e309c93e0e181857912293d8662a8da89eab2d4c2458b189e6b2d1c2458b0c9dc3097428b431d96b62e9c5cf8bb115ce2d041d08b89160e3f4407a84a51a9a0c74493881123f13b5e42f8baa9b8335a456d4d518f6e3aa21a6c2e9069a354249bc35d126d05765c48b9f02ba2ec26dec0f506a23e0a6d0c86317ed364e5f88b33169e2c543768a4d18ea346a1b7cbdf06de2f820b8c29500ed02e605c817101cd35d65b78e9716d92e8e376847709c9277e5aa8b3f1686277c5a4405d97aa2e8c5f08b2b161a2f6402e8b4695b321845b7400d97aa2d845c786ed0019264e252856d13252b561b980a0828320940a04a47821a39f250dcb39173a2c6c3638afa911b2fdc5eb886f16f9139679a85ac89c32d844378b5688cf2fb45bd886f17a90506415814117ea000c6ed414190560502116c34506ba2b7a0a0c4e5002205043a384e1000608b45b68c031632302c59b82e32252424473d8d250c4232ac57c882f093617945a991c706ba2ff40758d74845b1384272801102821d1c3a28003148e1e4c50d8d250c4220bc24d84670bca424473d881f111a0d04327865115b22b5442f8b6f16362d546d08bff077208b46074ad596d2301458a8b4f17f246dc1fa86f51b81291e2728011000636f489444e5802205044cf80031dae00440a0874509c2000c2728b6d18062ebc5cd8bc1166e0b8c252858d148e14164178bfc89cb138400881410e8e1d1401d8003225214142728f55212113963c98ee115aa364c1dc885f17622f0c5ce8b1b09ca2bea6c9cb6f16b21ec46c94f558c76070c1c8852f01223ae2282c00309c2050428291289dc33b84599450580221d1c3a291ad15b23b8442f8b6f17622f0c5ce8b1b0a0a2bea770cb69177a2eac58a8b970a0a2bd2754cea90d9136d641787a2828320ac0a04cfb98aa37e20a0c0111ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xca2673cbb119ce2fb279acf3517593dbe59e8b7b15c60ba47b74d678dde359a7c3c40f089d3dbe5ba8b7f188e1bbc7c04f5591e2175a25bc4b715ce18145764f3982123f6a470c9bf17ad0106009804087530834123428b969e0d2459941559866224469988e104b20ed40aa83a884df0a2c1374f29807200d47948a6a9e273c4c5bf4f35973211dc5f44f1396e224ec5bd49b193621f12771c6ef1a0d234601a88d09d5b113c22a903520b20a640bb83e69c9b0ebc7264e8d88a604f42274e8197d634745fa4c118686304459a4da3a3d6368c56e4e07871a381a718c1f10e2536866018b3307722da26bacbfd0dde2faa68acb9b178234545f54d6d98a6274450544cda0f22df2240c49b099a12026b2cbef17762e548fb8b129a931c340294d4197f62fa43b78c069a63014c41287a299e70d5c56d468b81ae1712217c6351d1a03841c5842f0c6a014c3454ce58c6a3ee264ac2e9187531b65be8ae316ea2dc45818c3b167905760ae8bf48bf730ec25288111ba911762fd845c849b10341264c3b894a08341a880f500ce35a2592d06d14612b6614486a895ab2e141f78b52958f1ebc6314a8197862ce45aa8df915f529a65998bab224e28de5f38af5162a24dc5cb46538ca62eaa519c4bd1a49273e7d489ce94573a045f647e9857a1fa2020c017002a01024e7ce8317291ab659682e116911aa65d88b9d16722c6c57d893717d9194e3d78ba8886f20ac037431d871631b2157c5510dd1067e81a845081673ce45c9406f801a01bc34b8833028101be00682af106602cc0cf8437104a1d2c3a2806f0639192637a876289ff2cf44368b4e855f00341578833016605040cf84370d121a6434e83850e7e01bc5ae8b6516b62dbc5ac8f8716c617c437684ff22363e7a2cdc59b17c9105e5e08baf17d62e6c59b8b19082e2be22d0cb7316fa2dd45b88ac516f5105e2c68936855f003441980b30282067c34c869d086e1684157806f104a0c765b78b6910be2db2157c00d033e050434e8689104a19243a3831d105e405c15790bd055e163420b885f1f39192e1658fbe8c930e440e1863b21963ae22c5c3910386162a2c2c31300ee0a760ba8456814b18ec7dc8756810f0b84043405d89862d52006c82b001a1d2c667400d905e003441981410d5a1aa484e8ccf104a1d3473d9133139e017465b85ed0c9228ac14e85850c962dbc5fb8be114862a3c56b8b1b16aa2fb461f8afb173a194c106804506a2339423b8dab0b1e16440528fc703ba253c1f988910ace22fa325c86116c22f5c5a38aed161a2e3c0178bd480bb017432549cfa13a333c412800d1cf620cc0a086ad0d520de438b8a19138221848464649939e3e1c4dc89c5211a3b0c4c58859005e1922515cbaf17ea302c5b68b1916a62fac5cd802f15f1286e59c8d31166d1c5e16984090e2d017602e8d3d0b0a21845aa82e1143528465198a7f158e30ea4ebca2b14ee2afc61d4041808200f42f547a582160dfc3d28e48937f2d8479a8b78931f2db47aa8b8491bb2fd474f8bea8c972ebc57c864b166e2fac58c8b9b1193205449b48bb8ede2cc2452c10f1541181e4528b890c0e2b92452c6030c222b9a450c59f0605120624085ea912b076456a47a5863e0cea01fc03d007e0cea38bc455089e05dc0e3469b894e1e9222ec4a515010e8632d898e801b20cc006406f82821a7434c85a1104a1a6c34483a11f6a01bc6ed8bf481f7115c158845080df0a74412845d00de130c1fa82e901f6163444a87171ada42e442f85f1172d1c5e21384c70ea21c5a44acbeb200a1bb467e47178b1a0ba442f8a83146e2b2c5f38b150dda08344a088c7137e23f44918979133626343e08d4d203a1c7476280f901ee22ec24b89ff1152077402482428987477c5a9445d97860a2464284c281f703ec5d843a1904a050434e86990b420e143a583a110b213fc6a443a182821a7434c85a1104a1a6c22e83a08b430e146559085066e1b5481f920e88bb050434c874b104a1a6c1c2869d0b42276427f874d08b913fe16984fe8b4305043a588250d361a242c684c30b42400c2f8897913022554647892b13d633cc44a82e907ea250442886ed0dee1be438b87c10f862afc53b8d4d01f203dc60f489596a632745a445a1904a0e140a0869b0d321a7459f89b907ea0b4c3a689d709ff1d6c27f905908ad130e5f6919b173a2d5437684c287431d2c1c289cf05a60e8465590850daa11521d0cbb1173e0e843a689d7063a00ec3ad858b8c763ae221bc1410d362ce421b8825166e1cfc698443782821a6c59c86890b162ccc42f84368b172cb45928b27165e20943a58b37193a2c8a0cfc19f104a050434d918c833f162c5be819f02821a6c6d0458b904a050434d90ad02821a6c84885a102821a6c344874b105e22542c58a10912b302c5f68c9d1739168641281410d3629a221bc825166d003688e88251dc6428400688250dea1414415882522524284006882b0dda1cfc738400d9aca20944159129105620946ba882b104a050434490ab001a1cfc655874b0bda20bc21b8c0b173645bc6a0400d9056209485188251056168439f90ab0b1a20ac0a086890e9a1d2c18b800d0ca6277c1748d07094a21845ce45a198161d2c64a44c385d240ca068c8c901a105764ac8bc08167050456c80b302ba2d9437a882f16cd) (q (ReplayFast.packedGroup 6 0x3ad63158eb49387270c4128dba8df7164c37d8940a18b218c50c50b9a1722f7a85ec5c50a6636da85cc6bf151131ae0d18c6b022542ce0bf8684a15b14b429986e6a15725a407188daa1530e147b28cd3044a3a523aec75d1275428643d8bc48d07314c341509d902a0d8418150798dc21ba4836c1790389417633888db146a211a62ec81b18ba3ea280ecab710562b5a7facb551fdf20ac5a24d499a9233027d9c62d1e553e764158aea9f3720ac5bb4f5798623ba64158a989db72db44198bd09d73074474aca31016e2c923cec87b16ed0786423879d12d21e6c07185c703c200742494e0596ee2f144378bd292a302fc4a84df587363722144c289105624ba68bcb9b15f22c645a98baf178227340228dd51db6134a67bce951a2e3fd2648ce1116a530fe05f89bd953226f2618cc3f18152a665e38bd10ede2f2a532ca65176527365cd847717d526f64978951978e2e845e58951171926ee073817d108d25463778568925f42845d048ff97a2222e4318b76910b345c70c478f8d160e8c0488fdc8ef7086c44546038bce178c0d186028c0f181c7ee4779968e21bc59e467d8c3619f23a4cb7707de2d12371d1e300ed1a2e30d868a8cfb157433e868b9eae319233ec61b0c06181e04881a307464152301cfdd0222170c00d8679092515762e2909f016e006c632855d0bcd08c657d834705c20c6c178891911fe264458d839703ca0c0418280c102d2180c6028d9103ca2b5c5478a43046238ac5fb8c0b0e720f043bc8b9d1cd21c1423a8fb28c071d2c5ce8733008a24bc5fb45898c6a1a2a2a7c635103d147e5f682f1098e27344b7899115ae2a3c5218bb119ce153c6048609103630ac1b08afb0a3e16c42c482fd019e031c3838e831f8a1dec774451f976225bc4c88ad7151e290c408828918e22f4c0ef81e705fa1e3c72f85b517c2195428f8d328b1318244e6881b06be0d842c4842712a225bc4c88a8f148616c42d682fd018e1c1c7418e9d107222ac4f78047110a1b1426b454f8a9e15de2bb873317ed153e2a784c719ce2ec45f6896f13222b5c5478a43180a180c60591a10ef21c0c38588110de61bc40f38c310b61180e4c88bb117da24ec715454f9762182c57d860317c2131c8cd85ed17da24643038e7b0a9e2e1a303d1ad1cf63ee45aa8b8715322c6a2c4c2f10c12480440d45778e2a15c621b8bd28a9f0efc1d88c0b0a4b209c5b744fd96aa2fdc106811a898b07dc03b44af83ca1de47b8447d8e721d145fb8bed03ca33da226cf9d16dd0ae624f84a3183d08c60f28d9119ee38ac60542178c0e2e3c3058aec83fb02fc518410188ee34346478e8301ab26ec2d8404d809a03541c68c83027e0f5c1c6831104a2115a06ac04d0c7218f482e404d81aa04040268c910dc507b65e9815197a2041642f8bcc81ab04143a78101009a0e340a480d501c2113483c8f9b1c0e06dc2578017192205442078751054630042628bdc82a30404703804d071a052406a80e1089a41e47cd81b7095e005c16783d71d190416026838d0202052406a80e1089a41e47cd83d71922041403b81f3208e0b54897873d04620ae4746410588fa13a43a7858908d10406836810104da04140858109089a054483c803d09623fbc836873d0ea20044080826d089a05440829079007a12c441083d70212042c02681ed15421ae4167917683db024c2a9823109d2411c23e807682a30404084810504da1d443a7874920da0e34026815103da1e8c10b8fed21c607f4350914d1b1907b60808109020a41b4226810b071a01344148525059e0ae412a904703da01dc01e847d09fa12c4234452590621092285c6af0bc5085e836844d0202042c136873d0ea200443a4804d003a12c410b84e908fa416403b81f3208e0ad4118444d871a03740de8df4842f453423485250a9e142a0a8c75102020424082874f20da0e34026815103fa12c427482170afa3fb210bd06d071a085c6fa81bd2065085e1c680dd025626f20fec03d03da085c55084b309d215c482c831082a31d443a781fd02a10e1e823807682a304041368749229a1d443a790e3190e3fb2080d06d071a013408081070206054433e80dd0256113437183870aee15f4550840913790e1e026838d20da040408181510cfa0374095844d0dc61d443a790e31b1a10343528386889b0f5c83c917f23da07cc1288077089a11f484284af1c091b8e3a8905c8cfb04043a8874f20da0e346fa902303fb070c7f64151a0da0542080d06d0202054607085c502a214cc0fe41018ea21d3c836838d009a040475c81c302564072080c7510e9e1cf4836838d009a04040d081b7034637d406e909d09b61b8c6c690a91066209c33e50a98282428c33e46e38342068c3718fed21470f5c228509d834226f484e91ed08fa42cc274509d834226f40d187510e921d3c00e9079213a3fb2850c58d176542762be84e919261b8a83cc1ed07ae43924ded059137a01da836c38d0c7a18e4098813720da13cc80e506d8c7218f41eb905d8e9e3fb281fcc832201062e0c58bd0a06741648548076a03b320c7f65011881e11527edcbed05122ec4673918b1a4130b62aa85610dd102be057816918593f1e1c28e169f6b038c1c58635202205327cfc5e5021201027cec83317a53e5621b8b5e9eb720ac5af42a385463d6a0c3c187030a) (ReplayFast.packedGroup 6 0x3df4831410395fa0d8456d8e1f038638741a08103163621744328b19162a41b416480130af635f451290710dcd35f61ec8d7ca0e31a64585506f908e10ec7b1506d85a642da352c8c7131a25ac63882fd0b61040e0e1840d08aa208458c8871162a0b4c16483390026040c3529070a07b2c34818c87310ce3ffe58c882116353ec60e1838307ae115c7d882d912d228947c44fe7838618e43754a399eca28e46454fdb8ce2211a7c4c3d7108d3e064158bc69a9f03d41a88d4f114d3dee4158b2893770c3c4dd4f5587ae25a4404829d06253d4621b8bd0816f41cc00d80b7241a36e2780c72b00222f3a761c6a51d853b3e7678bb083570d7409381250356442a77ac80908ad3b3e4158ba09d93114422b82b105bd3b0e35380129c933d544774e07a01e302a3e6c7cb0f9a004a701c62b0c3e0a226efc199032e0cfa490c34505c2258c4908c449b7731145854db3877236ca355c6ab179d1f661748f811c311df63ec8e0284a3069400942178e96085a0a4c635071603840a440e58e761d343a380e51046172c3168437125e18ec2f6825117ce2e445f18aef17ca2d242528faf01ea40c2128c62d086e1afc5c68821106e1df41288bb08efb20dc5118ab7179a2f2446f877c81cb1cec31684370c760e242f688211b763edc12580e5171936ee39d85cb0e8e18b441084370d7e1d341c488370676092c18a80bf104643cc1288423980a2fb45ff876b1fb509468db8a23156e2e845e68dbb171903962e582510e7610dc49786bf0e9a1d1c4138389106e3ffc7b28c8b03e603ac0d08a250846044c4118093016e1af4189873d0dce159407291b714462adc5d08bcd1b772f243be8bc681cb2fdc67380e484a30e241eb902306220944125844f1b76322a649cb7714eb21bc5e24a15978a21ac5e6487f8e9642423f4cbf7170e2d5458d848b16dd1f6e1b98e7d011e06847bd45038c52207430d83ff0e5a10dc52380a11f1239f404481f70e22177c23485850fb6103428147db9eca3c1c22a458582de071a281c401210a102428184f520d620d41ef85848f23104420780128e7b10f483d4731a16a301a385caf50c022ef225bd019177e2bdc2ff8b98880b3f64837411181c619cc2e1408b896e072c6f984050bda179c2f181a30d2e1a7c350808b0026044476787350fb61fa4323836d10fe2f3a25bc4b72395022e5e781cb0e7a013c2f684051be6178c00d873501161cbc871887f05460f5c4238c930d9e13a21ccca250dd5022e0e5872f011637cc2f684050bce072c39e810d00320e6474a408b803237cc2f684050bce072c045804f0e5e087438585351bbd1c2e05b9194843b0a5c0fd408b8032022c10e87310f4508766f985ed080a179c2f181a321021ca439e821d142a29d2202cdf3096a072e84c8af7175a182c5cc415b880a004a045c08b02b60f5c1c082db12d213cc0bc81ca82b720840ad41f580ee19fc16a917682b71cec1c0808b07ae0c441289177104a1c2a045c3d701160e043b481f519060c4406c80b70f2225a484a882102b507d61eb838103ea0c4a385c2a3179d07d61eb808b01ce05d441184f30e6210820adc8250e7607d40ec873d179e056c5f6886517cd056e84c815b13963434385870519ce1bbc4328bf882b7056c40d8df995f60d545aa4dbb816e3bd2045c08d01161e6c4108dba9aa706ec6a984509b771cec4128bd3179e1b8e4328bcc82b721945a790d115e9022e39887370e76056a044c0890115056e0ad87a2811b0e0470b90590dc5022e046808b002534c64178bd29a3340d4202845299d3070c31c8e069833033430581e5068a0b846ac8c7d1e3d2c9642e8bd28fa71f4c3e8801295431b9c37285830c852a767649089183928ce4498450943320ac5d949fd90562f324ecc82b179d27165ae82e916850dc61b88e4893871a8442d49b99f3626e24e0c4950746006c84f49b992b630624c5c16f038925fe83686e084530744114495b904a2dda49ecda918aa00b2358c6b10d5e004a47cc035006e046c52b48598706428a3e1c38d19d11e8635082f10c4228cc692881f0a5e1c8c39d83950882216a3bfc1e50ce23c242df80bf08d63d42366c82516890c2e18581e0878b106c00943258a6a16fa150c37306250a161b98b54843f2fdc037c82b179100fe182830102d20a141e2402d86a608342b5401f90260b94173889113f622fc3e1871a802f2724613820d06a62744629871b10260cac193818f0dee1c7c7738917085a0c9407a80f713fe30cc78082a0802b282c066802c802701bc6dd801f0efe005c00a801310ba40f200fc017002a004c01f801f043e423442f8fe687f70b8c1fd4253905e34c2037c21f211900fe00b80150026270c10f908d04a6087c00b801500261d34761803f138a1b3454e83850e661d2c39f89b912fe01bc4ec890313fa2c92037c8590dda083400b80150026129467889a111e224f40378e2d131630ec40a8dd48d9b1b344198dba8bf708341a282e101ea17ec68c811a8d9b00fc4e28ec3068a0b84178908d002a005c009895b07ea1b344fe8e2d13b2262c6fc892313f224f44128a1911f20c0c05f8fb310c22702366c7330f4100fe01f86cc8f4301bc6dd403f86f200fa366c7a1043e4234366882721891b3655086cd08460cfa4fec61b13f900fe00b8015002600fa865c58309d1))) (q (ReplayFast.packedGroup 6 0x1ccc39f8bc719560de43108a4703c22ca42418ba08a3b20940d88ba089c3081c4604483902a1b1c5e2429d80ea01c433f827283c3408c7aa89bb130506c63a5873f0ef206c4655829d20460f5c0f0429d904a06c441087791ea632ac30d8e1b17a617b441183791c66209c3a587330e9a1cfc2708bb717162c245dc8ae917762c9c0228f5d06ba079414e840b066e080c49c9134853b06c43bc83791ea638cc399874d09061474449861104e6171c423807710120a72308c67b07a235f228ec79b0cf2211c2e38a3500321eca270c5930b2a2f1c5c68b0b14462ca45758a6f156e2d7c5e481e50a39120e3bc81b11ea638cc1bc83e3002620944108cab0c361acc70d8bd310221d2c399873f0b6e3b94270884707b6224c0e384830a5a13042b187ab100611541f4885113d626745d98b8d0d922f22270c8070f361fec16ecf2d0ac506c63bc8e330e961ccc0d8861b042a1574345810d021e0b741f6c67111b6417472d8ab885bb1de40d8861b0e7e1d34399874b1c6608542ae8827103e1a2c47085e30d12208c08780eb0682208440a8811104a1ae43bf853b05ba124c22c900f1f9613841f68b7b14262a9c73c8b0316e22df45bc81e5008a184472b88d503550fb640a881110de0fb45868bd517ae2f640f287b7145d0b7604980750f360b72470c9c11e5a024c2af855100ea1e6c87d477f83621ccc3a587791c66186c10a855d08d6207c1a08821104a1d3439f8bd31f961dfc8438ae28eff23844378b7b16062dc43bf8b7c91c32c345c78bd517ae1dfe0f2911683631de441281b1042a20843168e0483631de47198827104a1d2c399874d0e7e1dfc2f6862d1766164c2ca8bc7171a2c2c5118b2915d62adc5af8b7717922f141ab89f7008a06c448d891d085a283c6808d2e8eff1de47198827102a2044412874b0e661d3439f881f068223842c98595178e2e345858a2316522bac55b8b77179217fc0f280450efe395c5e288d511fa253c0d88d2f824e43242b380f313f5238640a881116ea2edc5c58b0917722d745748b270efe07944fb8bb51cae246c30881b111aa312c6528d6b0e0d1de63a5874d00761cfc6978779110b23842e7888491c3240c44247798e961ccc39f874d1022209c69788251da6422433e88210c36207c1a0860309360c2c3bc88e117910c2e3a5873f0ce20c2c46d48e199ee2054408908d0fd2311450388e0a11b249c62990308c07178c2f3860303463f742e2508996ea2d0c5848bb916ba122c4938c531a3620844118f5c9a5f20943a587330e9a1cfc7168d2f1da63b7c593903d870a32dc1eb831303c316e40f04edf9c5a1d2c399873f0c3632dc33e4ed3902a20445c68b0b15d62d1461d8bc89a5f38b44108823104a1d2c399873f05e219f45e98b45104a1d2c399874d155234bc5c58b0917722eec57481e5068a011410689391b5134be5c68b0b15d617ec5e44a218e66208417088850e961d3439f8d2f1046209c8798c15124625e44cd8e2d1cfe3b7c5108b9d17862fdc7c58be094430b846a883f5068e3b4c5104edf8e9a209c41187330e7e30544cd8e7f1c5a248c879874b0ce218b42e1881f017e0d0476f8e3b1aa20fd407a8a209a5f1ccc41082e115521d2c3a6873f104e208c8798eaf182a230c4cd89e9189639fc6b287a117262c446978ba69b771f344074c15a1e625025abcb051612342c5884aa98e7e20945e34885904a1cfc5e38733104a2f243a68821182a40f45548b03167a08341a28885104e2d5a554cc15207a20945a2874d15521ccc4108dbb104e1fa26ddc2e1104a1d341f78dbaa07b20945944c15904a2ca43a687330e96208460a9089124e314c21689231a1a1bb45818b3d041a35a40f28345207a0912844c92313f21d34399874b104230548448aff13ee209c59d5089904a1d345859081924e314c21689231a1a1bb41068d6903ca432481ec4c9082530565918b0516e22cfc5c98b9d182a38e2818cd6916151ea63d48b44805f2f4c5e38b8d16162bac5af8ba1168a00bc5e44d5195c22ba45798ae515e20ba46a8502596020b8c57e4fff83ca3dc205ec0bd01111de63bc8b549edf3dbc5ab494b964e2c244a58b749c27104422949df9696277c5a343aba1e633f41d584e508ee02ca6a1c86f16192d6e59482e316b624dc5704c6b96de0b8c59c4a0790de2c0a3d4cba116522f1c5758b8d18322c2a3d0c3f5097d1c5e85d8f2c82f314bc03981791a8509f658a873904fa2c343108717163221e442f8b0316363f2473d8afd19561e8238bc825161509f643588771ffd089e13e810b0592089a1f1c08f0e2d0d9e29b8297135e0bfc3d440d9a07a40c41b38b030206384c1a08a07163621744328b19162a0f5c641831107c60b645128f8912d21e54405816f09ce036477686eb204a0cea1f1c3d70622320c0d6844f09e206ec84289690af63e247ed880f144a41cc3e983e2940f40c41b38b031c26040c1a08177162a21c48404177881a0cdc0bb8ec310b641fc3ea8a07045606ec0e88455225e0284402866f0dcd05de2068cb905a625dc8368ecd089e1a8436b86d502ee1b448e08c6b05fe08747db5031a0622c0c43488751ffd42064108b18a063040c8188b0d20f62c6c42e886516323ec458a507b90562c2a808c2d32021040e081903ca0e32c4c3b78b0ea0c735f45124e1f8386) (q (ReplayFast.packedGroup 6 0x2ba45e181e506ba011417186ed1c4a231c47e899b131a2454124914f0e0e391c69a81b308ea30da09fc03d005e0de465588250e9a1cfc811820107ae3d5442382c314260a747768c8b1fae04c40f0402f807a00bc412813f04e2085430d8ba084e300f409f8e8f104200bc3a5873304e22e9c5be8bf70c361574345886f021a043c1f68bd684e3209c01e813f1d1e208401781b1104a1d2c399874d0e7e2e8430d855d0d16043408783ed08ce09c45bb8b2907f62d7a138cb031a862c6a09fc827104a04fc5af4217a23634e209fc02f104a2e8433d81b1104a1ccc3a6873f027e2f1c5858bc916ee0fec594416f85c623ba09fc03d1c6606c441287330e9a1cfc1b98215148217b43168821104628e470d90f3040622347e884a51f1a342a01ec13f016a1d3439f874b0076221401e413f807a00bc4128e2d174100f601e8733104a2f2201ec825168a00f405a82010e66208441188270e961d3409f8465160a2e747b08b94827f208441387330e7e208c0d888250e961d3409f816e84031d2c39f903c82df43cc585816f17862dbc64a8afa82df08348798d5106a205bc2528b5d07ea1f620b7d0f31ad2266c4d08c1511e237544e2413f8e661cfc01e80b5104643cc4108827104a1d2c3a6861b1dbe207c3018cf706820c2c24d908d0fd226fc503820d026f38645af40b5805e20945d0403d904e20943998bc9005e20945d08825168a20943a68b0b0e9620945c6874b0e661cfc33e803d0dda1e4c05a8add01cf30ec59340b5807a1bb43c981b1104a07941a28aeb041a01141228121102d00f6017874b0e661d3439f8b2d161e2e445f18ba516922bbc33e85fb176d00be412874b0e9a1cfc2cc803d016a1ea4017803d07ba1d2c3a6803b1cf6070c1c8858b0c760bac83181a31c3d00be4108733007a0f742cc88250e961d3439f882701ce39ec10b802e81cf1d3401e8821104e208c399873f21e616640d880b50f2625044cd8e7f13d225e4412874b1c363abc18b8d57144235943d08b2e816b2084399803d07ba16640d888250e961d3439f8827070a208c1eb8f5521e6211c1898651062232dc05f85ed142616bc14e896b03f631cc46380191cfe41cc1748e7b13bd00f61ee8599104a1d3439f8cab06f228d414e803d016a0f5c811831102de04fc8dd80e6816b208c41081b1104a1d2c399874d0e7e04dc10080b4826f00f451a87330e7e208c879882707ba0de441081b1104a1d2c3a685cb1d1e130410183371bbe10f41e88847178e19fc3b48dbf1ed102d601e8a350e661cfc41190f3104e0f746558379104216640d888250e961d3431f81370676080c138403d946a1ccc39f882321e6209c1ee8cab06f220840d888250e961d3483688430756224c1eb803d1cf61ecc70d900f0aea02d4101820104e314745c98b5916461c6c712899a8403147405940b5866e0cec21d8d8511c100f6412859907ba28d414e874d0e7e0eac1eb82011126143c413882306f241b4138873321e632ac2f68821084e06c43a587ed106e206431f86a90b96291c2608203006e0cdc19d81d7212e0fa407585dd0bbe00f4009898308b241d45e387ab14b219fc67e846b1282231c40b8f69129e26347a7889b0e0e1b044438aad03920a0c05a89ee898313042cc86a921e62f1c33f894113361c6c44480b31b5e3a1458986c717b119fe2cc893889832f8c3bc8b9287570f741bc884320da28d46558599104a1d2c399874d108e114422b840b101a200c00983ab02fa19fc29484c10c7e291c07344c1946a0f741bc8cab104220943a587330e9a39ec09886b31cfa158c00e84c087570f741bc845107d2210c4238651146a208c4138cab0bda20842cc81b1104a1d2c3a6803b0e661cfc81189831cf6050c70d900f01d60eac53a88c0930743cc2cc898294eb43cc0598daf22363ccc23b8fac9087210c77a4a3587ba0de451a8969108620246fe4a3587ba32ac1bc8a130c4246b441088250e661d3442388930b0228d483686e7145e102c83786bc945f0ce419b8a2f14f128d6224843d0376203c19c833702260aec517c0190455284e36d9062937719d44494983978e24e46df84e4927340945ad8b8c91c317b4075813708aa0fa467e88c190a239dc8d247b39b9a004a1eec82107b91dfe5978be316fa2c445b28357199119ee41284838e962e321f5c3eb0fb10f76412874b171a20942418aa917a62ddc1ee831d14e90f76412882717a61ccc3a685990e961cfc575860b005e08541ee862114e90f762cc81b10e661d3439f8373042a02842f6882321e600141ee8eed1fae28e2241c8250e7e2f1c241867b1d1e06c4412874d16162ca449b8aea8ef32cbc588893715e119ee24181b1104a1ccc3a6873f0a3b2f1c5d98b0b17922ca423b893703ca2bac20991ad131a2f1470d89171f15120e41287330e9a1cfc5e38b0b168a2f245e98b7716520b84106867a836320943a587330e9a1cfc40a81b1125e20845e98b0b178e2e345e48483168a083428e8e7b12062ddc594867b869642047ea451d8a3a120c3a5882503622e3441087330e9a1cfc57588270c1600ba241c825036224bc4108bd3090619ec59482150c42324a33dc825036224bc7478aeb0e962e3439f8bc70e9a2c2c40a881106ba079428e8c710c2331f46ac4483904a06c44978e8f15d61d34585874b171a) (ReplayFast.packedGroup 6 0x370c46e423d933626846868c7b082608f4269439d80ca450c1ce8b19170a0d941a58d4119220f3e3998e331ea10e76032914320e20e745bd83650696350464887331c660aca1ced07100ca450c3b78b7f06ca0d2c6a08c910e660e747198ba8873b1664159c437153101962ba9071075a0d8c65a83cf192215d41d6907106ba22ec1b48d410682450c3b482c3056601d41e9806514e90ace2ba9071075a0da46a0914306ba0f3c64883410e6622ec3b482c31eca32ac1ce82b31dda0f8c1e38a5d014122ee45d8b2c8587102420580130802103439982c3195515d61e78c910682450c3b48b1915f20d741b18369166e2e146a08733042a29c4206908508161004161ca7514f20b0c7fd912f014210ec2ba85b90b7644fc29c4a7983f63bb464581130c3610dc41a4a758e6601d41e982d9225e06b40f785851cfa3d4c74a4a7195f22c641b18b8522860d7459b8341187a0f3c6488b1915f20da46a0835d166e23347b2914306c62e1410a83410e660e741598eed07c60f1c7db8a5d8c3628bc0018a98879f0f3c58c835115f10f3e838835107590e767a98f651dda0282159c39d20e20eb41a883691c220acc6a043ad95e61dbc577439d96322be41b483511a823244159cf651dda0b0a137d05908a2113c0e082d900ed0676761885a82bf0ba41a98d7e80330f1c1e7836d0802344c19b8019075a0acc0ea826f073900660af819d0031057e901819d02bd296630b84bd0bc5291e0dd8e12948336348e08ec29473188c60b47c18f82238a51ac37722e51f0e0e187c294431e0c4594a179fbe16b47558fa4874f1ccc1d34a0786e60cdc64581a11d8d27be1b9822513dd09ae6608fd9106a07bc13581d693df0cdc64589df8342044a4dfc62d196e34240888f6b127f14b43f4486f90de23841d38733127d260e6bd8996818703bc06186cb8b621b2c092497f896a47821d3cf9512fe2da47ad8b6f074e21ac5b043a7874e35245af497f8e7e0e9e7ad83a6927311ac2ae43a796de24e40178b6d10c22d843a68b010e962d945b18f95074e2cec4bf8b5d127200bc5b686ed16b212946b4899b1a1a2d7c660846b105e1f945b343a7927200bc5b68b6f1f2a0e9c7a98e96874f24e401783a692ff2d7c49c802f16da2dbc00186971d2d24e668188e08c7b18f471148e196da20945af48c583be21fc7b348c183860ddc22a489b8be2265465d8952911b18ec7dc48878c4a33543508d252246136c2e286e9032e3f72442c40d0822185c3748ab51b1a3f9421e8312814f139c0e08561014e114c15e801290ff204440a8e6490df3d6c5b74843831a064c8c847e98b0e154434f85e28c9719bc7ec86d10c951ece3118e528f4b107c68b45039f92140a28ec5cb0a3902be01280ae802b183400a446788ce0042151c87f1f0904363388c6681b72064151408981b60222074c10d0111035e06b80888037006c074415f8036057a00cc01902bd044e00c811287cb0f9485986e68eff314c61a8bca8ef321e45e646b38d662f12360cbd10d6721dc5e6463f82922bd231ac82f10522f4a2e7c1c11e49162656a8c0a8a3b401c8f985d51a1603d4572450f94e22b8c581835116790aae6058b6d16a62f0458c8d4f15f103e622b80f908a105660ac808881f30ac4835401786a627444e4801718a6309c48b900b1ad203e440888131b163a9415588be829314740a4850e82e300ec80041499c5a18fa08ac0e1071600ec7da81151206173c2478f9302e20c5208ac149071618d46c081970b12429408a464d81c2193233fc2e10dda0d1472c467d841a0d1478a463f93fa18fa33dc9fd180914764fe8c050a3a3bf46018861235a2f6a28ec9fd169e147431fcc051702218c314cefd180514764fe8c050a3a2ef41c88e2d0e5a2eac8938be71dfa1ce45cb85f121de18ec65b8b330e762c5401d8345200202fc656460385c20794748458b880e114228ec9fd0c52388c4628c05170218a44318c0322ae2f3477c81351a210dfe1bf86291ca6305c2c58a5d0a39162e3148c17097a394c0d287a48a3b426c2f08dd68a1f10dc5e644c18ea2301450d847d88fa2c6a233c3fb0ead11663a683fb87a220943d1882b1ded0fb60298cc087bb20ac66743d18e7610da059ce7b01650eae5ff8b6f05122d541748c0517da339c86943179bc22eaa185c62117650bae0178a88853f2be45d781e1173509c604881bb0d4614ba10bcc2d0aaa25fa0d8c1b1033214ba100c20115c633cc56e420184020d741ac8b0284032c841b18afc83c32cdc58c893717d506c62978179038904fe5d3877f172502d6693881e816700bc8ab403d91062f12017c7ed0e7e1d34399874b104a06c401e802f084e32ac2f6813f104e02d441188211c5a186c31690f31c3602cc5f18a7b17262c445788bb916ca2cbc5fb8bef03ca01141ae82e302de38942bc8ee311e223f44c684a11f9a092412287e3053e125a059c825007a00bc65580b50c3618b44108e1b0e66209c411873f21e638b409f85ed084e06c43a5874d03c2298c50b8b91160a2aac71c8b8b173a2b945918b59016615e46ca835d05c633f44c689150952391c69a89630ee238da0f0c73321e6080410b81e115de2edc7998d38842f2d745b7821715c1080656e8b271e7a34e20f0c7330e961d343f682e302de231c63d88f1131a19b46858b571136)))) (q (q (ReplayFast.packedGroup 6 0x1ea65e48c8d17950b7e125862d0c6e18ec41582df0e5a1dfe39d87a8845b08b456e835116390b7e4c4851d10560b7c1bc8a1885bf0cdc83389c484971dfc4158bc90c5a21bc28e8989049625e4415863b0c6e20a45e588490c420a245c6873b10f2343416f86fd0dde24ec4a08b7305d242a45a042df8e5a2f1a125c77f10562f242f6862d0c76212431082890d8a092c41582df10b61a2453285d485bf207439d851d13121fb441587e10fbe004c16f8a1990f22dda16fc1bb08a211541e982de84973d941b988cd01d63edc2ea824b03a21a2474a885b0e5a40aa4e2c72503391dfe28e886f0d8a20a442486210c5a0a2431b863b10561dfc4e28a1d1432266c7d78b8c943b2e545798ff11699286677d82e9168927164bc897d18a62f2c7d78ac91df51dfe36287150a3a20a442486210c5a0a2431d85ed10563d941b988cd040603ac7db824b03a208ac15d885b0d1217543bf897c931320ac477c82117a114764158bcd105220ac5e5873310562f2443786c51092188431682890c6e18ec41586f50a3a23bc1a0837306f22ddc59482e30af20ec448a8303120f2bac0668ba091df1c5436286210c5a18ec31b851d11de08cc017886f10920a24415873f120e2ca47b288cd1d720282483c6f504660bc42bc829f131a11b45e348ef905620263a68b0a8a3b1bd442482890bda20ac28e880911de23c45a2874d15b63fc4582480990de0ba43a68afe8a3b1bd438a886f10920a244158b45041a0ba447788c311e2314c28e868910b61eac89a43eb841a0faa362c62114310e4e4e28fe1168505e640f8757014a05e4297838f03890b0e3108caa83d709dc0f58f5319561d3430d824d1ce20b0c586886116350b0e0f582771ea61d34655861b049a0b0c717424d8e660de41f1840d049a0cdc517822b10b6044c4019038858709dc39990f31956186c2f6837903d63d4c3a587ed07262fdc57d8bc3173a12941618b3908da0d744c6899718e6247c38e8a4d040621bc2e0c401066d0b0e13b87330fda07ac7a9874b0e9a0de41f18cab0bda186c1c98bf7173a2f0c57d8be121e61ab441b854f08020b0c205880914ea161453c81ad062a0ebc2e082031916281c08980888b8312944c48cf1133632c4362883e8a9f0de47b28a2f045607446bc814117a50e4e32b90f30d5a170465387b7094a2af44308d7308ea11bc576899b008a269c6e587610a7a13bc612856e84ef07ac3568b49169a0e4c2a7890716aa09dc3a58b3e920f1d3457f87331696413c4168a1d1e3909de56f854f0c5a1d3457f8045098e1ccc5a584270fda1edc5288b43079e207c58e855d06820794236846b131a265c6d589a50242247c10586490492293413b8f750366241c4874a518e662d2c3db8abd08d633045a24a1d874e1e4c58e83411b65153e5a388611fe90e4e59e88631fe907ae7198b49169a1bbc08b86ad0a9e0e441c9838b167a2bfc5288ce310de218c399882d03d528164308b468c331a7c30c49398d462812154c71d05521c6245dc0730b0214cc7b546ad906e003435646a79c661d3408a43cf8c3632da1d6c82b17950b267ec8c6685673d147ec400d906e00341648d40846b185c4e085e282630e0416d840d04be33d40ce8337037641da006c3cf143a0034098401985c20794180891b122a314c6138d1b109a3112006ca6d0c5a1d3483888371ea6324435382b30ede2fbc106800d075a1d2c8278235117601142fd81e5003224e46d54a1d9c5a0f3e1e786a794da20dc50e87331a810cce35383328d5b15d43564335866a1ca252ec69f0d46004a50ec837059321747ab4131859204c2356cc3110c632d2164c837059215d641b8ee88593218461842b394da1ccc41b82b305920eb45f190f314da20dc7a98c910e9a41c410685751f9200643a580f5046a30ec2ff84a5102a3e3a2bac8370aea30c41648a6d0e9a41c40068f5319220eb45f18be511761ab450e80190bf61d2c11a4a1d841a18b43a5855d0d1636a407580668aeb29b4316874d20e220dc7a98c9105920eb45f1904f0e9622ec11a85fb176e1a84692855d0f1e3cb427ac66f1b6d0b2640c88371a820b241c88cbd1ead0f3e41b82b2859320dc1648d40873b0b647ec4333882241fa098c13117a9089e82c843b19650036774800c82631dbc5ec400d844e00346a0885d1861019631c8f7c80332eec3b78bb6801b0f3c1ce80650682450c3a58733001a0454159400d8e6632ac8d68e33001a006427a857502620ccc41a840d1ec915d600c8cb9106913d67e98194879f089c838914311760d7c6a08733044e019483888bb06be35041a082c98a9e0aca11acb950ede2e42113c39d00ca0d048a18d7517d62c641138b371b8e0d7c6a0874b1736153c5d789cd18e226546258cbb1cf62ebc5e0841f0be216c417b88c2844f2c640329143044e32441a98d410e9604543998b9b175e240c5e085f1046908f6204840b0025089e113806522860f3c8a1873500222a62113c2271dd2302a113c065073a450c1a083cf047a089c16487d31a8235d43b485750c8e334c19b8013044a445425c884922020e741a0914304de13d450e8a988aeb2e6c5e085fd05921f4c1a08beb079e421487f857b101e10ec7c98baf083e0012113c227153108f68a18065079e1d6211acbf517362f042528beb139a08f468a82350472) (q (ReplayFast.packedGroup 6 0x360528101103e0e241a08215063a32dc073816f001a1eac7c0882b0eae00bc3eb87c910023b0c87986e10ca220b4437815d0d5a02d413b820100dd02d62d083b3107e27844c889250e06119423b834c814b039c0b7800d0f563e04080882b105a20a4410885310de0a7c87980a50fae1f543a687fb1002200c00986e10dd206e40dd8651016a0f8420d8ddf045607540e8829b1fb2105c09f8ba10d5a2b1416f40a5853e040440f800d10a620a407380a50eae1f9c1c7821702f106c643c8bd081cf04040738cb70495039e00687ab1f0204044158829105a208440f874b0e721d44437834121e6143c10a80e7170a2d4c5fa89f1163105be08086a107ca374435081010bca0f943a88739020200340b7881f06821a843d58f810362004c3ee882121e620b48a18d2510de126c26d86e10dd2194409a90791f9232ac4438f7b091612bc6e38bf516322be47e08bae895f0ee46c9883f13c226742578d1d1621122e57f8b53169a41445a743e5820200340b786a107ca1f843ef8cd52212004a1f2c101001a05bc3508d250abe05e40d8c8290fcd05be35087d70faa200400986e9032e1792006c101105a003465b831d042a05bc1f286a110b634940d885570bca1ccc4f943eb892212521f2c82b0202003410a8b45001a040465b882b16ee2624080882d001a08540b78cb7063a3e0440f838910560d04100806f0e661de2100c86f05d21c543768c6d16161bb438a83eb1da62eca0b7c00d105a040465b8215103e0e243a5873901ce05ba0f0c92718a6303c5e5416f90422fd458c8c0316a620a44c7820d17fa356c49340e790561472006c82b053e2f241258101103e0d041f281e1053e20b44378f8110561bb42458ff3071e1d5c01782011052270c0738b4502de2c245e0800d11d905be3768ed302de230c46388f118a624542b98b05149a2e6a2b9c4a51baa3702073cb1d16462b740738afc891720ac594882b09161d342acc8210a3a2f420d8c85b0ea606c2245cf8104960f94416886f10562e345a28b0b16ee4204245424b904220a4416875102021d2c40f834110de3e04415824b16510f9614f882d1f020404415882910420f9440f450f849645ac59b424b84962c2a1f2c86f19560df487983e51651106e5dc8bbb17821dbc4a543e596ee2a646718b0a83c320ac41681e110dd0a7e14f873b20f50a7e0808821103e1ccc1a08f7b10563e04414882d10de092e5e88bcd20a22f2a033c20d00ce346a114c1bb00250806207841100263b0c080857b0ab1040641083e502021cec414882d10de092c1f488490c4218b4144863b0d8a0a7c206820117522b9c5a08b07174a1bbc1748dbc84030404125829f081e3b0c20880130fbe08041c2840d07ca20a439991430d8a18dc39d88490c4218b4144863b0bda143c05f8313062a0ebc39e905903b208a42b987290dce126c32887a5107e278420d899112aa273c5c88dd51691143e31b83e51052188431685ed105626f214fc101040218dc39d83e510521884316863b0bda20ac14f837313de30fc518429f905617b4310862d0c7618dc424828904960fa4416810110521ccc39d83e5053e126c2ba8753083a0c7c3f08728853f143c14f8f6e8aeb092c047881d0202080439d863b0c5a15d442a872904520c4418a817b235115d642a9008853f1de43d24201820220a4416886f049618dc31d862d0c4220ac3bf840d10421cec1008b770e5a2124144882b053e166c2ba8b0b178e1bbc6718b288eff0f94080862d0c6e18ec415877e883718ec7ce43e58e5a0406310882b1766208408042df95ca2dc459182e307620d644b941e185c62ca2080c24b05be106420d80131d8620a4206882d1092188431682890c6e18ec2f6882b0d7e04043f8857b0e7e207487981e117422bac5c686ad21e62f1c23b8703132a31ec5e489c7161507865d78b9b15f22fac0f0800513160f923f8c86f10920a24415851d17ea2e145cd8af917fa300c8ac8b19094a31644d182c5166e048444a82808a3b1de45bb41018a762124144874706fa1d340808979133614748ac8d0f10f22fc46858b968203450c879886f1a1a305417181010fe22ebc4e68ef282032eac5cb8be702022cca3f8cd0d10f23c4c5b9451d9056253c4bc899b179221244158b8d05123c0c87984a50bae064433682a90d290b7e416824b07d2188431686370c760b7c28e892312f23fbc3a3884905121fc45828adb1fe22c423f8c86f05d220ac514835115d514764158b4510562f2416f882d10de092c1f488490c4218b414486370c7620a417489410dea2874579898101ea24ac19483510e8e2c4a16fc621105a21bc424862d051218dc31d82df17222f8c5a48aef094a0ba46ea87f112f10b7e4158b450bda1884316863b0c6e092c1f4882d10de147403782df10920a2417487f19052305216fc849051220ac491897905be2b9459f82e9188e1d341a88b048a3b20ac5e4882b0c4218b44248289105a21bc3768b4505d2250441586210c5a18ec31b884905122f3428e899b171a3ebc4148a1c8a3b1bb431686370bda25e44be8d0d141e314c28e8b41167e11dc2528f7f09a21fc4381451d92f220b443788490c4218b4144889685bf129453285d6849720b436288291092188431682890c6e20ac437851d04960b7c3d4cb8d16520b8c3d449c5971a) (ReplayFast.packedGroup 6 0x9c46a48bd281df03cc0778c1e838f0e141eb844f08ae066427881c682df2f4c667816f1c0d087e305821e832b21bc174828518d505be2cc8bff180a1db40ae816f107e06545e9429f8dea35cc68d8bc305862d520cac437106621bc1dc8b390e721cec7e4872d032a0eaa0b7c15d0b322f4c21b872d0b322f4c21b86590cb62ffc602876d0e72301422c8bed17fe1bbc2cc883310de10dc56b8a43151e08245ce816f127626344d2876304b209746998e5f032a3fcc354419597da2ffc3778e411f9227bc0ca842284fb20845e942719dba43aa134c3fb17a5099e83d8b1a84972f0c62f8b54843f03342b44217801a1aea06acd0d191e03543834209841220945e58217041220947254217842e208410442179dba0826125872d04d220ac10f8209042d087e125872d04d220ac51582710f46450c10f87af172e099c54284771dee2eaa133c2691056265463d912904d209c43d78267177a092c39d8b15043e2e5c31f80450e5a20ac51587a307da1a5c692865309363cc2133c24b0e7609c43d78b15043e2e5c31f804515962a0c3de87bf04d220ac6b8872d1456450c3d185cb0bfe405443083dd04ce0fb44c689950ca6449c48b8cbb18f611dc7e684731846351a138cbf904e22ff2134c269179509c643b885f17b200345ff426997a209a4135c00d0d65065605f819484d3392c5e9426788da2a145998477196e18b45d5424ba36e092c134882b04cd09a646f8bf684cf2f243d68bca849746dc33d421f8e7246dc33d8739236e087c1d68bfe843f1ce48db87ad043d08268758c0511be2fdc39c8b9d0e5a28ac39d8b1b18162ffc0ae87f3235a08241618afb1762339c8cd875c842f20ac60288df17ee1ce441287a31dee05be41583fb163620944198ce721d621bc1d5816f1f92431a104d0f11ea6438a100d00517e907e611e8647002507562388706837f10341bb81c3118211441488f07066d03e61eb80f9062106c61b48615008a10520bec31503ee2834189415d906e424400690dc827b12942ff8e1482033154622401b8036188409e8d250bce1a8c08081351fba13d2080c13d1a4a1a8c00682c3020205720bcccc5041236e20aec01b0c4234247cc8e5b0dd642ec3f4413d8c42006c006815d027a0b0c49c8e5b02021c5c684415d8c423cba09ec621103e0d0409e801b001a02fc0ae846b08c639bc796878f0d6e01cc03a90bb0a5a1cec25e87230e4e02d47b586890d46451c225844700260afc423825702f220c48a1817d04fa1a0432f898d132e269448f81b110be2d3c6cb8b328363300c5638bfc82fb302c5f68b391636326c54881e51cc105e63c9886f04fa05bc0bc885f17d62cdc8e38dc7060a246c48a8c4b073e39a43f7885082f31e4c5f38b4f166636841fa81e5197e24ca0b7cc0b17da2d5459c8a491809057605f8621103e0d0409e801b001a157466085bf14c21cec25e872309761c9c328866f1fb219c410483950a0e47b41388c6500261a2432582cb10de20d41338767057e1da41f4827d02ba302c5f68b55167208c44b6415d8f2605745f58b3718062be45cd8dc7008a0c1448d8915085a0e7c12487f510a1057642f8be7166636847ff88a2827b006c310800d103e26fc10a83890cde3f643388757026a3cb425d87270b8a0224186826904d504d63108d250bce1a8c073cfdd0922124c2e240a59a121e3c7cc401b8c42241473d81490c42006c052881f01ce04d4436895a826b3eec73d800d170e2fb45ce8b39163607945d881351d06265c48f89f70a4904d6006876b1c55039e31088db0ce204f4375893f1a11029673d800d2121006e39686210e8e00ec0068e7b014a17942f3869f0746125400e80e7003606fc36881350e2607e414a8847212104d607f9090803700340a286eb02fa006c080c6712121039e2c3853100ea07e2052c621103e04d405286890a5e1ba42a88d24814b03ac8d68e7b0e5a1d1c0a4800d014a209c84840a5801a188440f834110de33dc8488823198e46dc42889eb124a38ec27f400d8202003439f881f0e8a02940738cd5026a0572073c00d014a46b4080873f0292207c1c887450e8e1cb441580e7027e05bc0bc8bc90dea208443c895882f30294080881f07223e6a0b7c0a50202207c1c8882b16ee003439f8827014a052441581b0827f20a41d640e790522eec00680a5235a2d0c080874716121cb45dc881f07222dd439f8149068221e46078bc11346209c49591f4814b0404006873f0e8a04fc0ae80a5195632dc4168829084e207c3a3872d1056039a0aec6a10bc60abc297413f905a02944148101001a32ac65b84270e8e1d1440f872d0e7e20ac22081bb027e216c07385e30bca157c1f540e79766039c31f8b15172e2fc45a785fb1665039e3c980e7179104fe080800d103e0294223844b038206a46558cb7105a1e4c4148821084e0d043a387450e5a1cfc41588490d121a8436890171d36057420285bf0b861c3438880bf0536095c0b78ed301ce2e4c5788b4b0bfe003c79d88a681cf04fc5ca8b1301ce2bca09fc7ad027d05be5dd8bb916122d0c37a8ac30eda4304607415d9d361e4c14489c517762ee41c98b08827f1bd47698ea9160a3f8472240e7969a17ec59840a590562ddc006873f10561de44c4400d820220ac0528cb7001a1ccc2ac40b580ee3f64370852d0b7d))) (q (q (ReplayFast.packedGroup 6 0x1ab2142c05d050a20ac1c94285820a01744158bed053e34345fb84370dda0a146b185be850b017441b862d050a44a21fdc73f179905763ce8bc4820b1d1c39f805d014a003441586b280bb0fec218862d13f20ee4171805d060602fc795846502090176218815d07f63d4c2328849106e01741a3885f0c7d05760ae846590c61194857843107f6218c232862d13f21d345818a4d06ba0d1471a8b3c88cb10c41fd862d13f20ee41718f530e9a38b41168303017e3cac5858a4d0e7e2f1a116c2f1045a2bfc1a38ada88630fec4fc83b9086221842328bd50916325c23e835d068a2bb47198b468917079423ec74d1619119639f8431909243c220dc733086d0fee20d83fb086e108e42f87331755106e1fd843710be27e417183b90e661cec31f8cef16290fee1fd8849106e1ccc0f643fb87f62f1c20ac73f02090fee5e483b905c6217c376894117422f3440489f91a1a07942d2830687d710dc5d043b3868237721d6c3ad154e218c80e43ad875a2abc1a78acf13f20fac1d98c790e9a2a5c0f2873f157d0fae1a78acf07cb2b2c1f1c87710be0efe56b800d15750ece716874d15260d7454b43b1894a1edc6e543ad875a0d3c56743ad956e166421b83a7a03a217c3998aca869f217480e42eb905629ba157c2d3038645cc22a8cdb22910a8603a80710d090a7e41580a50e9a20ac052873b22ea10da142c74d014909a640c91008497029458d835f181108c65aa83531635089e3958010838f1cdc00841b58de60bb446341958c8e06d419c416582ca05a40944151852a05ec03b408fa12232140528739086e05441c2863d038e0f5c07c83110b0a023c835417d8e7210da059c23117990296059874b1dba0294894416f840a3a52059c0a516362e74059817d15f605bc59c82af070a09a45f6829f17ee1bb41258195129a31cc1a7820319163d94503840b0226352a0cac16f16722c6c5ce80a5016605f4157826915f60a7c5fb824b17c20e142b88fc706362f0c25280450bee117426a84d3180a1594235802f032a302c1f1854f03d608f420589af0f96089c53a82a100ee16e427c853882df05f405982f102de2b64396857082df2c6c0be8afb06ba2e7402280a517c202cc5e185f71a6205bc5ff802f181609a45f681e508da26344ca8997184e3404090891f04920b0454481eb01ea0b84623812706020fa472642718e7e05ba0cac7331956092c5fb417d814a05f4142802f1c5a2a220bec0a50aee09c205dc0e102f902ce05280bb01660652097c12f0d15065673d8a8881773b7405d80a518162ec45f08b9d15f62c6c878873f17da065446486c6832b2ce45e98437105e1ccc0ca42af814a0bac7ac40bb814a02ec157839585d6455a157c61b195502ee05d82698e7e09a205dc61b01760abc82a85e703463f7485e42af817602941578d090cd22f4a186c61b0e660f3c2ae42af8a6636dc3c7829f8e660a1205dc0bb01cf186c82a85e70346039a05dc0a501760a160b78823225102ee24d8b1b17da2d5430d80bb16721ccc5fb8a7d047719fc4cd40bb805e02941e78a88814b2c6c1428b9d05be30140178c0b072a1ccc3168bf7017608545aa8115041a2bec022824b06a20f3c39f8b8702222fb4376823b026a126c0528a7d121619444cd89a3074e20c465881210d5a091c218883e8477160414f40bb850a2e7458d82df180a0e543998bf7005e302c59c873f17da079405d8bc3094a0abc57d91ad16aa0c3453e8b87133627e411d42af980a1ccc5fb8bc3094a1cfc5f681e5008a17fc15783ab9b86104a05dcb1b16720b7c60283950e7e2fb40f2802f18161ccc5fb862d050a2e7440f834101762bec2ae804508d636ac209820d132e312c5aa891f13c63d4c5268b87074e0efc41883090d5a02fc41f86510b8502ee1ca82df180a1ccc5fb873f17da1bb458d81e5050a2e74316802f181638b48d68b8716aa0efc33f80bb11fa266c33e84c914f90e562b8839385be1ccc602430d96aa0c345ce424b96aa2f0c2ff824b10220d3640a8c3a861b18b47168cb715f617ec59c424b97862d5407a84a5041a37547c78981102624ac12542df8fda09a215fc1bb1a310abe5e9846b19810a7e3378f6a850b1d2c134c63502dd08c64368b7682df3b740ca8b3902de27844ce8bff180a0a145e18231053e147c7d78268853f065459c816f13c226445ff8c05173a1d4458d87451b222fb2118c1951672302c602816f13c226441188b9d0ea211f2118d1290c5a0a145e18195167205bc4f0899d17fe30147d78bf7212238b4655881f0e5a1cec5aa823117d90a168948bff032a05bc4f0899d1322082414282af173a006c84887470e5a2c6c14f8bf6855f13046054285a25206540b789e117a6188459c843712fe2e74396851e832b05bc4f08991032a3b746059091152244a48278cb70c6e339a0cac20917fe05bc4f0899d032a2c6c3a28b9d1dba4244894829f04d31cb45fb41958e8e09a20b7c285032a1e8c0b78bb104e20fb45e9419597fe30141428bed0ed605bc5d88271055e2ce43168671103e209c1a0819510de3c242df80bf08d62a144cb891f06060c141d881e5170e0e3c58d42af84e205bc5d8862d120a05bc5d882710c5a08541428cb7104e19c4602881f0712331c08885bf0e723dac29685871e5a124c0498555003a4022142c16f1762) (ReplayFast.packedGroup 6 0x3a24121834106a60d941018a9f154e0cdc20683e08917015c03e805900f6015403c839314220e9c4eb805b03b2027404f8733159608243b587f9136e26447d48490874f0e9c3968ace874f0e9c25744658ce21e5484943a790e221942328ad280b7015c03e805900f6015403c83931422122c54d83a7159e12ac569805b09822afa02dc35f03ca11b402d8e8889830e9c56784ab15a621c4257c72b159512ae1d38acf09162a6c2558acb06be015c03e805900f6015403c83930e56275c0f28e89095b23f421689d1103617b4413805700fa016403d805500f228443778d0d0e0e11ac4fc8aa305c639941828e55155d12ae4328464874f0e9c248c43115a50efe43d8863077d122e1a78acf0e662b2c1f18ad309162a9c4368883077d122e1eb9064869f10c41a78ad288fb21d4569886908cb208456b441d8c0a183c30985f9155e2aac20e8a9288c7079404e8099048510c64128ab6883b09b455943e190ba2b5a1d9c85f044d0ec6006886d044d0eb642e8ad2872720bc55b4343981645bc74042dd9dce081c678854909550b360dd86dd1b750a161c1917284e30b5403b425780ee3f6467c422797a602960528bed105e09c2052c0a50dfa20bc22c40ad84ae02b44fc805d18120b3458d87f717da0a14602822717a50b3612b80ad00ba0a1416e8c04838f18bc3119120815b095c02e8837015a438a069c6f5076102b6056805d10ba2f3c11381c71f422fa2056c0ad04ae01741dc89f9192e0b341a18f00815b095c02e82e3077227e464b8307059a0d0c60483ad126234341c98b511bb20d141a38163015a2c5c5f483b30e9e2e645f4802507c2166406988cb0e0a22c451043e197322fa46388bac87671bb439b8bf287270b8c02e8257077227e464b8307017e0b341a18be9106e440452a8341196234341c98b1706ba2bdc0e1906d028e041c009857b076619447d4883f17f61da43e68f450d55051e0a181470c7200ea1d9c1c30dce1a645e7439384ae01741dc89f9192e0b341a181c7179d0d0e178835f10ba040c16ec1c717a50b5e178835f02060d245a38b3d0f8647aa168c2db11810b3612b805d14590a1602e8257106e1fb48714257905601745e78041905601040c1c871179901be8088ec2808320ac02e81af04ae060c65883b900821da441f8651050a20ac41b82e305e20e6c0378ec3081e0b4c168834105990b4622790cf1d590b36408876913f2343418180bf0b8e11ac3868703178d01be12b8cb1077201043b4883f0ca20a14415805d13f20b8c1cd8977056a216c208840d00de2f3a15ac9770569095e0c18cb1077201043b4883f0ca20a14415884900ba0a245e786a110ea2ddc4bb8257056b1f54114904a84af20ac65883b900821da441f805d179e21d45bb82851092060c14486a10ca227e44e182b50f2215ec3738b451742070c0438aea83070b8c02089411056060c5e4882917961bbc12b41838dea1bb45e58787178d04fe3768bb680df004c2bd86e10c5e319c20e91eb09ce0c0c17f80bf0b8e3b9429a82dc808320ac02e8bcf00821f543eb8013105621d4037841116ed01be43a8041105604fc0378b77050a1f5c76187d5002608d40dd84ad030508d63118a8c83070a143eb8ec30faa1f3c41589f907720bc411a8aeb120e427209fc0410faa1f5c00987cf027e1d7c14289f9077220dc17182f11df6305426681bb017a076464b834106be115416d8102817b1f5c76187d500260e4c389406f80821f3c09f882b00ba06bc5e482850faa1f5c00981bb1d86060c4158849075a27e41dc82e3017a01bc5a240bd850a1f5c76187ab105608b405e874f0e82053a05ec2cd176501be14487ab06920c0c058806f0c5e380c05e82cd971a2bac6b68d72817b29ac50f8289102218bc7018ae91716282c4e88c530e321ed480982b880df20043744041827e0a14415884900ba27e41dc82e3008202f415a89c300de3bec14483b3035d0ad6415805d081a06ba117ca871476307a0d7c431179d02f639b882b0e56053a020c82b045e20ac02e8bcf050a02f44e186a100ba27e41788875137225dc208804119da15ec16d84430dd2321c3ac8e1d0dce185c0d78c4e817b04fc41582e3017a3bec5e4813f05c602f44a086ef1056095e3958bc6817b20ac05e822f8e561cdc0a7c05d13f22f3c58587f7178d02f64248289050a27e41dc82e307662124144813f0ebe0a14415805d126227e465883b9106e0b8c178839b07c20d0c63c830303b202fc166885b07d23e5c89b8257029e02f463385c30b8e18bc11782b5101e0a6c2c086df24090ad616882d7083a06648569204845f204423140bd8ca23f6441f8a9505360ad435681a105ae1c4c243822f03ae02f2166c849051220ac76184650b861b3c1668fd888cb2044317862b22f20b44231cc6d1da621d45df43b388c63b0c8e086cf0da61b5c2e183b32021118e42d879119da15ec16c84431fb21b9a218c87516ed06be0d7919908c6158a1c9c1bb215a20ac4018801148e1b9c37485b721650a1602e882b02b908b61bb840d12ee216c3ea90f682bb2f3c082c8731789017602e800d050a1acc0828285178e10c41c989f902ba07ac716874d063608b45268b0a82bb0174006828502b910c6414805d850a01745e94393850a01745e98285020a32c41dc8837001a062c41f829f9052)) (q (ReplayFast.packedGroup 6 0x23ec4cc824306ae0d2c0ec8a530c9a295a01cc1ff14d600d42ff8a4b048a17dc5398e2d14be0bac5478037184e29bc2178a53010a46b452b403587262a2c16f803514960914716887914bd00d61758a8f05be1fb412281ff14d6004453d80350d1a29bc53983ed0e5a20946da403583fe29ac16f84c7006a00e42ec897d085a283c1b28a5306c638a4539436385be09140088a7b006e00cc8278a5f0e76293c1b1899886cb00e40ff8a6b006a17644be842d05be09140088a7b006e00cc6f28a5706ca29cc7a98a5f0e760d644cc8a4e86cb0bac547886b05bf00441f08a7a848b004453d82450e5a29da122c1ff14d6299c2f88033007211dc269894d122e0d920ffc01114f600dc0198039048a29dc39c8a6303fe292c16f8a5f075a293c1b183bf14ce182c23b84d312ae04844cc83e18e662a0a1dfc2df14be004453d8739048a1ccc541801b110629ca1d6c0110e7629ea16fc01114f61cec0088a7b0e72298c1228a77006600e452782df0bda186c533847709a6253c3998d0d150624ec53f882f14dd0b7e0088a7b0e72298c1228a7703fe292c65b8a5306ba3c5c47e8d0d05be295c1bc8ce114ce0d3e3058f0a85bf09140ff8a4b06ba3c5c47d8c27006e00d408d41ff802229ec1228a77006e00cc01a837f1206295c52982e10e76293c1a281e503fd0916008872d14f5004600880370072091437a86ed14fe29dc1d6871f10522a3c3d8873f150509160088f411336268c6868121075a09141a782451e820eb453b89a31256268463d8011077e1d4416f8a62877f0d041be88f885bf0b7c5358011006600e41df42459e820eb453b89a118f60b7c5358011006600e452982450ea20e2453183bf99c2207c53385ed1d4109160088a531e820eb453b899b1a1a268c16f8a6b0e2a293c1228a5706e608541f08ce10c4a07645338c7114c5091616f8a6b0022240c525892b024200dc019803506a20cac196824505d207641f143ad934624ac09082df14d6004438a8037006600d41d68a530e8e293c1df824503b20f8452b832b065a0ba41f1c86f1af2297c1f7882d151d0f86481837319c202821dfc2df14d600444818a4b0e8e293c1a0836306a2207c52f8a570e7e140a1d6c9a3125626846808011075a299c1df8a5711f20d143a38a4e877f004416f8a6b0e8a298c01980351d1e1d1c5258a4f019a182c76043ad9256048400882df14d600dc0198ce10e7e1d1c1a08a83149e23e44cc837914bd00460088a8687531abc6fb43a78d4628f21b8c2eb151d0b7e38a8037006a00e40088a8705be29dc3768cf11336268468688f106e22a0c3a58a6306ca299c537882b1ac62a3c6608a730bee1a342ec437180222a1c1d38a6f105621ac54742df80222a1c01b80390e7e1d145418a6305be29cc2fb8371129a31cc48b871d10223c0a16fc011150e1d14531873f150600dc01c800d05be1ec438f89a111e20d945338d4914dd0e9e539800d151e217c5458393904a29ba1b8ca630bee38a21b2c5cb0be23ca21a7c34f14ee1c5401b8033149e1d5c8648f1706ba297c31e8a4a869f29dc376803700661d2c3a68a63149e432478b835d03ca31c475d40118e2a20640088a6e848f46745c58609173d06fe5e6802f179d05de35890a682df196471040238006008c456804a800712441a78acf00062a5c1f1874d159502763378f4c81331e6c449407d8b0240442088ec300261b9c29b8cca80f728940e089691f1101e6206877b0339016e8318f7c800740740018acf08620eb202cc3d72259015e1b68177045a3b0c0e1906c8007124400183e480ab03343058ca480070efc553805b000605bc3a580551e9e19b42358e7b061a06fa02ac07900f6015c03e805500b20efc55380031536253c4ab80ad02422a8c04c8a9f06f21cfc200833713ae080c231409980f201ec02b807d00aa016402d8987013a02641a283a882df1d2c03c807b00ae01f402a805900b6261c2f68cab153e083454d82e1068a027404c8aab048e23ec6398c27065603ac0b78ab30bce126c39f8cf113ad05be54f807900f6015c03e805500b2016c4c385fb0be22a4c7168aae80070efc55380030bda32da001c74b0e7e01e403d805700fa015402c805b130e275c3768003153e08341df8aa715560dc41b24003877e2a9c41b807900f6015c03e805500b2016c4c3873f19561d2c4eb85ed15561bb40b7840106e22acc8d18365094a25341018917191603ac55b85d90d12000a1b8c3cf037d05be03c807b00ae01f402a805900b6261c39f89d70dda1d2c5558cab0bda0e141198f65119a080c1b28371079e05ba1b2cab3234612944bd894c837f10dc55b409f88fe16fa02dc05700fa016403d805500f20e4c5088233013a027c02d81d9074e275c377848b159e0f84565876b0e0a265c6868121136a3a243fc835306ca0da43d7887d153e2a9c5498ad7037e2aea1f0c3e115a6015c02c807900f601f402a83a713ae122c567805b03b20e4c20e8a9b06be12b4788441d87c22b4c02b805900f201ec03e8055074e275c2458acf07262844377805b03b211f455383d709563a2447e842d1a1a2744382881b0ed210744238abb1f6219c404544ab88fa2a9c1b48a931f622aec410886715ad0f8602b805900f201ec03e8055074e275c2458acf00b607641c98a11013a02647d489970242) (ReplayFast.packedGroup 6 0x2e345e782270e8e143c161873f179a14747e484aa8a3b1cfc1c283ff15d61c54585892f1766122c5a287db1cfa3b1c8f68c8303d9143e1138391103e18ec39f8a1485872ca45c68bcf0e8e2c2c38a8ba1044e2bac483835d008a182c161892f176612942fd8b450e7e0de45e687b10a1e1704689820301d6398c38f450f979a21bc3d4882303d90b0e5948bcf0e8e2c2c575835d044e143c1618bc510c221ac0df8bd085872ca443782e3044e2c2c1618b450e7e0fd45e6851982023c340f6450f979e209c39f81ec84c306fc435900e842709b413082128a170d446224507a1563f6a281d13d0f4113fe763808889f3181c34542158c5a085227ac0e91cf9039e2998f2d01cd04060808c0e89e302242e14217842e4242187c30f0b8d13a633c879b09124552271c5430a7a135226fc8cb036d1316262912e8833126c2f143c588320f1226ec0e3163e01da26dc0eb1c7513662478538832f1b940cb8fe4899b2f0430b8bde89932fec59883491699130602688c6895f387458b8c8916a10c8e4e4891713a2314c19185d6895b21845e844ab90d62f1209fc13f1771023e3a8874b011d125e43681be89230a84099448b894a083407a85ff06a237547c7898110263fda23ecd551e1d08be58a885f163103be58c88611619000e001822e8023004400180ee88c7000c0088a16802f004400180168357000c0d544318006004454e41db800600440ed42b98022000c15c40af8022000c057401f8006004400f442f8022000c7d1403f800600fa0aac0030022055220ec01100061a521f7c00313cd0fb600188d0858f000c16343e580061e1218cc01106310f8e001889887c3000c00884dc877f004424b411f8006004408f43ad8006004428c43a7800600448c0439380060044861437180223f121b1c00320510d5e00180111b9d00c6008800300610256008800301290cae00189fe8643004474c43158022397a175c0111d390b7e001865c8017004400542cb80223512162c01111210a860088c32853b00440018c1c84db004400188be84d30044001832083f7004400188b481030044001808083a7000c45b40638006018a0dbc003116504ee0018c388267000c699412b800627ea082c00318a103ee4ce8955027a3dfc57740db9f522fac5d78d75139a1c1a06ccbe91f522fea054c7d7138501be4b28d4680b70cec4ef8336809b47bc5b5403796f63ea45bf4033870601bc0198039006e20648f2806f0066206402640398386189c01c8f7c809b00dc0e1862704da01341c1805b054200e48718ec9190e15f482c403380de09b407d80d9009a0e0c40c80a9020a00cc82c83c7062a0ebc40c8fed0e6a20648808d6f105235dc1748c491b620b7c106857f0316189c06d85e70bca126c3588cf12382266c62987691a1a32c460a89d1107e1c0c40d859d175d036e6bb82e9103244046b7882905be08342bf862701d604241958923124e24ac60a8c5313aa04ac40d849b1886142c35880db238204cc29a84e881b720640099011220100ce1c18311006601d4054804d1032036c18a81fa81b7074c0e880db015201bc13486b11032138c7f6412b902240c206dc06f0152189c40c813b0bc63ce4259801312ee3fb2019c06f0c4e01341c18819025606f40db807702760a742f180db096600ca14ec1bd00ee0e0c35882cb1f0d04ee054826881b7036c25a84d91bde1d52095c06f0c4e0e0c09584b309be052c0a6810901ba004c03b82cb08ad04ae054806f0c4e0e0c40c91011fda178c80886b0820b02a440c91d681b7189c2f4812b062502a641283d700de189c1368383104202a414e8313121a1e6c2bf88470a66036c42c914908c2069454640db8c4e06dc09d812b09d2179425986b88153208406d406f81522084054882b01f60b14497838305d604140e1806f06ae34ac1748941105234a437786f5193227f4438872f17d50d5e1e3858a820b20ac0828bd0862b1d047f642df85be2c62175c38301b202a416289cb05d601bc40d876510e238345de42eb9032303440d42df90e62c32162c63301c2441c82c84890b8902a605482c5104a09a2162c0a901f60b1416f8bd310323034497804d04d2219c586882710462d845ec874102be2f5216fc3831032038481f42c581b602a601b881921c600dc16f857d1fce14a429b866f0ca218e40e186e9058a0364026838306ae20d43a083630ece02a4175831486cb2f0462d8bae86c71f3440181a508a90d5e1c1803705be15f47f3866f0ca203641e3831305d702fc1758c5b06972ebc42e8bb085d72f0c42e8bc085bf18e482c9107058a070c2ed8f7d05422432162c819058a25148a242c58706206434c869d0026452c31c81c30b060abc7be40fb87060b145a980fb1b590b1601b8b4710ce07fe4108b54806f18e401b40f9968a20ac07c40d981b20d4c0ff82458d9a2d4a0ffc0d906a6367406c83530c7200dc5a9838301f501be0e1806e81f7070c42e887116aa2d3c037c06f128903e64338b5481b3013406c4065834a1af202dc1c307061b941d38fe70d3e15f4009905901f500e62c18d8d055e297201bc1c3009a0e0c02d80f8806b070c032401180222a1c1c98a8b10ba0dc2019c977002500460088a7b00661ce4531403383fe29ac0088a7b006e00cc12282df006a17fc5258e2d0e76297c52782c50072))))) (q (q (q (ReplayFast.packedGroup 6 0x53c84891290c5a207c1c78b19209e2cdc7a98b5303a22fac00d873917ea080411d426b9d6e02fc7d9800484771bb411d8d1a810b33947198084822b3f642e440859c5a09ac0a7808505460452042cb8516322d4c5fa820d029e302c0e88beb166e4244042874b21022e6a135ce2d049b1ccc10b41eb829e07820e8c73f0e5a053c0e881e1886e00120e8c14f037e352400241bf829e44a20c5c1d1045505d606380cf092105c641781ea829f20ac01e4065829e035441086710bda206441188470b7e14d40b88065084205d47be4065903203544108671108e17b42df853502e220944b48077148a0a4c032870b10ca2f0c3008afa80cb3f9c6178e8d0aa601920b8c6710bda12dc06f8969148a070c7918c2e829f0354338814f108e03fc06f8eb52031053e06a88210ce217b42df848d091e224c0a785fd178621a45ba414f96e221a45ce40e590260b941738707001611ea06ac0d50bf22f1440c91d7104a03542fc8bc481ab2ed46f6882110ce2f0a059cbcf16ee06bc434808f84fa2f4201ec00511de00f41358004807b00140068bc5005e2f443ce808f165200f458580b315d60d740178bd1000a21240f08bc7105237245e58a4d18fa11b2059ce7b03c22f1c3a58b8d000a38b45d08477001a00bc0c5803d1616023c59481e5178a2ecc2f786ed057d023e0178bd1000a00340f08bc70e662f24047874b171a02cc5758e2d12062e840c58bb3053e2ac2059c005011e1d2c5c687331792003401e8b0b022e02cc5d9824d1da6122c5a240b3800a023c3a58b8d03c22f1c0178bd1001a0f3c4148ba103162f2c54c8477150a26546258cbb13c6366441f80bf075e46d2047c02f082a2f42002c2271032053c0df8bd1111620640a781bf179a03540598bc503c22f1c0b88ba101ca2ca47e48cb7070a1ccc047892f0bda2f245c686ed000903960a78bcd01ca0afe3998bc883db0d741a740e581ca21bc40c814f037e2f441dc82e3007a2c2c0f08bc702e22e845e680b3178a089c00c8b450e962e34753835d15d618ec6554171903206fc5e88bcd01ca21bc0598bc5044e00f458581e1178e1ccc8278f5317922ca45a283b90031053e06a80b3178a089c0f08bc70fda21b40f68b7710462f2c377814f1f9232dc82783850bda18dc5d0892f000a2e320a7c0b3178a208c5e580e510de00f458581e1178e2ca41718d911ee6265c48f814f0c5a1884497414f807a2c2c0f08bc703ca207c1a08391060a02fc784890681ab0b0c0f681e1178e02cc5e282bf029e413c5d082c3011e2e3423b8cb70bda3f244978bb3063a2bac1c2803d16161ccc5e486ed138e03544a7414f85862f4415f80e510de00f458581e1178e2ca40f2814f05c6248c1d98bcd02e2246c62582c715d60d741858ba1069e120a185c0e510de02cc5e28227007a2c2c7a987331c790b1e0f08bc71c5a1d2c5d08733171a3a7c5e4417185862f441d98bcd01ca21bc171803d161607845e381e5057e0ebc0598bc518f20c1c1a0835d017e1d2c0b88aea85870afc1d780e510de02cc5e2803d161607845e38819037e0f5c4118b29179607946c88997123e325c1a0835d103e18ec57542bf88ba0b0c11340198dda0d1400c4261901e15ec2c082bf00250396418882701662f140f08a9901ca2ca41308b77070a0f1c8278fc9196e0c4c047892f0bda2542130c82717a20826431822681cb209c5e58bd1044e222c0f08bc7104e2f4401e8b0b01ca2f34236898d18e6089c3998bc91b5222245a2820306f21702072c82707662f42059c227095a206443581be807b206413081bf01662ddc01e80b316ee098440c83b1037d02ce130802f103206fc0598ba101ca08cc0f08bc71446109c1c7881f104e208c39d875110de2f2c10490f317922e3449d876b158a26346868bb3134a26d4310876118c62f1428a825b04b215b432a82c70ff1098605980e5031600341138bd110be12aa059c0b30d7e1d345e6826106150df668484f91b6d098643580b3978a0034113862d103e0e3c3a680b281cb07845e380e517420e24594875119ca2e34575874d179a1cec5e48261178a0034316801b044e207c5d987b1071e0df47bf8b450e9233ea1c4c0e517420e2440f874d0c5a2f345e2886b0617089c35988ee81cb0c2c0728bd10e9a1aca072c0e515d61d445c68819037e0c2c5e281e1178e1cec7dd8bc913262eca185c0e5111a2baa072c3fb16520e2424b8bd104c22f143a8881f01ca0c2a130c49704c22f4224bc49709571d345e64497906e1fb4359800d03d9117647f8226882b2ddc4318227001a42821fdc1e1178e03343a88b8d1b3225c4625874d179a0fec5e88d9b0e762f221fdc1e1178e03343a88b8d1b3225c4625874d179a24ec4118bca85872ddc40c849683c30b0c11381e116ee20641fd849717a10fee1618415044d07860f082c3801a2f1439f88210d81098640c826083c30fec3968bc9044e1d1c585881914461d145c682c31c5a2bac0f08385196e413c67085ed178a2ecc70d84a508ba0d5c4a641e189562ca440c87470fda1d141618e2d0e5a2f241138b0b0a1e2d14170834503c221bc1fa851883c32ca43a38b0b15d60d743968bc90a1e2d141068819171a0b0c2fd862d1766157434580eb1062078408d450f90323d4c3a282c2895712ac11342c3979e0b0c3968bc88587) (q (ReplayFast.packedGroup 6 0x1ee1eb84f303e601ea143c823179600f45e7900f050e07dc5128f890f2a1b8a143c82716be0f5c01e8bcf00b20c445a28381161624f45e4872b0dc5028e046866f22763d3437082c9087a028c14384f08593023416d844f047a0c947b142c3838618bc04e9059220d06be161822d068200f45e7887110ba06bc5e68bd300ae2d141aa835315d62c2c0e187c305b613cc03e9058858f00ec69b422d845a2ca2161c03d02b908b601e815d007a2f3c1b08aeb06922d141af8b0b06b62ddc0e1803d179e21c442e8e5d179a08b45e942bf807a21c45e7422d9d8608b2151c03d179e18243068b8d00662baa13bcff504ee2d4c0178b4f01b621ac5a34277857e20dc26182a304ee20bc5a242bf857e2d4c7f78b55140a0a8c6a48b44857f3fbc41b80db168e00bc5a7886b16a90aae237870285472d040a48244853f3364457429393b22952140c57b0b02462482c84f30332070418f838684e72bac1b089071742160c5c686090b0209ac8498651217e272c5c68ba1191e36643a18bc684d718243b487890f2a2f2c5e386ef1e36206a126c3691cd905b60b683e282630b4c3ff819c80af04c402b4249881e1044009843b19b6332a11dc74f0f86190a100c5830c5619c4375810d104609cc2e181c1198a01dc28684e883fb160c31591c11d860b2437482d9037633b400941bf871a37ea0bed03b1449053e16d917680bb070c338862f013a09cc82b85c2806f00341139015037e0034113817d16fa053c316873f0e9a1d2c5bd8b0316e2079402e820116fe00dc3db898d073e31cc4288f7f086a1a2420c8b7480bb0034113805d109a07f202ec74d0e962dc4581862d1c6a011440f83410e7e2dec0f286ed0fda003411386ad0f0620c4437805d07ee0fe447e899b04921f041df41fd8e9a1d2c5b88b030e7e2dec3768963131a31cc7bf871916ea126c817803c837f0034113817d16fa053c3168b3d037e2c0c0fe873f16f6006441d8921109a08ea0fec00d202a089a0dfc00d044e1d3480a417d801a08220a7c3eb029316640f5814902fa00341138733202905260be800d044e217c2cc814907a212aa0a4c26b02fa0034113885f0b3205240a79126829305f40a4863b0bda09ac100824d0d5a0034113885f037e00f42cc843705020de43998b9717ce29a45fc84770dde27bc0fe8d2085031664419886f086e1ccc5cb8be717f2359c5a7427d87ea3c120a4c03d106e05f40068227037e217c1268cb70292166420d426b849a08040be800d044e217c0df8599106e3f2401e843708b21ccc0a4424d8b321cb40f54215858a2572100c82f00790526599814915ea2e5c5f3822f146e033430581e506ba20547308f1e837306e4083814a83c30c1448a891d118e32ec37f85b283a311dc54241bf8b3202120d5c00d1435007600e849482fb20dc0df814f8b32049e39981ea81e70ca46af812481b7006c002c00d104a0012033c8330079006e033801b010b05f401e4067829e0014033801b175e07445f58437106621bc0428b3705c60f4458c8dc7105e2ff406d8997123e03cc1bf8f2115f103ce20f80f2810b006c21b873b010a006c21b87331806053c60581271f923e9a093c01b086e019c3998c0306e607445d789cd17362fac5e0841f0be2049c4f78a31017e16c44b88c4b12761412093c14f010a006c21b87331c824242042c01b024e10da033c01b007a10dc03380850c76049e0a789f4810b053c002801b175e2be45a9808516320d4403381ab0c42107c2f681d1139a2e6c0228bc101ea1b2c065814f1816122c5fa80c30d7e2fac51f8833049a21bc8e382ab084e0ba471d8f050d2224a41758d0111ce026c09341ab8036053c01e89f5086d03ce5f58bfd1aea3c6406d406781e6019c0d58e23170906ae0a78c0b10da1ccc60140678036053c0f08b5315f20934042806681e7053c00d81e0810b006c39d8f5080cf2e6c0e88beb00362ebc65b8b1918322cda00dc0670e96006a033c01b0e9a07445cd81ab010a053c079801b00ce0df410a90b90cde04d424d858917ea2fac5a986ed15f2302c58c8351041a08041748b6d106235a48b789a308fa24ac34489ad06590856073830c840303cc5a9806717ea08340428af906a22e6c0d5837d03a22fac376814f18162e1485c8fd50cde249c09a8c53093635a20d5c0f316a607445f5806717ea1bb40428af9178206ac58c834d091506ae3a6801a81e707445f5806717ea053c00d808515f203cc5ef82150e961d346e38b9b163201140d58bc11a0a17fc1d5846b198200120d5c01b01e62f7c3a68b1903a22fac033874b17363d4c5c282151b8e2cdc3168085029e302c5fa8af90aba11ac45d84131e5a26344cb85e3073e048448f8689050227dc5b6883122de10ac42840f3829e302c35f80f30bda32ac86f40f38d7e019c5fa814f0036021457c81d117d6302c51f8a890e9a32ac3a583791632186c5cd8d05178243e4022835711a62534447856701e625f4629914f19e2080c103805b002206ac59b8c8b140e352a079c14f181628fc58c8bc1010a2be40338bf503a22fac2e98bd10bb2165407580f3067204ac1f490b108f9019e399801b810a2be40e88beb029e44a4848862d1ea6413c40f8b53166e0d041c782e11632371c00d8bc101ea019c39c8b9b008a17fc135406797ea080437680668037) (ReplayFast.packedGroup 6 0x21744e586ed17a6343465889f900d222c403c8d23107e079c5a282df05c237aa0c1c0f117a206bc020803d179e015c59481e510ba2f4c4e18bb300d2272c40d85ed0c021bac09ec1c315d504de04c8bcd01e22f44020803d179e203c169819d164903c604c8bcd0082038409e8bc71e1a1e54413874316be1d043958b8d01e2224c4228581101e111422482d30dd6403c52e8bb317922c2c344803d179e24f45a28a2f0c5e24bc71f40f18f2a03c409b413d808202645e680e1027a060c07886d71016114a0c1c13d01322f34020803d179e015c594817d108e1da43c4896917960704377845108a61bac1a082db0bda2c2c0b0c81b03ca240209ec099179a00f45e7805716520ebc1e6889316be19d42c0879b101e0b6c2248b0b0dd60d7c0f285ed056d038607088930cea16043cd86e70892203a070c0e101e225a44058de281e31604849880d205903860be884709ce25a204cc2bf17a200f45e78865201d01964498a33089e07041384041807a2f3c02b8b29008208b41a4835f06c22f445a28b0b15d6103411e8bd300ca1b8a03dc6710cee289433a83d903e9019616d857b101e02640a74041807a2f3c0208bd301c201045e9807b07d200f45e7813d00ca2f34407817d0f121e543cd896917962f1c44981c109ce1bac34485ed01e2206c58589c90e6e0e7c25f8bc880cb01040328bd2827b01045e983e9007a2f3c09e823d168a056c5af816111261604371416180ae2ca4170803d179e288c0e78065179a160c0c18b8d0b32208c232805d1fb62f2c5e38aeb0ed225a4377861502c2206c4e589c91a1a38946138a850fc6088c623847508de018c0768596839f19d4298884683072e8402b8b2905c200f45e78583171a09ac30488470ca2206c4e589c91a1a323c613818317923114585814f04e5060e01e8bcf0c121cac39b8bc716160794743415b8806056a09ec03d179e15ec371404180f60fa420684070822103c7618b5f002620845a2803d179e015c5948bd10082248c4e5822301d6060c09e8ced103617b43748d8d0dc20704532853719a21a120c1c03d179e15ec0c1407b807a2f3c158807b039e1044009857b179a20840f941cf97a601ec406815e80f700f45e7807b179a073c0f9c87117a1073e807815f80ca2f3209ec2bf179901ee221843b056200f45e782db161601ec7618bd301e22f1c070813782fa1e5442340f1807a2f3c02b8b2903ca21745e8817d108e1bac3b487890bda2f2c40d86ef1201038642e8bd080f7110c21f803d179e015c59486e90dce17b45098bd1164a00f45e7840716be0166056889c80af00f45e78059035e01ec5e6885d17a603c45e4882906662f2c0f9813710ae015c21f843b08860c4437481d90bda1cac62e8bc680af03c45e4803d179e016442e8bd300f62f3419981370e6a2e3442b83e900ae2d144168b5f05d207cc3e78829179606bc40782870ed21cac4e589c9178e343461386ef1f52348c19481d917423fec44280e114c904de03d8bcd007a2f3c02c885d17a6015c5a280f1179220b45af82e910522f2c3e781af144641fc0ce89c30d121cd411b8737176629943958b8d15d612dc5858bc71036057c0e789c90b261654613891705960ca470a84a1072503c603d8bcd007a2f3c02c885d17a6015c5a281af01e21eac3eb87c90faa3b0c5e5879100261bd40dd86931616346c62989d1103617b43748581100a416452340f180f62f3401e8bcf00b221745e98057168a06bc09e8411081e07cc76180f1026e24ac4ea828708863fa43744287807a2f3c02c885d17a6103c761807b179a10440f98057035e20dc407881b0bda0a8c3708ab5174219cc66d8367062103c603d8bcd007a2f3c02c885d17a604f420881f300ae2d140d7820d16160b6c3a78743101e2e345e387690dda03c4491892b1a1a2754691881b174218541618aea81e301ec5e6803d179e016442e8bd300ae2d141068b0b0e862f1c376874f171a101c5af82e90f2214ec2078ec3082207cc1f481af14460ca4075828717661a1c6688aeb174203c423b83631ed10a1e1f785fd094a164c10ec323103504f603d8bcd007a2f3c02c885d17a6015c5a281af10b606744e18689176608dc5758601103627246138917043a04f41068b8d0e9e2c2a11bc3830386404210ecbb3168a00f45e78aeb14ca37a4704413787d2101c09b41f38af61604009905912ee103c169920683bb0b6c1c0844e80f70afc02c406f830e026a02ccbd1201e0164032c03d10ca2f3a02ccbd100f601645a2882317960a1c5e386ef007a2f3c1eb8bcd1f62209c8078aeb16be3fac1888381161624f45e481f300de022c283806480df07745e6900f104e2d7c01e8bcf127a2f241aa86bf1446057c40d89cb13a227246868a0f184e44942b58bb3046e141c39a8ba1171a0c546b0847700dd07ce01e8bcf15d60d544138b5f0592403a03dcbd1050e0f5c01e8bcf201e01ec4238f43144a07cc0f78865179a3ec41758b4506da44ec74a903b06761c9473e407ba01e00f45e786e3052e0a1c4208fb100f60bac4b4821d1dda2d140e0836d227641b402d8a5d09cd0bae0ec882317960a1c5e386ef07ae00f45e78fb1104e403c5758b5f06aa01ec585893d17920b261648c27224a2ecc28387351742022c5c6904d10350b264c689c910361c143b48fdb0115))) (q (ReplayFast.packedGroup 6 0x20ac0738e2d0036089c033886f0bda18b43618d3d10c203bc5138bb515da2f541ae8a4d094a0d5c48a4053807a10dc01b8e2d104a001426385c30b7e014c35b882f1f223312073c437006e38b400284c70c360c346708cab133e039c0974019826a00f409e8437000a131c6a48466800b001400c8b89010b05240ae4019810a001600c81310e72089c09b801b0e8a218400240198262089c00c8b8f10c2006c017886b172d006600c8b8b006e019c43780db1ea63f2471682770f262c8c6708ae507ea02b41c78923160a142c42f8b930e662e5a00cc03700ce21bc0c18019171e003406d8f531c5a413c316822704ee207c572879316460fd41a080ad1dd5006639c87450262001601b874b0c62207c1bc8067070a1e4c13b838f068221bc113810101b600140d58ddb045e217c1dc801917cd0406033886f044e0fd45ed8bd7161a0dbc080882317b1060e01e882b104a0294430801a826b20bc01e4037832a019c437800d01b620dc0a48183042e2dcc399873f0e9a1d2c316803716fa2dec581881f16421bb41a0838b06e609dc67b82e9188a31b4493837d18a619bc6b4849b026904be30d85c31a1204bc1be419582620e520c1c00d0412036a0afc1310131057609b801a827b0f7401e4137904a00f2098c82b007903c629b83248167149c2e340a7906600f204fc86f16d502661138c08811f0cec1028e7c80fb0854277404185ce0b1201ec041178a00f45e7886702ba023a03dc36d066d01e630a8ca080bb027c2784041808200f4059404180ba01045e6803d179e403c0f9405d8082057a02bc37703290106020805700f201745e840798ffa1ffc3cd8969112619dc053405d8082015c3ff803d179e21745e987d70faa3b0c00982b519b6291a02bc0790ca201ec5e8805d171a1d3c01e8bcf00ae2ca403e89cb13f203c404c81fd164903c603d8bd1007a2f3c02e8b8d0b0618e45208b2481332e8401e8bcf16160d7c5758cff102a35640f28741178d01f603d8bd1007a2f3c02b8b2900ba2e343a78b0b06be160c42e881b17a617b40fe8a4117421834575407980f62f4401e8bcf00ae2ca402e8b8d0e9e2c2c1af85831fce2bac03c885d10362f4c30681fd174101e603d8bd100ae2ca44e580ad16be01ec5e8803d00f22f3a03dc03d179e015c594805d171a1d3c585835f0b0601ec4238fe7075e0f34575820116be2e84171860d190101ee01e8bcf00ae2ca402e8b8d0e9e2c2c1af80410ca219c45128ba107b20b643a08735178e2f2403d881b0c1a17cc5758bb30386251409b845280f71bb402b8b2903ca00f45e7835f00821eac4e589d110fe314c67f8d1b15d628d45a2405d80ba01ec098803d098e1d6203dc05d01322f4409e8bc702622f24376803d179e01043d58057165201ec42383af079a2d7c03e82e30f862bac50589cb13a227e462983030d9202fc48388db176501f602e809917a22f1c03d8847079a424c16d8041057a060c0788069087201f40d2842480f7015c594803d179e1944338807b17422bac23b89e481e3010402e809917a204f45e38057165206ec21e87cd108e03c45e5418380ba02645e8813d178e010402b8b29047a1f2c2b08bcb01e2211c21e8068827b015c594803d179e0d241af8361168a2c2c57582d1038601ec11e906f00d104c60208057165200f45e787d302620d241af8361168a2c2c575840b05a104c602087c717961f4c0dd805d01322f4401e8bcf178e015c59480f1108e424c1d783cd1e9a2d7c39b85ed1616206c0f286b481e300f45e78a230ca219c45128ba104ea182423b881b1396343464788c51ac20e9a034cdf1212501760348bcb007a2f3c02b8b2901322f44410882717a62d7c3958bc901e2282c575805d1742182440d835f0e862c2a078c6f500821eac02b8b29007a2f3c4e889c913a6314c6138d011ae644d421a87c11766126c24f80f106920d845a28a3915d503c6101805716520b8c020803d179e288c0788aeb0c2a04c45a2813d01d6060c66e8b0b008a049405f88db120d060e15e823d066229742aa85e31426211c21e86e6827b17ac19f8137857a2972098ce3b07fa03b408240f18c4628e42f384db168902660d7804100ae2ca401e8bcf0132206c42e8a0b0bfa2f4c5758bb30d421f5c3ea82350025026601e8bcf00ae04f4594407990ba37d2034c041007a2f3c41187c9164a2f42020c04101322f3409b80f117a201a403c8741171901a6098804101322f3403480f117a2015c594803d179e272c0568b5f10ba2f4c42d819d23821b5c3224131808202645e68069026e03c45e8803d179e0bfc0e0845302622c9209bc0f117a2010402b8b29007a2f3c5e38137171a01e409ec9cb015a2d7c42e882d17a504de0348099179a03c45e88041007a2f3c02b8b290e9e2c2c09b89cb1a1a02b42368b5f17962c9442d878b033904de03480f117a206bc04c8bcd008200f45e7881b10ba2f4c4e1819d17660b4c300813d08a501a60788bd101322f340208057165201a42c18581171a40d45af80ad139601e60d7803d179e206c42e85fd17a6270c5d94069875e03c45e881af01322f3401e8bcf00ae2ca409b876919b601a45e382ff03820f2c3758b5f0bda0162034c099179a03c45e881af008200f45e7805716521afc511818316161f0c3a78aeb171a185439b881b1792) (q (ReplayFast.packedGroup 6 0x1cac14380a5009a027c0a481710e861c440d5837b068209ac1a8831101b6085e82c85810d0d07161b781aa82a30d1c06d400f801e050609b8005027d003e007811586c6035e09b813e801f04341348217001e01cc03a8404801f085c0b88769021a050406b826908ca04fc3ba800f0e260a540a88114801f1cac0b880a50dea04bc0a4800f01b60b0c0a7871301ce06ac13581d9038a049c2528e5518ed071617081d90386393c80f8fd9017e0a3c18283e9122a309c622400f8e5602940b88117001e049c2e28a61017e13747a380e719a20b841a380990e261d0c0ec81ab060a31d46d4400f8e5604bc2ff800f0389085e086872b01ae04bc0a482690c2e18bc09380db042e0712013c6f5094a3922007cfdb027e20542c9859505ae171c05f800f09ba039a007c0f5025e0d1c0138915123a309c6808c47024a003c1f48045035233ac0d540279bd60c14013815c842f2054408862f01b6185c093872b014a30ec0ae41c5814a122c0ae419b8e5602920a0c10d01ae09a40a081490c5e036c30b81270b76123c09787110e56465405280e70bf605763a181aa8283043424782690ed205040ae8099038a1c440cd41c585b20b4c7ec80771d860704372419b99da291c10b8013017a114c42d86d723810576247872b014a05240b882870e221d0c0d5820d1b52268c629892b13da066c0eb8077053607142de919501ce09ac1708c4507d2114c22781c302b907160e281bb0386036c1a8856b013e0994130801310023d8c37041d7838219cc0e2c4530dca0fa4696419b85b220347ec8a0103821baa0a0c269021a05242478465027e41640739035013e02b44f4817102620b5c04c85c30e5602943d086890dc230bc2bd8ecb0a120a4a086c1370445035e13487690c560e141118085028204343388fdb104e160c2df86eb0b8605ec04f848908fe066c0ba909307be05440e2874f051a0a440c180e701ae06ac0eb880f0e4a09da1c2c2690c561d042468363027e19c42df401d92ee0d34009908f021e08ac00e85ea84d30df40af400384d2000c4b08ee086ff04dc0fa437d826e07aa1b9c37309e90dee1fa8dc486f3083462f436f8e560dba187c48f061e28021b9c741090a382c18e8eb1040a1cac23485df1cf90dbe6d480a486cf097410788b886cb0d7406d414182e205043b58084866b0cd42f5436382e21db40a0435b8dea1ee447143579b461f0c135434f84d6103c16783411f9e368a1a6c7d51b0d0d161718f828667187c52e8dd100250cc618587b2865b04c4109c137039d001e38e82a90426001c1f6432594ba1eca00bc4a5002d030e2fa80c282b31a7c52c403d82b200f2191c50100790c7e334803c82af055c01e431d89f600f218bc69d00790c3634c803c86171a5c01e42eb8cce00f216fc66500790b76331803c85af198401e42d189ee00f20aac2e302a90b2626584808013002416e40bd904202f200bc5fd002d028e1c080a284af0d9409f40c38b22030a0edc0730b9d05d6315825680f30da403c4025804a05d2008c35b05ad00060008010804f009c0ed4029805210ba02bc23d00ad0afe30a88bc857b0db489842b7870240ca085c37b02150ad662480848563127404f42ad8eca04fa151d19701090a7e88980ee852f30ac04c419983321cf2081c1030355042e0858cde8527193c01e4005800a0a4a143c0051d7909de002829e8477001411d4273800a1322138c005182109ae00284ae84a70014260404d800a0132001c0050005071e00281c681b3001406c4237800a3b5211ac005108508be0028730845b00145504229800a12da045c0050115072e00281ca844f001479a4223800a350210ec0051825085e0028c40841300141564205800a1262100c0051bfd07f600290e2825b001409641f5800a44020f9c0051be507ae00290fe839f00147c241af800a3bc20d5c005162d06760028bdc832b001451d4183800a2e0a0b8c00517f505760028396829300145a84141800a300209fc005180d04be0028b98824f00145df4101800a190a077c0051759039e0028b3481b7001457b40a5800a2fca042c00517d1019e002875880a717f4252821c806f1f1413489b2805f270c1d487d700250066350837505b6103467a8977075208a2006c60d0b5a16bc065842e800b04c4002803700320034827801b826e44a2002c03700320034827802f0e9a00f441580a5000a014c0774005807a20ac0068005098e0294017801b006e0064353904f01b5014e02980e7041a0214002803d1056006401b873f001a019c1e780a510de0fd43998351091604fc3ec40e7807a20ac00680a5005e006c01b80190e66413c32b4085807a20ac00680a5006e00643a6802f209e03bc01e882b001a001426380a5005e006c01b80190d4e413c04280db90c22bb2042c815102200f4415800d000a0294029803700320f3c827802f003630ec6534053807a00bc00d80370e7e05c4006c085024e20640af831701b605240068227084607aa00cc0e701b6014c0a4800d044e006476b40e7826e04c489480198e660062029c0190e6600f4412801b1056014c87882531981014e396801980321cfc01b803d104a20ac00c80e7086e38b43a6801b044e001403381410d120404655805304ee19843618d3d10c203bc5da85fb15d904060028037007a10dc00c874d104a) (ReplayFast.packedGroup 6 0x402087c85d16a5034e0a480d310ca07fa080c865052d034e0a4887116a503163cd8969112606fa05ec2f106be040a05bc13103f902a60548114805f191c01740ab8936128c2f1861f025d02a60078140803b0c5c1164019878a02a2007c01901de09a416b801901de0314134800f0ed230bc06d80a7003a02dc204823d087a110c2bd8fdb101e088c3d5855b09b202aa05bc13704d2006407780c518ce088c39580b70c2e178c3708eb10af6125205bc0b702e209a4111801d03761cac05286f5014e027c0078127017a004c09882d30132113c11d836d01cd02f609380b702e209a4111801d03761cac05286f5003203bc0628c2f014e027c0078093069a026411d80e706da44b40ee8e8b031607c427f833c816f05c43b482690446007409f872b014a1bd40e0801901de0314053809f18ce04bc22480b70dc2203c30b87ab024e1b244cd80ad01ce41641e9830e816f05c41348223003a1cac05286f5003203bc0628c670af61b7c0698eb12355007600c80ef018a09a4053800f02e21da437386e500d215ec30b8223027e04c404c818d003a066c069401d8dce15ec11e8581185e036c22982d3015500660628269001e166400e8019016e1b9c2c0857b047a114c22882d905a60ddc03b8013045a043c0ab81a6816f00743b482690032211c1118599018a003c0e081c301b6029c04f872b016e08f422184410af6203c3a187410dc2156c0e5810102fa039c1888f5f098902de2cc80b701ce44ec0ee829502e502de0e180db0352211c09f80ad11aa1d0c0d580550e8204ba00cc26905be088c395813f044600740628269001e1da405e812f02c6006404c80b705b2038205bc743035604bc01d8d3701b601142cc81cb014a05c405b80cd06ba05f404f840108a606a436d81290d06235a0bec1ab06ba03340978045027e02b41dc88d502f902de073836d035a0c440f88e8b0db602da0b1c171014a1bd4328812702fe06143d588030d92266c64781630802027c05682dd05d6131407341639182113c06d836d02c506167a280e185ba03820bfc5810af61b7411e845305b203861758076817b1d04111401d818a09a4007876901c206144dd8223017a1d043a181ab0032026414389bb027e0ebc2cc812f007634dc06d81cb008a05fc1e483d3013e039c056801d06ba23544f483f9219a21420bfc17f066d02f613489bb064100be6c480128033103442d802f12ee006405e818b2085061608680e1075e16640628269001e1da439587430e8206ac01d812f1a6e036c05381cb008a027c0cc823d052a0b8c066835d19de2474680817d80aa04940c2801d83560b8c677891b1356314c0b880a50dea04bc0be85910b1e00741ad905b01320a1c001429581ce0db489d8ebf00f60a3c0c541998af6139c3738199088e112419c880f154a156c149417d819a0d741a240e18b3203141348769057615ec0be817304021b9c11189450332224c07091cf0ab614e20bec269018a0aec14a800f069a0264093817d014a0a1c19789bb04450cde16e8076865f16343a0812f0d92266c16e903520b2027c71280e682fb09a42bd87d102fa0c863958222852b0a540b842bb82e2034c14ac23703371bd40cd40d3824e0a542c680d2852b09a4077829507ae41641ea83d3044619bc187429581de029c04f8269024e04c404c80e7052a19c415d429581ce029c04f876904d2003c06281270262026414a90930577088c395823a852b08f42c090cf0dce038414a81bb0fa50a5611e842701c2224c6e987eb0b0201a41478447066d08ee14380a5044604fc3a080ad025e266c36440d38b320314007826901a6039c1eb913b20b2088c16e81738e820802069c0d302bb029c04f40d385e20ebc007823d018a09a41cd82e30af22454069822302ba036c0e18377118241b416c801307ce041c0b981a682bb33bc0ae40d38b320ebc44985810cea1b9c37081c30476036c67781aa818b043409b813104d204fc3a0872b014a1d0c14a81ab061602640c6812f04d2003c20482d31182036c02281710dea1a243b4812704521b2406980c513361594075828f014e0cf404f836d015a039a14ac269047f0c5c1868012818317b470082288157211c09f809f02e2065405583e9081a08f404c857b09ce1b9c37084c500ee06a42f680e71e8a02b43e887430e8223544cd89e9014a44d421a81ab025e2144773820b06ba011465290cd01820ae2055c23f05260a5400981bb01550a562bd855b09ce257a11fc23f0376055c7a4423f802615ec2738077154a08fc16c8f45089e1f441ba902685230b44009428f85a60aec407428da06a160420085c1067e111c7a685dd0dcd003e053800e838b1d0c0e242778af60c34373426586161b920c6c3630d5a1cac14341639ef2039a007c131026e088c08a872b04ca027c0a4809907ea05c409b813f0eea1ddc08a832d009a003c13486bf014a0a1c37a8efb19fa231c40b883b1072266c4f4896b126a37641d2818d04b6058c2e5811f0a8e10d20b1c68901de0654093868f086204ec0b185af0be207cc4a2812e84cb026409b813f04460cb41348115009a027c00780ef029205c42c681270e56029414382650b1a164440883f5032a1da438981d90e8606ac106836f06f6140c4cd89a306a220ec498892b06ce37641978321031a3f8a132c0990616)))) (q (q (ReplayFast.packedGroup 6 0x1bc4379813f05c206640f281e11cd226344ca8997184e32ec48f85b31eda293405f83af013e051432280eb0212046c00982030ef907863c0802503c105060a08735025e04d40f642099e3231c20f6c137010a039c0f28623027e05c411b8f271cca0c2c0be8209129e1a1c24d8e42833307943c183c11b490616328827680af04d4085812701ce021c39a8141026e08dc05480ef0b1a021409f80d30ca2180c0a48005038609dc02b410b826204dc1a58135026e042c3048735173621745ce410b8476042c0cc87370309066609b819917f907ae18585e4833304dc5f58a3f0331061642e824a82171cdc05e40878262021c06d80ef01ce042c1ae81418e6e06aa085c735025e039c04287370356079449b81ed102a1842043c137069604d409b82710476042c12880870bda06140e54087826e021c1858c2119ce0502043c01110ba04dc35f8a3f16a62ff457c80cd061630845cd808720f9042e09b82510e6a072c11d834b0e6a042c39b81eb1036272c418813704922d8c0568bea8493343412480ad155a2c045708b5910fe24da124c13715f22e6c0f68b18821704dc08582730491042e085825484e7217409b8a3f17fa2be41b0819983323b6a138cbeb04d721745f6426990ba2eba130c85d1671095639b824a84a30944073873701de049c2c680db019a02140f981ab06ba32b439a812e84a304dc39a8737082e217456c424b826e302c5f68b1b17fe079462e424990ba2faa11dcb39046b04dc72841998dde206c4e58d0d13f223140cc8e24833b183446c402b83ca1bbc68689f9033a1c1c64b830508ea0edc26f802a844b25044638923122a38ec6d38304843f0ddc01c41cd810a03bc11391dc80fb43cc0ca808501ce04bc0778227001e05c406d80a5050e2a1410f80cd1a3e26344ca85910b1e128c63989a5197622243b187611b32073428a807c8447333400942158376102c22a40879396343464789f91ac21f8c6cc816d010d056e0ad8452807b121c01e4211847a00ba0ffc0bf056d07ae614810283c7092c1b081dd15f5042e125836102162bea0eec1c31cba0c920edcffd0ec506fe0ef8300837b260c38240378a9600da018c5910b1e274462989cb1a1a04cc0188947062a31c400441a7894e0cac162825b0f76257428b419d8dde1dcc0f18704833727e44508940833335843f18e73062a04ca0c6c30d0fd5062e30f8185896a05f20bfc49b02fb0c2c2f141739a1a323c4a0919f18e1040601283e31d250206136808113620402020c2e5008105a60b4830082c70c740444157850e3dfc052415190ba206c59b836115f1050604c8afb17da2ce45ff8c3106c21534542409d838618bc04e413d806a0e74460412d813226344e4846d10362c6c08ac5fd0e9e2e7202dc22500b5034e0548171025e0214077822711360742038c2dd01c2416416c878d059a115a034c2550e9e0142008c01100cb04c41bf401180e209c405b834104d6019421981c302621f0c034813f01ce034c81a809f015a266c3a7812f052e004409387370e8602941518f7f026a0a1a069c2dd01a6433a008c131026a004200dc78303ce1c12008c26b016e1cdc14b827300e202dc138800f0b9600440738065014a0a1c37a801b013e045441b80ad077207ac43089e90386188c3d086890dca194441f89e313b6047e4d584290ec21d8c11a854504b6047a08ac07101ad006e038801b104e04fa00dc29704d609c405b82db0036019441b81eb03861f0c311815b080630b413040b7826e02da080c7b501fe1bdc16240ff8f6a1c6c38c8211057103e63da82b90e3d0316311809194ba3e7a038c011069204c459c809104d600441a4813116720194138834105b601c48b980c480e300441a48131167201c4062c867165501c6008834902622ce4032827106ae070c0348e5080370194008826b04e2006c0628071069204c47288b3880e304c4138826b00ca006c06281f504e209ac032801b018a0d0416d81c30f8645cc0808cdb00e20f9c069c27702b501c6032834104e209ac00d80e705b61d3c0629173020201c414f80d30c46049c66d81c3027e04bc1e5809f015a25e407c88070dcd03e634490030e6e0292069c2db22e6336c0e18ab880e3070c317809d00e201da062c2db018901960088da302a2039a00dc13100ca03fc069801101ce0b84151876904d609c40fe801b0202070c07c862f038e089c7b48823046d03fe098826b01a60194138801b0c7203fc411812c81ff070c07f87a2821f08547fc40ff82021e9c298839881f328941cc81db0a6201da032c01100ca0d240988b39012204c459c87951ca1019607c813103fa0044073834701b601941358271068203fc3cf83db021e04f433b9177059e004c6a981a119d2161a087c2710022039c1a380db01fe06f41ed834108a10196098806482030b5414c917680cb03e403286bf0035019614b80f900ca0246432828a80e301c4834406581f2019407f81fc80cb067413880f904d60d0403981fd01260244230806481f31d0c135401182920044069c101051500467fa81491b460d04008827104d60b6c8b98867168d00460a48b1d1b4609c40698b4f01f22d1c00881c3022a0a5c087806991260f6c1e68969137616044c2914904a201a208acda304e2070c1a78ec30f2215ec12486e681f303e40a441018262) (q (ReplayFast.packedGroup 6 0xb040f281bc804304dc052801b01de16a409f80db003e0b9c1728c6f132e247c1849041078200a200fc1e500c5006e171809f106202a2004c13701ce205404c80a50dda03bc09f800900361c0c4ca8cbb0b66218c3288183006a05440f9401b81ce03bc05286ed0012205404c801b028a00d43a78651035616cc0f289dc803704dc1708149102a03bc09f81f302a216cc4b88c4b0e0e218c0108182801304dc1708149013217b409f81950fda02fc06780cd0b4e0bec17c80db0e0e32fc4cb89e1024220fc43187830f02073c09d874f1e96243c0d580431dfd0016003808500ae029437680ef01ce00240978227000a04c404c801b00221a942c6812706161ecc06d8359030604d403e401b826e0294376813f032a1afc3f68099003616442c7801f0332077c162802303ce025432c81b680470f0c32d8fbc804302a43b481d903ca021c0d5401f826e1fb435f8195027e026400d858d024e0c2c2c785910dda03342d180db038e394c0a4801f0e06073c62586870386278c2bd86e5107e03841d783b905b2056c04f401f819a033c3c187810276009446788c5041e248c08d8327031e03f200dc6ed02e62e8c0b688c71ed23cdc4a7899b0cb226343c180c70f8231c40ef801e800b1bb4077801b000a057a00dc81505ea0bdc6574005826e1bb4077881505c20524171809f027e00146568569195e06ac3b480a903b2218c0c184010f86021a002c13705c20524077813f017e033406d800515a2360c09340098262015c00380a501de039c042809900120d04008802100361634093861f061624e40be81eb1ca612c425980db01d2004c1ac8ecd0812060a00dc1370dda039c09f88c7131a006c09b813f01de1bb4463896b02de26344a0899b11fa004418d84c701ce1fb401185af0ca2001401a810981b60d74031c74f0355008e09b86ed027e065406780cd018e0bf409d87071156243c49680290092218c1b5914f040e06cc121402185c60572004c00700ae03bc09b80a501ce021409f810900c6073c01080090f060f040f3830118fa31ba010c1370c3e160c09f83c30cb6033c18189190616278438786e9107e03843b480a905b20b32004c1370c3e172c2c184c70dda04fc0ca81410616251438786e901b619440d480cd012a231401088d51336246c0948c4b1c4e04ec0118949001102562c88315005204cc2da8ca91c4d018e09b808501ce042405286ed027e205417082e505ce05240e7821f01b603340318147005202543c183c1061231f41f041478786196c0a385ae82a3194400a406380c616c2084c137014a1bb409f81270b1a073c08488c7131a25ac48a815102da0f843c1814082db0f0c32d80cf193d050637688c712d624540a8898d07c2050441d81be82a3031c755883d0605050637688c7131a0f84014883909c9042609b86ed027e065417182e105ca0b9c04f8149080204242388041028201843c183c103ce0f847b8899713c2247c127883e828311e423881b7004a05041e1865b028f25d44b7891f13c20c24380883e828306dc01283a08213163408480db006a1f0c3288fab03550426777806392e2312c3a7870703ca06aa00fc0630266259c150856f08de127c2684007800e3b3c09b8268800f04c409b800704e10056185870e800f04dc11d8057003e001c00a817f0dda073c42e8b9d19ce182408489cb1036078c00841098c12343464781731c4e348c638858f0f0620e40ef80250b69005609b8c0b1736273430481cf002a206c0a883410022011e0e1906d0649005609b8bf50dda182451f86bf1396274468689f902e6283c46e8d230b22163c0f281df03ce0c2c15088a9002a2be402386870aca135a00ac137147e03344f2909d0a4605b2003c247021205fc376885d17860a245ce8ce7094a327400a8173129e25e44cd89cb09a61b646518cf11036417c0c88239000d042609b8c0b083e2e6c4e68bf517821bb40b98979133613ac685401f8212007c09b81cf0616251200fc23b0212050402b801f026e21745218bf717860a2437685f31036272c6868c8f015a23144a08b6f05c2073c5aa8035080219443e184631d8a2c6a00fc23b003e05063a780bc803f04dc02b8bf50dda2f0420f82ad1816042411d881b139627444e48d0d1282314c48b82e122ba2d4c00f8691039e3cfc0e1803506ee1d3c07581470ca202fc12b401f8e9e04dc3768a3f1632371c0ea801e8213131c11d80570d7e0504084417f90ba2fda0a0c61f0b06050457d83610c1a033440d89d31a020c2c0f586e901d606a4091414190ba04dc30f8af906c2183409a814082cf187c2c1870f0dd61d6c52e4141826e206c4e88c53021705fc1a14109826e07cc0848c0b17ee2bec14486ed06c2033467f819d1036196c17389cb107a2b344fc80950611042642e813703e628fc57c841f17ea2f041b080cd0dda206c0ce8c5b139627444e489d305ca0b9c6478c53122e340447b915d1f9a11c400f8041059623a445588690096059c094408785b60dd410a80690f9a086c11140578262042c07780e7010e015c39a8227066200440a482e102821cdc042873506620524170812f035607940a281091022167c0ccce6118e1042604281ab03ca0b8439a812f0412042411b4145826e08ba084c735025e0b840d581e5041200ec31181c3021219441324109826e) (ReplayFast.packedGroup 6 0x33e09b8d04819304dc1a140c7826e095a062c137139902c609b841e812b04dc46e4093826e0ab2048c13722dd021e09b81fc810704dc52d407d826e4352036c13717f9015e09b8b36809f04dc57c4049826e2eba021c13717e9010609b8b9a807f04dc5e0402b826e2faa00ac1371631001e098813704e204c409b81f5026204dc0fe8137039e04d40038005002a006630b82d70616006c6178c670dc215ec4e04015800e006442e8bff167200545e1812d18e6309c48b802b1396045440d402b800a2f0c5fb8bff16721ab487986bf1a1a02b46378b6f03b2077c3a78b9d1ae612942fe82ab06b61eec67882030056053c04e903480572f0c16d8afb00d200041ba85d91502064c20e4019826a04dc0e781fd166e0054002801918a6274440d802b178204dc16b830b18ce30bc0208b9a805704dc2fe874f1735006609b800703fa005400283430936006400dc61702f9006609b800717ea1d3c6824015826e001c0028019002a006c0fe81cf10ba2fdc58d86ed005623f44cd89cb103617b40218bc3009200fc01d8b9d14162bec69b8b5514fa133c33e40498f561f3468d893916a9010e2fe8601173a2bec2c18945006a3f643c68f450f561f3468d81a5027a2d52015c85d015a113200dc2610031005609b8019000e0014879826103fa073c42e887510e22ffc58d824b08da07944c68997189631cc6138121123e27443fb8b6f00362f0c0158d9f002a2bec15f8b9c80572fdc0368b5509fa0b841068c451a36063c180824101061ee41df401585ae005200dc5fd0c022e7457d82d70069006609b8007000a2cdc6e38c0b03fa073c00c813717ea219400d883116d9006e09b875f1632006c49189cb005a206c5a985ed00562f0449c87cd008600fe0b39049007d010e09b803b173634dc020ca0b15f100fe2c182b302cd00ae09b85fd0c022e6c57c801f928a00d409e8fd9047a1e3416c8f62803704dc51f8d0d13f2258c2098e67192e14841db83e4803304dc605886510d2073c0fe8dc7000e2fd459b800522de00645b6801b0c2e007c4cd89e906864354787849b1b3e080c2f18a5d0c960b4c14681d702f23e6200fc1370032006c30b8b6d17fa2c645fa8a3f0b3234344fc896308261da43b8846b007e0b845a984011b3e24e40278af9003e274415f8b9b0b0618648658013051e0cfc2f082d718cd007e09b8bfd17ea258c3b88413147e10b4629834308b60104072401b826e2db45fe8c0b22de2c645fa8bc10036266c4e5834321aa206c68284010c02007a00dc13716da28fc2cc8d0d13f2258c3b8803f05c22d4c200801b18a6274440d85fd0c022e6c00fc13d15f1006e37686c90d36039200cc13717fa2fd458c8a3f0036185c00c899b0215006617186ed1a1a27e471289630826174464b830508be1dc41db80b10031006e09b8bfd18162fd449e8b5322de28fc5e0801b1336272c4f483431036341430085cd15f221441f4813c80370b8c3768d0d13f21bec71289630ba2325c2ca8771076e00660db84e10589001e09b800717d60ad4596885d10ea21c45f68b7b17ce20b439b873516c62c3c5c880ad1396206c15f85ed0bfa2bbc5db81770d4225da003c135026204dc00281f503fa073c003885d16721cdc5ff8b1b049611b44cb8c4b0e6a247c4e88b9d0fee0afc2fe8b6f15f62f0c04e8159206a007a003c1371aea2ff400381370e6e07f2003c13718162cdc0e781fd03ea001458c8dc7000e1c140b0898d132e17b4613891f0e6a2e6c01d85fd0c2a2f0457c81591a6e070c04e809116a60b4c7df815316da02fc5608e3a800f04dc58c8a3f0b321dc43b98735173600ec003881b057e17b42fe8af91782070c04e81591a6e02445a982d31f7e0b845b682250056248c71d80eb03d5001e09b8a3f084e1fb44e589d11392274c4fc842d1a0200640218b5305ae006c003861515f1010e170816902a5010609b8a3f084e0b840208b531222367c57c80451c1e09fc77f40218dc230bc37284bb0b0207042498f470b91006e09b82d7000e006c57c8c1b008a059200fc1c30c8a031200dc137017e032457c862f1e95006609b8c0313f234342cc83e503a606dc37789131dfe1cd45cd9037008a010401f802b118d002609a86ac800f0ddc0e1862f20da09dc0dc8012800b04c409b81fd00ca04dc00380ef000a00241a08011003604bc0e585f1024e011c19281cf0126006200dc009000e039c00f801b0012001400380ef01ce021402b874f035604dc1a080a50dda04fc0f2835d01b600e4093858d118e263448a87070e0a16a441d83068037002400380e70036007e0d780628037001c07380090e9e04dc171809f05e60bd42c1813f03560d7406d8fe70ca220c4054888101b100260988005000e021402b8009044e084c09b80ef025e17c409380a5039617b437680e7027e007c00d81ab0f86053c1f483af0336248c01080bf0606246c62587e5004704d40b84021a0c2360c07583290291007e17182e1013e367c0a440098012001c02b8005010a029437680ef01ce00842ce85a9118e245400f83048043002402b8005000e021405280ef01ce018c00dc6ed03ca104c7e1898d0b3e231a004c00700ae0214002813701ce0b9c17284c7014a1bb40778195001211c415088a90036008408b8049039e0b840a482e3013e10043e188c10356))) (q (q (ReplayFast.packedGroup 6 0x38403882750d5a02bc41f40018be6206c4e486ed036a290c238831911ca22a44e5894105de0b2c48b89d118a6328c23b8d0d1c4e274c6808cb1191e109c01a8afb000201fc01480611d8a1e0c1dd809b009620fc2d58128805304cc32d800c800311dc23885f300020a7479f806b219a032c0258ec5005100c6001885d17da2fdc0038bc3010e0dfc1618afb0c02206c4e98d011392245c4e88c5313963434376887305ae04d43568bff152231bc23585c70b7e02fc3158b9d094a0aac1ad8cf10552072400081230bb2062420e40118d120802004c0030c560172003c0110012084c043800711c201240188003103641f430680410066013a018c005048a0ba401580430dda0124703811d139627246868941184e15ac016820f002a0c54479874f0082025469182831b1d001e1098009002221745d880070006206c83e860d173a00cc57d4007800a21745b7800916aa0ba45f68bf70dda290c0088bb1010e084c1bf89cb139234344a08c27000e3864622820f16360c54479874f173a348c63887831b1d001e4e88c53141e2fb45fb86ed1762272c75182e91282343452187ed07d20fcc1f88007173a339c07f87e51bce0202003c00317da1bb44e58d0d1c4e32c41858a430b96001c387865101c220fc13a9185077a00c458d406780060c2c0e183830c4601c4372400780060c2c356861f0b06001c0b386e90046112c0384009800600441bf800900862384703802b0092084c043886506da011c89d804f0c1a206c4e58d0d00ce408423580c50c3e001c3a782212089019e4e88c53141e272c68689c900af000c002836d008e013c01580430dda381c08e86bf003e01040628095050604d404880c900da3c3c24f877103920c64479896520a607a2004c21304d605fc001801106fe0db4043885d008e2ec457d860d1036272c686801f0012339c8104055800644ec1b6821500471da46dd86ac803f000c30f8939044205f200cc0030c2e044449c8019047a102434f8c7f230602d433781ef225d0066001913b06da185c088807b04de01d407880b5051e2972008c37f0c2e0b5c2df830b010e31fc00d8c67074500161788003816e0cb400c80030e6e040c0028c2906ca039a002c00300220064032873706821cac0e1800520da1cd4317809d007605340dc80df0fa6004c03b857b05b23d143758cdb22e50066098800300aa039c00f80db06ba06ac3a1805501ce000c00f8019024e026406b8085004604bc09a81571336029c05682b08047039c0848002803f084c00c8055024e029404c80e701ae0dfc35f800300220d043f680570386040c836801f00ce04bc01d807d01de025c65880ad013e10040118451020e20c41d780130152061441f40978b1a17c4252894f12f2266c76c901b0d22212c38f820b04720eb203ec1c320da18bc04e81b9029a004c06f857b185a0bfc4af40678e82007e1bf805700aa026407380d70006004400280e9013e02b44f48067027a251400f83e90d120a1c428405584760dfc0018361017a0cb402b8afb00060d8405e832d00aa015e16d800300221f0c0a781c3047a15ec3a180050c5e30b43758cdb101d0066001801106fe015c073801903060d6419880da8033039c00180110682011c06d835d03561d0c00c800480af08ec001837f065a00440f18341008e0d8402ac85d009d000e0988002800f06ec2c186a30c3e1ba2001c0070005009639b8014800f1cac00340238802070c1bb866b20da050c228822b02f6025a001c0a70046001c0018b3916de2ec404c8e07015a272c83e800f8e822e72001c02306fe001c01280d7032a039c05280ef013e0b8c0568979133627a41098741025e000c093858d0be2129480d816d026a05c400782870dea1c840ed88c7054a09644b5843108e604ea001c0d701ce027c05689e913360ee417180ef014a1afc00385cb026a05c400782870dea000c428805501b60334181891b023e245202ac30b0c46394c0e2814880070c2c06b83b905c606541fb83f507f205243d980db019a0c0c1a2891b122a24642c78591135610a44f080030ec61d8441f84ed04ba196c0aa402580460dfc02a807d048e1afc42e811d00ae010c0248041007e02c447080cf1036272c4e889c9191e27e44988e25141e245c28d8e730dee1be4801884f02020ed41f18025018d040673982e3023a325c0808279074901f63a0800680ab084c11a800706fe1d0409a802310ba0474021804900822384048806d0dea182440d89cb13a227244e98e2518a60e7c680858f0b221c6c3e087430076005403e812b1a6e0fe4027885103120152011c023042501660218041007e02446b9806c80470dfc00387410032029c02c809f01ae039c04c80a5025e049c05684a5133610d40114059800e0dfc00c874100b2381c0218041007e033c2fe881b13a2314c21a80fd826a01b202cc00706fe029c00c874110ba2ce45ce8bc316de17f402c402184ee08f422a40078262084c00380990042021a074c401038602741bb819e8043001c073808501ae04d40b880210e6e06ac0f280e908d9008600381350152039c04280d7014a00840d581e512c603a64cb891f18f20572010c135000e0194010815d000e049c073808501ae02b44cd815701cb1d3c0974021800a0064002861705ae0c2c0c5817d004207aa06cc1370999) (ReplayFast.packedGroup 6 0x112400982d1052602e4189400980060b5c31580090b7e170c244900c807b000c89d81c320da08fc37382dd01c2416416c8284805f00f4000806f000600f4017837f00020d0401982c30f8610cc12383d520b20b742c082010d120c5c2129149135e21745fb8b6f16aa2f0c5ce828923e22ffa01ec74306fe0b6c02a802f00020d04029885d17ee2f0c5f68afb0dda180401e828917621d3c5ce8ce70ad22b3408c89790db100f600186ed00020d0402982db042a44ec16b80a30e9e023401086d5173a129403f898d18e61c643d5880f0a6a14ac01e85c680ff00041a0902118de11ac0ec85c700d204e410d82910525014e00182db038610cc01082dd20b100be000802f00a601f642e823080a700bc1bf800100a601e642e807396360da457d405d8006188c0e187c3086601740d2842520b216041578f4c805f00bc1bf800106820c2c02e806f90ba37e200dc30b0c2e0b5c00d870f18fe0e8c2df405d8006085c219402f8e860b6c1bf8001068200640298055042a097c199885d17ee2fb45d88ce715f62e7437680258e06265465d80178006097c00b8a5d00a6006403080250ca20b740ff8d98804b000c03082db00420094168829301722a94014ce8b087a334a012c2190005005e00188a5057900060988000800f0a9c0c3806e800300040038087002e23841098e0706fe00943958003000a00fc02085fd023a00ac40d89cb1392323c613802f048a0ba40148e3b009e03dc1618049016203144a089530b620dc40b580d0805f000c39b801506da00fc02085fd1036274c68089cb191e00bc16182d7009e016c0228a31017e01e40398124805f00fc024805d018a19444a94025802e381c433837f0426021c4708001005e09143958735008201ec703881b13a227245078c271c7603ac39a80410b960c2c0f585eb01b2188c24d8049009e0314768802480f7000c304861500920b0c027402f8e6a010400c804920fa2744507872b0e6a014c39b80150032072c027804900820314768849b000600bc0be82dd01c21b6c82c82d9035901ce07581a904ee0af200bc017016d01be0fd88eb00dd005e000872b002d01ae017805c802f04c400b8086805b000c1b6833b19a617ac2058a08802f084c09a8017005a21745d88b9d19ce441483e405f80060e0c14281c305a60b6413b84510026068418b81430402037488f405d80060db489d8201062e0c340fc402f80060c2c1b6913b0dce06ec3e9805d005e09bc1688cc280bb420c19a402d800604d400b802d00ba017c40d89cb13a63434680885d06fe2e745e1826715220b0c16b846b15f6171c02280bf00f204940d480eb01ea09dc15e8b5480bf1cdc000405d800603541618228805b000c1bf82c30032007618582d70c2e3e640cb81ea802f04c4003c007010d003e0dd801c800f1cd4000c1310426021c0078e0711c2010c0008743002a001c0248017048a00b449589d50e8241f402040178006000400788e1000e0dfc024804322761d04030804b00821314123803f01620172003c0430e8600547038007048a24f407e400f810e21745b78a4317ee00043a18b1b00be2d540358bb106fe01cc5e185f31036005c00740739636083417487ed1486109c3a08b9d007641f430489d1139210b45078c53184e311432083f107e603ac03a8afb00e606c203ac00303860e0c311814a80e70934076804504f60efc07c85490a821352035c00b06fd017e001885d00022fdc0038bb106fe012c3a0913b00c22f0c1448b9d2336131402ed07d05ba27247bb8200800f017c003805c807b04e4149400b80060b5c09a803d05fe002c71881f1091e2804634905905b20a6c131806b0af6004c18b8d3e80d73d140c686e0801700f417f806b0006123c2438711001501ae00182d70e26171c26e80890b020c747af403d80060b5c0e083d501c606042e38d5d00790186001836d00e60704175826f04ee08f202fc00322760db470b82d705fe13142478e310a72058c2e3405d80060db470b84c5091e0c7c3a0820480a7000c50181dd058d012e001874306160db4198913b011e02841ff84f503ee038427384c5154a00c618e8292800f000c3a1800706da385c17f84c5091e0c7c2e38e3106e5002e0449194800f000c1c1861d017500061098003000e000402188e11c0e00ac01f86ed00160914432862906fe00a402782c3006602c402980408053180402f91248017000c000802b00861bb4003803f1c0e23841b68029009202c4049881b139627444e489a71282314c1cf8917036a0bbc1bf8087227600c40018043007e1bb48ae811d0596002c4b082c5012602c402e807100960044041405d812201b4218825b0a2d012e376915d006a013c7e6826d229e00de3a780148063129c34d884b1db100a60018001000e00fc703837f010e0b0c027860110362744629800306da385c16b813500b218ac0ba80090b8601d480640018006001c1bf808710ba21c45fb8a4317862dbc5f686ed00022d540148afb058600cc1448053173900a6174860101ea206c4e589d1139225046298c27122e16542c98c470c820a9c1f9820f020a0cac38c8e150f7200da000c00310ba2fb45fb86ed16de001c5e18873010e0dfc1b6913b00620a245d885f31036272c4e48d0d191e32c45668941036a389c2388ce7000219447ef80030ca2)) (q (ReplayFast.packedGroup 6 0x49c00680db007e003c0978227001606ac053800100d2016400280ef02920d4402280c30b1a1fb404f804d07ea44947828923124e0dc46868c8f141e25948d09052801f000400680db000a03bc00381270b1a00240a48131013204d411b874f03560d44053809f009a09f2006c0590002001c0938065001200140018737001a00ec02a8047002e00a4017804d0b020b7410083170046008411b81cc801b00342c18945006a0abc11f40078002019435f80090292109c042800501de000c39a830b025e089c00780db007e002c0d58351008a04d40b880a903a226344ca8c271976340463d8ed11cd6126c2b2853f059217ac0d480eb0dce049432880cb0b5a2054003400f861600340e186230d0e1b942c080e1005e0b648b9400980020014001802b00ca018400c8053024e003c10a80210e6a034c328806a800b00143958002800b04c405382130002002c0d5837f013e026400280db010a000c39a812f008a00440a4804d07ea0d440098127045203d462380f31246002416b8135017e34340b885c708d62a12009c01106fe001400e401180160dfc00280030056006402d80330082014c00182d70022102411e823f0fa212e419185628023000c0158019005a010c3cb8ec7034600c2005c73700050016098821302620012004c001026a0432002c04f06fd000e09880a7042600040028127000602640528743035604d40b882870dea0024077858d06fa002c0a4804d19ad002e0008005024e03bc2c68003014a00ac01e80610e82014c06d8049025e0b740088d388013000404c800300160df2002c213014e000405280030e8606ac04c837d0e8200ec002809f00960524026820d07ea04d40b882871b52315c4d183511256036c6a680eb00e9001600d837e800700040a280a700020024077837f014a02143768099013e004c0a4804d07ea00140d5820d002a049c2c6894119ae1f644cd828706820d4438e800301b6129401a812e802b0004052820d010a0fd4077801502e202a41438da918ae266c1a083511a1a036c0e88039025d0056000808507ea1bb403380db0a16249c6298d1b0f5600540978227039639d200ac58302ce422c07040058002026404f801302920fd4026800901de029404286ed046604d40b880a9050e0054093821d0b1a26a44f5825303b633f43b0898d04b2097412d868f086223d44a180051ff21c2200ac00100b201a404c8135050e02a40b88015002601340a4800901de0dfc05280850dda0174185874f025e089c0288d1f00ae3da43f284a3093e16444c68c73134a22243da876104060b1401b895d01c213bc2738eb2802701a40008059013e0024077837f014a021437680990fda00ac01e813502e202a414380130356007c09381f30b1a01bc348868f00be266c4f4914f11121a6c218812b12860bbc10e8f691352144c630401f80020164034808501b603bc35f86ed003e0c2c09782270396347c0e880ab093e26344ca8c73134a31ec7738c611cd60c642884013800203bc0428013024e2b140724013800200ac01e80db01de0214376801f025e089c0124009814e00041bf801b024e013c06d82d70132029404f80090292013409a8171050e004c3d089eb124a03ec1bc8063025d004e000806902e2036c09380f5010a026405286890d1e1a44633812f0452055c01389a30b26165449581051a9900260008059013e006c093804f01b60b5c04280a50056014c0098009018206ac0978045026a05c4054828702ae2af44cd89a118a6269c63d864918c2096c2718ff9128627b421840698002065202cc0d70003029c000400380e2000a02bc2810005014e89d8002809f0b0c0014049898a000a023c2850005010e137800280830224001403f8116000a01bd047000500ce8b68002805f4164001402d99a6000a015c36d000500a61ea8002800b00140f44017878e000a00ac381000500361c18002800304c4043801700020034118885d002a0d4c122400d8e6e003200bc213001a00041a0837f0e6e005c01e8072802f0034000873700a6217400b40198006011c00c873704221f4425e869f0e56227c74a802c802f00541b4804e801b084c0008341005e23847038033009e0da41aa8015048a00dc020861506fe004c00b8003016200fc02482db042a44ec02780410c2a010c3a1802b0dda0474030802100da024402c80691c7e3aa44cd87730d120bbc1768c8f0402194400640218f9a26bc40740178e8601040098049018a004c02487430056013c47087ed002e04d44b5897100da31cc6258a0f00ae2a12009c003011a19bc051801905b6085401086d500ee242400982d1052604e4014407782261e5c76391ed01660a4a01bc02f000200cc0278369006d01a6376806f0d1e1a4402f899b1a3a3c3c101806903b23a4463782ef05da26344d281a680bf3434626805e80df1bb46ca84a9094e017c4bc899b13d21754787879910a1017e68689a712821c0c3b082ef05da043a019c003005e381c470804300020d04019804100a609141a982e9002a1d0c01586ed06fe0b0c03d805d007e02c40678d0710963aa2029c0010682014a019c0030066014e01e837e805f00bc000805300f9015600182c305a60b6411f80e100be34ec1004053805e0dfc0008341007a01e2007c003007a018416982d9047e038403b822d001e) (ReplayFast.packedGroup 0 0x4c404380030e5604c410980010262026404280050006002403286bf000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461640 : (runProg 6 (evenMask 217) (s2461640,get4 s2461640 0) p2461640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h45 h58 h59 h64 h116 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461640 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u116 Z2891 116),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z3904,Z897,Z897⟩,⟨Z1561,Z4162,Z1561,Z1561⟩,Z2233⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u64 Z3283 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z3970,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1722,Z2378⟩,⟨⟨Z501,Z3512,Z501,Z501⟩,⟨(R Z1291 u58 58),Z4034,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,Z2560⟩,⟨⟨Z682,Z3724,Z682,Z682⟩,⟨Z1412,Z4098,Z1412,Z1412⟩,Z2051,Z2770⟩⟩,⟨⟨⟨Z35,(R u125 (R u121 Z3132 121) 125),Z35,Z35⟩,⟨Z935,Z3920,Z935,Z935⟩,Z1583,Z2255⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3335,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1118 7),Z3986,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,Z2414⟩,⟨⟨Z537,Z3572,Z537,Z537⟩,⟨Z1334,Z4050,Z1334,Z1334⟩,(R u6 Z1924 6),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3791,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1439,(R Z4114 u45 45),Z1439,Z1439⟩,Z2122,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 Z3192 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z973 u52 52),Z3936,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1619,Z2272⟩,⟨⟨Z424,Z3386,Z424,Z424⟩,⟨Z1163,Z4002,Z1163,Z1163⟩,Z1795,(R u64 Z2438 64)⟩,⟨⟨Z569,Z3620,Z569,Z569⟩,⟨Z1375,Z4066,Z1375,Z1375⟩,(R u7 Z1968 7),(R u116 Z2685 116)⟩,⟨⟨Z781,Z3839,Z781,Z781⟩,⟨Z1499,Z4130,Z1499,Z1499⟩,(R Z2165 u105 105),Z2823⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u64 Z3267 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z3954,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1661,Z2356⟩,⟨⟨Z463,Z3445,Z463,Z463⟩,⟨(R u57 Z1220 57),Z4018,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u116 Z1837 116),(R Z2482 u128 128)⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,⟨Z1391,Z4082,Z1391,Z1391⟩,(R u71 Z2004 71),(R Z2721 u61 61)⟩,⟨⟨Z856,Z3876,Z856,Z856⟩,⟨Z1529,Z4146,Z1529,Z1529⟩,Z2214,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u116 Z2898 116),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z3908,Z903,Z903⟩,⟨Z1565,Z4166,Z1565,Z1565⟩,Z2237⟩,⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),Z3974,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,Z2382⟩,⟨⟨Z507,Z3522,Z507,Z507⟩,⟨(R Z1295 u58 58),Z4038,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1901 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3757,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1416,Z4102,Z1416,Z1416⟩,Z2061,Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 (R u121 Z3142 121) 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z3924,Z945,Z945⟩,Z1595,Z2259⟩,⟨⟨Z368,Z3351,Z368,Z368⟩,⟨(R u7 Z1129 7),Z3990,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,Z2419⟩,⟨⟨Z553,Z3578,Z553,Z553⟩,⟨(R Z1345 u59 59),(R Z4054 u45 45),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1940 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z739,Z3805,Z739,Z739⟩,⟨(R Z1453 u61 61),Z4118,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2132,Z2804⟩⟩,⟨⟨⟨Z163,Z3211,Z163,Z163⟩,⟨(R Z977 u52 52),Z3942,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1627,(R u125 Z2305 125)⟩,⟨⟨Z433,Z3412,Z433,Z433⟩,⟨Z1187,Z4006,Z1187,Z1187⟩,Z1803,(R u64 Z2451 64)⟩,⟨⟨Z577,Z3644,Z577,Z577⟩,⟨Z1379,Z4070,Z1379,Z1379⟩,(R u7 Z1977 7),(R u116 Z2689 116)⟩,⟨⟨(R u1 Z795 1),Z3858,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1509,(R Z4134 u45 45),Z1509,Z1509⟩,(R Z2169 u122 122),Z2834⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z3271 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z3958,Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),Z2360⟩,⟨⟨Z472,Z3471,Z472,Z472⟩,⟨(R u57 Z1229 57),Z4022,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1847,(R Z2486 u128 128)⟩,⟨⟨(R u6 Z650 6),Z3706,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1395,Z4086,Z1395,Z1395⟩,Z2019,Z2753⟩,⟨⟨Z866,Z3882,Z866,Z866⟩,⟨Z1534,Z4150,Z1534,Z1534⟩,(R Z2221 u123 123),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2926 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z3912,Z916,Z916⟩,Z1570,Z2241⟩,⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z3978,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1741,Z2401⟩,⟨⟨Z521,Z3547,Z521,Z521⟩,⟨(R (R Z1317 u89 89) u122 122),Z4042,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1909 6),(R u116 Z2583 116)⟩,⟨⟨(R u7 Z704 7),Z3778,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1420,Z4106,Z1420,Z1420⟩,(R u57 Z2074 57),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 (R u121 Z3149 121) 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z3928,Z950,Z950⟩,(R u64 Z1602 64),Z2263⟩,⟨⟨(R u1 Z377 1),Z3373,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1144 71),Z3994,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1774,Z2427⟩,⟨⟨Z557,Z3591,Z557,Z557⟩,⟨Z1354,Z4058,Z1354,Z1354⟩,(R u70 Z1947 70),(R u116 Z2677 116)⟩,⟨⟨Z758,Z3824,Z758,Z758⟩,⟨Z1482,Z4122,Z1482,Z1482⟩,(R Z2141 u58 58),Z2811⟩⟩,⟨⟨⟨Z189,(R (R Z3237 u59 59) u61 61),Z189,Z189⟩,⟨(R u116 Z990 116),Z3946,(R u116 Z990 116),(R u116 Z990 116)⟩,(R Z1636 u128 128),Z2329⟩,⟨⟨Z442,Z3427,Z442,Z442⟩,⟨Z1196,Z4010,Z1196,Z1196⟩,(R Z1820 u52 52),Z2465⟩,⟨⟨Z586,Z3654,Z586,Z586⟩,⟨Z1383,Z4074,Z1383,Z1383⟩,(R u71 Z1991 71),(R u116 Z2693 116)⟩,⟨⟨(R u65 Z821 65),Z3862,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1514,(R Z4138 u45 45),Z1514,Z1514⟩,Z2185,Z2838⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u64 Z3275 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1054 u69 69),(R Z3962 u45 45),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1701,Z2367⟩,⟨⟨Z480,Z3486,Z480,Z480⟩,⟨Z1269,Z4026,Z1269,Z1269⟩,(R (R Z1876 u5 5) u45 45),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3712,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1404,Z4090,Z1404,Z1404⟩,Z2038,Z2759⟩,⟨⟨Z880,Z3895,Z880,Z880⟩,⟨Z1545,Z4154,Z1545,Z1545⟩,Z2225,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3916,Z926,Z926⟩,Z1578,Z2251⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3327,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z3982,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1745,Z2410⟩,⟨⟨Z530,Z3566,Z530,Z530⟩,⟨(R Z1321 u122 122),Z4046,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1918 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3784,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1426,Z4110,Z1426,Z1426⟩,Z2117,Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3172 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z959,Z3932,Z959,Z959⟩,Z1614,Z2267⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),(R Z3998 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,Z2432⟩,⟨⟨Z562,Z3610,Z562,Z562⟩,⟨(R (R Z1371 u89 89) u123 123),Z4062,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1952,(R u116 Z2681 116)⟩,⟨⟨Z772,Z3830,Z772,Z772⟩,⟨Z1488,Z4126,Z1488,Z1488⟩,Z2156,Z2818⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3257,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z3950,Z1013,Z1013⟩,Z1640,Z2346⟩,⟨⟨Z453,Z3437,Z453,Z453⟩,⟨Z1204,Z4014,Z1204,Z1204⟩,(R u116 Z1828 116),Z2472⟩,⟨⟨Z613,Z3661,Z613,Z613⟩,⟨Z1387,Z4078,Z1387,Z1387⟩,(R u71 Z1999 71),(R u116 Z2697 116)⟩,⟨⟨Z845,Z3868,Z845,Z845⟩,⟨Z1522,Z4142,Z1522,Z1522⟩,(R Z2195 u59 59),Z2844⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u64 Z3279 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),Z3966,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,Z2372⟩,⟨⟨Z493,Z3501,Z493,Z493⟩,⟨Z1275,Z4030,Z1275,Z1275⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z674 70),Z3718,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1408,Z4094,Z1408,Z1408⟩,Z2043,Z2764⟩,⟨⟨Z892,Z3899,Z892,Z892⟩,⟨Z1550,Z4158,Z1550,Z1550⟩,Z2229,(R Z2882 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u116 Z2892 116),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z3905,Z898,Z898⟩,⟨Z1562,Z4163,Z1562,Z1562⟩,Z2234⟩,⟨⟨(R u71 Z301 71),(R u64 Z3284 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z3971,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1724,Z2379⟩,⟨⟨Z503,Z3514,Z503,Z503⟩,⟨(R Z1292 u58 58),Z4035,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,⟨Z1413,Z4099,Z1413,Z1413⟩,Z2054,Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 (R u121 Z3136 121) 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,(R Z3921 u45 45),Z937,Z937⟩,Z1584,Z2256⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3337,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1120 7),Z3987,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,Z2415⟩,⟨⟨Z550,Z3574,Z550,Z550⟩,⟨Z1336,Z4051,Z1336,Z1336⟩,(R u6 Z1925 6),(R u116 Z2626 116)⟩,⟨⟨(R u71 Z730 71),Z3792,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1445,Z4115,Z1445,Z1445⟩,Z2124,Z2800⟩⟩,⟨⟨⟨Z141,(R u125 Z3193 125),Z141,Z141⟩,⟨(R Z974 u52 52),Z3937,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1621,Z2273⟩,⟨⟨Z425,Z3388,Z425,Z425⟩,⟨Z1168,Z4003,Z1168,Z1168⟩,Z1796,(R u64 Z2443 64)⟩,⟨⟨Z574,Z3629,Z574,Z574⟩,⟨Z1376,Z4067,Z1376,Z1376⟩,(R u7 Z1971 7),(R u116 Z2686 116)⟩,⟨⟨Z784,Z3840,Z784,Z784⟩,⟨Z1500,Z4131,Z1500,Z1500⟩,(R (R Z2166 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z3268 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1031,Z3955,Z1031,Z1031⟩,(R u65 Z1670 65),Z2357⟩,⟨⟨Z466,Z3446,Z466,Z466⟩,⟨(R u57 Z1223 57),Z4019,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u116 Z1839 116),Z2483⟩,⟨⟨(R u6 Z638 6),Z3680,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1392,Z4083,Z1392,Z1392⟩,Z2005,(R Z2722 u61 61)⟩,⟨⟨Z858,Z3877,Z858,Z858⟩,⟨Z1530,Z4147,Z1530,Z1530⟩,(R (R Z2217 u105 105) u123 123),Z2853⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z3909,Z905,Z905⟩,⟨Z1566,Z4167,Z1566,Z1566⟩,Z2238⟩,⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z3975,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,Z2387⟩,⟨⟨Z510,Z3524,Z510,Z510⟩,⟨Z1307,(R Z4039 u45 45),Z1307,Z1307⟩,(R Z1902 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3763,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1417,Z4103,Z1417,Z1417⟩,Z2063,Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 (R u121 Z3143 121) 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z3925,Z947,Z947⟩,(R u64 Z1596 64),Z2260⟩,⟨⟨(R u1 Z370 1),Z3352,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1130 7),Z3991,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1768,Z2420⟩,⟨⟨Z554,Z3579,Z554,Z554⟩,⟨(R Z1346 u59 59),Z4055,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1941 70),(R u116 Z2674 116)⟩,⟨⟨Z746,Z3806,Z746,Z746⟩,⟨(R Z1454 u61 61),Z4119,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2135,Z2806⟩⟩,⟨⟨⟨Z164,(R u64 Z3219 64),Z164,Z164⟩,⟨(R u116 Z981 116),Z3943,(R u116 Z981 116),(R u116 Z981 116)⟩,Z1630,(R u125 Z2316 125)⟩,⟨⟨Z434,Z3415,Z434,Z434⟩,⟨Z1191,Z4007,Z1191,Z1191⟩,Z1804,(R u64 Z2455 64)⟩,⟨⟨Z578,Z3645,Z578,Z578⟩,⟨Z1380,Z4071,Z1380,Z1380⟩,(R u7 Z1978 7),(R u116 Z2690 116)⟩,⟨⟨(R u1 Z798 1),Z3859,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1510,(R Z4135 u45 45),Z1510,Z1510⟩,Z2170,Z2835⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u64 Z3272 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,Z3959,Z1037,Z1037⟩,Z1693,Z2361⟩,⟨⟨Z474,Z3472,Z474,Z474⟩,⟨(R u57 Z1232 57),(R Z4023 u45 45),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,(R Z2487 u128 128)⟩,⟨⟨(R u6 Z651 6),Z3707,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1400,Z4087,Z1400,Z1400⟩,Z2022,Z2754⟩,⟨⟨Z872,Z3883,Z872,Z872⟩,⟨Z1535,Z4151,Z1535,Z1535⟩,(R (R Z2222 u105 105) u123 123),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2927 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z3913,Z919,Z919⟩,Z1571,Z2242⟩,⟨⟨(R u71 Z313 71),Z3323,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z3979,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1742,(R Z2404 u45 45)⟩,⟨⟨Z522,Z3550,Z522,Z522⟩,⟨(R (R Z1318 u89 89) u122 122),Z4043,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1912 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3780,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1421,Z4107,Z1421,Z1421⟩,(R u57 Z2078 57),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 (R u121 Z3150 121) 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3929,Z951,Z951⟩,(R u64 Z1603 64),Z2264⟩,⟨⟨(R u1 Z379 1),Z3375,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z3995,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,Z2429⟩,⟨⟨Z558,Z3593,Z558,Z558⟩,⟨Z1356,Z4059,Z1356,Z1356⟩,(R u70 Z1949 70),(R u116 Z2678 116)⟩,⟨⟨Z763,Z3825,Z763,Z763⟩,⟨Z1485,(R Z4123 u45 45),Z1485,Z1485⟩,(R Z2142 u58 58),Z2812⟩⟩,⟨⟨⟨Z190,(R u125 Z3251 125),Z190,Z190⟩,⟨(R u116 Z992 116),Z3947,(R u116 Z992 116),(R u116 Z992 116)⟩,(R Z1637 u128 128),Z2341⟩,⟨⟨Z443,Z3432,Z443,Z443⟩,⟨Z1198,Z4011,Z1198,Z1198⟩,(R Z1823 u52 52),Z2466⟩,⟨⟨(R Z601 u5 5),Z3656,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1384,Z4075,Z1384,Z1384⟩,(R u71 Z1993 71),(R u116 Z2694 116)⟩,⟨⟨(R u65 Z824 65),Z3863,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1518,(R Z4139 u45 45),Z1518,Z1518⟩,(R Z2191 u59 59),Z2839⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 Z3276 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1056 u69 69),Z3963,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1704,Z2368⟩,⟨⟨Z481,Z3488,Z481,Z481⟩,⟨Z1270,Z4027,Z1270,Z1270⟩,(R (R Z1877 u5 5) u45 45),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3713,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1405,Z4091,Z1405,Z1405⟩,Z2039,Z2760⟩,⟨⟨Z882,Z3896,Z882,Z882⟩,⟨Z1546,Z4155,Z1546,Z1546⟩,Z2226,(R u64 Z2867 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3076 u52 52) u58 58) u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3917,Z929,Z929⟩,Z1579,Z2252⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3328,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z3983,Z1105,Z1105⟩,Z1746,Z2411⟩,⟨⟨Z532,Z3568,Z532,Z532⟩,⟨Z1322,Z4047,Z1322,Z1322⟩,(R u6 Z1920 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3786,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1428,Z4111,Z1428,Z1428⟩,Z2118,Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3173 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z963,Z3933,Z963,Z963⟩,Z1615,Z2268⟩,⟨⟨(R u65 Z405 65),Z3382,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z3999,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,Z2433⟩,⟨⟨Z564,Z3611,Z564,Z564⟩,⟨(R (R Z1372 u89 89) u123 123),Z4063,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1958,(R u116 Z2682 116)⟩,⟨⟨Z775,Z3833,Z775,Z775⟩,⟨Z1490,Z4127,Z1490,Z1490⟩,Z2158,Z2819⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3262 u123 123) u128 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1019,Z3951,Z1019,Z1019⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨Z457,Z3439,Z457,Z457⟩,⟨Z1207,Z4015,Z1207,Z1207⟩,(R u116 Z1831 116),Z2474⟩,⟨⟨Z619,Z3663,Z619,Z619⟩,⟨Z1388,Z4079,Z1388,Z1388⟩,(R u71 Z2000 71),(R u116 Z2698 116)⟩,⟨⟨Z847,Z3873,Z847,Z847⟩,⟨Z1523,Z4143,Z1523,Z1523⟩,Z2201,Z2845⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u64 Z3280 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1069 6),Z3967,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1715,Z2374⟩,⟨⟨Z495,Z3508,Z495,Z495⟩,⟨Z1277,Z4031,Z1277,Z1277⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z676 70),Z3719,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1409,Z4095,Z1409,Z1409⟩,Z2045,Z2765⟩,⟨⟨Z894,Z3900,Z894,Z894⟩,⟨Z1552,Z4159,Z1552,Z1552⟩,Z2230,(R u116 Z2886 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2895,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z900,Z3906,Z900,Z900⟩,⟨Z1563,Z4164,Z1563,Z1563⟩,Z2235⟩,⟨⟨(R u71 Z302 71),(R u64 Z3288 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z3972,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1725,Z2380⟩,⟨⟨Z504,Z3515,Z504,Z504⟩,⟨(R Z1293 u58 58),Z4036,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z691 7),Z3754,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1414,Z4100,Z1414,Z1414⟩,Z2059,Z2777⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 (R u121 Z3137 121) 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,(R Z3922 u45 45),Z939,Z939⟩,Z1586,Z2257⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3339,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1122 7),Z3988,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,Z2416⟩,⟨⟨Z551,Z3575,Z551,Z551⟩,⟨Z1339,Z4052,Z1339,Z1339⟩,(R u70 Z1935 70),(R u116 Z2627 116)⟩,⟨⟨(R u71 Z732 71),Z3801,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1450 u61 61),Z4116,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2126,Z2801⟩⟩,⟨⟨⟨Z161,(R u125 Z3194 125),Z161,Z161⟩,⟨(R Z975 u52 52),Z3938,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1624,Z2274⟩,⟨⟨Z428,Z3390,Z428,Z428⟩,⟨Z1181,Z4004,Z1181,Z1181⟩,Z1798,(R u64 Z2449 64)⟩,⟨⟨Z575,Z3641,Z575,Z575⟩,⟨Z1377,(R Z4068 u45 45),Z1377,Z1377⟩,(R u7 Z1973 7),(R u116 Z2687 116)⟩,⟨⟨Z786,Z3841,Z786,Z786⟩,⟨Z1505,(R Z4132 u45 45),Z1505,Z1505⟩,(R (R Z2167 u105 105) u122 122),Z2830⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z3269 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z3956,Z1032,Z1032⟩,(R u65 Z1673 65),Z2358⟩,⟨⟨Z468,Z3469,Z468,Z468⟩,⟨(R u57 Z1225 57),Z4020,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u116 Z1841 116),(R Z2484 u128 128)⟩,⟨⟨(R u6 Z647 6),Z3689,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1393,Z4084,Z1393,Z1393⟩,Z2011,(R Z2726 u61 61)⟩,⟨⟨Z860,Z3880,Z860,Z860⟩,⟨Z1531,Z4148,Z1531,Z1531⟩,(R (R Z2219 u105 105) u123 123),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u116 Z2904 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3910,Z907,Z907⟩,Z1567,Z2239⟩,⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),Z3976,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1733,Z2388⟩,⟨⟨Z516,Z3545,Z516,Z516⟩,⟨Z1309,Z4040,Z1309,Z1309⟩,(R Z1904 u69 69),(R u116 Z2579 116)⟩,⟨⟨(R u7 Z701 7),Z3775,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1418,(R Z4104 u45 45),Z1418,Z1418⟩,(R u57 Z2067 57),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 (R u121 Z3144 121) 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z948,Z3926,Z948,Z948⟩,(R u64 Z1597 64),Z2261⟩,⟨⟨(R u1 Z373 1),Z3353,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1139 71),Z3992,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1772,Z2421⟩,⟨⟨Z555,Z3582,Z555,Z555⟩,⟨(R Z1347 u59 59),Z4056,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1944 70),(R u116 Z2675 116)⟩,⟨⟨Z751,Z3817,Z751,Z751⟩,⟨(R Z1475 u89 89),Z4120,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2138 u58 58),Z2807⟩⟩,⟨⟨⟨Z187,(R u64 Z3220 64),Z187,Z187⟩,⟨(R u116 Z984 116),Z3944,(R u116 Z984 116),(R u116 Z984 116)⟩,Z1634,(R u125 Z2318 125)⟩,⟨⟨Z437,Z3422,Z437,Z437⟩,⟨Z1193,Z4008,Z1193,Z1193⟩,Z1806,Z2462⟩,⟨⟨Z579,Z3652,Z579,Z579⟩,⟨Z1381,Z4072,Z1381,Z1381⟩,Z1979,(R u116 Z2691 116)⟩,⟨⟨(R u1 Z804 1),Z3860,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1511,(R Z4136 u45 45),Z1511,Z1511⟩,Z2175,Z2836⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u64 Z3273 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1045,Z3960,Z1045,Z1045⟩,Z1695,Z2362⟩,⟨⟨Z477,Z3479,Z477,Z477⟩,⟨(R u57 Z1234 57),Z4024,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1855,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3708,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1402,Z4088,Z1402,Z1402⟩,Z2028,Z2755⟩,⟨⟨Z873,Z3884,Z873,Z873⟩,⟨Z1538,Z4152,Z1538,Z1538⟩,Z2223,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2928 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z3914,Z924,Z924⟩,Z1572,Z2243⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3324,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1743,(R Z2406 u45 45)⟩,⟨⟨Z526,Z3563,Z526,Z526⟩,⟨(R (R Z1319 u89 89) u122 122),Z4044,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1914 6),Z2594⟩,⟨⟨(R u71 Z714 71),Z3782,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1422,Z4108,Z1422,Z1422⟩,(R u57 Z2080 57),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 Z3155 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z953,Z3930,Z953,Z953⟩,(R u64 Z1607 64),Z2265⟩,⟨⟨Z391,Z3376,Z391,Z391⟩,⟨(R u71 Z1150 71),Z3996,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1780,Z2430⟩,⟨⟨Z559,Z3596,Z559,Z559⟩,⟨Z1365,Z4060,Z1365,Z1365⟩,(R u70 Z1950 70),(R u116 Z2679 116)⟩,⟨⟨Z768,Z3827,Z768,Z768⟩,⟨Z1486,Z4124,Z1486,Z1486⟩,(R Z2143 u58 58),Z2813⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 Z3252 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3948,Z998,Z998⟩,(R Z1638 u128 128),Z2342⟩,⟨⟨Z450,Z3433,Z450,Z450⟩,⟨Z1200,Z4012,Z1200,Z1200⟩,(R Z1824 u52 52),Z2468⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3658,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1385,Z4076,Z1385,Z1385⟩,(R u71 Z1994 71),(R u116 Z2695 116)⟩,⟨⟨(R u65 Z830 65),Z3864,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1519,Z4140,Z1519,Z1519⟩,(R Z2193 u59 59),Z2840⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u64 Z3277 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,Z3964,Z1057,Z1057⟩,Z1705,Z2369⟩,⟨⟨Z484,Z3489,Z484,Z484⟩,⟨Z1271,Z4028,Z1271,Z1271⟩,Z1879,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z670 70),Z3715,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1406,Z4092,Z1406,Z1406⟩,Z2040,Z2761⟩,⟨⟨Z886,Z3897,Z886,Z886⟩,⟨Z1547,Z4156,Z1547,Z1547⟩,Z2227,(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u116 Z3098 116),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3918,Z931,Z931⟩,Z1581,Z2253⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3331,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z3984,Z1110,Z1110⟩,Z1748,Z2412⟩,⟨⟨Z533,Z3569,Z533,Z533⟩,⟨Z1328,Z4048,Z1328,Z1328⟩,(R u6 Z1921 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1434,Z4112,Z1434,Z1434⟩,Z2119,Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3174 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z965,Z3934,Z965,Z965⟩,Z1616,Z2269⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3384,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1156 71),Z4000,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1789,Z2434⟩,⟨⟨Z565,Z3613,Z565,Z565⟩,⟨(R Z1373 u123 123),Z4064,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1962 7),(R u116 Z2683 116)⟩,⟨⟨Z777,Z3835,Z777,Z777⟩,⟨Z1491,Z4128,Z1491,Z1491⟩,Z2161,Z2820⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u64 Z3265 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1022,Z3952,Z1022,Z1022⟩,(R u1 Z1647 1),(R Z2351 u45 45)⟩,⟨⟨Z459,Z3441,Z459,Z459⟩,⟨Z1210,Z4016,Z1210,Z1210⟩,(R u116 Z1833 116),Z2476⟩,⟨⟨(R Z627 u69 69),Z3665,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1389,Z4080,Z1389,Z1389⟩,(R u71 Z2002 71),(R u116 Z2699 116)⟩,⟨⟨Z849,Z3874,Z849,Z849⟩,⟨Z1525,Z4144,Z1525,Z1525⟩,Z2203,Z2847⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u64 Z3281 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1071 6),Z3968,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1720,Z2376⟩,⟨⟨Z496,Z3509,Z496,Z496⟩,⟨Z1283,Z4032,Z1283,Z1283⟩,Z1884,Z2541⟩,⟨⟨(R u70 Z677 70),Z3721,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1410,Z4096,Z1410,Z1410⟩,Z2048,Z2766⟩,⟨⟨Z895,Z3901,Z895,Z895⟩,⟨Z1553,Z4160,Z1553,Z1553⟩,Z2231,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u116 Z2897 116),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z3907,Z902,Z902⟩,⟨Z1564,Z4165,Z1564,Z1564⟩,Z2236⟩,⟨⟨(R u71 Z303 71),(R u64 Z3290 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1084,Z3973,Z1084,Z1084⟩,Z1727,Z2381⟩,⟨⟨Z506,Z3519,Z506,Z506⟩,⟨(R Z1294 u58 58),Z4037,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1900 u69 69),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z694 7),Z3756,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1415,Z4101,Z1415,Z1415⟩,Z2060,Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3138 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3923,Z942,Z942⟩,Z1587,Z2258⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3341,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),Z3989,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,Z2418⟩,⟨⟨Z552,Z3577,Z552,Z552⟩,⟨(R Z1344 u59 59),Z4053,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1938 70),(R u116 Z2630 116)⟩,⟨⟨Z735,Z3803,Z735,Z735⟩,⟨(R Z1451 u61 61),Z4117,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2130,Z2802⟩⟩,⟨⟨⟨Z162,(R (R Z3210 u122 122) u128 128),Z162,Z162⟩,⟨(R Z976 u52 52),Z3940,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1625,Z2275⟩,⟨⟨Z431,Z3410,Z431,Z431⟩,⟨Z1184,Z4005,Z1184,Z1184⟩,Z1799,Z2450⟩,⟨⟨Z576,Z3642,Z576,Z576⟩,⟨Z1378,Z4069,Z1378,Z1378⟩,(R u7 Z1976 7),(R u116 Z2688 116)⟩,⟨⟨Z787,Z3854,Z787,Z787⟩,⟨Z1508,(R Z4133 u45 45),Z1508,Z1508⟩,(R (R Z2168 u105 105) u122 122),Z2833⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z3270 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z3957,Z1034,Z1034⟩,(R u65 Z1679 65),Z2359⟩,⟨⟨Z469,Z3470,Z469,Z469⟩,⟨(R u57 Z1226 57),Z4021,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u116 Z1842 116),(R Z2485 u128 128)⟩,⟨⟨(R u6 Z648 6),Z3696,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1394,Z4085,Z1394,Z1394⟩,Z2016,(R Z2749 u113 113)⟩,⟨⟨Z863,Z3881,Z863,Z863⟩,⟨Z1532,Z4149,Z1532,Z1532⟩,(R (R Z2220 u105 105) u123 123),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2909 u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z3911,Z913,Z913⟩,Z1569,Z2240⟩,⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z3977,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1736,Z2399⟩,⟨⟨Z519,Z3546,Z519,Z519⟩,⟨Z1312,Z4041,Z1312,Z1312⟩,Z1905,(R u116 Z2580 116)⟩,⟨⟨(R u7 Z703 7),Z3776,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1419,Z4105,Z1419,Z1419⟩,(R u57 Z2072 57),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 (R u121 Z3148 121) 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z949,Z3927,Z949,Z949⟩,Z1601,Z2262⟩,⟨⟨(R u1 Z376 1),Z3372,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1142 71),Z3993,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1773,Z2425⟩,⟨⟨Z556,Z3589,Z556,Z556⟩,⟨(R Z1348 u59 59),Z4057,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1946 70),(R u116 Z2676 116)⟩,⟨⟨Z752,Z3823,Z752,Z752⟩,⟨Z1481,Z4121,Z1481,Z1481⟩,(R Z2140 u58 58),Z2808⟩⟩,⟨⟨⟨Z188,(R u64 Z3221 64),Z188,Z188⟩,⟨(R u116 Z986 116),Z3945,(R u116 Z986 116),(R u116 Z986 116)⟩,(R Z1635 u128 128),(R Z2324 u105 105)⟩,⟨⟨Z440,Z3424,Z440,Z440⟩,⟨Z1194,Z4009,Z1194,Z1194⟩,Z1808,Z2463⟩,⟨⟨Z580,Z3653,Z580,Z580⟩,⟨Z1382,Z4073,Z1382,Z1382⟩,(R u71 Z1988 71),(R u116 Z2692 116)⟩,⟨⟨Z814,Z3861,Z814,Z814⟩,⟨Z1513,(R Z4137 u45 45),Z1513,Z1513⟩,Z2183,Z2837⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u64 Z3274 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1053 u69 69),(R Z3961 u45 45),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,Z2366⟩,⟨⟨Z478,Z3483,Z478,Z478⟩,⟨(R u57 Z1235 57),Z4025,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1874 u5 5) u45 45),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),Z3710,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1403,Z4089,Z1403,Z1403⟩,Z2035,Z2758⟩,⟨⟨Z876,Z3888,Z876,Z876⟩,⟨Z1541,Z4153,Z1541,Z1541⟩,Z2224,(R u64 Z2861 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3915,Z925,Z925⟩,Z1573,Z2250⟩,⟨⟨Z315,Z3325,Z315,Z315⟩,⟨(R u70 Z1102 70),Z3981,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,Z2409⟩,⟨⟨Z527,Z3564,Z527,Z527⟩,⟨(R (R Z1320 u89 89) u122 122),Z4045,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2607⟩,⟨⟨(R u71 Z717 71),Z3783,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1425,Z4109,Z1425,Z1425⟩,(R Z2086 u45 45),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z3931,Z954,Z954⟩,Z1608,Z2266⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),(R Z3997 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,Z2431⟩,⟨⟨Z560,Z3602,Z560,Z560⟩,⟨(R (R Z1370 u89 89) u123 123),Z4061,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1951 70),(R u116 Z2680 116)⟩,⟨⟨Z771,Z3828,Z771,Z771⟩,⟨Z1487,Z4125,Z1487,Z1487⟩,Z2154,Z2817⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 Z3253 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z3949,Z1004,Z1004⟩,(R Z1639 u128 128),Z2345⟩,⟨⟨Z451,Z3436,Z451,Z451⟩,⟨Z1202,Z4013,Z1202,Z1202⟩,(R Z1825 u52 52),Z2470⟩,⟨⟨Z610,Z3660,Z610,Z610⟩,⟨Z1386,Z4077,Z1386,Z1386⟩,(R u71 Z1997 71),(R u116 Z2696 116)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3866,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1520,Z4141,Z1520,Z1520⟩,(R Z2194 u59 59),Z2841⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u64 Z3278 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1060 6),Z3965,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1707,Z2371⟩,⟨⟨Z490,Z3500,Z490,Z490⟩,⟨Z1272,Z4029,Z1272,Z1272⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z673 70),Z3716,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1407,(R Z4093 u45 45),Z1407,Z1407⟩,Z2042,Z2762⟩,⟨⟨Z889,Z3898,Z889,Z889⟩,⟨Z1549,Z4157,Z1549,Z1549⟩,Z2228,Z2875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z3919,Z933,Z933⟩,Z1582,Z2254⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3333,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1116 7),Z3985,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2413⟩,⟨⟨Z534,Z3570,Z534,Z534⟩,⟨Z1330,Z4049,Z1330,Z1330⟩,(R u6 Z1923 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1436,Z4113,Z1436,Z1436⟩,Z2121,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z3935,Z972,Z972⟩,Z1618,Z2271⟩,⟨⟨Z421,Z3385,Z421,Z421⟩,⟨Z1158,Z4001,Z1158,Z1158⟩,Z1794,Z2435⟩,⟨⟨Z566,Z3615,Z566,Z566⟩,⟨(R (R Z1374 u89 89) u123 123),Z4065,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1965 7),(R u116 Z2684 116)⟩,⟨⟨Z778,Z3837,Z778,Z778⟩,⟨Z1494,Z4129,Z1494,Z1494⟩,(R (R Z2164 u105 105) u122 122),Z2821⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u64 Z3266 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1025 u5 5),Z3953,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1649 1),(R Z2353 u45 45)⟩,⟨⟨Z460,Z3443,Z460,Z460⟩,⟨Z1212,Z4017,Z1212,Z1212⟩,(R u116 Z1835 116),Z2479⟩,⟨⟨(R Z628 u69 69),Z3666,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1390,(R Z4081 u45 45),Z1390,Z1390⟩,(R u71 Z2003 71),Z2700⟩,⟨⟨Z854,Z3875,Z854,Z854⟩,⟨Z1526,Z4145,Z1526,Z1526⟩,Z2205,Z2849⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u64 Z3282 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z3969,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1721,Z2377⟩,⟨⟨Z500,Z3510,Z500,Z500⟩,⟨Z1290,Z4033,Z1290,Z1290⟩,Z1886,Z2547⟩,⟨⟨(R u70 Z679 70),Z3722,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1411,Z4097,Z1411,Z1411⟩,Z2049,Z2768⟩,⟨⟨Z896,Z3902,Z896,Z896⟩,⟨Z1558,Z4161,Z1558,Z1558⟩,Z2232,Z2889⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461640 ok2461640)
