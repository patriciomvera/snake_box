import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2473639 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9298240007368016167084) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 12080021511) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860077) (lf 4280059004650550607892)) (node (node (lf 1695879) (lf 958515) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 92369177608216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744829) (lf 68725987057749)) (node (node (lf 100615985488019) (lf 141304224686273) (lf 100615985488019) (lf 100615985488019)) (node (lf 91880723694654925561987088) (lf 125356808634426) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 113812943986883) (lf 59930162274341)) (node (node (lf 12684894365) (lf 3178821) (lf 12684894365) (lf 12684894365)) (node (lf 105015642742935) (lf 16644882534) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 136904835899593))) (node (node (node (lf 303109) (lf 7449927759) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 15033171975) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021045) (lf 423386749323591750)) (node (node (lf 1812111379) (lf 1892535) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 98967321215016) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545760) (lf 6376087639)) (node (node (lf 101715094462613) (lf 3326211) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497320592) (lf 138551351017536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 3837319124235667931144) (lf 1892455)) (node (node (lf 12819095707) (lf 3309935) (lf 12819095707) (lf 12819095707)) (lf 11511025036863824265240) (lf 7449862223) (lf 59930565173291))) (node (node (node (lf 79790579942186610048679940) (lf 62129856913457) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707362447494) (lf 11274616849) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1564735) (lf 12691792317210304249880)) (node (node (lf 46732801187861) (lf 8389615675) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 102266661453876) (lf 15906250925) (lf 15906250925)) (lf 55530505150531) (lf 436900847076180000)) (node (node (lf 7969822190145161576584) (lf 3326223) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834773) (lf 128657088397396) (lf 33538661834773) (lf 33538661834773)) (lf 128107668971721) (lf 15638257831)) (node (node (lf 123705863954585) (lf 12214902838) (lf 123705863954585) (lf 123705863954585)) (lf 136901614280873) (lf 62128917192777) (lf 62129722712165))) (node (node (node (lf 1679505) (lf 141303419347153) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 14630469649) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405487) (lf 1794139)) (node (node (lf 7822230220957683957892) (lf 17181941996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 116560447045686) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 1153045214564843680)) (node (node (lf 837756402579759250) (lf 3227941) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442524820) (lf 131956025983066) (lf 103366442524820) (lf 103366442524820)) (lf 129206375243971) (lf 57731139051561)) (node (node (lf 11208532131) (lf 15301910628) (lf 11208532131) (lf 11208532131)) (lf 105016045559979) (lf 8855446076609906933904) (lf 139104396091627)))) (node (node (node (node (lf 1335429) (lf 9298240007367613317292) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 12482723847) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311925) (lf 119311307415701)) (node (node (lf 927837191354318982) (lf 811091) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 105563317338136) (lf 58827831894059) (lf 58827831894059)) (lf 106115691323553) (lf 68725718556749)) (node (node (lf 819742003801809030) (lf 141303956119745) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 97318524526761) (lf 16644522042) (lf 97318524526761) (lf 97318524526761)) (lf 927851487757353094) (lf 4280113054993776934948)) (node (node (lf 4228128799) (lf 3293515) (lf 4228128799) (lf 4228128799)) (node (lf 855785096552431766) (lf 138554169589866) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480331) (lf 136905372803241))) (node (node (node (lf 1351813) (lf 132507192090831) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 15435874311) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557138589) (lf 423386199232135190)) (node (node (lf 3025491222364862709779) (lf 17249018041) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053944578930204834) (lf 109962437656616) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1597507) (lf 6376054815)) (node (node (lf 101715631349909) (lf 3326217) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857203) (lf 123158724870216) (lf 3959857203) (lf 3959857203)) (lf 119310502125765) (lf 61029808365639)) (node (node (lf 14966841503) (lf 3219847) (lf 14966841503) (lf 14966841503)) (lf 101717107974297) (lf 16040730831) (lf 4501501009324950503466))) (node (node (node (lf 6198790635083801870468) (lf 508966138500743216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174565) (lf 12214255633) (lf 31338833174565) (lf 31338833174565)) (lf 4362592311) (lf 136903762026697)) (node (node (lf 99516071190675) (lf 8255266907) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 12080300084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042054213) (lf 123710025179345)) (node (node (lf 10404368998033204142098) (lf 3162391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638464533) (lf 14630469718) (lf 31339638464533) (lf 31339638464533)) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 123708011454621) (lf 12885991488) (lf 123708011454621) (lf 123708011454621)) (lf 136902151184537) (lf 114912858317001) (lf 59930565189677))) (node (node (node (lf 1679517) (lf 141303419314353) (lf 1679517) (lf 1679517)) (node (lf 101716168335497) (lf 15301640209) (lf 101716168335497) (lf 101716168335497)) (lf 105015911309487) (lf 122060489179290)) (node (node (lf 47830433718291) (lf 140754468831420) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 7181475939)) (node (node (lf 4093878299) (lf 3162411) (lf 4093878299) (lf 4093878299)) (node (lf 1499191) (lf 126458870415456) (lf 1499191) (lf 1499191)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 1351717) (lf 15704563818) (lf 1351717) (lf 1351717)) (lf 104466222637226) (lf 5704933443) (lf 130307900350669)))) (node (node (node (node (lf 1597575) (lf 7584211047) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 13422362631) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810909) (lf 118761551593620)) (node (node (lf 401425) (lf 8389566565) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 119856968712216) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728441) (lf 1826911)) (node (node (lf 18143619768329) (lf 1157563659344150720) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 12885606464) (lf 132503030849705) (lf 132503030849705)) (lf 1646665) (lf 130307766132901)) (node (node (lf 4228112407) (lf 3227993) (lf 4228112407) (lf 4228112407)) (lf 31339772813337) (lf 1062963875027697860) (lf 9150666052579048063144))) (node (node (node (lf 319495) (lf 131407411994831) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 16107044871) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971885) (lf 48934106603545)) (node (node (lf 84672462880915) (lf 141303956185305) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 123156577386536) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 123160269373646)) (node (node (lf 119309428007061) (lf 3260685) (lf 119309428007061) (lf 119309428007061)) (node (lf 3691405347) (lf 131954818023496) (lf 3691405347) (lf 3691405347)) (lf 128107668906183) (lf 495453140528414790)) (node (node (lf 53330676293663) (lf 1187973) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184567) (lf 14966972615) (lf 130307900137643))) (node (node (node (lf 368657) (lf 141303419363561) (lf 368657) (lf 368657)) (node (lf 31338833158153) (lf 12885426193) (lf 31338833158153) (lf 31338833158153)) (lf 34638576148511) (lf 123709622395033)) (node (node (lf 117110136283283) (lf 68727329366109) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 126455917625396) (lf 7449485359) (lf 7449485359)) (lf 117111478853827) (lf 123710025113761)) (node (node (lf 120407194837147) (lf 3162395) (lf 120407194837147) (lf 120407194837147)) (node (lf 4279896855820162596884) (lf 15704342614) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 8560262142083443753096) (lf 62129454243941)) (node (node (lf 8265006124671624773776) (lf 14228168788) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9150449853405433594008) (lf 132506252353743) (lf 62129722662989))) (node (node (node (lf 385041) (lf 9445818464107210014896) (lf 385041) (lf 385041)) (node (lf 101716168319113) (lf 15704342545) (lf 101716168319113) (lf 101716168319113)) (lf 860289795624386718) (lf 122060489179290)) (node (node (lf 47830836371475) (lf 8188051518) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040583343) (lf 16644489270) (lf 16040583343) (lf 16040583343)) (lf 47833655337027) (lf 6913024067)) (node (node (lf 6241394717) (lf 3211569) (lf 6241394717) (lf 6241394717)) (node (lf 279253966913945638) (lf 138553498501216) (lf 279253966913945638) (lf 279253966913945638)) (lf 1053962173398221003) (lf 132506789404873)) (node (node (lf 55528357437477) (lf 2031749) (lf 55528357437477) (lf 55528357437477)) (lf 104466155389082) (lf 5839151123) (lf 139104396091621)))) (node (node (node (node (lf 873787397950718084) (lf 61030076833871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 704519) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187741) (lf 52232775721031)) (node (node (lf 1450129) (lf 7852564533) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 128653061865496) (lf 129205167038635) (lf 129205167038635)) (lf 106115288670369) (lf 6510338135)) (node (node (lf 3246879176145877778440) (lf 3187075) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 132504104607917) (lf 126456722931776) (lf 132504104607917) (lf 132504104607917)) (lf 48933703852101) (lf 129757943210148)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (lf 35737953542185) (lf 7449747535) (lf 9150666052578913616040))) (node (node (node (lf 1368199) (lf 1080995317913600174) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 16912449543) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401697948) (lf 53332287332425)) (node (node (lf 46732801122323) (lf 1153058409375531192) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 131952670539816) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 1843297)) (node (node (lf 6789122479188201341064) (lf 3211535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 119860995244116) (lf 1482805) (lf 1482805)) (lf 128107132035269) (lf 495452590436827174)) (node (node (lf 87046200935750735069642768) (lf 11275378728) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288703145) (lf 1712209) (lf 1071986469458493610))) (node (node (node (lf 630829) (lf 132507191877809) (lf 630829) (lf 630829)) (node (lf 3837174995301750325256) (lf 14227767313) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4228309039) (lf 1008925627771322520)) (node (node (lf 117110136348821) (lf 563017031415988284) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 138550545711156) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 141302345375905)) (node (node (lf 102815008776339) (lf 3211553) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 123159932829786) (lf 103916265447573) (lf 103916265447573)) (lf 113813212455107) (lf 62129454243881)) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (lf 4501284810151336230954) (lf 132506252353737) (lf 68726792429645))) (node (node (node (lf 1433745) (lf 9445818463007429755056) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 2031633) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292768064666533920) (lf 68725718605909)) (node (node (lf 84023517438318590189256710) (lf 141304224751857) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 116560715481146) (lf 62126769446959) (lf 62126769446959)) (lf 56630687899719) (lf 1876069)) (node (node (lf 10805813403) (lf 3277113) (lf 10805813403) (lf 10805813403)) (node (lf 279253416822489110) (lf 16644866148) (lf 279253416822489110) (lf 279253416822489110)) (lf 5436448837) (lf 128108608430249)) (node (node (lf 88255274378863047984037892) (lf 1187975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311931) (lf 48933972254741) (lf 139104396091565))))) (node (node (node (node (node (lf 548899) (lf 8855504637150434525356) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 12080701492) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860061) (lf 4280040988602572242964)) (node (node (lf 1433759) (lf 1007715) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 98966247473176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389105) (lf 53332555767837)) (node (node (lf 6715326495144419672198) (lf 141304224555201) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91882494582086001678942224) (lf 126456320278586) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007083520195) (lf 4280131071041755430980)) (node (node (lf 12684861589) (lf 3342661) (lf 12684861589) (lf 12684861589)) (node (lf 12819292327) (lf 138553901154406) (lf 12819292327) (lf 12819292327)) (lf 7315628109) (lf 136904835899561))) (node (node (node (lf 565253) (lf 7449927727) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 15033491552) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021037) (lf 423386749323591702)) (node (node (lf 3422724115) (lf 16644882614) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 100066832859176) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 6376087631)) (node (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855301943827497287824) (lf 116561655005256) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 3837319128084159971336) (lf 61029942616135)) (node (node (lf 14966579355) (lf 3342703) (lf 14966579355) (lf 14966579355)) (lf 11511056563710617518104) (lf 14027448523) (lf 4501501009324950700106))) (node (node (node (lf 79791760533807327459983364) (lf 508967238281003088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 11275477032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356244535) (lf 123709622493385)) (node (node (lf 83418980732527781374738436) (lf 1007723) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 105565196386356) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 436900847076114464)) (node (node (lf 7969822190145161560200) (lf 3195157) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140480991253) (lf 131955623329876) (lf 29140480991253) (lf 29140480991253)) (lf 119311039013001) (lf 128108608413863)) (node (node (lf 123708011454623) (lf 12482723845) (lf 123708011454623) (lf 123708011454623)) (lf 136901614280857) (lf 101553310987325458780586000) (lf 68727060930667))) (node (node (node (lf 1286277) (lf 141303419347121) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 14630920282) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405471) (lf 52233044189211)) (node (node (lf 7822230220957885309060) (lf 140754468831420) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 12214517814) (lf 12819243183) (lf 12819243183)) (lf 7822338331541218279556) (lf 9445746397715736690848)) (node (node (lf 981871590655615122) (lf 3162407) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101167217803412) (lf 16644784218) (lf 101167217803412) (lf 101167217803412)) (lf 129207314784459) (lf 62129453998121)) (node (node (lf 11476967587) (lf 15435874309) (lf 11476967587) (lf 11476967587)) (lf 105016045559963) (lf 8855446076609772716176) (lf 132507057873101)))) (node (node (node (node (lf 1597573) (lf 1957999) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 12483354682) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311917) (lf 14497259716)) (node (node (lf 1187857) (lf 811059) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 109961363914776) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744817) (lf 68725718556701)) (node (node (lf 819742003734659206) (lf 141303419248833) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751783085) (lf 138550948364346) (lf 106114751783085) (lf 106114751783085)) (lf 1035937878814244998) (lf 4280131069392286416932)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (node (lf 1515577) (lf 16644964464) (lf 1515577) (lf 1515577)) (lf 14027432133) (lf 132506789159081))) (node (node (node (lf 1613957) (lf 132507192090799) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 15436144742) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472885) (lf 1777753)) (node (node (lf 10134659219) (lf 16712016089) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 105784551419033653416149022)) (node (node (lf 119307817394325) (lf 3178765) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187619) (lf 125357748158536) (lf 3557187619) (lf 3557187619)) (lf 128106595147973) (lf 61029808365607)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297269) (lf 13893198023) (lf 4501501008774590709802))) (node (node (node (lf 7379382255801213173892) (lf 132507192107241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 12215001142) (lf 26940786663433) (lf 26940786663433)) (lf 4362592303) (lf 119311307448473)) (node (node (lf 117108257235091) (lf 8255266875) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 141302345490649)) (node (node (lf 10404369013426501156891) (lf 3211543) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2213861519564692815892) (lf 15033172054) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 8560226109437932765320) (lf 15503777959)) (node (node (lf 123708011454617) (lf 13422362629) (lf 123708011454617) (lf 123708011454617)) (lf 136901614182553) (lf 132505178595533) (lf 68726792478797))) (node (node (node (lf 1679533) (lf 132506789224625) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 15302008932) (lf 101716705222821) (lf 101716705222821)) (lf 105015911309471) (lf 14899962010)) (node (node (lf 30238650343447) (lf 7449862207) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 126456051843126) (lf 16040452267) (lf 16040452267)) (lf 8412670172896167501956) (lf 6778806339)) (node (node (lf 6241361947) (lf 3195179) (lf 6241361947) (lf 6241361947)) (node (lf 34638441930775) (lf 128657893703776) (lf 34638441930775) (lf 34638441930775)) (lf 129207314768067) (lf 128108608659657)) (node (node (lf 29139809902627) (lf 16107044869) (lf 29139809902627) (lf 29139809902627)) (lf 104466222637210) (lf 5704933395) (lf 130307900350637)))) (node (node (node (node (lf 1335443) (lf 7584211023) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 13422878792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 95507501207548606221221916) (lf 14295793812)) (node (node (lf 663569) (lf 8389566549) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 123155503644696) (lf 129204361732267) (lf 129204361732267)) (lf 106115557105825) (lf 53332690034775)) (node (node (lf 3246771085906328846344) (lf 1157563658807279808) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 132504104607919) (lf 119859653066816) (lf 132504104607919) (lf 132504104607919)) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 6375596055) (lf 3277149) (lf 6375596055) (lf 6375596055)) (lf 35737953558569) (lf 1695823) (lf 8855486620552901755048))) (node (node (node (lf 581639) (lf 131407411994799) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 16107233392) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 53332287348809)) (node (node (lf 1220629) (lf 141303956185273) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 125355600674856) (lf 7315365933) (lf 7315365933)) (lf 13624713411) (lf 123160269373598)) (node (node (lf 101715631349897) (lf 3293453) (lf 101715631349897) (lf 101715631349897)) (node (lf 3691405331) (lf 16644636744) (lf 3691405331) (lf 3691405331)) (lf 119310502125705) (lf 495453140528414758)) (node (node (lf 53330676293661) (lf 10200743941) (lf 53330676293661) (lf 53330676293661)) (lf 101717107875993) (lf 16040714439) (lf 131407411765419))) (node (node (node (lf 630801) (lf 132507192074449) (lf 630801) (lf 630801)) (node (lf 57728185999397) (lf 12886089792) (lf 57728185999397) (lf 57728185999397)) (lf 4228341815) (lf 136904298930329)) (node (node (lf 99516339658901) (lf 68726792364093) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 128654940913716) (lf 3154468903) (lf 3154468903)) (lf 125907571876035) (lf 141302345490593)) (node (node (lf 102814874558611) (lf 3195163) (lf 102814874558611) (lf 102814874558611)) (node (lf 4279914870218672078868) (lf 16107044950) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 1663051) (lf 57731273498697)) (node (node (lf 8265006124671624741008) (lf 704517) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9150418326558640242840) (lf 123709085556937) (lf 62129722662957))) (node (node (node (lf 647185) (lf 8892402629997261095088) (lf 647185) (lf 647185)) (node (lf 101716705222793) (lf 15704662122) (lf 101716705222793) (lf 101716705222793)) (lf 1581121) (lf 53332555817045)) (node (node (lf 47832446984211) (lf 67077592039486) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 138550679928886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56629748359235) (lf 6913024035)) (node (node (lf 4093878293) (lf 3309873) (lf 4093878293) (lf 4093878293)) (node (lf 279253966913945622) (lf 126459138850916) (lf 279253966913945622) (lf 279253966913945622)) (lf 1679437) (lf 132506789404841)) (node (node (lf 55528894308389) (lf 16912449541) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 1744981) (lf 132507057823949)))) (node (node (node (node (lf 1089541) (lf 61030076833839) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 1106006) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472891) (lf 52232775720983)) (node (node (lf 1712273) (lf 7852433461) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 131951596797976) (lf 102816082649251) (lf 102816082649251)) (lf 141300197630113) (lf 53332690001951)) (node (node (lf 3246879176145877762056) (lf 3195139) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 132504104607913) (lf 128655746220096) (lf 132504104607913) (lf 132504104607913)) (lf 57729796874309) (lf 127558718357668)) (node (node (lf 12819112095) (lf 3260777) (lf 12819112095) (lf 12819112095)) (lf 35737953542169) (lf 5302214727) (lf 1925227))) (node (node (node (lf 1630343) (lf 1080995317645164718) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 16912539772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808194401632412) (lf 53332287332377)) (node (node (lf 29139004497941) (lf 1024123) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 16644374568) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 53332690051161)) (node (node (lf 7969714099905612644488) (lf 3244303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538930286643) (lf 123159530176596) (lf 33538930286643) (lf 33538930286643)) (lf 114912455598217) (lf 16040927463)) (node (node (lf 106113677910173) (lf 12080021509) (lf 106113677910173) (lf 106113677910173)) (lf 106115288703129) (lf 53331750412361) (lf 129758144315562))) (node (node (node (lf 9887797121271134814212) (lf 141303419347177) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174995301750308872) (lf 14228267092) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4228309023) (lf 1117015867454554264)) (node (node (lf 6641530511650192507012) (lf 4612235521360850026556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 102266795671606) (lf 7449468967) (lf 7449468967)) (lf 117111747322053) (lf 1153045214564909264)) (node (node (lf 120407194820755) (lf 3277089) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 125358956118106) (lf 101716973625493) (lf 101716973625493)) (lf 120410416455883) (lf 57731273269289)) (node (node (lf 6644080675) (lf 15033171973) (lf 6644080675) (lf 6644080675)) (lf 4501284810151336230938) (lf 8265082710607389065360) (lf 68726792429613))) (node (node (node (lf 1695889) (lf 1007733) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 2031761) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 292768064398032928) (lf 68725718605901)) (node (node (lf 87421443301523) (lf 141304224751841) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695672361) (lf 12482953274) (lf 62125695672361) (lf 62125695672361)) (lf 56630687883331) (lf 59930430971973)) (node (node (lf 10537361557) (lf 3277117) (lf 10537361557) (lf 10537361557)) (node (lf 12819308727) (lf 138553766936676) (lf 12819308727) (lf 12819308727)) (lf 6241787981) (lf 136905372803301)) (node (node (lf 95119098552483) (lf 10200743943) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504365) (lf 51132995510293) (lf 139104127590605))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9298240007368015970476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 12214255623) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977645) (lf 4280059003001081724948)) (node (node (lf 1695903) (lf 1007699) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 68725987057741)) (node (node (lf 711652314142883974) (lf 141303956250849) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 91882494649641645491191824) (lf 128655343566906) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127007486189767) (lf 4280131071041755430948)) (node (node (lf 846764701413228692) (lf 3342663) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819292311) (lf 131957099724906) (lf 12819292311) (lf 12819292311)) (lf 14027432139) (lf 128108474212521))) (node (node (node (lf 1122437) (lf 110620845065368920025317422) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 15301640199) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021021) (lf 396364601467912214)) (node (node (lf 5570207763) (lf 17249018089) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 102265856147496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 6376087583)) (node (node (lf 119307817394327) (lf 3178761) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855301943827363070096) (lf 13422477384) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 3837319128084159954952) (lf 61029942616103)) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (lf 106115288719541) (lf 14027448519) (lf 4501501009324950700074))) (node (node (node (lf 79791760605864921497911300) (lf 508967238281003056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 12080021521) (lf 1384489) (lf 1384489)) (lf 4362592315) (lf 136904298930389)) (node (node (lf 83418980840616371454885892) (lf 1007707) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (lf 46734412161093) (lf 436900846807679008)) (node (node (lf 1269787) (lf 3227925) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 16644735060) (lf 33538930286629) (lf 33538930286629)) (lf 128107132035209) (lf 16040911047)) (node (node (lf 106113677893785) (lf 12483338298) (lf 106113677893785) (lf 106113677893785)) (lf 106115288604825) (lf 101553901283135817486237712) (lf 68726792478821))) (node (node (node (lf 1679493) (lf 132507057660081) (lf 1679493) (lf 1679493)) (node (lf 97318121824393) (lf 15033171985) (lf 97318121824393) (lf 97318121824393)) (lf 106115691372719) (lf 122610245001371)) (node (node (lf 1237015) (lf 17181941948) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 119858981978166) (lf 16040468655) (lf 16040468655)) (lf 8412634141899923931268) (lf 1153045214162190496)) (node (node (lf 981886983952629915) (lf 3227943) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103366241058964) (lf 138553095848026) (lf 103366241058964) (lf 103366241058964)) (lf 120410416439491) (lf 13282160193960214593576)) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 103916399583387) (lf 5839167571) (lf 132507057873069)))) (node (node (node (node (lf 1204359) (lf 62129856929895) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 12885426183) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311901) (lf 118761551593620)) (node (node (lf 139273) (lf 679987) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 116558433779736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744801) (lf 105180088500219139439820828)) (node (node (lf 1253401) (lf 1157563659344281824) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 109964048269376) (lf 132503030849709) (lf 132503030849709)) (lf 1035941177416278150) (lf 4280131071041755185188)) (node (node (lf 2080595991) (lf 3211601) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558581) (lf 138554572243056) (lf 35737953558581) (lf 35737953558581)) (lf 15906513101) (lf 136904835670185))) (node (node (node (lf 73735) (lf 132507192058063) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 15704342535) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472877) (lf 53332287348821)) (node (node (lf 10403094675) (lf 16712016057) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 11274993704) (lf 4094009387) (lf 4094009387)) (lf 5033730115) (lf 123710025195727)) (node (node (lf 101715094446217) (lf 3195149) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187603) (lf 126457259802696) (lf 3557187603) (lf 3557187603)) (lf 119311039013063) (lf 56631493189671)) (node (node (lf 1318945) (lf 1187845) (lf 1318945) (lf 1318945)) (lf 106115288719529) (lf 14966972619) (lf 131407546245323))) (node (node (node (lf 7379454313395251101828) (lf 141303419363565) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128487) (lf 12482723857) (lf 57727649128487) (lf 57727649128487)) (lf 4362592287) (lf 136903762026649)) (node (node (lf 99516339626131) (lf 8255135803) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 123157382692916) (lf 3288719399) (lf 3288719399)) (lf 97926681079912863791333380) (lf 123710025179297)) (node (node (lf 87421711769747) (lf 3227927) (lf 87421711769747) (lf 87421711769747)) (node (lf 4279914871868140961828) (lf 15301640278) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 7084274890716363292816) (lf 13422862408) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084382990303170461848) (lf 123709085573321) (lf 68726792478765))) (node (node (node (lf 918828892453732484) (lf 141303419117745) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121808009) (lf 15435874321) (lf 97318121808009) (lf 97318121808009)) (lf 864796144299262110) (lf 122060489179290)) (node (node (lf 47830836387863) (lf 8188182622) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 128655075131446) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 6778806307)) (node (node (lf 2214830101) (lf 3309867) (lf 2214830101) (lf 2214830101)) (node (lf 31339772698647) (lf 131956428636256) (lf 31339772698647) (lf 31339772698647)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 55528894275619) (lf 16107217008) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 6107619411) (lf 139104127639757)))) (node (node (node (node (lf 1597587) (lf 7584210991) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 14227767303) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187765) (lf 118761551593620)) (node (node (lf 1187977) (lf 8389566517) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 125354526933016) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728433) (lf 6510338139)) (node (node (lf 3246879176145877778452) (lf 1157561459784024256) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 106114751766697) (lf 123158187999296) (lf 106114751766697) (lf 106114751766697)) (lf 57729259987013) (lf 130307497435301)) (node (node (lf 6375858207) (lf 3342685) (lf 6375858207) (lf 6375858207)) (lf 35737953558553) (lf 5436465223) (lf 9150634525732254580904))) (node (node (node (lf 1122439) (lf 1080995317913796814) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 2031623) (lf 100617059360931) (lf 100617059360931)) (lf 7084401006900703232156) (lf 53332287348761)) (node (node (lf 29138736029715) (lf 141303956054201) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 126455112319016) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 123160269275294)) (node (node (lf 119307817394313) (lf 3326221) (lf 119307817394313) (lf 119307817394313)) (node (lf 3959840803) (lf 138551887888456) (lf 3959840803) (lf 3959840803)) (lf 128106595147913) (lf 468430992672604198)) (node (node (lf 53330676293657) (lf 10201636888) (lf 53330676293657) (lf 53330676293657)) (lf 136901614297257) (lf 16040845519) (lf 130857723322570))) (node (node (node (lf 630789) (lf 132507192074417) (lf 630789) (lf 630789)) (node (lf 3837174995301750325284) (lf 13422362641) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4228341807) (lf 136903761928345)) (node (node (lf 117108525703317) (lf 563017031416119388) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 131953475846196) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 141302345441489)) (node (node (lf 120407060603027) (lf 3277083) (lf 120407060603027) (lf 120407060603027)) (node (lf 4279914871868140847124) (lf 2031702) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 58829979607107) (lf 57731273498665)) (node (node (lf 8265006124671490523280) (lf 1089622) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9150449853405433495704) (lf 132505178579145) (lf 68727060930637))) (node (node (node (lf 9961593105864873607174) (lf 9445818464107209818288) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 16107044881) (lf 128105521225897) (lf 128105521225897)) (lf 35738356260897) (lf 68725987057755)) (node (node (lf 47832447049751) (lf 7382745150) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 105565599039546) (lf 1450033) (lf 1450033)) (lf 47834058006599) (lf 7181459523)) (node (node (lf 6241361941) (lf 3178809) (lf 6241361941) (lf 6241361941)) (node (lf 252231819058266134) (lf 128658162139236) (lf 252231819058266134) (lf 252231819058266134)) (lf 5167996997) (lf 136904835915977)) (node (node (lf 55528894341157) (lf 16912523388) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026805) (lf 51133264076869) (lf 132507057823917)))) (node (node (node (node (lf 73733) (lf 7449960527) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 14630469639) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665325) (lf 52232641470487)) (node (node (lf 1204243) (lf 2040039) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 16644243480) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 6510338127)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (node (lf 7084346957107568115856) (lf 131954281152576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 3837319128084159971396) (lf 129757741613220)) (node (node (lf 14966595743) (lf 3309933) (lf 14966595743) (lf 14966595743)) (lf 31339638497305) (lf 6375989323) (lf 61030211084387))) (node (node (node (lf 1122313) (lf 1076488969238724782) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 10200743953) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298010295745849426076) (lf 48933972287513)) (node (node (lf 46731190542357) (lf 8389615723) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 138549740404776) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 53332690051105)) (node (node (lf 7969822190145161576596) (lf 3260687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638579237) (lf 125358553464916) (lf 31339638579237) (lf 31339638579237)) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 123705863954589) (lf 12080685108) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184565) (lf 62127843418185) (lf 130857655943338))) (node (node (node (lf 1286289) (lf 132507057856721) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 704529) (lf 97318121824421) (lf 97318121824421)) (lf 96111964126363120197550110) (lf 1117012018828214424)) (node (node (lf 7822122132367603810436) (lf 563013732344234044) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 105565330604086) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 1013431976446263456)) (node (node (lf 120409073901723) (lf 3178789) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 126458467762266) (lf 103915996881045) (lf 103915996881045)) (lf 129206509478091) (lf 62129454227529)) (node (node (lf 2886000675) (lf 15033475168) (lf 2886000675) (lf 2886000675)) (lf 4501275802401721630746) (lf 8855378520966094717072) (lf 110016382146554406048989228))) (node (node (node (lf 1302663) (lf 958563) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 16912449553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 292766964886405152) (lf 68725718605853)) (node (node (lf 100615582834835) (lf 141304224751809) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446957) (lf 119859250413626) (lf 62126769446957) (lf 62126769446957)) (lf 56630687948871) (lf 59930430971941)) (node (node (lf 12684861595) (lf 3277119) (lf 12684861595) (lf 12684861595)) (node (lf 12416639143) (lf 128658296356966) (lf 12416639143) (lf 12416639143)) (lf 7315529805) (lf 132506789388489)) (node (node (lf 99517145063587) (lf 10201653272) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 4280059004650550607940) (lf 139104127590573))))) (node (node (node (node (node (lf 1204357) (lf 9298226494919463764140) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 12214919222) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977629) (lf 4280059004650550493204)) (node (node (lf 1695919) (lf 1007667) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 102264782405656) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744825) (lf 68725987057693)) (node (node (lf 819738705199775878) (lf 141303956250817) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 91882494649641645356941328) (lf 131953878499386) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 127007486173379) (lf 3984965149814424109092)) (node (node (lf 1302559) (lf 3195211) (lf 1302559) (lf 1302559)) (node (lf 12282290327) (lf 16644915306) (lf 12282290327) (lf 12282290327)) (lf 13758980293) (lf 136905372803273))) (node (node (node (lf 1220741) (lf 132507192090855) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 15301927012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138605) (lf 423386749323493398)) (node (node (lf 1812127763) (lf 17249018073) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 105564391079976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 6376054863)) (node (node (lf 88520954912905) (lf 3211529) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691421747) (lf 119860189937736) (lf 3691421747) (lf 3691421747)) (lf 114912455614661) (lf 57731273252903)) (node (node (lf 14966579351) (lf 3187075) (lf 14966579351) (lf 14966579351)) (lf 101717107974313) (lf 14966989007) (lf 4058770143806306730026))) (node (node (node (lf 110512261243017) (lf 508967238012370992) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663461) (lf 12080783412) (lf 26940786663461) (lf 26940786663461)) (lf 35738356211743) (lf 123709622493337)) (node (node (lf 86321931657363) (lf 1007675) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 55530505183301) (lf 436899747296051232)) (node (node (lf 50031738724379) (lf 3277077) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286613) (lf 138552693194836) (lf 33538930286613) (lf 33538930286613)) (lf 8560262142083443769540) (lf 16040911015)) (node (node (lf 123705863938201) (lf 12885426181) (lf 123705863938201) (lf 123705863938201)) (lf 136902151184553) (lf 101553901350691461298487312) (lf 59930565189709))) (node (node (node (lf 1417373) (lf 141303419314385) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 15033573472) (lf 128104984289447) (lf 128104984289447)) (lf 106115691372703) (lf 14899962058)) (node (node (lf 30238247673875) (lf 16980476092) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 123157516910646) (lf 11745452199) (lf 11745452199)) (lf 8412670170696942895236) (lf 6913040483)) (node (node (lf 1286173) (lf 3309863) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 125359358771296) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509461699) (lf 132506789404901)) (node (node (lf 93469629776035) (lf 15704342533) (lf 93469629776035) (lf 93469629776035)) (lf 105015911211163) (lf 6107603027) (lf 139104127639781)))) (node (node (node (node (lf 1335431) (lf 7584211051) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 12886007872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810925) (lf 14497259668)) (node (node (lf 270353) (lf 549502932790951986) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 10201251864) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171361) (lf 105181121531399715726917660)) (node (node (lf 18143619768341) (lf 1157563659344281792) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783081) (lf 116561118134336) (lf 106114751783081) (lf 106114751783081)) (lf 1035941177349128326) (lf 130307766132933)) (node (node (lf 6375596059) (lf 3342673) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813353) (lf 16913465468) (lf 31339772813353) (lf 31339772813353)) (lf 15906480325) (lf 9150666052579048063176))) (node (node (node (lf 188423) (lf 132507192058031) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 15704580202) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472861) (lf 48934106603593)) (node (node (lf 10403111059) (lf 16711884985) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 119858042454056) (lf 3288703013) (lf 3288703013)) (lf 6644342851) (lf 123710025195679)) (node (node (lf 119307280490633) (lf 3244301) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959873587) (lf 128656283091016) (lf 3959873587) (lf 3959873587)) (lf 128107132035271) (lf 61029808136231)) (node (node (lf 35736342749209) (lf 1089553) (lf 35736342749209) (lf 35736342749209)) (lf 106115288719513) (lf 16040714443) (lf 131407546245291))) (node (node (node (lf 237585) (lf 132507192107217) (lf 237585) (lf 237585)) (node (lf 57727112241161) (lf 12483436602) (lf 57727112241161) (lf 57727112241161)) (lf 34638576148527) (lf 136904298930377)) (node (node (lf 117108525670547) (lf 2072701) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 125356405981236) (lf 4228259887) (lf 4228259887)) (lf 112713432342723) (lf 141302345490641)) (node (node (lf 102815008792731) (lf 3277079) (lf 102815008792731) (lf 102815008792731)) (node (lf 4279914871868140961812) (lf 15435874390) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 8264866511433774596240) (lf 14227767301) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9150449853405433594024) (lf 132505178595529) (lf 68727060930661))) (node (node (node (lf 253969) (lf 9445818464107210014928) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 15436226662) (lf 128104984289445) (lf 128104984289445)) (lf 864796144030826654) (lf 14698496154)) (node (node (lf 47832447000599) (lf 8188182590) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 131953610063926) (lf 16040452263) (lf 16040452263)) (lf 43435608825923) (lf 7181492323)) (node (node (lf 4093911069) (lf 3178801) (lf 4093911069) (lf 4093911069)) (node (lf 34638307581975) (lf 16644833376) (lf 34638307581975) (lf 34638307581975)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 29140078370853) (lf 2031621) (lf 29140078370853) (lf 29140078370853)) (lf 103366643761306) (lf 5839151171) (lf 139104127639725)))) (node (node (node (node (lf 1597603) (lf 7449960551) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 14228185172) (lf 1368103) (lf 1368103)) (lf 106115557187757) (lf 48934106587207)) (node (node (lf 1319057) (lf 7852564565) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 126454038577176) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728417) (lf 53332690001999)) (node (node (lf 3246879172297385738248) (lf 3162371) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 132503030833321) (lf 125357211287616) (lf 132503030833321) (lf 132503030833321)) (lf 48933703852103) (lf 129757943210180)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (lf 31339772715033) (lf 6376005711) (lf 9150666052579047833768))) (node (node (node (lf 1237127) (lf 1080995317913796782) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 2031751) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697964) (lf 48934106505241)) (node (node (lf 46730922074131) (lf 136904835801273) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 128654135607336) (lf 11611234469) (lf 11611234469)) (lf 111063963566275) (lf 122610177917086)) (node (node (lf 119309428072601) (lf 3162383) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959840787) (lf 14227783764) (lf 3959840787) (lf 3959840787)) (lf 119311039013061) (lf 495453140528185382)) (node (node (lf 87045020344130017658339344) (lf 11274616837) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136901614297241) (lf 8781650092566125297862) (lf 130857723322538))) (node (node (node (lf 630813) (lf 141303419363537) (lf 630813) (lf 630813)) (node (lf 3837174991453258285064) (lf 13422960712) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4228341791) (lf 1117015867454554312)) (node (node (lf 117110136316053) (lf 563017031416119356) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 16644472884) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 123709622460577)) (node (node (lf 120409073885339) (lf 3178785) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447589) (lf 16912449622) (lf 103916265447589) (lf 103916265447589)) (lf 12175256455500821782594) (lf 62129454243913)) (node (node (lf 1335331) (lf 14630469637) (lf 1335331) (lf 1335331)) (lf 1531963) (lf 132506252353741) (lf 68727060930605))) (node (node (node (lf 1302673) (lf 9445818464106941382832) (lf 1302673) (lf 1302673)) (node (lf 128104984289417) (lf 16107315312) (lf 128104984289417) (lf 128104984289417)) (lf 292768064666533936) (lf 51133398294605)) (node (node (lf 84022336846697872777953286) (lf 67077592039486) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688745) (lf 109963645616186) (lf 62125695688745) (lf 62125695688745)) (lf 56630151028807) (lf 7181459491)) (node (node (lf 6241624093) (lf 3211577) (lf 6241624093) (lf 6241624093)) (node (lf 279253966913847318) (lf 131956697071716) (lf 279253966913847318) (lf 279253966913847318)) (lf 7315497035) (lf 136904835915945)) (node (node (lf 88253503491431971867082756) (lf 1187847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738222026797) (lf 51133264076821) (lf 139104396091597)))) (node (node (node (node (lf 172037) (lf 7449960495) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 14630838362) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665309) (lf 47834326425623)) (node (node (lf 1543675923) (lf 2039991) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 138548666662936) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545776) (lf 6510338079)) (node (node (lf 84122774184073) (lf 3227907) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855234388183685070992) (lf 16644571200) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 3246987285079943315464) (lf 1062977070777794724)) (node (node (lf 10671579287) (lf 3285391) (lf 10671579287) (lf 10671579287)) (lf 35737953443865) (lf 6375989319) (lf 61030211084331))) (node (node (node (lf 40134926082057) (lf 1974385) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 10201735192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9298023808193998979228) (lf 53332287234073)) (node (node (lf 46732801155093) (lf 8389615707) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 100067638165556) (lf 12685025453) (lf 12685025453)) (lf 46734412128323) (lf 436900847076180048)) (node (node (lf 7969822186296669536392) (lf 3293455) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834789) (lf 126458065109076) (lf 33538661834789) (lf 33538661834789)) (lf 128106595131529) (lf 15638257863)) (node (node (lf 106113677910169) (lf 12214255621) (lf 106113677910169) (lf 106113677910169)) (lf 101716973658265) (lf 62128917192781) (lf 1941613))) (node (node (node (lf 1417361) (lf 132507057856689) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 1187926) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405495) (lf 1117015867454455960)) (node (node (lf 7822230218758660702340) (lf 141304224653501) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702699) (lf 109963377180726) (lf 11879702699) (lf 11879702699)) (lf 125908377215173) (lf 1153045214564909216)) (node (node (lf 120409073868947) (lf 3195173) (lf 120409073868947) (lf 120409073868947)) (node (lf 103366442524836) (lf 128657491050586) (lf 103366442524836) (lf 103366442524836)) (lf 120410282221763) (lf 62129454227497)) (node (node (lf 3422871587) (lf 15301640197) (lf 3422871587) (lf 3422871587)) (lf 4501284809600976371738) (lf 8855446076609906966672) (lf 132507057873125))) (node (node (node (lf 1433735) (lf 958547) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 16912621692) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421857) (lf 53332555767885)) (node (node (lf 100615985504407) (lf 141304224686305) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446953) (lf 123157785346106) (lf 62126769446953) (lf 62126769446953)) (lf 98530627489893313900199942) (lf 57731139018789)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (node (lf 12416639127) (lf 131956831289446) (lf 12416639127) (lf 12416639127)) (lf 6241755205) (lf 132506789388457)) (node (node (lf 125905424130211) (lf 11275395112) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 3394597273064513765396) (lf 9298240007368016167116))))))
set_option maxRecDepth 524288 in
private def p2473639 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x237c38c4c3d987a26ec44c889513be27cc3c188fd136e0e644e34c3d916232ec4e78893112e27cc4ef88f911f61e043b489eb13b6272c4f1863919291c364be89ef0e1a227c4df89d306d60e344e38909197d1c364f78c71136626ec44f88a7196626fc4e989cf187a271c48489db0c5a1c3261ec9d3196e32f2618c62b18ae274a4bec9ef18e226cc4be89bb193230c4440889b1132273c4ef864d198222e444f889d0f021e0c4df89e3139630f44db4cc198e226cc1db83c9079626fc4e389b7113a278c65cc221196311241b84c9993de25f44dd8c99112a27cc47d88fd13b6271c65889d2993327bc618cca312fa30c2622c74f0f021dd464c4c3d80420074110875b04ad25f663889b313a630f465c897d198a194c6228cc113b5331e2248c72998b21f41e188b9113e2274659874f137e278c4e7889713be1e0c3c089b71396330e11084f90e6925f61e1862b117232cc4e7862f12f932e661e89d318e226cc65c864d0ca6273c4ed889313e623f4660c9c719631a6465888f0997330f463889b31972276c47d89f31126330265cc9d3187a31c465c89b2997731c465989b29973227465989e3139e1a6444989f311f2321c4f54c3d93a631c44d98cb9138e32ec61e870d188b31c44d9864d0ca6273c62289da9977274c63889b31976274c65c89c71212276c63889b30c5618b4660ccb3139d32e64e98cb9197932fe63989da997b31c44d98cbb98ae1c36659870c98af19343864c3d8c560f0c45c889f113a32cc4df89e3139e18bc4e5878d18ae30f265ccca313a632de30d8cb5889223c2659c0d70c1d32c62248ca292fb225c4e5878113bd117603a845d127a267c4be4caf84161dfc38c4cad8d4232ae22288f0995313e43984ca784161dfc3ef87188b33165c2cc4c2d877230b2632c023003e3192652c41506bd26661dc831b093925064cc892380ea248c4a04ca3913e26fa650c3ff07b5327e1948c24993b11046394c0b912a302a64dc44111e132664f18c979836277a64ac023003a17043ab8524988b008c00f85ff0042007c34089f311ca0fcc2158c4498e331c44e94c938842239a648c15f07e1323e20d88e4991b1fcc0364c8b88562392644c82111d9321e40888ec990b102423c4c838d3223d260dc0230042306a640c4df0e2d31fe3fb887898fb1fcc43c4c678fee319a63dc81118f31b9c3984c7789f231d637387348e1b30ec4e747078e0e21f43864c738d3223c2638c0ef137e227c4f74c6f85fe096a636c82311dd31ae17680888b3316644764c3d804200743a78c3c98d31a444764c678ff201b2632c6810bfd318e33a86c2986330c44dd4c61902223ba61ec78d1879317e26f871a98bb205c39c4c5b89b6182a62cc32f06e125464d3895098af08844db4c558d2223c2629c01f003a046a628c1a908dd181e47885a111dd17fe2ff887f0c0d254e4d48952989f106c1f54c4d8ab212da625c81311d9312618d84a4988f10841f54c45869626ea621c4e10c2631061ae871c987f1a844784c3d84ae26da61dc023003e30e62f28602986f0fe446c4c3589aa182a619c7fd00d930c6010801f064e0d42617c69511e130b618d84a698570f1c614c31b0501309e216806c982f23f460b4c258042007c1a84c2386a226ea610c4df0c15307e105835e983b13dc3984c1b8dce1c2260cc8fb182f22ec4f94965934a25921aac89b06a10d2e1a5888106a9305626f855098271f9c4714c1189fa18842d08730981f13b43104c0d8856129a605c32907fe0d32604c327071e0d42603c89709921c22602c6e70e09300e270860906ca10a4600c42700d92ffe46485e7111d2ff638d87190b1e1fd40364bfb8e361c642c784e297f30a843de4bf78dd21f043d24bf58dd21f143d14bf38f8a2e9e44a8ba697e3162415d806c97df20345b44bed8b1219ba5f5c2210e652fa63338be78b1223825e0cbc111862daa5f2c0f501e62f8e111822517432e840024bc587ce19c25e1c0b30c012f065e18bc5053e0a845338a2313ba23145e08b590ad615a400c808902be2f7a5f0c0b306a12f7e1f58bdd835219aa5edc15f0cd52f6623183ea97af03bc1b94bd584420dc25e9c0ef0c452f0e5e2829f14ce288c4ee8bc3117623145b88b5902ba055c0448baf17a31ed42da8666978719bc5e14bcf899218bc2fe4bcd8e3a1c5c3c1820e979710945d74bc5978a299c4ee88bb16e22f2c1f78bc191762dc42128bc097971eec5d7842507dd2f1653389dd178a05f445d8bc116e22ebc3dd4bc78f6e1ef4163858900d92f1653389dd178e057c0a98b5907d222fc5e28b71175e1eda5e3c9dd1446299c1f481a1178a1edc3de8589178e00645e181570ad201b404482c517930bb40f34bc78ad62f0a5e2c1a114ce288c4ee82f1011216bc3dd88bb118a2dc45ac8157175d2f0e4628b589783299c4ee88bb118a2dc45ac84230ac601b25dfc939177b016c48ec91d12592eee40687329773246405c8917922e00125dbc56b0f752ed60608bb3800a016c48b89a712552ec615d83e8975f1fbc3f6806c975b10541f54bab88a623ba5d4c7cf174f102446b4ba58a022e8e2b284b6974301d448d89a912712e7e49c8074973b0cbc4474b9b89661ed25ccc3b302812e5e06b8610972b2de45c0875117152e4e5a28b550c5a2dba5c8c027015a05ec0b0807700d9) (ReplayFast.packedGroup 6 0x225c2fe4e45865e2f52721c4c91c8300fc2904c6b807231aa71fc027005618426a4c6390bce352271ec2bf086938ee194832715b538e644d8899167938de3a987029c6b17b44474e338dce1ba45be4e3182fa19ba717c1f30e0924de4d389369c5b12cc2b74e2b804e060c6334e2989f2389e34986209c4b02cc08b4e23804e00ac309494f80ea03dc49e899f129d3886194834c9c3f03943124e1d84421cda70dc8fd181a291a70cc32717ad385e4058e109c2b205c7084e138f0e37b26fcc8bd1bf1384645d8d269c1f22ec46a4e0d85fe2122705c7510e05378e27c8de29c131c5c2f2862d1ab930563248c149c0f224c6d24bcf8bca2f3a702c89719bd380e44988d49c031a6469f4dff836a11e26fec8c7175537ee2e0863909921472604c1f3181137e63e288d49bef22ec6ce4df58dce1d546c64df3918623ba6f8c3c5093937be4068a729bdb026c04a89f900f6153c2a884d10a1d357e04d80991016205c43a87e114e534ee3a787891abd345e04c80970882345c69d84a49b17026c04c880b10ea362c3f08a6f102e29ca68bc099012e345a6f5c3270bda35926f4c75118f5358e4058d629af718cc6bd4de7920a29ea6f2c80b11dd378e3ab8730982b1e0460a4d578c6e355a6f0ca531bbf242453d4c158136025460a4ddd8d4234fa6afcd5f0e65376e69f8a769bb313e46ebc5c10a39375644e883a9ba71a843104dd18fe2026c04c88f91b9f1dec43c4dcd84161db438d4dcb888a23ba6e4c8971a91303604c8097077a30326e3c329069d37163be88789b871ba43824dc18eda1c5a49dc93b00e936fe27c86249b7b1d9c38b4dbb81de35326dcc5ed0c4536de40b88ec9b6b114c4784db38bda1a4c3114ce1917a33826d8c097012a0f0c3268da09b5f07a43824dad917e23626d5c8bf11a933b64608cec986f230461b4da983e6095a6d3c03f04ad36963e788d49b4720ec3da4da181ae050a6cfcc8714dd36762048d9b912a23626ccc80d1b2f1bbc3984d95864e0d326c9c0d106c911d623a86c09b230f3c06b83d49b1f22640f98c049b1b07cc3844d8b8136026447c876f10ed34fe4618d3e9b13230c4764d878f7e1c0a6c2c63b036a1b026c1c0bf06a136063a787810f1a29ac5218d7f8dce2faa6bec6391af7170435f4d79864e223a6bbc0bf1aeb18f43004d73899218f42fe4d71912e35be0f9834c9adb0bfc23b4d6b996a292a6b4c4c90e0d359e0f987069acb1b9c4474d63901e1ed45394d61816618126afc2211485357625c85fc9ab717946734d598d22355e44f8bd3149535560f983509aa718bc69b4d5181de18c43114d4f913e29ea6a6c5e50c4533ae318889b19d5352e17f88449a9313242fe4d47901621ca6a2c3f30699350e3e287049a8317942fe4d3f901e23b269ec6e90f821c1269dc3b1149534e634088d49a6f17943004d35865e34ce2f2888e9a6315bc3384d2f888a31ca696c4f91a57205c3984d29913a29ba693c69911d9342e4488d0a9a4b179434086009a4713243014d21913e292a68fc099012e01e403b84a5113e11c268ec0ef1a370cbc1b94d198b82212268bc44108a6128c20d8a4e9a2b205c3994d13874a129a685c8bd1a15344625e84f10a41343e2f789169a1b110c1b94d0b8f8a235a684c5e90bd62eca683c0b306c5341647c88e0923726a448d4bbf977e01d2681c4ed0c493406077837499ff17044214cfd864e0dca2bbc7ab0f4a15dc2ab4cfb918633e640b897c99ef02ec1a74cf5817e30e2679c3f508f124ae495805a99e307cc6034cef87e62362676c3ff11b133ae2f28ce9817e180248cc44107d1245e48c891699cf13e43104ce5817e0d3a671c7c519bd33863e188d499bf132438149a180ea209449f89971341337622288f299b702fc0f9839d06a133663748cd78f8a1c0a21cc4b30b0e13a221bc43900ce10da665c9011995335637386e91702209c5c34cd39176236263ec5d718f9309e2178c2699a316342c58716999b3334667c7fb11c1333661988e0997f32fc6668aa90ebe2caa666c7630eba2aca65fccbf16ed332647087fb0ffa3322665c8e10ff21fdc664c06d198b10bc4724cc1873a00fc08d4cbf96621d8455c4cbd99762cb43b08ab499771d4c3aa8aa8996f16bc2d1887699330f140e58140992f19443714c9588560d8262bc2ef050131164628cb4987b21e4618c2e510dd308e115827e983f231c4784c198f7e1c5a60bc80b11d9272e2298c7292fb1124477470d93de1c344e5897d113e26fc46388bb138627cc4db89bb071a323c4e349cb8e1a221c43d8021003e25f446388bb138627cc61189b7884223924bec70d13de305c4e38c1913b6227c44e89bf13a6278c45d84490d3227cc47c89eb102223d2386c9ef18e226cc4be838b0e1a307c44f89bf186222e44e589bb11320e3c4ef8783136d272e45c874f113a278c4e9887d1966273c44b89df0ef61e044f589cb102232a2618c89d13c6274c43f862b0caa194c4e589db09f21a643104c1f983e1d3c44f889d137e278c61889bb071e26dc3c18c969863274c63889b31862008c00f8cb3139e1794301862f188a272a60fc38b18e226cc61888b88e1b25f44f7870d113e26fc60f89bb112a0e344f988fd138d307e61e889f137e229c1c58c71136632cc4e78893112e27cc4ef88fd138e0e4c4db8c1f0416)) (q (ReplayFast.packedGroup 6 0x16a490c93100b500164908004923f247c0024c038056300a728c7531ca13ce64498d2497cb00bc5f24be380622f8a732c03b1cc92ea64488ba897e722f45f94ee1912a3b8279bc8951dd9384e3248e129e6b231c4e54c5d8dde3172760c3cb1d813a063a88e809d5f0f2c7574d8f912a33b22e1c7551b1d03e601780f8860b0244182430381220c0a183c091060d06de04781b68373023c0dc40c3803e030a062c01f01890c06048830083ef00840fb41f9804207e207bc02f01ed08a60188228844f00c411344ff806613fa266c0230999010e04985c2803b00740214041803a01022e3c0930b8d171604985c4808b00740224f3391762e9a5fac8bd17e93aee15b8eba9e6323f47614f2f877a3292795c0991e553a1e1dc8e86981b23f46064e538136394a2f0c09b0bc1143e01d850e8a1300ec284450b8076142a286c03b0a19139e01584e6809b00d402645e38136178a2edc09b0bb5177e04d85de8bbb026c2ee40db804e036a06fc02701bd037601380dc81c3009c070431f81320c7a18ec09906390c8e04c8322864b026419241cd812e07320e9c09703a5012601a804883ab025c0ea404b806a012a0e7c097039d040e01b8102820b00dc0824109806e0422083c037020d090601c8240847700e411d410b806e042a271c02b09c5038e01380e2864302641904215805208520e8c09703a108fe01c823e848700e4121423d807208f2274c02b09d1139601584e489d700ac27542138052084a108c0290421083e014820e9d27025c7494ebd804e3af2716c5871c5910e601584389e5b07f410382a49e570ad41904f298fd21c62793c1b5073611e274bce9716893c9602381409e4722ec64e4f1d8ad2199a74bce97142e296c230845f088227441e3889d166e3c7418d89070f1222e46478b471e422cec329864f00960a0414181e104853c8645d8c729e3b3c7459d89091e4222ec6478b469e43227459f8e971686204478fc44111dd3c765a18e970882227459f881119062cda78dc1cb0dc93c6637086db0396197276dc4f91db53c5e0e284a69e2b16d42d388769e2721c42d488789e23204467f4f0f8ad220c43da4f0d808e153a785c5690b6d3ade2208ea9917623ba74bce9716463aa475b874f14b627443ab875316862d1459e831b078e241c24f8419082e01b44008cd110f13c2602381429e0f08241414f058d4223b2781c7b10cdd3c063508b389dd3082438c493982f21282496c8bb1dda207403a8939135224b477487cd0f96016a77fc29105e53bf626e871e9df71fa43da85870e2d3be60d183ea9def175c3704ef58fc61f940364ef385320fa249bc93700e93bc62ae87b49ddf0aec1524eb79d6e2d126cbc4f91b2d3bb63438eeb88222362774c8d711aa1044207868500b53b9e16e82db06e13b9622d8ee38d3e23c2770c0bb08220d3a76fc175069d3b760f183e89267016c4cb89329db71a8476cc5ed0c413b5e45e8ed18f86235a766c67516713ade52d89d1078e3adc6478b471d9a3b445a1831b093e129420c841700da0c6c59b83c711723b4c40588bb11da384434886a116762ce436b86670b1221e276ac6d710f13b4e438858d10ed3b4659b83c71d6e323c5a3889d167e204474a8ae11d9a22e43158e97164613e47088b3b0ca62a340778e8c9d9f06742524ecd966e3a5c59187830eee1e2459e8b3f168631ee27c8c7a9d630c9c0778eb09d971a5469f4ec98f9e210a762c1c909453a8e45d88d69237246c0024e979d2e0f1c5a24e9f829e0faa48ec30100b624744b84e97966e3a8c74b87851d8a3b2418d8b43168a296c45c889d0c9e2cfc74f8b3a9d933a5c76287851d46296c4e8849f094a106420b806d09ba2d1445c864f0e2e1c6c74981cf0fd207fc1f8808305493b1e059834e9d2f2d147628ea31d2a2cdc50b8a5b13a222743c688b9167e193c59d8e9706362d0c74fc8111c222d1c20d8e9f09413a5e24f84a5082a106420b8e93039e0fc40418ebb1d2e09ea762cea31d822d12761c41b11c53b063c68ebf8caa22e275ec0ad02f6038275dc1e304253ae602381389d6f2cdc44e890711fa242459f8b43168e3acc59d4eb583ca0fa2759c8111c213ac61c883749d5f011c32a81409d5b22fc33a88d49d5703bc5464ea39d463aa659f889d16893a9e1f988d69d4b0adc1f44ea39d462d0c4838b449d472cdc5a2881111fa24245a38e111675088e11186f30e653a862e986dc9d3f3a4c1f54e9d85420fa274dc4d30e2d3a6620a84a09d2f07941214e95913e2d12749c19702f2073a748c1c302ba06aa746ce8d0e613a3e2f68b389d1b22243124e8b9216176443b4e898fc61ed2743c20b19493a1626e87169d07085c0728388991b0fc41f4817d178d20063fa8c8c8fff1ffc03588009d031b9c40887329cff1d7c6a54e7d865e114c1ed4e7b975623bc73cc44515b939de0348067100539d64728e738cd6199c163817d17ce01b2738c87f1cd539be22d8e6d8d5223c2735c0ef1cd318dc3124e6795622db457f82ff088a11da732c5090b4a16cc4394e6385d60a9234bc6970d8a16543104e6180d201ac21a4e5f8b8220343ab8e5d8f86210a72dc62d1a8139661b1835f0306037272bc6ef111d2fee5fd8e5580561c6a729c58d0bb539463738cde9c9f1bbc3994e4d88860dc2725c1e904ad39260ff87189c8f) (ReplayFast.packedGroup 6 0x33246558b0ea067274452d81f31ca22c3c6658b430ebe34f47e68b40a05f0f5c8178e3191ca23841638e231cea38c43f387fb00da05f40c1866f0c2640c62d68e2ca05f239447082c707ae017452f84351a2e31ca718c8e511c20b1c7118e751c62060c0368be70cde40b60568f749c630b1c711860f0c2619242c784e500da12cc718502b901e37f2814c7690ef6409e5b4881116d94096341867f1779408e4088dfca0430e746c1501f817e355280ec6730bce33a280dc5e90bd6245a80cc5c10c7e1afa674c63b19d1405e6558aa6a02b17044078842a02729b45148bbea023087c10d8ba0a01f1c6c38b82c5041d403666885daa0172aec7f78b8aa0131a546434ff9844234527bfc8c71f5a3dfc7fc8db515e6401e44f8b8ea003227c5794ff99f5a3fe47fd88c7200240166db8b86a003231c1eb90011701400e2dc86bea00322847c74fff897207a438d4ff99ff63eb44638ff91b6e36d47fec89f15d93fee3f388e09ff33eb4463889d1b6a3fde44f8aea9feb17943104ff39fe62cec3178b289fe718b43198b229fe31dec38c4fef85fe0e6423b4fed8ed21e045964feb879222e27f4c38f17a93f9622983729fc7136425b4fc991422e027bfcfad118e3dfc7e48b789eff3dfc5c78b5515ae231c7f18fe516c53f9e22b8455177d3f961948e349fc72aec7288b1f0dd23f0e4f88a7b1f9a2e1a7bfcfad118e3dfc7e14fbd913e2b8a7bfc8c71efe3ef27f0c89f1b6a2bca7ecc89d15d53dfe2f688c71fb2231c7bf8c731fbf114c7e74fdd9a7e2ae27bfc8c71efe31ca4a5c91b129603da7bfc3290bda231c44786e71efe22745c14fb38b82148a7bfc6e9118e227c1eb84531f663dfc4e08a4b1f993f6e049808f0d893f665b889dd14ce2ac45668e5106522c547e68b6b1faf1ba44474fd596ce2d343498b5a94c7298c008800d001e2622002c4cd000a260a7e9cfad11e13f466da8fcf913e2afa7e6c8e111ca10bc5d74fcb913e2b824a6c94d12753f266da8fc7913e2ba27e2c89f15453f0e44f8db515c53f0644f8ae69f7f06dc490895a9f7b36d47ddc89f15c93ee633f8fb7899617f27dac957036d3ece7d88e789ca30fd47284fb1918e231457e4faf918e39e27d6cfab16b21a845a54fab8d2a1a645a44fa996de19d45b14fa78b4e16c42a74fa588860fe423b4fa3954e1d7c58e4fa1854232327cfc5370a7a21ca7cec0d908520d827cdc0ef0c4d3e6657687c515d13e5e0ce81ce9f2b20040368f9389c21c727c8c2eb05de079a7c7caf11b6a2c227c6cb791a162e1a7c5c2a11dea1eda7c4cef50f693e1e04385ad0f7a28ec1514f85918222f45824f838b6216b425b4f81834e04227bfcb051b6a2bb27bec5a70bc13dee31b8bd29ee316c42874d158dde345273cce791ee13de6222845315b939e64788db51cf13dde6da8aef1a7e2bb27bac1a302c13dce03d80770d69335e7198cd69ee32bd465a8ada9edf27644cd8f6d8dd21c0a7abcf57170a1f145bb4e55805239527b5c5b510763da604186b48d6700a401383628d631acc04286b09ecf020403e86b49ecb214442d87b49ec7069c0824f6196de2a7431f8b329ebf136c2a44bef97de2daa7aec75f16f13d6e04a804c9eb33d64551839515013d661cf839315093d5e3e187cf16e93d564f88a7b00d93d4e26c856b0c261ed451d866f0fd22e427a8cae91e762afa7a7ca9101de2b92515cf4d1456235446b83ff159a19d45654f4d917e230457e4f4b863e0b047a4c2b50f6d3d1e25984d51e813cae0098f2a9e8b2dbc5aa863515393d0e03481608c3f187c1ba4f418f6a28ec4044f3f8e3a28de0f18a369e7b2a0c1db8abe9e7707cc6054f3995d20edc54a4f2b81a23aee1b18361058608426d5c56b0ac613943054a2b945636ac57e4e5186520e646b74ccd88860e4c23b4c4f8ad612da51dc7b505761ef251bc2b7041d28ce197844307262f52517cb9b09c215b43da4a2b95fe19d457e4a278c6a2f4a0f8c1f11809288e44b8e50943f18b479c4a1392063332507c62f1ab500664f68018941727545094a0793a2283a501c9c9141527fe4e08a0693eb27d450149fd93ba27fa4fcc9f113f927664f489f8935327344d449a7937a269a4d2c9b51349267e4f2899e933727844cd49979372265a4c8c9c5132126264ec89889437117c627497f936225fa01ac0250069285e0148eba81130b7c795404d804a0132024c0250091012e012804a803b023400e4041811a0102022c08d00890076016801c808300b40204045805a0112008c0110111003e0078088801b0034044401994660062509ca1b0031283e50b80189417283c00c4a07940e0062501ca3b003127fe511801893fb28dc00c49f9945e00624d4ca130031269e5018018934b27f400c499f945600624cdca270031265e4ff80189323282c00c4989943e00624bfc9f9003101fe03f801880fb01f400c403b8076006201cc039003100d601a80188103020400c4037806e006202dc97f00b500164bf8004925325fc4944075932e01d24c3c997131124c64cf89309243267c490496b933e266a48fc9a5123d25a64d2899092c326944b0494d934a25324a2c9a51289258e4d4898692bf26a44b549499352257a4a1c9a9128524fe4d38968927b269c4b14935934e252203ac93f00e924c649e807480b724d402d492f925e))) (q (q (ReplayFast.packedGroup 6 0x2e4445d80a52122427e82188f0a13b003c4cb5091917642441c7909911e1426e00789f8a1331a647de894ca123198416bc8f100031a644e98a5d1b1e1a7c1ff904d0d0a3cdc19482d7124200044aa814907b5423e53c88f113de28d416b4a15942a29644e789479e6e23c416bc69d0d3e363c342904d177a0b5c5cf40a588a60294129caa3113e2aea052d07f172222ec0528253128e114c1ce90950716227c542864d1f7a22e444e8aeb0d32114c1ce8a850c9a115422b83ff11ae1efc30588ed149226fc405892d10222bb457787b517361dec3c3856309c93efe3e78c049ea72ef47df8b9e928f114c7e54253972222ec83f894704a5256640b8b80928f18ac5a2845315e2253453c8a3513de115422b83ff1b1e3cdc46b868516aa18cc5998c2116f21f6c5de8b9f128732247e44253972222ec83f80a504a322ec4a6844508aa115c19483ff1b1e3cdc46b8685073a2a7453c8a3513de2d14128864b1666094c4a18bbd211e1a5e0f7835284a725645cf81b70b761b12128c39d14f228d44f78b5504a207cc3ed8353177a24844ac8b9f128e06dc06185f10d2d09465a28a79146a27bc5bc9093184202cc3058b3306a612e412981ef04a22ef429285bb173d24fe5a28a7b13e22de48498f5301aa032c30587b713f2138414b806c814b13bc22980a5051f227c52440a588a61984052909507fe0ca4770904d1c42309422a84571b1e1a1405083dd184a3b84342892b126e1a7449f81eb21220a3a052c6610149425e3268a8e9f7f1a747ef85990d0a3efc36240a587fe38840f58329069e4134612845508ae363c79b88d70d0a02844958921127e251c06180a5111e0f743d0828ea12b227c50244ef86520ffc6c78f370d0a0d3c05984ef0c56424e3078b44a12324b447644ef94f20ca4612904d1242251c1ff834f01662ef479d845508ae2d1451a8b79173e1a7430984b909be2ccc2dd908f016a00fc84684ef0a3d423e06180a5013e188c5aa508d9c424134845c1eb1765422626c860a81430ca4826834f124202844aa8148a10f0624360507f972222ec83f9033210e23c419483ff031f063c1ed5087a10e0b5e477832907fe0b5c1ec508796de2ac451089db14ca420c1c78fc0a10b02e41a950838c0e24dc6c786890d164134495508181820d4a2f5c5eb0172180283fcb9108a640fc8198fc0a0fb1a9c644507b8fb61f645d95079913e2a1281fcb6f20671a046c74fdf8d3a40fa25fc937097e2e7a5c8cb911fbd40b647088e5205a39ca7efcacd15ae3f7c4639032a0ef1a64564507595aa2044568503398e62b2225fc92b097e246a5f7c6ed0dd6246a5c8cb9116e2231c5589033162a11141fa839916de39447108b6703d223bc81487190fce1fc444e8bef16d941ce40b8b6aa067299c4ee8cc916ce07cc66588e11f9a2db43df8b6b0ebe370a5c8cb91206541c62229060a0df409467485e98bd217ac48d506d83ca0a8a819d033171d3dfe4638c729b17114c8004b9197223dfc4638d8aa0c30fd47934d8b9b16418455d50678d323532830d0611b160e6458f906711da29ec4f88cc5199623845c58baf101e2e1a833ca7b13e21a4473950619b1641848338abaa0d70234048825aa0cf41a4220845708a6115453d89f120ce41b4476906b1026332c5c5506ba0ce29e451a893720d62bc2836caf114f228d434e893720d729e44f78329207a4134710835112560fcc05f8573153a0ebc250849f038a3d5416088e0a0d331cc5aa506783e641964f88a7b19922de225fc5e9097e17f2830cd8b20c2253634c8b5481f30dcc773894d01f14186478904f888a2c7a81fc5990d7d362e81f904f071e0e648318d8b0d32297c8289067209341244704d8ba0c240fc832838f20ce23848248d8aa0cf0e3c0f99050a0cb0e3c47088ed0d32297c82881f320931efc66290490e0a1ba482a8baf1ff9418e44f8adca0c3345c478505b835a1b02827d04f207e415c0f9905b1b16238282dc1f307ae4174348906120b62382830c05d00be10d4472505ba0b639ca82fc811163141761eb9059913e39e26c5d05b20b229ac6c587e714ee203c539505b93c21f9c3f889e9101e27b282cccc51992332c5d78b77101e2dd2827d04f20af38841f988e4a0ab227c4e0505387920ec4542504fa07e07cc4778dfd209e345c828c89f208d413e44f8e7aa09b0fec0f78e20a0931d7c3aa90491996412e44e89e4a09322745bf504795d2270466450458bd21bd4447503fa07e410e34c8aaca0830a5c3db503f91da405c4dc8a4319962ae44078fcd156d40f619483fd205f03041a74b91918e3dfc8178b91171d40ee0ce84a2a0730044006803892a7254c4af828f07ba02840a44fdd8fbe376a73ac7eb0e39376e3b3871897232d147118fdd17220e6453d8b1f1f8633246658b79171607cc7ae8d3c97233f7447288e1058e0fcc71183d71bb61a4473a866b0cce018403d8b912072184c53587e71c59376e7ee88e507e6238471188f1088a2c7c81c903b19921f9c3f88ddb14e540ee7118a6b1f9a332c5ba8d3f16ed40e60f98e20a06f34fc5c5502d885e309c5f3858f0cde40b43094fdd9c46290c739869111e211145538fcd19963f7455b502f9efe40bc7f090358d322d5a819cb571e6a4002817d02f155640cc34c8b369ce7239473988e0a067274452d9033167a) (ReplayFast.packedGroup 6 0x1b7c37285a70bb9402e31b90e69fc32e440528fe1205a402a69ec1f31a7940b648488c711e236d468b90551f99402e463900aa04324247fd4e55918e36d45744cc591da34fc4088b7c9427242432790f50f0239546628a12a017227c7bb4b9197222aea7e8cd3f156d2e4680590211fa22e2c5c780a507ae2e445998763205a2d52832cb9f128e43aa816ca7b13e21a443508b6320ca40b478c85b91f9a2e1c40787c11085441e0498091108d4416463845521d530ce3fd8c32a0d741ac0f98a68a207072c1d784a0a203025c04d86e093d3304c4f48cc89f1f05fc3724b91918e0f5c4768b911f1d304e60987e7005200ac38e50ff804e00ac30a89d0a1eb025c04d86e4a09f13842ee5021a042413c5c750219fa20ca405283d721ea2e3c8108b549a571bbc695502194f627c434886a116c640b48328b4503e643fc3289020a1ff07cc36f81cb2043408454e50fd806600bc31250fb926e249400e50f984b6095c1668304a1eb3f445c590f5171d420602d898e87fb0ca41fe9080a1ef132c3e88d669827304c2178a12a1eb231c476880f1f853f460528fd1201519de33b85fca0172c7c222900aa1db43bc8798b1f088a43b2879c8c719562c72878c6470cce1b742b485630bb943be1cc8b1ea09f2e2c82788c711de202c4078811163e2e1c5c08e5121a62de2876c3f51ad943a63df88e6a1af02fc30150778c863082805cb1f07ea402a7e8c903171d02960528001159a435c7e89077120e436a873c4f90e62222431050dd873e42aa7e8d0dd0002231c5228a0113762b3456a8fd10d3e1a7487490e721d7205447750e98d3a1a7c4638a45140226ec22a90e7926e438c872892b0d0a1f5446a50e58d0e100c46c4fd180023f4486b50e3880243863eb88d69fa3231c7e8410f9a9a043c69b50df90163aa286ec001159a029456c90d711fa41dc86dd0c7158543661cf81b508f5435e0008ad6a1ab1bcc10d8732a1a71f9c3b590bd0f6d434625990cf8b0e1392866d0b30c2537fe2228dfe9ccf1dac64046bd87fe0ca435e45bf89f214722c0c5bf0b02210a278c5e70bf90b5e2788c5282eb06cc0ba86c084a302cc3094001814a09440008ab105ae2dc47338907162a231c1cc83ff11ae1efc7288c0b16ce07a47f84e678002029412882d716e2231c5b68e6711de203c5b5880b07fe231c46b87bf0f9e2d9c3db90292179427e6c786638652198c1ed508587fe0ca48644f3783e642145f74e6784a200042298fc085af2ac41eb88fd11f22c541fa83991ccd000600088c705ae427a50ac5870cdd0b5e128800108a63f12000cf3704a2000416b9033118e3f2c1c78a14a1971c6438e878109c543261ce8ce485af114c6c786811f95000679b8251118e000485a86950d321a5c16b83991621314e2f786208d7b0d3c35dc0b30c1d00061288f37014a433434a8907118e1aec35e8c53212e0e3c0005097918e432c4774c538d322d4a35ec699212e28646c786990d0e297434e90c9128d1aee34a88c7073a00046c78453073a1a7434286bb0d7a314c14790952152251a866c251014a231c6da88ed120e410c865c81121894326342860f13a602cc1fd8bbca18b22747fb5043918e36d481ac89f15dd3cde12880a51e6e2af482188fd218e2a9a79bc251014a3cdc8628b21206a431e2228c1ea18b40d44838b8d118e36d44768af3102222845c14f3791fa23e479b50b5918e417279bd0b51e6e1a64861cfef16213cde46383d711e223b473c84451e6d42d64638b1d088a31cc5a94fe1918e3f82854c39d19ee41345de4fef888a0fd47f7508f8b4a177a34bc89f1ef10fee19483fb0d2d40fe3248c209e6f20444508b18929b16ac2b74943a16a199a128d0a904a240fc5a244ef8fbe1c5a128d0a91b1e2aec85484ef071e2dbc4a688c711e22bc41ff86850d0e2d54128862b0c662ccc6108b7914f228d44f788c711ae1f6c5de8943128d09468548abb09de2dbc463894d11e217cc12844ef96de13bc8198b4489df2dbc55d88c71e6e17cc46384ef211d430638e90bf946e1eea85eca370e3142ee3b387f10e3142e65c386e916f142de31985c11af605c436250b5834619ba0dbc1b71262256a859c17b015a036a76fc3291dbd42a68548b6ea1631f9c4734edf87fa3b7a854c8c707ae42a44a68f8ea15f1f9c38e4cf786520ff467b50ad84961cda854c0a5129a231c47688f1088a2e3c58f890117162e464088fc8928f115c22a8b9e814b02945c888bb128e42a20f8c7db03e13f961978fe4a15711148514947928e3f42854c0a515ad429e3258c20a14b16142ed50a387f237fa7ddca47001a004400789a6928f41dc56640a5814a2e448528947071e428c4a3838f014a2e4485381491f75429e5c880a5214d3b363408ecca14f3ea46c74947814a2e444a390a5956205245574947814a2e444a390a511763f4a4ebc6791b1d251e0528b911176429c0a48a61143a275c4a350a7a14e05248544fb59fb63f7c360893702da3ed2854c4531f75429e0a48b62831b1d3c38c41498cea363a053c18d014e05222ddc5bb09ea147a83fc6e70eaa1c22052d07f0cc22e4445d80a515624294853838f2145429e53289db02d70ca41ff8d8f11ae160c826909102d60f6a852c45321472b9c44f8b6ea1430ca41ff8d8f11ae160c8268ee121231a344908992814b)) (q (ReplayFast.packedGroup 6 0x72c0a1469787f60ffc19490c90d2d328e3518c88993f11142298441031e02946518b1f1216327a651cca3210a0fea651c3fb031e02946518d8b1a462a743238b449b17111458f84530882242c64f8cf796aa0e7467b8d8f07fe302c0f488c711ae413453c8a3513de231c3df85831bb63f9c83e8b80994711146518b1e9a470e7479d8b789947063c052890b08a6110434b8c9f95e2440c54e4c258c6e2d5234bc39d07f60ffc194834f0166424a1fdc18f014a0fec34b8d8a972318f46604697888a0ca40f583f30d2e30943298b9121922a225c8c65307e6241468b8b91219226d25c8c42f120a319c470469788a62e4487f8697120a43d46654c258d2e241487a8453113e27046654b918c8a3f2a4ebcb1f14f627c4665499d89c236f24b4c6a311d9094625c825092a71a845a6404d83960ebc25282bf087a060c37281430bb201324a0c5d70dc924fe3f8866391fe2382320c31909450fee222818f13e229ec5c78ccb163d0f6e05580da84a70c6443a41eb91fe23920c7c94101422ae40c788c7157623bc405880f10222adc55a83ff118e235c3df87cf15661edc3b490bc831f114c12940a1928202940f5864107f6198c050416b9e6e2e7a050c0a1071e425a050c93f02d6363c34588c7193e1a241ff86790652063c05083da831f231c0c7416b993e05ac49fc93f113a29b249fc7590fbb2044883416b8d7205aa331c3fb0c820ffc19486b90cc6194c32289530fba0e7454689fb136625a449f47dd86520ffc4a98c250fba25a41ff8329219227ec49f49698d4e432454747dd86520ffc4a988c7151a2cdc35090a08cc719041fd866308a60a3c84a8ca3127e1a9c7de46638c82198c229839d20f21a444b486968cc719041fd8453051e425465183ff118e1ae46c788d721c61f5476f90910d463f9a1fdc641146227ac53a83fb0cc6194c3228a9b16860e743ee466394ea27ac51886910cc61f741cc839d163a2a6c4b4c909202d1f761ff88c71b1e235c344868b209a24cc4ce89691e761f724b4c8c7065241141a780b92119198e331838f2069198e35c8a7513d605ae1ff88c71b1e198c0b54953947a432452c4641918e23c48218453118e321c86243fb88a640d20f5c941014a07ac5c589ef146a29e432083fb12a60e7454e864716aa2d1435486a7118e363c871868b0d1225a21fdc3fb13ad254e1fd89528d7b1aa45aa43fb94f228d44f78b9107f60e7454e864716aa2d14353893e87f729e451a89ef118e1af41fd893e8d7b29e44f786b9168a191c8508a9c8c83190435e8b918d422d5235ecb8b0d222d5435486a716c643bc53c8a3513de0ffc4638d8f11ae438c3ea87cf0f862de45c386bd0d1625a65de90468c8319044b489d787fe231c84f49699716254e53c8a3513de0ffc46383290d7205ac0c788c7220a420a320cb8b14f228d44f783ff118e363c46b90e30f9e1f0c5c3895316f2111458f8a79146a27bc34886bd07f619024a9cb630d46254a35ecb45212619ac61090b3039643c21fdc6a716a907ae4a088c7014a43b41fd8b8b11e229e451a89ef03d60e7454e864712d107ae46381eb189629e451a88c7128e29e44f783ff0c8e1af21fdc3fb16a91af654e90a90faa235a1fdc0a512822e2c46386bd073a2a740e588f114f228d44f783fb12d32d1446388ed102624fe4638d8f21c6190634586891fcd0fee35e839d153a29e451a8a7b13de0e2c1ff88c706521ae41eb85f3127e2d8c2f6845508ae231c4768813127625a41fd80b3028604f402680e50a22190431143fb87f6363c4a9c67b0cfa3f9a49fc5f3073a2a7430780b301aa182c1a981f316f213847aa8b7911da34fc4058b870fd624fa35ec8c70d7a23c40f5c1eb13ae2d120f5ca3514f2231c47688131a7e115422b8c0b03d6413419483ff069e251c5a2903d12a5250605283d71722250455e8a4313722ae447d8fd10d22412431586530c8a193c5408aab155a2aa405f85e50d422abc8808cc91a462aca824c69111f60f5c82488fb1372290c4638fcd113e2adc551880f1755405e0e586de9fa32ae44638fd1202d41461cd8ce49fa323ec4dc8a431f9a3f427f0c5e5155525065c880a51fc22504884869107ae23ec82b90510c9e440483290c2a20323844728e61058e10d40be81810cda1b84873c5a30bb942d672b8b1aa0cb1a847f78b12a0af0ca458e83f520a2194c3228a9b21922d0a828c8fb0d220f5c824c6df11c223940c08cdb858e10d24a0c94119b62e32823c8c720c9336e463889f113a2bcc5c18cbf88a631824a0c329216a250432986450c9e411c65f9049169a2a3c66d8b36a093411c4a0864f0c8a194c31589090d224404828839d071e2a540f99048a0a3415c1948c25118e34f45128a69152a2cf48738b2aa08f242482883690d22440482350518df22424348910120a12506484889f2216443c1c78909113e442c88646ab92821aaa887d0f513822ba47e6875f1a7a2bb2886d0f50d2244346fe880f20af443c0f99056a21f27847e68b74a21b43d44e088e111ca1b6c2c68c26a217242444f90f5208f1be44f4880f1bfa411a85ac90913da29dc7e68b85118e227c5778453113a2dfc40b88ee9fc32e447f090b4a2132e347f78b20a1cf00fc2f280bf073a0ca44478603022e0d4467b904d098a12bc074908aa0ab12d42d58508a05b) (q (ReplayFast.packedGroup 6 0xa444e871b13aa267c3c189971357088475847778d3236ea032c009000e002c01489b113e23cbc4d388951176270423989ab021a26bc4ee868113aa179434c8ee518e611647da860080370024003800b005226c44f88f2f134e22ec4e08777136a0f2403289cd003626e48af80191c0e1a044ee89af8ca6362a00dc4c9064e26bc4d5801b071e07cc3b08c0706aa359c37686eb018202e483d40658792002c00480070caa362c4f2801900ca13fc8a149e5920e1e1c45c477793820024003800b005226c44f88f2f134e27b44f2877722ce265a3bbc391064e009401483c70eee09fc10b8d0113a945ee44a88d693db13fc4f6916713720f1c8afc78922bd459e05f88951811458e40e8936a2bb1664021515188b60dcc0c988f0a1c3103c870512988b603ac1b95021a2c627724d8c9b1203b002c004800713f126c60038009001644a44fa89c122fa269c4d8839122cd271644d901c936327040038009001644a44fa89b122fa269c4e288c7065e26d44ea915d0bda19344e8889b231126c64e080070012002c89489f522fa269c47e89c5118e0cbc4d889891c62274444d9021072226d44ea915d0bca4622810c0070012002c89489f511fa270481089dd1362262471889d122fa269c4e2917b22a202fc4da89d50caa46144e651898056002c004800700522274455871b133e35944f051858d32002c0048007113a283c4cf517b8012001c00589c122ba26948b3ca0b138a34762298d1ca2bb009c01280070792050c09f81bf021545460048007001645f44d3889b065e45448a0c8fd11c940864e288c7065e45040048007001645f44d390ff1136223c0048007001645744ec902113c21b9c825515d8dde412a6c5c3c91b15450687f800b0012001c2f28a0aa1ff002c0048007140e191487f5129938a27048c2912922f626f2899c68911a944a60058009000e27e48c48453065e002c00480072252194c8ae89d4a25324248c48453065e44cc0058009000e0f244d29189065e44a2899c3ff0056009c0058009000e22e48a0913322cd450644a83390016002400391410031362e01380251b154626013802507160e444da89f1230f194c6c55185938a002c004800713ba45ec4d391631b1d45ee0058009000e45ec4fc44ad895a155a8c1c4850dbd421e34d9086a30303d43114921924225ec2094d3d8ebe34f27aac0bf1ea945ee013802922f545fe20d83e8a2fb009c014842b06c945ee1de8362a2f310541f4517785ca0c7a8bac8c708ae3b8a8b9c47b02de11da8b8c5790af635020b8d16f08f205c40b68d36a2df05dc0b98d3698971a9c625516d84660c3c17950e783961b7c370865121cd45ae48188e4a2d308c42328388a25f00ac014912ea2cf18445035165853e1eda8b1c00b0012001c3408e239c46281a6e5c8c71b95457e012802922bd45860d481a307d9457e18d8282a2bb2f5c4d2515b872e39128acc7772046267a8abc44307e60e4c6b6515585fe43628a9c6eb0dda245a1aac1f306a945461f9834ea29f22ec6d2514d85fe452e4088844a29310241a74d6f881235ba8a3c6e111621b72899c77b226627828a0d141031d451617f8ccca2871dd44f251418f061ddc4f084ff133d44fe05f913d91360d3a89dc4f91b31423e2f28d5080cb00ac01280650a9a423c2a846c7836a1b1a89cc753226f1b9c65451358d0230da899c00b0012001c3c48d71132d44c626584c3176544be3df87cf0e3a27826ddc62d1b7544b62d6866ea2570e545eb512997ae2752893c19d03a1449634c8faea2471f6c20588dc9b8707d46e151218fd61fa4036511f81ae0d8288ec06900ce201a88dc7870aa1446627c8e6aa22f13ec27e8ba0a22b10c4219806ca22713e4888c75b0e69443e27c8e70a21b38c4472910b91c2108c212858f00d944260ab866ea1af179431890d6a20717642a751018962143a878c5d90dc943b6204834ca1870aec1f750bd87d60fc415c843ea1430fac15c83f0a13f065c36e509787d60fbc1748eeea12b082c38c4f6d8ebe3db269ec8991a79424e1b98c9f088e24da846c705210b222c1a64dab8c1e42cc6d5866ea107238447282c720ae01b42c686db0dca123c832c19d0399415e0c1860ea093082c3f587e906be0d8c0c1806ca08f23045e08afea087299c007800d13f940f6376832b111d3f46448840f0fb6235a27fc6e70ea2204427f8730930b00cc82144ff91762044476859f207a00cc4778fd1032a1d4437387cf1122441c42189371246262c4c287030b3e12ac2bc84ff0d32010a821cbbd1a4540f640887510dce1f3c44888430a261c0a7e8c2d91d013d5644d83ff069d3cde1dd8ca49a47167c67bc195173d327e1b982d906e9300605a832d069d2eee7ce8c0088ab1e14023854c87f71bbc5dd416b8e221c4c2c8404d87f60ffc467845508a6115c220818f065202941eb8c9f086e242c0268cf713de27c453d8a3514f22bc45bc81f31a462a74328864703960ebc7ad8b33168a12942648761057e0c4c21e8183027203fc07e86970b2605ac3844cf787ae233c21b890b08a611044f88a7b15e233dc54e86510c8e072c1d78f5b168a129415f8313087a060c09c80ff01fa363c33c8b630d2e17443568f188d2f003c0088036809b063c05283d707f6233c64f8437121643d422984410d2e2bc40268a9c9b17) (ReplayFast.packedGroup 6 0x1c6438d81830b1e47ee163806c97931eb41628bc9191947de8fb86670cd615a40ae91db23f30a7c1f482f10f6d47de8fb829f23f219942b483eb0352476a8fcc7b50cde16d40ae91daa3ef0fbc33287baa3eb0b3c87551f391aa23643ea8403125547c61e083c3009147be32c80490a9547b61788471010a20e28f5c63719cd47a63e08cdea3cf2394470842518cd47965d7843311c9478e309871506c947868428708a3bf176432186da83e322440f851dd920e477425081bb00d947764838319093d476e525800f001a00444ff51d98bb2242c37251d781a203640b1512da25a19aa8eac62d239d474e51f800f002200344d24d65864e22646b251d1864e0e341b851cf83661a0c36051cd8306036a842c87d2109472e722837106e608840778a96a3372a845688abf158628cc5604e45969e391457d510d85fa2efa629c4ab18a5001e003910ca217001c8854bbb800e2eea88ac00722291a5e00386969867001c6195121800e4482824c0072091420e00390829ce7001c7395039800e40e27cac0071f293f360038fcc9f17001c7c54fa1800e3e8203fc00700fd3d9e0038f669f13001c7c4407d800e01f201bc007006d020600380808073001c01c403b800e00ea400c007100132360038c8c9deb001c77a4e59800e3962633c00718cd33260038cc8984f001c6134ccb800e332a5f8c00717e12ff60038bfc979b001c5e6406d800e01b25e3c007178d2ebe0038bae9797001c5e5506f817e06d48d4919b023641bc4938044a39313e46f451c78b1e1392714c5ed1c5144ee3ab913a9e0b231478251c58c9604ea479c8c50d2a23ca8e1c5870ad9470615f8320a37f05f40b051bd856e0a8a8ddcc8b11fa27e28acc17f094533de2cb8cf6a1b343644fc514186c20d941e08210a1b3001c01c889f13fe25fc5d784330fc200643f787e700fa01fc01a914108de280c190844921b20d841af817b0422311c140915913214366219801907860f044d2899705fe239447d90d913f94506219914113f146e62438c46a357001c8d551b783ba08a28dac6a9089a23d28d9c6990d7d46c60e686e0a35f209c3a651ad8c4a167c31151ab92063f328b7c5e50c0607cc8d484c306a20d2c445832d22de1c1448f82b3125d46a60f6832b06a1469e1d68388a34b02fc1aa51a38c9e27928d0c789117132b64199164919b2334656519f833e04128cec84f0dc10d563b08354a33710140fa834a84970464125847a9c871d5427c8e429ca32264728519989fe00628a1c23d05de450a8c8c4a1093a21a4486504b8bda412a1aac1f306aa222c603512f897a1bac384504b8d42188a810c5d110dd04560da81149c7f16642e34e27924a010261fc44d177d2ece4628c3e93e317b47134007800e227c4f849e18d0235024e8c6811bed27262f28624938316d43da41898312062c47849bd87fe235a25dc7f10e39077e17f8759108900a63df8f32804f065422e401b874e0d8a004c2d90011002e0ef81d9069900261668476800f002c0048007003627e2012c4bb1765006e00d8027005200944de86b3915e0d8a031c5e52231006e0038009001600944de89c10d660cbc4c889e113ea220444380270052006c1b2902119dd006e0038009001600944de89c10d660cbc4c889e113ea2204443802700520d941f9801b003244bc46b401b804a26f4013802906ca0fcc4e080070012002c359832f132227844fa8881110e236401289bd004e00a41b1801b13922704003800900161acc197899113c227d44438e3f13a219e44c489f107862414031901d8d2232d2031c00b000e00244e0832f1322006c03186df039a36b60ae866a93c3009c01489af88420d92359c6b31382006c22489c88d6726bc01289bd07161aca4eec8930cf236b24d7c9c106e226bc4f849b58bce19e430049af804a26f44e0802700160024003802906c60f048258996804b00944e0801b139211248c8402580362774031901d004e26bc4da802513820c9c4e4838d08920dcc07289e102714076457901ca32f13e4110919590221cda8c9c2ff0b82211a8c8c9c113ba26bc4da8327003627241c68063004e00941b980e513c204ea8c7c40503de0d328c6c405069a462e1578476a3130fcc1f549e1835a07440cd8197003627244e0838d00160024003847919e60fcc4f05185918a1a5465a517d864e0e346865167853e0fc28afc59f0e61450e17387b6a1ff2594114508b85e211ba83dc6791bed277680e801b13922704224800b0012001c4d789b50ca627741e58997064e0e341b8904b8442412a817c40908ed111e193838d088e03d41b94fb583de422a711c89b080e40ba6c5c6a709ea1882679c38d088633ca4f6c80f1be527861f5899093bb009c0128007027e050c4eac19902152736261891e935f001c0058009135e27e2355c8f10c0e1aaa4dcc409112a33924d7c00b0012001c4d78a0a93630bac1f849af935e27740058009000e388c4e080ef0c6a006c4e481b5071a02fc08a49af93820c9c00d89c9071a43fc44d80bf069e006c4e4800b0012001c1f9840913ea23ec472401b8016002400389b113e2006c4fa806588364502015c0bf06a9006e00480070016388c4f8801b0c562754316863113ba362c4da401b8012001c0058029136227c479789a71382006c4f08065134a00ac0058009000e))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc53385c11c1a294c1e4921aa4b7078c10852598c96183a92bc0b306cd48b615087b6a42702bc3354d1b8886346a80fc3bf0c96035c78442cf88f211f416783029f6703bc70dc32706e9017602e866a9bdb1bb40ec870480bf017c53d4a478776447a02fc05f14a6291c44888991c3629fa523c89d148d360664e84a49a2f3ecc53b4a479b02295c68b8a5b035e299c5378a5f0d3218cc27c8a470c9a28fc44f8f9b1495291e6c086f900be294c68b8a5b1bda297c0d7807b00ee1ad43738099012e01e4030889f1496182c27284b30cce298c46285ed1aca223c523832f077a293c20a84a69c27005406d4ded80be294c47e89072425360668b8a5b113a29bc7098a771022227c5258a6f0c9236046f64d179a52225c02f8a5300f201dc03d925714fe30347dd8d1707160ec41e383c9203d345e02f8a5324ae29fc47e8d17245a026404b84a70836293c46388ee9a3f129c20d8d1ea4af48b444b805f14a601e403b807b09fe29dc483925707160ef41d883c707923eec80fca4b148628fc193901ea4af22ec04c80971e3e1292916c05f14a6026c04c880b102229dc483887510ee1efc3c3922ca0cf249c00e405f80be29ea6f3c6e70e65017e44f805e9abf08540f34d3b8c5a419a4fbc1e1042126b644c80a492ff1f4c49540eb8dce1d545f5405f80be292c22481af24ae299a045c81114ee23e46af405f9bce017c4088a771abe23e453d405f949649645218393089206bc239809b013229fc45d805f12fe1f3c53b8de510e621d43a7891111621dbc459878714de295c37382211a762084411844913ee025c04a808b135a32c41bb873506620ccc07284f30282247c51f80eb127534ee3b78d3b14dd25fe02f8a7f117649645218a4b089211cc4bf8a731ac629dc47781af01360264405881710e621d4537876f1221358e4078e7e92ff01dc03c807b035e299c5258a7f230a298c02f88bb24b2290c4bf8a771cfe202c6b187b70ad6017465a86910cd525fe0d78a4b14fe017c45d844908e6026c04c8de510e621d4452891080bf29fc37c805f00c220244038a7b149649643df8f33148e06bc53384491176379403b807900f622448c28a6308e611bc37c809b013201844bf88770ede1e1c5378a571446296c92d84e524c722ac305497f80ee01e403d81af14ce1efc8c28a63117625fc46b83f307f23a74527497fa4b622a44bf525b835e15ac7b9866692ff06bc533897f1e563aec52d80b3143e297a92cca4b0132025403c925914ee29ec3c4925b148e0f041409261113a090a92dc44924b5498604c809505060784140525f85060a040f0821280bb01dc02e925f00260a840b0525f80f2017c4bf815f054549763f088e0a4b7297c04c8095071a0c9c8e88bd7042e28fc1e58280a4b3292c22481af14ce48fc92bcc8314bd48fe4088de794de355e44e8a7a835f025c04d81af14b629ec32286dd0d2248fc53f88bb1aae23b26f0c409064e0d3a6abcd571bce378292ac2db173d37866f0847314ee355c91f88111a52243a6f0cde11aad3d1e26c8f469d1b13e47465253854635ae41d87b69ab3004c0b041af835e35646b550f591e2377e0c886229ad735ac5298ddf21e94946449840d249f1a2c46c44c591261a2426285fc9ad729ec0d7923f14fe17cc04d80970ca61b743488d6b0786486e44f921aa42f22ec4784d6b917644341db8d6aa21b025c04a805d0286050405580e0a1270be48864d9f912635026acc65314f506be53d81af14be179451f86310136025c6ac86e0835f297c2f28a3f0c6248fc53f85f300f201dc02e807b1b3e1a2c33c868914c6485c53d8909120a294c53b8d4f149611bc1258a47035e0fcc1fc8a4f07d6057c06e893391520d820d7c449072a03bc1bb847717a618948d688ef00120bf440881ae84970e54193923c835f022c4fb89ad1256424c198893312ce2ef44c28b9f06ee06bc1258228a49b205422c8ea8a49702fc1a5524781da1aa43115227840a0d9290bd23f117629fa6cfd23f14fe22ec6cf8de714ed367e6cf8a57242e29ec3c0877514d6489c537521794be179451f86310136025453d864f242e303c2a74d9f80ee01e403d924714c6297c91f8a7f112617cc2888e0714f629ac6cf924b11a931be3b1803f073e31ba925c0610f7e1f0c539871709c615ac3338d6318d1367e4588769242e367a923d23f14fe297c35088bf248e29ea924c4b90e2d491e4828a77190e34a2922c8c107f2235a921c0dd06c9165e2cb85a1108549064078dcaa47f355c47d8a7aa47b11245eb523b8ad6199a6abca7b21ea191452d8a5f0bca194c51f864f0136025c370869114ae355c52f523992ae06e291bc15f07dd48d609880e2a46742042e25231931a1712701c7c31c0534e64498d38a45f1efc511522d9446295a915c2170e6948a63e7870299af224466b522791f613fc53f51e9912e1d748f45225889223d2911c6811c1d48860af866ea43f1a445e9521d9d6a08ea90dc097012a01dc90cc143028202ac08552178136025c34886990dba299a90ac54f22021542909ca7f09fe29da908c07512ce089a907c45f241a05ec5d6520d874a0d82905c31b10e148262178baea40f10841f452058f821e8a30fc88d0c3d433e5cd90cea4070a843dd51fb86c60d7c0c191faa4030d7c8ffc41d083e01b28fec36306be) (ReplayFast.packedGroup 6 0x18b43a884f90992375a8d4c4390ccd045605f839b0229074e0e881d302fe011c09f519f830610fa8c7c5e51ac945a65e98a9ea24b1b9c69951238c5a356a88bc5c3157938661c68e18a21b193c3c68546a1ef0e445eb50e580ba003c008800d13e9438e28790e18a9a153c2c584e8a1af0b8c14050c9808e0a0a846c047050141b6177807780ba01da026c3390099028612280a09edb1f047b6503d88e64492000c339000140e61ca923c99af1e6c66b5013872238626a7c7511a9d31ae3e48c6a906f01740bd806c906b20d404388369ea722ec7a9404d848a0132808c75d19fd3efe3e788449c0722f47014faf912248a27c3c033222d043e318810e831f0ce40c74f77918636da7b9c031202139f64638f769c8718c47214e7b86523d52704c8992119375644d90d6836f023c0db4dd193c6404a6e7c3d71f5d370e4638e7a9b6b1ba490249b9873626e26c1c89521c1353e4488fbe9a470e648c74d21913240f268fc8c121c933de4489122933b1fcc4ce4ce98ebe43da651c8c121c531ae44c8dc2982b226c67445bb8c6616ea53fc89b219129ee2da8f8683e31d540f84a77912237e2537c6e923d129ae40b8df2936b224c4da4a67913246a252fc09319ed296e4628ca294af00cc69145eb913617aa529c8c71b69293e4638e7c94970eb48b44a4385ce41b251fc1e3237906be2a685a50aa1026602e800f001a00444cf40978f9e491204ac05d001e00340088a02811702bc8cf407b819602c203cc05d18d501de007903880bf2d1c69d8b5680bb017452b805f14d601dc3c08a7a80ef29ec44f8a7b1496382453f80990116017452b805f14d630546e88a77012a07a438c8077147e195488683cb14860bfc44e8a6f0eb2373a03bc05f14d6292c04a81e90e3612e40d7807b00f201dc0458fbb00ba295c60a8a5b113602fc61c8a5e812b01ec03c807701163eec02f8a6b00ba295c60a8a5b11360c9c04c838d012e02541a88d83016628fc32a813b01ca11241b941af835e299c02f8a6b00ba375452b425188120e6c925409980f601e403b808b1f7629ec04c8251147e0e44690425181320e2c02e8a5714f6195490d409980f601e403b808b1f76017c535805d14ae29ec60a8a5b11361e04529809907620f245258a3f064e293c53f82510f7e1c640f48d82949f01ec03c807701163eec53d8a531ee6017c535805d14ae305452d889b11fa323c527808b035e029204cca7b14a6026404b8d4f14fe23f468f4d4f80be29ac02e8a5714be1e046a74f7394f6227c53d8a53078e22747b950ad83d212e438f4f7380be29ac02e8a570f0a026404a8079050249841214c0d89be184a045c05f14d6017452b808b14a629ec606878114fe38266a78a5e9bdf114c62c408b811629ea6cac21718b1353e12887bf00ba295c02f8a6b0e2e365426f8a5a8117353c5258a5f035e299c93d889d14fe29bc34c8449011623d26eacc1514b618b452f4dcf8f7e49fc6f788449b2b017c53581af14ce094444986810f7e38226abc013040a3962517c8950812026e1c68d9480bb355c53f8a7b00ba4a0c04c809b00be29ac3bd8873101628ba6abc05f14d601746e88a7a94e71124030c22123a10176030805d035e29cc4708915113a29dc5378757215a06bc53385c109724a4c0d78a670c66297a539ca77247e29fc517c8bb24ca23b2030ca7b24fe29cc3df81af14ce375453b405d80ba4a0c93f8a732516297a02eca7b00be29ac04d809900ba1dec483887880bb29ec53b805d14e601849468a7e80c31f0c128405da15a373c030851109c601ec03c8d571076017c53581af00f61edc5178f7300b94a3647e88e09b9f373c53d81af14ce1efc941927f14ee29cc6eac5c1113a29bc3ab928c9b9f42b453d807900f6373c48388fd14ee29fc12887c314e637545cd4dcf835e299c53d8dcf14ee170402f8a6b215a136452d86390972227453787572527147427c8a5e9b9f017c535809b0132373a948c90111c54a3e34a86750d7d4a3653b880d108542b68568a5ea51729dc0d78e0114cd42b60d78a6700be29ac8568717250629dc93f8e0114e54a2651b83e8a15b017c535874f14be29ec3bd87830ed229dc5218a6f09f206bc53385c10c66204442390ad0a454a1e06b8612a4ff017c53587bf0fce49fa942c01301b54a0e02f8a6b0f7e1fc493f52819136360a93fc25114fd49f600a8160a4f706bc533889f1496297c93cc8bb198d09460d78a6704a2296c93bc893244549d63948e10a4e7230446a49bd918226f2938c0bf07220d3a8a2c3f92289094645d8250a4df1364309425180be29ac53d825100f21e0c6ab8099012a49bc1409261113e090a937c3c7076a294c5259265196946262209188a4db1a74644526b81ae49a61df8362937b22544de4d298416345e1dc835e84a329ec52182511a2e34a2932c1af14ce1a6452f4db18892474268bc05f14d61d6c53d8c1514ad094653d8a4304a234a230fc61f17a5094652f81af14ce017c5358c1514ae36c451f863f007e13e468b805f14d6305452b8a5f09f2026c04c877b04a2294c483889f10ee292c4058e1c84a3017c5358c1514ae36c451f81af14ce0e7c0da84f90c7e00fc08d82510a4136c602f8a6b00f201dc03d8db10c9a3eec9328a770ef6499c7998a52a4cf241c7f552658c9a017c5358c1514ae)) (q (ReplayFast.packedGroup 6 0xd941df80dca7e317945aa53ef8e82079a9f6c89111262cf29f5d3eb27da2a3431a8b3aa7db18b43188a92a7d72d2c59b863b151d380e3408e02a7d34fa42ad9336a7d319b41f188e68e871c4c00b84e30b0e162c33685b707ce142c3a181e6a7cf2e045c38b7917162e3c4068fbea7cb19ac1f188e7114a243a9f1c42500d94f8629b93df8b16138a9eec15703060fba9edd1df0c861764485860f25aa1b725f1cbe306e14f66006909aa33346644cd53d780da158c7c453d58f6e1f8c77a92cda3fe4b329e9c1a5033e0fc29e8c2ed08dd4f3e0cf80af02154f365c1867916b94f2e034806b08794f2644a80a488a31df4640444f889e11445cf53c784160ee41b3481b843e206c3994941921625029e2c58b0dc94f0e18793c188ca12929dfc31b0ee60a029dec8970e054eee8968e2d0cdd4ee647288e10fce30cc0be8183276f44b43378e2d0c254ed643a886f05be0ad43bf831ca7673e2477a90cea763133c2a58585096d4ebe036935b26b94eb60fe92a4992f176464b53ab840e0d9a9d4c16d036d4e9e3e78eaca74b10e42a553a3937a2c0a9d0c04b04f14e7e365860aa73b0c3c13c539b8ad61ed29ccc7c313794e5e1d98f5b02754e5622f83eaa72717743725391807e045a9c7c2e310e94e363e08e7ea69323849a481eaa71716d40d482f1001d4e2643b886f05820c729c3c56b25dd4e1615e835ea7074a9c1f45381830207329bfc011001a003c505537d924a01129bdc0490a9d4de633c8ce0a6ef0a0413f82bd06414dd6036937389c2182a9b8c5dd0db94dbe8e38612a6db0af418f536b8b4a14229b4c6470c1d4d9e1028362a6cb0d8c1b08ebb02d64d6a9b1c20d23f61c7296ec6af25b94d86415831110e54d7e1e281cb0279458e40f9162a6bb034c1b0535b8852109c03653598b1e01b28c6c66b0cce055c49ec56300d9091e204800908ee22541a6918d048e08a449e81f88e5722ec224872b11dd4d5e2118ef2a6ab0e9c8fd50658dca419436d524b8ce6492a9a9c1ff0e354d466db8b50a69f224446b534d83fa0d7a9a5c8e511c24d263fb9114a68f37f457d5345809215229a1c29d001d4d0611c822d0f2d4cfe61988e6a67b219c36f533b87de06840b153398832105c036533791ce4cd62129333884601b2998c8e511c210946194f9398663e4a997c35f1b220d92996c8ff23cd4cae2048ed0a65313e43508b26a64f1a848f5518b8562462a10cc393066208646585325852a0fa2991c891112a2b3a990c82910560032904cb6f0ce62d8a02ec05d24112f2602e8bc8a3bb01748ee51f180ba47c28fdc05d23f5480602e9200a3df01748f751e780ba479a8fec05d23f946ae02e91aa800f0174003510b80ba442a5ddc05d1775445602e91149867017461949e980ba27a2890c05d2241304e02e8c12a0930174824508380ba420a739c05d1ce538c602e8e309f2b01747ca4fcd80ba3f327c5c05d1f153e8602e8fa09f1301747c4400f80ba003a006c05d0019004602e8010900301744004c8d80ba323277ac05d1de938ae02e8e2a98cf01746334cc980ba3322613c05d184d332e02e8cca980701746014bf180ba2fc25fec05d17f9012602e804880970174025406d80ba01b25e3c05d178d2ebe02e8bae979701745e5531f8566248298ec771105a14143a6531b8302447a6a1c6e91a854c66161821298030e6c600509b80ba004484d531792362ef41958d22a62b017410590950e36163c8fd531388922c72988cae704422da2987c87b18c14c3644a818ea3ff01748ff523381a60eec1b041758d7e05d4919530b8d022362984c05d175e1eda8cec84d2339427602e801121394c1e02e91150fe23a12081c0ab02053be60d48ef8a60b11242298b211e5e2c2a981c7550dce363644c8d8ca603005400984e900d6084a97fc60f0c26190c27252fd8c66339a97dc88525f31a645e952f7917623145b252f591762e32979c8c516c54bc602e800d00224362977c7bb0f6a0bac15152ed80ba003c006801113214bae17482a2a3cb01748f288e0a5d3017447e8fcca5cf1fc447052e59c222b62971cacd25c31a646435111844244428d0c3c7120e468296fc0170ace0a9296ec05d0ac601b496dc1510cd54b660ff8f90a437067c90d52d78dbe218436e52d582fe0732969c7c315a54b460d492cf834219aa966c15707dd4b2e40b8ad2a5931e2c84652c78c86176436e52c59216482a4aec7bf248924f649e895c8cb7011c32d52c38f1621e2960c6a111ed4afe3df8e0ea57b1efc2dc886ea007400c43b52bb80ba09cc02452b987963c22852c5a321494ade229832f06f14ad607d807ca567177436d52b1814a2b02957c8bb19694ab627f8ad4a5570ad418e52a980ba1b440e48ef510e9043e08786c0a54f0a143d252a5845e09fa951c45311ed4a863408a76a53f0b0c1f4529d89f24a6e40b8c78a53301742b5856302ae057c0368bc900fd4a5e45d8c9aa52b205c07552938cf2383a945c6911a7d4a0e45d88eca4ff176432786daa4f71d4c63c52658f0e193c2a3526195820cbc55f524b8c5a1a4c35f523f960207cc5524f519ea22a8a91ec38d07322a8a914cb070f9e2c0290dc0af02c1428e1ca8443214537ee3ae8dfaa40b1d4c3a88b308d2f01740068696a3d31b9c7054ecd9d9a2cec33c8b58a37b168c2c285de9baf) (ReplayFast.packedGroup 6 0x13fc5c5548d89ce13ac00a8f42a91714e42c584eaa913162c43a438380d201ac21d432386464b4400794650705521e10082c8a90b1e1c43a858b09c90e0e1c1832327760f8c4738e2d285e199a1c1c32325a2003c174807907061c4c0f3548396fe2ae45778a9b13562d4aa40cb8f28ff225456b547d91321c226afcf5728fa2dea1c1d46501060e0c00b801327760584a2c8069287e13921c1c323002e0e0c6af871328f2003c0ae81a90cd238b42b182a109c61edc3b5877d107551e617694778536079a6afc3830646005c22084e90872139c03592030cce06a40078079053651dca3c878d28fe324c6af547f8d2250daa3ecb890f822e32a3dcb4516aa2bc48478a9ca8f3480ca13547785361a443bc81e7042a324ca1b547596f22aec7b68b86a8e738cc384947196e629ac5ba546396fe3db45be43838646518c38983831c5a519400781a928ca4b3c007546f814a2c22a36c8bb118e2c2aa33c8f111de120c408940ca8cb0bc417487b687070e0ca3381a928c951ae0508ad6a8d3224c5a254678cd20544a32c00f00f20ba40f35463802e13a421c8069070550a64858874a7db4fb45bd8897168d0e0e1c1848d835206843344383802650a2191c323091a0e0c29e8085002644b4a2c860e935b518c5858b7b135a2b62a31d323014a51865808b0309fe2c1aa2fd44b01b20804036545982f605821c1c0850646021c238846d091a004ca2c871309c2512ca2688a128be16b435685b50f6a5174896838302c2019c153545d8e9e1dec3c1945ca8bf3c74042808708e22284009912d02c2227c03382a707055176a0b852b112a029457b8afb160650cc582452b8a562b52a2dcb3316aa18cc5b75459810a0c8c00b801309ca01a40b0912ca87f14f43074ca186523282295cad115922b4c89d8ac4891b0c8c0438085002e50fc389852b0ab615a42d185ad2196138c29e877d08da513470186db091a1b72a2bc35f06ca0ea496a545597162e0455d8b1f170e2e3ca29c2ff101a51463e18844a89f04fc0a0817f01c151165a185e516a5510e5a086ef167d51069888ab08a5750fc3898323010e021400b801308e211b4a22852b219601a40b0866d0d2216d43da928d0f021dec94b94168a570c8ca1f8085010e11c423687130882510429586ad0b6a1ed4a2184dd1c06513661388e6a8974d6ca24c3a506bd511e57d85e515f1510e00b84e32682510a295c085002e004c336816100d205f4271852b0a7216dc40588e71d522e3aa22c713010e005c787876b0472138ca21c1e700d60a9aa20c0850646021c236943f002e004c220877d1996138c034806b02c219b434885b527ae50da9fad3f5167950fe19180850872004c00b84e900d250a60b0866ea7fb239c24088e08647021c191912d07ce50a4389877f0ece4ff2a14c323002e50a43c384e50b0e199c3489203225a0f8c4739438a87b4c0ca1dd431286950e62209437a85623c2a18ce33264650c2a1acb75169a2dcc595943389f234aaa18c70919ae2b4c0f98ab6a85344b41f188e7285216b4901942fa85650b63488c9aa85722ec4618b889a8722446a154298646005c333855b0ad213943b89427888250965c38a6b170125664ac8b86a83f2dd440b8b72a537079c873c217170e34545c04743863a1cf648888748707079c1c188a28647021c39e912d07ce227419187130a7f1e0ca0543238e7a1d0c44e912d07c6239c0ab83e70026110425c90e70d2216b4901929b0a7a14fc3c684db0c1e01b41918201283e4c0a94dc74f2536505aa11c3c12699505e59a941717194a6e45d8cc5253550861e0835ea5372dfc5c28b7716a6503c94d50e78e7a1d0c44e912d07c6239c0ab83e7010e021400b8013088212e4333855b0ad21394036853d0a7e1e3430783230402036c44f88a508de4c0c873941b283f5084a0f530396f62e0c55e930315b1508645d8cc4a83f2dfc5c2881711e9506e241941b283b2d5c34c8b70a837503427f93f7a7ee2d32a06cb690d322d3a241cb530d322db2191c087010a0b2419184830912117c797921901b51d0e39e8087002e1d0c3c087130ed21e0c2718587281950667008b7ca82f2d5c5c4913b170550565a99413a81e1882a08cb7f1a2a2e12a07cb7f09f22cc2a06c66f07ce502e44f94058482079a3a1c73d002e13a421c84e700d6162c29587750f1a50143a14e339c662dd43778b72a80b1a44220866f07ce501410a8c93113e485ca04cb8d16f62e0c55e8af3280f08847405405810e4ff2a01cb8d17122dec5a387c12779500627f8acea7fb079c1c18240a7cf2e2468a8b828e7b02149f387130e7a44b426f84e107ce0f8c0ab81e700da1d049a093d105920c543cb473d8e7a16b4356920327f34fec70153e995e64f968478a9e8e7b4f9c9f4873d0a7a14ac29c876b0e8615a49f28e03971e2e2c5c38b451c062dba3a1d203106a16da39ec713002e138c3a18587240619b441a83e70e7a079a9f3c017225a4ff42ad86650b46139429e93e727cb1b6c36e848d27c94f9e89683e707c64ff42ad815700da15a447384b90e9e4f9c9fc8b8ea7ff2d5434c8b6ea7f33d5c220874f242e1d040f381e927f22d529fed12d07c6239c33393fd171d4f9e3c881fb05920bd49f353fd8d224a5a9fdc8e711c2106c48a53f98e0e4fde34c8b66a7eb1a045b353f386be))) (q (q (ReplayFast.packedGroup 6 0x2c245788453286d55e6585845315e527560a18f2b13aa04faabbcb35170632a45ab55758a7a14e436d5573902e37f2ab8cb79170e33645c7555d9602111458b53db9966199caae93daa353557c8d4556f96161114590556d96122c7c2229424aad72c142228b1aaad32c2457884532849559e0f98ad8aacb0c4c43a5563801a0582ab0d35b148e3a4c251555b971e12e4aad555f8cce5404aaec0851c59556e5c38cd716f15566a159554aaaf2dfc5988b5315de511488c8a9aaaab23bcaa9d5531022203c5be555396fe205c5c25551877a0d82aa7c6ad0b6d55363bd878709c9552e17482e30591545e25987bb28ca2e6c1f386710352545a240c4b9090155266308b8c89031d3c5bc8b870dd21202aa3c77f0f161392aa2c8a10f2d550e0af89f8aa83519414c953f8f6e1eec2b4883aaa7b069434b54a1970e2aec5c08b8b29422bc2a9dcaed0f862bbaa9ccadb154a2b045818afb13562a1aa9bd45b16662e045c58b551bb22dbaa9ace1115f554ce5848d8f15ad54c647e8cc8aa5f2be40c78ac6aa5b2d0c9878b3eaa5354a45a0552b86ca0d7c1d480dcaa5329ac59f54fb810a53eaa93cafb01de2a1a9e3d35b278d547e5a2951f28d554969ad835eaa47079c03f5521a9da51aaa8fc89b15ad54761978e56aa372d545788ad720262a72a8cc3a906c5545e2da8010aa2b2de45c086e70901544e007800d13f154461ff83f91585543e058807caa1b3d6458f538f85e24e3aa85d35b06c15426967946eaa07241c12954ff8882519aa7dc08708e1518e5858af316422e0c5198abca7fb357c46588d49edf0044007800d1edd4b3e5bc8891171d3ebe5bc8b8719ae2e3a240cb79171e3ebc5c5446d956a518c5b9432388820c8c9fe846d09021c4ca3294fb259e136496894ff29ee541a7c7cf8f0c1d53fea328bdb231a19ac040829907c61edc16488550e7620eaa7dd0b1084610941f0806d0b0e1eea967d3fd09025194236832308824b3c0d494f729f6134ca8354fba59e06a49fe9465088253a43da85b52a0a4392967d3fd09025194389846d064648ec5ed8667259e02042b190cb213528568ff8364890311b450a848125a211b4a7d94ff29ee4ff419184412a061344a83c9f52a0b22ec62a5503a1a219bc1f387baa9f74b4423693fd064648ec5ed918d0cd60a641f188e70f6e01fc04090e50882437a240c46d27fa0c8c2208439091a488433384810f6a16d400894fb0f760f8447354fb90163aa44fa50cf8f0e1dd441d448185e22e6c03f446da7fa1204a3290cf25a21384a818481219e136419192d127fa519438984e108da29ec00692ed088227d44608c5488db5194220866b0cce3c740a281610ad226440be88e713ea2304236847129e632847dd50cfa7fa1204a328323219e06a453d80111e861374a7d90e52a07513423654fb83524bb43488441118223c2867d3fd09025194191923b1e861e0496789f91e3b3c740064f43a9d253ec2714481a5a253fc7a188e711c212042364f43a9fe0c8c9fe8f4325a25404a81800d225a16d4a2c943f219d540e348832327fa3d0c96884412a06134490b89f4aa074344337816100ce4bba867d0cf0f695406333866b21a25164a1f54ffa8ca4ff2a4dc909293553f6584948fa18e2c7aa17cb79171e523c5c04f4388721234a178f4314f6199a7a1c4391e8553ee03592eea85f0bc43da53fda85e4ff250ac8e707c6108c2128a1500d953e64ff89d90032265ca50899ea9ef00342d69220a9eb48844fc54c997b650b6a658666848f002c12353fda85a4ff4a64545d8c8a51729cccb09170e4e645c74d93a6b6364aa79c3a517760d7aa78cb8716662e04a198b54a9b32cbc55b8b7d16a2536454c54ef97122bcc5c18ff9157953b6a768b4711362b62a76c89511262b1aa75d4eb292a2b22a75ce3b031e534658294471cae2c0aa4acac1157e2b4c563949515a15326a6894eb299153765c394dd171d53ae220889f11425092a35cb0928d62aea8c1c487230553a62c384b309c54e665c5939915ad539e5818811160d53965858abd01422b62722cae31c8a2ab2a5cd35b06c9367e31686811b3d50b6a1694b8a9c72bec9868ac8a9c32b64a6fd061153d53765998b6f1702397c5c554db819a02c2a6cc4f91c8152e6a6894b908d9535ea238afb15b62bdc58194d5a2322a1aa69cb11161a2c6489d8b1ca9a30214716848ca99f226c052542f86464eec0af94cb0cce0f8c473942ea227088488954cd922221d43c754cb9c5a12cc04054c988e252e434888cb193553060529323a646530291fd23f15814b2e9658ad0a53b2de45c38b3316aa4a745c054c795e6531656c8b5720262a7aa61c81711ed53065bd889915b152fe8688666a97b2c1c4de8ad4a9771b243658874a973021c7168666a96f12c428454b5961252ce4de8ad6a9635204a3754af9712205c5c154ada95221d44588910a9570efc1b054a98a72162c2ed54a797022d145998d5b16a952960068018a94718e45a54f6f93b2266c3e28f6ea94308841fd549f95e20e3458f4cfd99fa2bc27a1c66f002200347a184e8a8072dec5c486e9280552765078b4aa93711fc37251bfa37e239aa16d4972859526644b8b78a92f231c4618b04a8b302b4a2c4f85969a2f5c54a48cb9f0a2c2c4658b88a92b0cbca49c5e51cad52467ab88d6a91f) (ReplayFast.packedGroup 6 0x20eaaddd36907a935ae4508d6b015e1c4c19195f12bda1e5c1d695f3279657dcadd85690f6a57e67b58666abef021404195b3107619ac3db81a70572290c1c455f19ad602bc38995f10f2e57cc9e595d12bea56eeadd93a1875a00341188a4b061e03f49d055f5aba21abcad9866aabe74d6c00d85872b1157c66b580af2bdb137c3c284dd28d24d6ca3555d18ad21ab433355bbaa464d0c15c95d0aa471edc8369523107535ae4508437070602bc38995ed2be2138c3cb801b2b12060c068856908760ae4add8d6aabe3137ca348b09171e2dbc5a288c10d0233baaf7cb0f16422c544f08b10abdb10dc1c1890f015e1c4caf684e30f2e006c30495890306035c2b485dd20c957b621b8713064614f429c95750dca1abc35681810876419415c951907521edc08e906d071157ae5a78bd3152d57a65a88bd31531579e59d8b4b159a33d454955e596aa2d143188a9cabc72becad38d8eabc313e439b55df88122bd2aeed317173d24e60be8938abb70f3c09c55d995f62b8c58884431c89575e56f8ce715d5575659f8b3716764bf4591515983064562ae9c06702aa574603f82a2ab9f3f6c5325469a8d22e3aad3cb4b0d022cdaac0d4e91e86541c007509f94662bc2240d5a715c10aa61978af0815f120405782a9010a250c716856321a2239c613853d0a72238448a86af213e19aa8d4c899069d089611280f31f0d0aa624082a923525604a8091ab2b0b1a44a7e5581855213a421c806900d619bcac08160a3530aa424080af23521e3cac284db11c2513448a40ab815600daad3c443161d46a61548f0f2b4e1ad4a8042a9a3521a4405782a9292e565a154d1a90d2202bc45082a8ab9b1abcad255cb8d022da2ae4c3b906c548a60b093430b6a19b2240d22909021abca5f866b0a7a14e484f4481815e1204a17558f967a563c5a355c78712228aad5d5070ac656643db82932b19541e3da82eb0f75120624092292b8e1ab405795a72b561e6429e84db2b92003400792ed2a0e114c45089feab9320ccacc87b70526563430755c78cce540421c55c5960237f457455c394a62bbaae0d5bd10222bbcadfca53160d56f65818a5315d5466600690e50132003c8cc55bb852656ec03f5253801e494aaddc22b03cd56e65ab8b4715b233d454f55b796162e345ab8b8316e2231c97055b583f6079a8e2d1c5027e0f140e855b3810620ecac5557f8cce15a430795012afe56a6041883aa45302bc24095a92b5612e43a7951491bb237446c88c1245156c614987b6ab5f056c03e55ad8f9e26f2ad5c7791e1e434427294bf0f6a19bc03488330346558aad4c481015e1e643c8853d2b4e136c25c874f2b5256ac30780d101b21cec7b3904100d956ae96794e5014a2c0491f92290e0d56a624080af0f321e4429e95a709b6183c39d957eab4f3c3c274843900d61eec4a1934325dd569633686dd032e0582ad1c20706bd568648786e1032e0732acfcae909fe2bbaacec4ff1639566ea4f8ad6ab2f554c476558f968613fc59f4481815e1202aafd55f27763cac30755838b5e38b2aa3d3ff2539373e35786ad001d32ae1b183650706124424786e4855339f458440af864632ac15495470f1601a42c394bf0cde56244738ccb0d223dd40578e6104c6373c58442a98552561c29e8cab24ba332c47388512b2e136c3079115030610d415c9308aafb2de444c8ad6aa132bd42248ada995732ac15495831286158c21c90d12a8e14f4abe88550f66564ca84958f0c1d564e0e191d8ab1f0364068935b00da521c03e557d8552560c4a190d10a7a158caa384392b1619ac30786af2a120364068957cab070aa4ac795470f1601a403585872b0652faac7c2a92b260aa4ac3853d2b2e136c3db860f2b1215a4ac79599a6861edaacbc4390f6956560d380b0ab2720ac9908829295b003c4fc4cab855232acaa3878b00d201ac2c384e7297e19bcac489431eea004c99087b90546183c0438311297652b2ac5c15102b655f6abe806ca8df03ac8ed4cab8552561c3b8853d259e1d3cac284db0c1e5624655958b10161ecc42895950d5e51bc0688f6701b2564c036559589b64b3c3a7866b2aea20dc056807d28de564e10081e7042e2de46f38b80ab232c4458a946d1a4d562e967957f0d221abcac5946e99570aa4ac3853d2b0a183cac4856909b65404348959110564bb46558094ab231edc9a1958fab1a0a4c9ec558d80da0a8c067807eab170364068806d2082280c4c88caba8da32aaac4c6671e5619baac3d0d10f2a209c3da558589d210e4034806b0cce560e3378f752b03004c977557f8cd6540441b80ad2afb410403e526196ae2e0c6738b349c7738ec930557b96a22dacab58c72aab7114c57042a9855246a43489437999653f2795c1a328b1098e4508795074e006c131838885531d3c15487712ab50aa68d48f2b06461394034806b05521a44a1b5569905e0c4ca14529d96123d8e5298af085531ab471686af0d22525c45087950cde3dd4ab18013062208c41548c1705e53cae8d48323253a14f429c87710f1655a4abd8f631e5632cca844f63a59e2c24ab683a501493caea848f2b1ece3d8c1c481e106c603647ba93baaaf713a421c866f00d201ac7ba921b0346004c35a80870b6a08f43a18389074a542294ec6910e9e55ec3b9929caaf750dc4508794a86f)) (q (ReplayFast.packedGroup 6 0x48a427080af0f061da43bd874f2336514ca7793c9261a2b445508ac314662afab12d589277638b40429458a8bb1e043b4945ca8a7227c05753c9954a2c0c5838af528a62c128cdc89f2c4a1934322953923364f24a315625913e2f4430792d50cd61a44a928b2115e651b465a5525917639e27a1d22909c202bc3898f43077a5492b11c4532c3f0e5c5eb4f43a45202bc3b4877b1e8653acb0f562196362bb45be8a33156d587e4a1961ea9d7541c5e88da29e8702bc389877b0ed21e0491484e129d638b404285ad0b463d0c30488b706c53d0e3078cb301b2073436e8f42ac3f4eeca2c88ab0c1d53ae2b485dd11562294456860f19660d7c06c92d50876419433582b91ed61eda914c0af0f021da43bd8713219648a4465878129d21e0c3b4877b0e26587ca75878129d21c4c1de958906c5587e46587830ed21dec1c1961d29d753b444f94eaac3b56241b2561b96e62ad458c8e5115a1353e580923f1606353c583561994662bcab0bcab9163a28cc577561595662c5c5198ae8a907520c56a56138bca18b472354a39fe62c94a518b36ab97572c59f55a7ab4e2d5ab08caab161e582e5198ae0ab97572c5c155df86ca0d7c1e180dca0d341a45b7551f96162d5c5908b7129e7231c69754cf91762364a888ac11b3a2bd26eccb8316ae2e345b88dd9166939f6a8895df15810c2661b8b1e815f02bc18488e111ce39f43b3876d29e62454a26842b09c2533c58454f3815e39f4a8f830911c2240c3b394f29cfb547c057830911ce39f45848b871702205cb0584e1184e583e6e58b1eac172e1ca74960b2c1b332cab6560b97164a2c3335529888a54a2b04d5532c0f31a4333551f815e0c24473951f0ece1db45848abb1716581ca2691ab08561384a67cad7299e2d12b03c8e707e62c7c17f8b091142333457856058e761ed2a8fc0af0612239c73e951f0efe48a42708c2716122e045c59603963e57b64088dcaaa8b231c863905f11d9547e47088e71cfa1c4c3cb8ccb10a23d943db94e905723e540be95850cd539f626f878509ba1df488a951e9957063c6e58ac2861332ac0578e7d0efe1d9c184874f170e2aec5c08ff915e132ae0578e7d061232ac38987670efe1384af694812a89580643584a4abdb512cab655d38c8e32ca655c0af1cfa1d9c3be8cab294f4ffc9d0d45b294d32ae0578e7d0efa138c2c594e90ece1dfc9d083090e260c8c65594692a8b2c2455d9425009a2b5a90dc8f1243655aa655ccab28b219a4356956d074a5514189942920da3e440558388aa8b01dc34b8388a437205ca9a4cabaa3219746554e7d8612486c73e4bab97562bc2a90d35b1a2d39f65848b87171640ac5784d6b9cfa35ac58254f3961249065c38b8b24822c7aa50c7852941486e9d08309015e1c4c19195212a8a1db490d84e12ada53cc9cc521baaa6142c41a88cb29d2138c034956d2ba6486c6348668aba70eb42c594e91496469c13380772a9e5624486801b2796127aac8cb07031e2b52ac6cb05031e2b4aaa2d5212a894b4e9698ad4aa430c2405787130a7a14e426f876b0f0a1374ac6944b2a415636465890f1c061b6cac0c6912b2d558e5858aff0d022be2a9acb03088a2c629d0c30927413d0eaa98f42a95b069ca5654bb88922bd2a56c19f0cd152a61f98ed0a8af570447653a1810a38b44a14d6b9a7e2c1a184cd6b015e0c243b388a29ad702bc6b58bd109c20c2438983232742515ca5487b72b3254d435a866aa8af2f44a2b890b29521edcacc95350cd652b412982b906321b4425154ad8546563418994bb0c1d52a641593212959515e5e894a90f6e5664a3695350cd6515c30795ab012a4bb42228c54a8af1b2c3649456aa6b574c7ca82932ac5544e0aa866aa953202c41580951b964bb29d0c0af1ad62f4427083090efe1c4c6c994a92742512ca5853a19b2624449d09457a76a1eda9d0c80b1e8756446e58b0b2a6a2bfa6c9c6af0cd6562c0cb885110a61b826b5c0af06121df4a748f430f6a1eec414894326850c2605787131ad60c24a2b876b0eda3c3cac084e12a263c3cb00873b2b3257b46c994b901b205844c889f513fe19ac46093a0aa2702bc3898d6b0612515c3b68f0f06461dacac084e12c02580c486873b0106562ca8956038d5e19ac39d958aac034cbcaf655fbabf62c22affc6af0cda065c37055fda32209d425155fb9bfa2bc2afbc0d50c1d57ce03695b381aa4da25e8c56917a154de149952386160b22a89cf4b0946067433554578612228a9d0c45318a9494e9a19522861335ac05787130646515c450879724520c241d684e1274224348c8849f061e0c540368939037644b492953a18f2e5744afa93a12a264d049a181e6aa2700dc01c91a686130c24a2b84b90e9e54da4e0c5691381417e82f8b1ca5ab56cca2c43099142243ca2b8d6b015e1c4c191879724521384ae895f50bba4b5430486472be61b34a8995070cca0614036829306120b22af9c90f0cd61b840bc95a0a5ab183c37292d50252032c08e8389268200e2af8c3a706bd515e6b580af0e2614f429c84df0f0a1374a349457289651aaa2bd45729fb4ffca7e5457921e51a437286db0d5e515ca355581a9d2250cac055eda90251aa6b5cd6b2bda1a4494e55ed87e619ac0a28b09149e2bc2914d4e909c63d0c3da87bb2a0e01a40099229010a) (q (ReplayFast.packedGroup 6 0x47fc0368d91121a0fa41f582b52ac104be06d860f01a227e405780db0646324c659860f01b20344190812f026e161c333866f1d26136c02587951286162c72e81fd270a480c2da936504ce26641af82752999099e3ca841506b25334133838929b904be72e871309c23e548ff812e9cbb3974921878e9cbb1d3c26f84e123fe01b41f48299052a26a44fa89fd133e00644ec85c1101a3972190c0db0c1e034406c8cb3015e324c19183211eda4d9c3b890d109ca52fc4a1858b13f21ab4b1b800f10d20c4c8325367864602bc06d8c931eda183c19080d126ce43443cc94bf12861ab4a28c9f903fa08bca3b4f6d8c1e0c840688cb31eda4d9c8688795009652fc4a186ad13f24e160fe800f053608ac18883e906b209e29b3c60f01a20364921c4db026d3db619080d101b21e3c26d8775a3fe01b41f4829527f90c8606880d909c204de8ff806d025f4e141f440db864602bc06d874f192648843ba853d27c2139c271871300d201ac921812f0ed21d9c3b686570cba0c949828321121e04dc4cb801913ea280c4ec82ff101e514209bc1370dc21ab4b1b4137825604dc9b34321a4423c3ca65412f8eea14f409788ab0cad04be3ba853d09ce1c4c057832301b6488409788b70ca63962097c323015e036c91087750a7a139c27180690e2601ac9f0812f13f24c14190866698ab0d94098835e86431ab43659634825f1974649922124861e5c9f983bf24d204bc19083f328d25692190d2032a0e00e419082788eeb02bc19180db2442324c25c874f18aa13a427380691eda1e1c3c6877527fa480cb1684151c66357c9f68703294d58b61f481e32bbd529e6af8b7316ee2acc58b94a716e93db662a84e7015e0c8c06d9221192658c43b88f6d13f2480c7014f6d98aa139cb1884e900d601a40578c9327da0c8c06d9221260a58b47b6841507d258e403f82a4ac7310541f4922103c6490a7b6c7790ee212e4192890f2aea1ab4b1b899713b2266c7b68018ac6f003c11b829b0e760bcab16c0af0646036cb165635801e51dc7c882e110e958ce007823528ed58c662a8323015e036c3a784b9192648844fc92031f5d58be5a78aad16a24a545715629967e53e65558b41252a2b82982c15d0d5e19a262ac0af0646036c910871318aa1dec3b487830f02432c03495df07e63cbc9108c932c4e227c33783e529f24c14aac54f98e9e53e2982d5ff08924c144498b0eabff2b844498af2a9f357fc10b81e729f157fe3a79553285657fcb148df326263b44982562995d60fec57755ff965e2df4af08b50a94f20346a54c558e2602bc19180db2442324ca538ddb0ed6138c034858b24863154b028e0298ab1c4c6ed890f015e488436d95ff0d5a532ca1588a10e8251dc5018c55089227faa3bd477001d532ea83909aa94f532c3be9629294d58b6910962ba40627e2b14c0af0646036c91087130cce1ab435789f92c3b003c14d81e7046a228aa6ecaf1163e1124a125243882a3cdc92154cb815e324c19180db2442532c3cb84e31d0e162cb0e94dd2c4f480c04095ccac3b243c36d86910d5a5734afad553285623b2ae6c7b52a0e20eaad2cb8717163b5c5c754cb8e2613748ff8a1507d20fac41b9385852a27e206dc587087247fc38983e907d628540af883705320a54a6540af815e5174057889d01b54d96a56810481b702bc9b280db2b4a4e127b4c0871ed156963c395a4ab570cbcb0f5385815e4d9406d93852b4b4344455957fab12183a9fec07f010201f48cc5385815e1e349c280db27fa26b27a1c8ad1e860b0c1b0553989fe2c029fec53d26ca183cb12936509b614f430780d900da03449c280db2afe3d9c7b59040a70b02bc44e80af26ca191430780db270a1e1c9fe5385815e4d94322860f01b64e149fed0d12b114e1605780db0f1a4e149fe547388a62f5a9c2d36509b602bc322860f064603640369473077a4d6c4849385093d51ce05793650c8a183c06c8cb30a72500e4529064a6cb4d9405780db09ce1dd43c6878727fb227c6a7d45325aa353a9b2c0af01b6139c3ba878d0f0e13a43a79365097201ac21c93fd113e0ef4a39835f0422078c3dd940328c238cc6af93ed0e0653be574845328e151cea3693ed07e653ac6af88d729dd4ff60358383113e4fb4b0e81e90422078c3dd94ef28e64ff47bc9562a6cb02bc06d84e70eea1e343c3853d09d201a421c948b064654e43c683bd121255d4ac4866f26ca004c7ba5539887213a4035806907060c94b0e821103c6078400987bb2b9a569441a86ad05e6466206dc0db015e517645288e0a8a72c2c5c18b8d20462bca96ad30d15aa2b448118abea32f465c5858b83171a55e498780a4a32f538c96a8af7154a2c0c583919715b54b8e56d9229902225f28cdd5531b853d0e456836281b748a427080af0f021e0c3b4877b1e86466c06d945d2c4a183a06dc89f01b619343229539014a21ec96a8b7117062e349708b56a5ab029443d94e3261a2b549718ad081b7227c06d860e9ce32a845f58abe81b72f4496a866b0d223d6c06d86b5033a069c73883c9028139c6a9c9483014a21ec7388c87170539c6a9c80a510f6520c44a8c8715a1036e5e892d50cd61a442ee89092bea1b940e481cb01b60034ad5880b25062c2c5c18b35157a2d5c56c8af3153e13e473880a0a79318dc08b519b9e86) (ReplayFast.packedGroup 6 0x21a4a7485870cca4ce44559057a0ae42f239ec0af0646239c39e8ef323192fce41d90cf0ed2434239ec73d064602bc74e821521ce2fcc910889d27f9439e39e8323015e08543b48bf329d51cf619180af1d3a239c10a877b015e1e1c868922113361e244cb876f133e12e406d93231bea269a10ac215015e0c8c39e9313042a02bc1918e9d0e7a02bc19190e6a62721a42c3921190d2199413383f105320a7c036818313f25654a7b50e797e653d266cd5cd17e719941f549a5830602c2434c66f07ca1eea39ec215015e463414c866b02ba199c2b4832307d22f6c16189f91f423e440074215a1ce08544d281d7015e0c8c3a78bf3206219bc4a18cd90e7a09144738ccb22160f9442888692536003c2c98a3514f22e1c58f8b81284a112c22684492422345294dc22b05e51cf666c80af17e640c43378157042a1cf406d874f0f2a239c25c83f30846106c03684db26cd336639e8cd897e702bc4d2873d01b60c8ca3a829507d2108c20b8ad7170e2e3c58f8bf316f1439e10a873d0f1e02bc4d280db0646439c818866f1286055c94d931311cd4d067bb8b86a6270c8c05780db042a1cf44d2878f21ce40c44a1866f02ae4a6c41a879107ca4fec356800f114608ac9899632a5374c8ca158b8f29220fcc1f48295053601b400784db28e1439ea3a829507d2108ca174d8da79e04eca3d473d842a02bc3a78713134a36343be873d11ce108c2128f9529d219bc1f2929a8e7b085438989a51b1a1df405783230e9e4d04818866f1286439c14a83e9057e105c45196330b4e16d4356873ca1cf055c7ca93a121ce51da9d0c69127414d06a3a90e7294d363605789a50e26085406d83231b1a4fec473842328ea1ab4357961c9b1b1c4c6c6878528a251d434890310cde250c0ab806d09c24d04a3b93a18d5a4e829a0d341114551d6333866b0b0e51560ab806ca8a3520414a83e907e65692957caed08922c6a6c6c74f0f2e137c26e8d8d206219bc0ab806d052a0fa420b94549b1b1e5c335815700da0a541f48417121e55d470149a5815e532481894f4842b02bc19182151e1e32b44d292af1b1a0a8400793ef82ba0fc2957c7710ee6561a6c6c215134a36343bc90d12c09363610a89a5015e0c8c3cc853d09ce1ceca7a87b70b0e10e4332829900da183c0c183ea934b08540578323134a1cec7d049a5842a02bc65688a10ed61db47ad87671e1e036c6c690b111c24fec20d8423084a0f3c8c6806d0d221b2c36986af09c253dc8ed937f2432281c84789a49b1b08540578cad11423c3c1918d8d29ea161c33283eb07e20ae4036841903064abc0d3950ea55f1a448ed90e5255e02526c6c0af09cf2f6c4fc4215815e036c3a7945109ce1dc43b990d109ca4eec910806b042a3634a3a88e707ca4fbaa3ad45119b31d3c06d84b9170e4c8c5c78cd916f14fe61c78d009b1b12e44d3899b13b2265c3748d8c89cf514405780db0646139c9dd815f13f24fe43bc94bf206f1a4481b8b86a7f34eec0ab84b90f32136c036829507d2108c99194751715139ea2880af01b613a4273843900d61de491089430cce08544fc94850d5a4fe2a42d477046e003aa28c0af0e2652149dd84e102ba057c0ab806d0e82529ca2854cb8846239aa53c29503cd51460409450a90b1dac3b68f5b015e22843b3871301b6138ca748069244219bc4a1866701c21a443a0948511c2239c9fd86cb12061b4c1f283cf0286079c4d28a071416423c4ff5485a8a251c63568e02a8a31d04a3b89f89d4f4c8c7535403864e395a9c2cb8525c22daa9b3cabb168a2de456b81f321de52648f05365aace2af2989c26f05e53e5e9898aee9e33242c78c4ea5963211245754775852a01b2133c2a107e104be8ff8ea51429036e09788ab01b5098e27c8137901631e206dc12f113a036c30780d104ce02bc097813719260c8c13194bf1ece04bc05780db192604dc1338cb30646183c13194bf0d22434490195f501b23e5c272806b12861ad404385b50ee9490e5748b17089251c23bac789114a22b4a428e990639098e06880d9026e098a133c12f113a036c09786450c1e034406c83232ba602bc09b8c9304c6434427294bf128601ac2c586ad04ce4ff43c4890504223cbc8324267801e0a6c1f484152805098e26d87870ee904de38984e1115a4802097c0af01b604bc29e8609026e434427294bf244201ac2c5826304ce27e44a18c930cbe1cec35a80870642490c0fe9268a4871d0c3cc4321882a291a133c7952c56099c0fe89f884cf1e54ae4801b29b9098e06d812f0a7a02bc3048137297e13942c5806b21a2250c9108c930646574c9b286ad04c6099c19087732b0e490c1088ebb06ca10541ea5243a8561ab4348800f2ad22c7c65a8af09edf2c5c3e28b1a864351443cc42678646036c057812f0a7a182409b95d321a248849b282630f2a27e40fe92032b92537209bc71309c22852097c0af1926036c19184b90e9e183c06c80d1064204bc09b82671ede1dccac392cf0e9e55c27b7c0db0c1e03641908cb3064602bc649812f026e1d3c0688267297e3e5c34890d1128619bc7b780810d693dbe3cc88a103fa08bc90181e7121a50ac1f28af12bfa3db64788e5d88922c7a133d2cf0972136c8ff806d07d20fac14a8299052205744fa80811edd04de06c871309c21d9c3b688a12402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c3cb93fb1576324c51b88e111ce240c2128423064a01b41078ff90ba6078457885910ab652a4b3fc46b08d2003ab3ed66f0abe1b3c0b5567b99b24cb4b3ccb812ce72e1cae3c81711864ffc47654a987e20bcc0ae800ea423083c161928899b302bcae394a92ce648444e0967519b159de8ff83eaaceb51940d493d8ace7480c15095810ac615a43db820300da20ec0ab946504cd4846b3884e699b32704ae6856b0ac6484466c56718ad612dc3da85b32b99560690182a103ce15a43db82ef107552a6ae3942b2b0252a4057871d040a08345ed966f13f152a6ae3955328563c7ca54566f8cd6199c0ab855f00d952a65c08b870dde571c5c58b8f0f865204aa9942b254e52a41f44ba5974a0202b36c0af0e3959a620b8eb5294d593636d84970db9150637085410dbd571eb3091652cca1dfc057966927b205740d481a704ce08f4b2683eb2b8e1c72b26c1a90e3a28dcb26820eab8f0d5cae3566b87764ebab34d66122ca5994b33cdad27b145964159164accb15a441487b4acc742cc1f856618efa1d3ca7844eb88c213aa802d0051701597e305861301ae197ab2ec823126d596e106871c860b24dc4b78304acb31594008565795622dac7fc8ae6acab1a644fe565387d60fbc17482a4aca3094c036564f858610fab26c2c307d9509ea1383e8ac972e046958b86ac9300440ae8670ac8f2c7c2048ad69c33110c70c5603ac062c22b22ccfb15b5576e7ad95da8c8319040365643955a2d3c5a88ae30442393a184cb8f06122c22b20d1ff2bbd58fe555822115c158f62e8954eac7750aca0dd41b2b2d58e655a8ea5239558de3e28b16ac6b0c6499c82c8ac632d0c56a889b2b2158b65c6889116ed58ae99c83ecac532bdc57c8d5b1605587671c8ac7112e2b3aafec4a311661272ae4caf715522cb456f8a33161951766be8b329a17342c5c74657a9322d12191d283171d02be05784b30cae517419186669a6b2c2c5ab8af31a6a2d1aacac64d1965559e32291bea87b38cca1e54d38d5a1abc008548da9a62c6aa3dcae70d022b82a28cb4316a62bbc8478a9a9eeb10541de933c864702bc25982150cae0c8c7ba543d8e0650d29b3c89f29e94cf61f482df093d3dd6348905689d70c4c2514323815e12cc19186570f0e1dec00a84eb0cae22ac32b80af09660854191877b2abd13ae27580691eea19ba77fc9391ee90c8e32b8d05064514fe74984a08647195c3bd8787064613ac03580af0966250c29f8eff0f121ad404388a528a13bfe32b876f0f0e1dec05784b3042a0c8c3c4801709d601ac10884b90e9e3cbca1e4323815e12cc337815709aa01b432b8943042a14fc19184b90ede1e243c3877b0e9e1ad4a1e91ff114a4d9a29fc657120a238405786570a7e12cc35787870ef63bfca46866e9dff1914abf4ebb8c7a2a3a61cc62f0c622a2a435cb2b167a18f454a473d8f8a170a29fc0af0d5e1ab40088657120a12cc33781570e7a0c8ca83876f0ef61e243c38691002e12e43a7886b0da23bfc9f684eb00d614fc0e6933d113e0f0c75d80b3248658a4b178c390c5e2cbc66b8b34a67b10fc1f4453fa8562414189853e9dff12e426a806d052255340e695d3287921ae259866f02ae1abc3568011120a1dec435948b11561b92435c9050ede1e2400b864509aa227c372806d047e21ac4298efe8caf02bc25986570ccd3e367c68b8e9a17342c5bc51bfa67a1b7232bc0af0966005432b947b0cde250c8df53f1a7e22d12ab0cbd3152534065708d0115195436450929ca437486c4764d8d968a1cee5078b548caf02bc259866f02ae51ecab382152ac2133c32b873b170e2de45998b8b16de1f0440790108e7751ec19180af0966558433781572ace133c32b88e707ca4ccc649801501c2250c35680110d221e3c3cc823311c2228436586d30e760bcc13b8d8c8caf02bcab084cf096619bc0ab947b2ace4ccc64995950ee6239c99681570836449c7ad801501c2195c45093cf027654345bc8b33168a2aec56b91a51539569656381f315554cce47384d52665565605784b3042a1a44ac3d571170d558605784b30cde055cab0947aaae33ddc5c0556789ae558699988e6aa9b4ce41f45523881235c2a3dc0af09660854a3d9036aa1f0a441f454cd882e5332a7ac8f1219e34fc7cb54cd8522548aa3dc0af09660854a3d87670e9e533272ece5d15e1533696784b92ae152460f98d42a8f712e43a7947b1f5d522611882f2a8f71d3c26994f0a8e307cc55d545180220c7494d473d85be1cf29d0c2df07d14d9e94d9325856a0fa294dc5a70b6a21d2867cb1b196a2bb239ec29105d65224036453f982e21d210ac94317a2541c00840db861e4a6a057c215015e1cf486780db0cce19aca6494751c5a0f9444e82c3010e14fca5f878d28154c4ea15949081b70854a2e80daa4a7554c65440db842a1cf444e869101b657d25f9caed16a2423c54c40db8e7a036c5f98214a19f1cf410a80af01b60c8c47390cf29924c94a3a50cf8d222fcc82bc89d2be92fce25c874f0ef61e1c3c4876f28791cf610a80af0e7a415c5ed86670cd646340ae83e50586161caa68569015e2fcca42925297e7161caa6856900fe2fcc3db5057842a517439e80af10d2433c19180af01b6161c332843921a24ce429e9056a1cf060c85e50cf864602bc10a80db0f02) (ReplayFast.packedGroup 6 0x2de45c086e715761e543a78b450d7a426cb668b092dd622ec64481f10dce2dbcb5588bb14f228d44f796d111e15bae5c0893d16f22aec9678b8f168a1e5437386bd21362dbc0f896cd16121d3cb558a79146a27bc34e869f2daf5b045cf8d1f17795b3620a93ff2d9a5b8c5d683e90ac63c7c0ae829f2cca0042b66d297171d5596230846327b1426e2ec890b21361abc35693d91056559284dc5d92d8e4d6c485874f2d7a5afc18c880b105220ac9ec81c31a262fac57846bd95762c7c35e909b2ceb431c584509b971e22ec84d92972dc601ac2b185d5182e2444b665543973e17140d886c2a1371764b6396e321361ab4b3a46bd815e5b5c35e4f1fa406550a35ecb8f0d7a2d12273cb8f11765b8c78f8a79146a27bc4058823173e2ef40b3806d2082139a35ec69103e229e44f7909b16125bac3458689177a111445d8a79146a181c47788230d7a2e7ab75cc371611426e8ff8bdb2476199c4fc8569054245941f7815d2135521e14b9486ad0b055cb42543fad320364a1f56e791e21104b7356e9ad3201b2b73d6e12dcb4ce4b6456e3a3fe5b22b70c7e30ac65b7e2ea84db0b215ae6047809108f55956348923b17b6463482096552d711836321866b23be46fcae8923b10b621444858179032e02bc9b181cd2b321834065803aadbb4cd4b6dc7e111cd4276006909cadb31f84b6bc5632dab17542c853e3ad924d5c9f156d3a22a239a394c7290c415b4668f8fe6ad9f262c2e256cd8e8621d416f87b8ad973bd4b2856c987d60fa40ab96baad8f1f8c05796b688171f6c2058ea2ad8b22ec34e869f173e2ef434396c3881a2362b60c21f1046379ab5fc5d912165af43f28252ad7b01b40e48540ad770a6403656b9853241045db8a0aad6f1f8cb5856b5806600c439a56b391fe4972b58c5630b21493e208924ead5f190c30556ad8e9e12e46c380aea4b70adc92d4c3fa4a230fa9edc64327b55aae26587d90e054d2647f9348895b167425653dba7b6182ab54c90b192f072c64b4407880e11e2b53c0c1080e0d2ab52c8ff11d15a8e0cb8179039959c648591dea6c719ac2ec864323be46fc42d819702f202bc0e68549024e1832909c06b26c545762eb806c9da32c0c40b8b0499b3484c858493d927a5a047688cd922ba1f9c38e8b8117162c24408967103fe08249778563289a583ab38c7e72a7e52a451b87bb2adb158ca26553fac1e2c22a54c42b2161484e16187e7040a44542b192eea2bb3364768893d22ba3324481949727fe565a8aeccd916123b44aa9960ea0931abc3354cd9927a3364619842502ae3b443f395530f7e2e045c388c30dde4a9c1f74ed1927a5a043f88cd91da2412438e820d040a4bbc85885632229412649e87f119b25832768c93d0fe2336466596812ada1fc438e94a911c127263458689125524f6b4096a322ba484c49e83a7209124f69098b812d0227245c78ed116122e2c408915d29022b5c5aa8a79146a27bca3688ef20fa251c49e83ff1d4524f63df87d70faa1c745de81ff0412059c49e92eea4275a8c8ae89c9171e3b44584930d15ae2e045c5881128da5a044778dcb11da110458f8691074a5a74b38871d2a7e08141c4921313f145765c089c917162e1c8ae8785166644ec5aa515d93922e2c5c78b8110223b44a36879722ba51a483b8b6f1c222d528aecb090f2e1d3c5aa851117162e1c3e18b81102229e451a9597220a380483e93ff0d5241dc4918b45131e210c899915cad472e044e48b8b10223b44afd56a18c962e5a824c20b20921c72b4fc0fd006d5a7638887e923f55a6e0698366ad2b204457556938de21cc2a9fd1432d2608d4a9f5661a19a19aa4e4d6610fbe1df476896812d2a1c74106820525de158c2b5806d2d322d145c08b3313f2055406680b101ca228c07e8b552bca13e44e4569981b2184ab4aced128da59843ef877f2d025204b4a56979246263cb48569595ae2c2455d804d11de202c79f87b68317064c0c5569383ca450a0c5c18b02315a4629085230af2171ab46c6a911ed3a0e2208e82ad031c3c0574ed199b23b443f491212d1a5a02b47d33927295a360ab95a1a3fe5682b40ccd91da244843f587e92d015a1699c95a0ad03055c3df8b8f15ae5a0499c918d0cde1ec42b4962b22c211849ec56819e662c7aad0c66f0f620fbaa50d35525ea22ec5c18af31642509e4089224a6ab23c44768f9710223a92768d68119b21c44768942726aa528403485890b1a2e1cad083a5194956865c58d3f0d224ffcad08668a94320148ff920105760dec1f45355a8561e5cb429354a84f5a043a794a11da25a0466c87971d0e509c40285890cce1a44a1594f4a84f1074a13568b882e2ec2768d681206e5a0466c8ed1100a5a262c486669da33b4466c8417284f0aeca13568799fe2dc275bceb707d15a162c496089da35a04a40942b17162e3c5c396471da1568648786db0ca25682b40ccd90fbe2004b40968382ae19aab40c691200b50ac802567d89f2339c39a85e52c7d59ee5918681165153dea7b8bda9b1b003c1524cd9815e33646c6871d19262384a5496712cf642c4212806d0ac64884b13567b858642c2a54c77f10a228dc3db4d8dacf63364057871d170252a43c281ff04122ccc47093fb11ce1094036967d13f22f6c9cf86911b1952a65c38b8119b202bc38e967b106a)) (q (ReplayFast.packedGroup 6 0x2c2453c8a3513de54cc3428f1c89cf2b5c5c788bb0d2246343f283172cce206c3068af1082e0c9c72e949f19fa223c30e8b5484eb056c34880270f1624f413a8667297e158cb744275804e1a440ad827516122e3c49e8b7917024b3c15587e51b262dbc2738bb58d0a1f6470744e794f228d44f78f1c84eb17a48c6415b971e22ec49e8b791702009c3c58b33259e1d3c5a2827502b62b5c7e888bb16120ffc26486e719a61a243848a79249e27bc49583290dce28d40f6901b111d056e13a8b09168a2e3c013878b166624f45bc8b8114f228d44f78691259e1d3c5da8b6f24ae1d3c013893d259e27bc51a8a7917022de43c58b33171e2d1413a8b09176a2dbc348815b2322139a5dac6e72d56288c3ed8f1c89cf02bc273415b84ea4ffc0138691161248ec5da8b1f02b627e48208d099016372a13acb45171e24f45bc8b8114f228d44f78691259e1d3c13a8ad7245e2dbc684925790b621749668ef49a1334248c6522f8dce1a7434f96ab11763f44927892b126e3c7e4118de705b223ba684c81b15ae009c45d83170c1a105c58f8f1f1b3917fe2ff85fd0182342278fc81b0d022f6c5b789f92082488c428885302ba1b840cd90a084eb2d14013878b166624f45bc8b81245e009c3c58b33127a2de45a28b8f17021b9c967874f2d56288c3ed82748bd31f942f44f1d91761a7434f8d1f2da224acb2e88ee8c1b0a6491b8f1d13f1139e306806d24ae544c4fc42758d22206c13a8b6f0d3a1a7c27385631e3e19c29b1c41d2b454c863ed84011d454b6e10393f2a59b1b840bc866aa4af4b6c911d6652137426c00751cf83d2495a8c8c017270d426e41595989ec7242c6164d9380d619ac91d8d9328b24bfa78ec1fb052e0b225dac207062e019c03583b912164d6c5da8bc52a6e0d9c78e80dc82b719acae8815b001a4c84ad84d13808214925e2c3c50396129a5dac90b038630b252bc1810dc126362b1920290bf1af42b187ba903715acb3291652c911d0e0ab86708d7b4b340364275815e09d4306c5d72d6d09d6306826f04ea48022f4c41d062e17a2306d1ff231a17a614c82070591064688a88e4804f009c0c887e110b6479cb0640278322216c49e8795171e009c35e86910bd2477c9ff4027804e2c245c7893d259e0644425885f10b61efc5bc8b810f2a3bd43f1860d0e862dbc0529223287e2d123a1cb09248a2c7c55d8b810392206c58484291a263d8a306cb0915761a443a1943f0c1a02923a1cb09171e1b9c53c8a3513de1d3c5a2874316de1a7434f96ab03e25b5a3a1c69116125afc9228b1e804f2e3c49e8abb16f21e543a7898d0d7a17a43a18473004d26360c887bf157624f45bc8b810f2a3bd43f1898d287e206a4c6c93d17022de455d92cf02ae1d3cad0968515ae07cc5da8b8e8323064452b960d1702295c5c3881711862f144764595a39e1afc5de8595131a550a5e2c191265a4ffa52bc1911996064452b8b1f2cea24f43ca8191015e5b64b698ad7178a426c9f181a908d259949ec4bc5832224f43ca80af2db25b4c56b909b178a4f8a84dcabb163e2e045788e5d00c1295eb5993fe83232aec49e8b790f2a1d3c9678b8f03221af434885e90e8611cc0138b0914ae59c40524a578d224f6c9ff40278d7a009c5c047438e9e1af4348964b27fe13b49b146bd97022e1c40b92828bd32d1449e8b79171e4b3c55d874f0d7a1d0c2f48b089037170c56b45e993de28d453c8b81170e205c45d86e72c96206c86a8a6b14ae17a40ca8b551f0e0cdc447474397022aec013cb871ff21b9c1eb8b87170229e451a964b103629ac2cf80268d7b2e1c5c088171b962c2449e874f07ae2d545c08b79170e205c5c781f111761b9c53c8a350d4e1aa4a12844b173e257c35e90d505191af63e287a483232e3c45d893d259e2aec3ca86bd15ae06448c8874321362c24b7080a4a1371d0c49e8795032246445c788bb2dcd1d0e49e8795259e1af455d8b7915ae07cc0c88b8f015e2c7cb238e5121362c24b2a96671ed21d0c35a81a902ba3be4850843f0306184a3a1c9110ad220a42e7929b0f720ad43a15667978a2f6c9cd88291056599a9cdcfa1273627e25e2c46b08d24f642b48829178a1ee2b2ac0af2d5d4646348860d27fd064635e8ad7171e22ec49e8b7917022aec53c89ef0f2a1d3c5a291912caa2dbc34096c116aa2e4c2f28d3b0c4217ac69088f103223e1ab2ac6bd127a1e545c091912caa2b5c5c788bb259e2aecb70c8f12dc2013458456e18bb25b1c99c88f12d431104b645655927a2aec5bc8ad703e62e3c9678b810e9e2ed6b2390ef03e22d145c786e714f228d44f78b550bca5aac45d86e723c23484447834b09860cb45da5191a3224ffaaeed2031d3a158c99c51918d224b3c55d8b790bb25b1c8c8890b2d7e20a441593d9038615028c8cb4515ae2e3c3738a79146a27bc3a78b1f2c8e43bc5aa86a70d521794b5581f311761b9c8f0888f06965b04261832d0182577261fc44b187d426e58f809b15e11af65c7893d015e2de45c08abb0f2a1af4b7096a12d5e426c584965523215b3641084fd0e6146465c790c7163e4d6c45d88f114a6110457883a51f3a46441b081cf0332517c041823d07115956b5793fea1375b8445d96e3088223c4b7096e32d5e59544058829105603ac9ec846b15e11af65c7893d259e) (ReplayFast.packedGroup 6 0x724370493d878a12923c7d5010cd6516430942158ad60852273c0d329550bf606a9258804f24f45bc960d127a0bf432b80270f1e22645c08ad709ce2eacb3953db91ca238421091150b1e1624978d5890c252eae8f289150856239ca1f8bae89cf0bf449e8657004e1e3cb06889915ae2e043c886430c1e5abc06c80af0b1e59c44018b872abe139c53542fd927a2de40138b8b2da22e040138b8b1022583417e92f1175e1fbcb01805d27b62eac58453dba7b64632b01cb8b122a2c7cb638bcb97962392978d2f12c1a009cb5f96eb184d4bc617e80272c1a24544704baba7fe59e217ecb81004e2e2c40892f11756583449e878f2c062ebc17e86430c1e5abc8d590b3019e134458f866b13f21a446e588f51612110413342fd96aa2ebc0b387bf153a29e451a89ef0e9e2d14af282fd23562c7a17ec6e70bca4ef42658811248e3a0442282cd05fa24acb668936ac0758345c08027171624f43c780af2cce239c8d593352c0524a64948982addb42cc9dd56eb8ac653aab73d1bd0bbe16a43da56e1853248dab6cc8c32b2d2eae0138b8b17565b465c388c3170220447bb86910cce154c6da4bf785ce07941214bab9702009c5c5881114f227bc49e87910f1e58345d58bf727fe2d54b6887ed175e5b64315864b168a1794310967909f613f458481572d1e2bc46a68be51d015b665d5960d17021b9cb688baf038a1fbc3df8b55127a009c3c8878f17ee4ffc5c58811078a011c3a78143028223b406a8885118e2d145c9862116124ef4276918d097215242d396d7834e1ad2b68c93d004e1e443c7960d17ee4ffc5c08b8b102259e49fd8b08acf3231c4764bf7878a011c48181cb0ca232642a086ad0d5e48649e1869697572fdc5d5967897ef009c5c58bab170e2c7c5c09553127a1e3c3c880472c1a19446e58f7714d62c24348844117ee0fa499a85d32b42237c05785912d2215225fbc8c3050a2fdab65c64b0c1557ee11682789757583449e80270f221e3c5c08b8b163e57ec5d589152d8e2f2c47056c790225b1a5d5c811008e1944b658baf1796071c0c18b090286231c1d98baaad9720440579667266a5b1aafdc027163e5834afd802717162e04408960d2d7e2ebc3f796c702ae463435686af27b20a7c1f756bf91ce5832afdc91511c953765d788e6a5e3583449e80270f221d3c5c08b8b10224bc421583b911ce5b4465295f12bf54bc60138b8b25e25374b068b1f17022044b65893d004e1e44af8802717162e1c3e0874f2d7d4bc658f8b81004e2e2c408960d127a1e3c8f289152ce24bc4b6356d18f7e5afab65c4212d8f372c58456bf97025ade3738dae9e07055c78186bca7c71ec40f352f180d25b4c03393e30d7a463417482a10d5a1abc97856918ab6157c2875671975e02bcb3888e6ad0b19441df80d3038e3c22b38d1e5222a237cb33c5d32d61597647394ab01a62ebab2ac20700d94e7627f8b6c932b08ac9ce468f80b62654347564b8542079ab06c027127a50baae3cb8d164257b458555b182fe06041b055a18ba61b6aab2cb4309fe2d1aaa1cb5309fe2d5aa9bce2b11c1548648088e9094e071463355138c9632caa78c7e3131950de10881e310bd50964708a5790ba295c63353db82ae19bc2d693daa07706a481d53dbaaca0faa9dbc2e907d54e6e2a986689097156c4258590a5530c4c41592a89097212c2db538790561eda9a2c8e524ba23846338e2b02fa4eda966c6cd03964d1292bc1e9180d48be0be866aa08700448215223a67211842515005802603724ebc3b9040e09e2428c6911eed009e0138851170e2e048028b09102e372c4eb500590a22e1c5c095c7265a009a39dd3ff0e753c767bb8b749b27364c5964db79b962c5a6c9cf77165d344e4938d1290a3009c42894370fc202bcb6e806900d65ac442993d692e7431c5884851804e1a443f0923b0cd6199c2b1856924ba2144ac5922327b227e40aa95b100d90b3e57d83291591056e57f83291599044659286991651009e0ad8027200901ee6db8b2e804f056c49e80270f161d3c5c08b7916662e3c088807b16122d54a2d84f9117623c48638a5308822c7c57893870c4d01ee0888b8f1176364c0ad80270f1624f447688f110161104167815f17b63da4a7b92cd034e01ec32f860a859f3e849cd89f91dea15ac8844111804e056c5c788bb02222c2447688f1218e294c4058441163e3c745784111804e1e2c5998b81127a364c5aa860d0e9e056c5bc92cd245e2b5c27c86b9171e22ec6448a79146a091441f88ed11e2202c41184410c1618ac3239257153a2c7cb23839b089a248c03a898f12e65a443138111059e1f6c8bd538798ea039410b91a6a1b7436c56045238126023452e84f90a454b3605790d122123bd2917c5e9245d495e18d890b2672128c36b81c92d9548beb7186bd00da0f9cb4c95a1015d364e0ad80270f16364c5c04f1d875a0c6c3c5860d1216129424f81c90386072c03696cb00960b0c2e88279046201da6c9cb450e762cca67ed3212da1206e18d83b912164d6c24f460d8bae5b1a0adc0270f161d3c0ad94f089cf01ac20e82072a4257c472e42758992335a0adcb8f127a2de45c086e70d224b3c013815b04ea2b5c2738b090c1a19ac91d86670ac601b40a8815513f2488c30ec7bf1379183649e8b810d220aac3f28d9316de))) (q (q (ReplayFast.packedGroup 6 0x1ecab3cb8d283a51b46435539801a580a683c1e91a0d437603d802721ba5366a9c8b06a47f528c91f8b2b2e5e2cf291fd5432aca13fc5988483141d472e44f89cea1bb227c4e78e55a7ee39524e7c4ff0906570a03dc02700f6273cab394d8939f01ec5c189cf16062b44013877b16e61e1c5968b3f099222443c48b4f014a375454b973120b3586c58149cf804e01ec3c38789156a2c0c7ad89cf120a227c575845313c20f0c329866b0dbe4f3c0e09459027d330e463888e93c32c0c1978a97072e472a4e7c07b17062cfc0138787165a2da431c877b16e6132444889e1169d01ee01387890ef61e1c03d8b3516f62af43738b5709f2227cb68407b804e273cab3807b28da1e243bd87871986414e57d8aff0d324162661cf5b2982227c4ea905319862c3408890c6a0a72d2c5568b1121ba2a3a661cf7919862a8c5538a81065e3d645eb4cc39ef2569431b8cc32c3e2b74a798ae693ab035c1e1864d13a901ee01389cf2ace1e243bd807b16022acc5a694c1113e56545748a951777114cad5407b804e1e1c4e7956700f62ca457b8b25113e3cd456f407b8dce009c3c4807b15f613e4552889f22222b6a03dc027120e01ec4e795670f121deca6083bd2b2a19ac3c786671d2606842b18bbb0941330e446832f15ce1a64aeb49cf804e273c3bd8cc316021dec59e8b4d0bca1e1c59584f90f122acc44f8ae91cd62a54b008a33162d330e013878700f6273c3bd93ed28da1e243a7905319865ce45528af915ee2bd4560923f09920e6420491e0ae731e247f095110dce584cb9bc5e52e6b227cb99ce3b111d584e5568b1115920e641948d709fc32aac5638e51161d330e01386e70f0e1e243a7889f1fc22b6c57d8aa519862bda7f0c0270ef61e2403d89cf0f0e227c9f690530e9e57247f08aad162228cc5714fe18dce24149f6946d2c22584c654862f10163f847218b9d1545390e72195a5951228cc5424fe18786194c7f0843b038e1b7a829c6e7004e1e1c3c48f5b2b4a2bec5528af9288e2bdc27c862f1c8618948888a8701ca414c0e586530281473e1de935b239d569637380270f0e18343c4874f1d7656945548b23158a0ca41ff81f31b1e0d4c2fd947ca7f32aac570963f158e4fe45465601920a1e1c3c48f5b0792072c32981410dc648640d29600ab4b1e24b9895a5155a2cdc5478ac906520ffc1ce8d70ab4b1b9c3c4874f2e66388426495a51c8633d455055a5950633c45404e2195562b1cad28a8d07fe0e7471057318396194c8df4ebb920a3d6c1de935b113e5ad475d8a8b15522c9456f80ef04424ada75dd7312e663aec59b57338c5e18dc54657319fc22ab4571915b151d5ad60e58653028248640d284a09fc31b9c27c96b51fc21794b3e56b58dce473c555967da2222b828e7c4c9180e473c3015257a4ae0d7ab33c1e10071584e2f29610aaef2c34b3d8c36a9df53bc1fc844518e6599c59b54ef961e5cb458849cf804e1e1ca778d1f113e273a68fcafb15f22bdcb968afe939f1e1c4e7811114a62b7a4e7c7890ef64fb437393210f0e528c3a78d1f2b4e273a990cab11696444c5734d1f8d3259f24e7cd1f2642383c3ec95770046274cb0989ce9fc33f845565577a2ea55dc5518f35155955de37396b52d8255dc27c84f714ba2efab78d563299d55deb5a91110e6229244108bbea9df009c3bd878716562cf45b3863927ee540203dc0272de201eca6cd40d287b227cade407b804e1dec71987870e9e01eca57957680f71d3c01387870ef61e24b78943d29de232c03d9731160a2d445b5869919125304aca8b510c6629c451689e7112253642638cfd18e55cc6013878711965bc4b98807b822201eab98c74f004e1dec3c494ef102e227c89b9642a9df2c0444f94eea87b5bc4013877b287a2dcc5b48b7d167e4a845c1543dade2009c3c3943d168e2cd45b88639283a356c5ab543d8e9e009c3bd96f10f0e50f28adc45322b550f6b95943d165e2cacb3d8a76a87b528ca1e972f969a4fdc6ad543d899250f45a88b6b2e5b1a64507543da7da1f14a1e572b96762cdcb8e8e10ae535c94b945431899250c239ecb41167a2aac39e8ac6ae535c8cb2156f1804e1e243bd87870e9e559cb94972b19c5559e33586452ace5bc4307572b913e5c92aadd55b15f15ca65928b5716a22cdc13a8b4cae4b38ccb928ca92e4f2aa45978ff915bd5c96b8f881709f22adc8888aecae47205c5a857219c6632a2b8fc817165d5c7640b8b40ac332c2c55e961916415356a6a8ada99c74fb47198b7d19c62e0ab8dcca92b915c6615e82c30945338e5b98b3f19c62cb2b8bcbe518e95c562eb935aae270e3c56b571184120b22b87c32911365c2ab86c0f306e55c2e6998b54ae1316bc2b74c419882239ab83d61716fd5c1661988e70e3a0b0c21a401b8416006ab81d0b10cd65c06161817d00d95bfe10395f0adfb071c36e56fb8ad228eab7cc5691e815bde27d8be488772f1c15c843aadeb066c0d28140aa170ee4a85527396fe2dcc58195cb0f9e49cab79c31509394e8e9d18ad0a13f427c5c056f1832e5162b77cb3f2c7e3402b68d11115e55afe3db8a3f0e3959ce9508b86ace33bd4b32566791824c2ab06ca6d0a462952b01c00f0022266aaafcb2b2a032dcc59e8d5b169950fe5818afb15ee511c6735259967e2cdc89b8b229757) (ReplayFast.packedGroup 6 0x42a088fb11ca23849178c328a8301ec01380012a621dec3c187810e9e1504b18866d167e2b4444d96288cdb20443368aa515ee2bfc8c98af48cdb02943368ac911362cda336c8c7190e1a64987844516291506452853991ca333c88a4001804e01ec29c800111f623944708a57058e04447308435100605f40c0866d0dc215a42a085dc822323945f48c2680035b4429c807b004e1d3c000878d0f12580c71d8c8302223954580411182225472641cb0716fe2d0c5bb88c70dce225ca124001ada214e403d802700021e1c728958d29aa58a4a7292e9190539467288b7e800314e403d87930002332c82c568995925cb45624111907e4a3447e8fcd0f7e554c0889011226e2d2a088caf7022259e2b14c0a51605563641f8b01159e38e40c754e5a9aa20fc95880a52b1a34f455254259a662d4a728c53900f6009c0008787160e2ddc56a8ab90b8639443df928d1639000603d80270f2623e4000942503d5000629c94e516022b3c71c8000a9cb53540528d1ea9ab226444b8ac68a7301ec013874f2c365b44a6a85390f1a5394b01cb0316d22bac79a8b4ea9cb539491f96028a735b44013807b2c3609d429c8b0315d6231c2299466a9ab009c03d82750e9e2dfc5bb85390dce1e34a6a8b30ac3723ec47288e12d124452b01d51d28695396a7291e525d223eca8e8b0127ee56964638c86aa3b2044b0d88111b85539613a8b7716621b9ca6ac27516862d4c3178ca91ab6554c241936591f6479293dc8fb1ce54376b5896d28a73009c03d82750e9e1e4c29c96d121ba48fc64188fb0c9e2394ad09114a47f23f4645519795f62bfc7008b049ac71f046b15081aaa6372a29cc02700f609d48f292e911f614e444f8c8399062c04552940715b5320e6418f4396ce2ac4a038ae6990757b4588905f1ef2320a29ccb070906551213ac8f9269501ee01382750a722e0c5818f432d021e0cb4e807b15a22254000407b9e86009c29c82752d025a745b4807b17064204aa98e11169d42067a1807b2a393d0e03d853917062c0c5b990811e862b42840c2752e765cbc13ac53904ea2b4403d853917062c0c013908116e61e0c98650818a722e0c581807b1e8756b45bf4d31ab96363a13ac07b0a722dfc0138f4316fa4204b0180270a722e0c7a18b7d167e1d3c5b98d310f1a09d45964d31804e14e403d8b7f17063d0c5be955321021f0c3a78793156a352c58c889f1a6142065c187c3167e49dc5b44f4380f6009c84096030a722cfc5b9802700f62c0c5c1889321023d0c5bf87cf1956009c3c6807b121222acad595d125653d0e5c18b7f16e61f3c7a150818a722c0cb688aeb08a601ec5c188c128cd3d0e3c995a51957491458c49ada0262a023c7c38f073a2a1229cc0270a721e0c3c096811e8601ec3a7878f2d3a227c8cb478f804e14e43c18f4300f653b4a728f4329da009c29c87830f0201ec3a7878f2da232ac4e7963129c620444d6930d154a2b6c57b8db784425782655ccab261a535457b4caba5aa2b024e7c9090ca6405a4d6ccab15811e3ea7694a3014a538c57f86992c5114e603d8f43004e273c3c68db7135a5abc29c91470cd6065c3c749cf80f6273c5c68b7b166a47245ab49cfada201eca6c8db7004e48fc4e79080a47f5a743c790d1128536deb6880272e7e1e346db4e3faa8613fc598940f24f50ff69918b0b13e628e453e8b8d16f62d1c55e8b5726ca5ce4373946d2d825b341fe8ce91fce24ac47b86a9126d36de7a1932300f6009c3a7923f18f61ae43a795c51c7e36daae2c4ff21035cc4ae24e3f8e9e2d4c5a18b77166218bc26495570b7e072c2dc91469b6f38fc27f8db69c7f22ec5a989eb14ea2d0c5bb8b310c5e1b9c2648703299e16fc3ed857d0d16420471f573f9e8601ec991963129ca5cfca6c4cab902232aab9fc4ff261a2b3ab9ec2ed04855ce64088b8cae6320445bb55a9810a56a263dcb8d16f62cd463d8b56a47f48fc5bd8dd9168d5c6eb8d96429e875cc4b4097391e855cc6b988f432e77009c3c694bf2e73498c0135615ac2a2c02b98cf432e5f01ec3c980272e5e02bc26d8809058a22b48fd572f80f6009c3c996bd8c92182ab4ec6450c15529600794a4acf74d6c9c2d5b109413d0eb3d80271e861e0403d94172cf6009c7a187830f0201ec44f93852c071e0445288ab0cce54b636d94138b4616142ee53859196504ca9693850dde1f0cb018e5f26414e169c28b50a827528c5a994450906504ab3dc07b2a3a3d0aa6acafb288e5352a96c8932ab654b2a8ec027113e1e0c3c08f5b2d0222b4455923b24265a7438e820525de15a42b1951d00da020c03f95b1019a055490c81090161580eb3d8e0eaa3b20ecb5f50dd970a2ae47fc8aee9e874fb486e9603168e2d5c2f28b7b00f62e3458580270e9e51b44089137166a1e347a18b89113e54727a1c07b004e1e4cad295c69a63193c48483bd2b425af49ad80671e860d7c15e849f094e53ec0e581c301ba516400a8d30ada3227c0135603ac0601ec5bb80271022227cae24db7902236dc580561b95f644dc57b560380f6536401393ed113e13fc37394452b872bbc1978cc2ab57158c33355a58c9e24241de95a12d7a4d6c1af8201056e0b1415e8bb70f6e1eec24f84a727fa0bc42b481c300195476a8e8af29bb32dc45ab862d166a13246ec50dda1ba)) (q (ReplayFast.packedGroup 6 0x53a4641d507147e1eea527c8bb20a6320c44f866b028a34bc58a8ae707f2293a697c8930d0230dc671cb111e6a2b72641c8bb13c32be459d8b371a5e2c3a227d4ed2de1056ea76844f13c2320c0ad9511162a41445664c838d02533a4f0ca93226a2a22227cb3b161e2b1c8388a8c87fb464c549438387062dec5a38b8319064fb403d8b57089e24241fe8b350ea6469463d43fd92122dec58593ed24fe193c5c688b90ea20e2c1de83c715b20ff48268abc889f0e0c5a38b8319064fb403d95c716ae2dec5c189051f0a469459a43838706113c5b9889f2b8a2dda227c38328c2227c7f08b3f19060e0c2278d4f165a13245bf875d00f63fac57589e119c53fae48486531fd527862298b4f167e2a5c4f08ab51baa2b44ad5866b01ba542a6a7c90900f6193c45c83b11a9d3f8644f8c83089e24241c1807b1fc242a445c83c92b8a555a854c65321513f86641844f12120e0c03d864f1172353e1de83c71a9d113e2278b7316020e0c46097312aba23ba227c38328c20e0c9f68fe1113e1b9c1c193ed09fe113cae150a989fe555a7f0cb7f012e2c627aac6670cd610e49e7864f008e3abc36c85509ea323044474e5187f2390e1949050889f13fca2243b58872151c25a85ab0a1d0e0e64193ed00f624141c1838b076a390c1d8927f077a0f1c1e48e3b089e2c045678f551529113e71d8ebb089e2b045528a8718522bda227c44f15924984556444f8dce32f42f28c39273a3f84b558c1b1ea2583487e8c111ca2113c55490a915893aee75d8ad09c87227c7215125865229fa721cc8307060ed41c58e431602511c57a8adb224a0f0c1e58ac11c76548c552512595f62c0c543911915ee3e16327912a9c870e0c1c58e4316322bac5a78443065e2f5c54b83c307964162721c3831c862c5c5748443065e3e141e58a3315653e161c58f849c874fb46418383076a44947218b1107f2456c1e183cb2c25456e571832f16220fe4547905122b62b241e08aac9c870ed4482807b1c860f2c89595c9234b18bc7284e438716241403d912b1872390c9ce512b920a176436d5125a7da320c1c183b5120a01ec315864f0ca64e748928b1115c60fe4197951d20a20f045645125a7da2414315864f0ca64e741c58e439ef23f8471d832f07822b7c7218aa29fc32f5c7288ade876b2cfc1da83b1077a0f1c1e48e3b27f22cda1dacaf9167a0ed457c912b167a2be41e183cb1fc10ed61d583b51fc10e0e641807b07062c0ca2389051172193c57b8afb0ca62a1c88c8ed5913e2b6a75dca97165a2ad4614c39d23490e0e1c188c1113e30a265dc31b05020a0c0f093190426129c1628ed49853320c03d89051172194c327804b29e630a455a8aeb08a62782614c07b1906241445c86530c9e30a4a778b3c985301ec64189051172194c327804b29e618ac9f68cbb2e5230a49ce951d224a38ecad58ebaaa3b2b8c8ad8aaca9e70c6c140828303c2090c17782ed10ee1b5c2524c2980962a345708b372ab60cbc0778379042e30a4b1f4383913e320c03d89051172194c327912b07062dcca77cb4d15d22a54672c06316550e0e641807b120a22e4329912b07062c6454b8aeb23262d3a1c1c9051172194c9f68ce5070619aa672c9051172194c327862b1c7633945618abf1506464c5644ce5aa223394a068a8520a22b72a06c38d07222a22672d51119ca4e765458e51151d44ae5878a8d09022b8459b832f2255472e1cd834e9907320c8e5927396e22d9c9ce8b68a397320c9f691cb24e62e0a95ed41d2cf1472e6419567190653648e597311c222d3272ad5651679320e72a8aff16e2320c58a83f9113e19ac573922f828a293a8c9c32f20710e0e06e836106c60e0cb805047858601b272acc832a3e320c72a95630d022c3ca7995a69cab320c9f6889f2a3a3606a778afa99074fb4b688d8107160f1c1d883c92c52320c5b88b6715fe2b3479d8ab09907320c9f68e550d02464a6c0d6d127da36045b88b6716762da48238b4b02b64492728c6e709921d4c89b85bf0e06202c95e4d8180f6241c45c862b2da24fb46c08b832b9658a45a7940d0636385c8014d8180f6241c45c96d127da227c33586671c7648bcad396890caa3a4c6c08e51168d5a269f6972b2e7548be48388b92d1248bc32a831b1d2632dc25384a502fa068421e8079058609eab44d3ed2d125cee5bd86e72e5f51b469a5689ae5e5a246c78d1eae5f5cbc5634d8191761a04641831b1b015cae3408c832e560c6c2b185690bb621e43d68876ae5f4fb45a38ced15f15b46483807b077a22e433586672e765b449ad85630b121614b97573b8cb203741b0935b0ac616242ea972f8ab621bc43c82e510790376056817b01b95c1e45d83bd19de5b461b0812b28b20684250558d911a2f0aab7c32913712f0e5e18360a9bf2c84ab794deaaef2c2c56d94e515fd5476a8e8c371e6a2c42a8ecae3207a2b72a77cadb29cb49e457a54d5a9de55daa12cadf2e5a2b8a990cb6715622dac94a8ae6a4c30ffc6b84e559caa2d5a917c8b90caa464c336cb3b0cda2b328c9cc832982511c5608c15150d395671d8e5196f61b9ca368d329907530457c4be98eb62aca52bcb6716521b9c99048b1a83a498203dc02700f6000471888b10c1e19ac305817b015e2ebcb12466d969633ac5494541ae0e2c1a000c02700f6) (q (ReplayFast.packedGroup 6 0x4bea81ec3d72079275e18a89d6ac271c84aa953c3875a4f0a714c6331c5149962ec926493d3240c4f4539d88e64e72256c575095958461d28c94ac0716c428452df810e4b7a609c9031825470e25991c2a4ab304453c8a3513de07a40f681f303ea2aec5de892b0636245c86484fb153a1cd4398862501da4952864c3c5219116062c084cc88fb023c048847cabd71f9c38c55c980f6572458455d98896208c47a55c980f62c7c9ff90c6a4f70ca4b854e738fbe599203dc07b24f639ca9bdc7e70e2e34be69787189ce701ec73992e926f6572444f951d16062bfc57d8af515b62044ae255c9960e2c74ae3c483218d571634c9224aa3b231ca8e55c38fce336438c55c1876a1f9c38b871909ba5c0a1dac6550cce46f41da55b991be3bf488a55b7959a2a0c3bb8abeaacf57ac575551faa3e2db2a67cb0315fe533c57d51978b12200a739c07b1ce623ec47e937b113e465aab2c20d0e31555e2d5854eaa532a5c5428a950ea25bdc6f355238eb23fe28cdc7591a2939ce739807aa32f466c8cb8b06aa3f2d0c5a98a9b15de120c6dd551d9ef2519aa6bc8f924b94c869908b68a6fb21e478985daa6f701ec47c8e72a57b2cec5878ac720c22a327ffcb19162e2c448d28b0c9d573aac59b4a4f949e1d6c3ab8ab8949f2cc43ac8aa8870743dc105828304fe0c3c1214145960a5914581407b870601ec5278145077a3ffc4848feb1172193c95e935b0cce53a42c48716a57b0d8406e866aa4e32be459f8b37151a2b84b1f80ef256d3ffe7ff95b71ffe49c45a78b53257a3ef29a3cce116a14af64089346a4e3227c7ff927129a22bfa938cfff2a3a3ffca6b51fd841657c2687c5f11a1d43de10291fca0a753445b64fff949e5b440a2c89f028934d683a8e10828b53b4527838300f634d47f5814516162d5c56c8af31c862a7a67ac2211c35051603d8feb1c76051459b8afb15c62b2454783ff24e132867f587df1296599438b864f0bb24404934937a828b01ec7f58e3b028a29345818af91412511c5608adb150e18c405f839101de045c8948c9f1c3618948d68937044213e49be414580f63fac71d814515a22bac54b845321ed051603d8feb12123a4c2f288bb1c76051455f8a8308a618c407783730c4a0e2c27c88b90c9e2b120a2c07b1fd60ffc0a28a850c6202fc1a98fff19e905162298ca1028a19aa749cac715c2556c8098a8c9a6b3a4c5858b831a6a5ce495e4d359d262d5c5a38b710c5a53b4527838300f651b469a87df12961c5c85f84b92b7134d65c194ed17121bbc69a4e939d26414ca88caff29a22bea829d4ed20a63a4ca88951da9a22da2a88ce9329af22eca688ae7197e2db2a68c6992b82384295cc6552571533e8408b04a88b2a6472b8a969d27293c1c1807b25c63a4cb0152e38fbe1c5c4a590bf24d24b8c5438af915fe558ca238c1515814b8ea7680a4a4d3241c8d0831b0a6e21e28becb3b1e6a2b8285fc65524cd3a4e7498aff15f6385458250818d323dda829d5a719da2b22749c07b0706293c48394ed1d260f2493386551fc20c6c0524fe18cce19aca748cb70e2e4034400887712720bc441e4e93a9da38640524e4388a6404a70cc90706360f1c333866b196e3a4c71684a70e2e05f44004a4f80f6293c70c8b0b17062d1c5ab8b210bca390c7f097391b953f865ab8b83120a3e1444f8e51166a49a45794e439c32390cae38b829c87227c52789051c322b64a768b47170601ec721494b92963912721cb2116160fd47218a9f2c323d6632994449c33227c1c18a4f1c323d6445d8fe116062bd49718b069fc30e0c5278e191eb242fc03d8383149e38647ac92611fc22bac5bf914515693f866e588112c2d3d6603d89051f0a227c8ad8e5129ae227c9308fe11eb2224cb088b3e9fc32c648298b0e9eb3227c93088bb1eb25764a9485e51fc22bac19796389fc342047f091932c4257244458aa3102e1d6cb8d5081950a28cc5404e518ca60f0c45c4e19913e386445d94ed149e0e0c71d90811ca22c0ca238af515822b6c22494d09ca342fc03d8e51299e57b45a94e51aa2238ec59f8ad115d63944986838d152e45f432983cb01ca026c1a781e901661c6409e81c72241533ea6795ed15a9533ea6785e51c7622ec22295ed29a22bbaa77ca8529a3223c39591d0a99f57b45a150819c7622eca7694d11c32420485fcadd20be37f2840d0811c3353b45278383113e3862722c7df0e2e1c64a7490be9c3301ec7c289051c76391470c8b03167e2c645688aeb2a2241441c6917d152e03941a780b3299d391671d8b3715f62b8c5888ac92a22110c828838d151e194c7229445879622e270cce3b288a19ac75e93cf299e386457a8b0f15122b745619511227f0e4489f54cf920a194c45c83cb1eb604ec0e3946190021c5ca748666a88b1f7c4a595ab0e2e1c642718a37176d4e76a0683951505386671d88bb1c322b0456d824b150d3866a888e19273a2afc8288a84a73b17948c98e57153138665638ae11c322a32934d119153d293e527951ea09b41345fd526187824c528adc7df0e2e1c64a74820d040a4bba89ac0c906c1252e3ef87170e3253a410481ff25dd064e27c85e5111e0d4c6ad86250de21bcc05c8193129542a61059268a0a72c445448b0d00c62b72826c1e901353f8644786ef2c41353e1028bfa9a5f) (ReplayFast.packedGroup 6 0x1e0c44f8cba8e7b2cdc39e8b3d113e1dec65dcfeb1d251cf618989090df21cf465d8feb03960f243298789094a3d6c232921899771be40258e210f1230f61e38cbb23411cf618987870c9e3a2c8d0882b0e7925ce19c94ed06a625cc2f283291ea242b2240c9050f0e176461e41938622064a0adc0010d2212040ad8b031a6257248be4d3182b62c0c6988b8293d3367458c415b91061a4419c86e70dde056cae489e916022c144768811160e1dec97149e99106056c43e86e71d9e535434896c7206627a2b63c8832bc75ce447654d790222a6aa6ac691190e2d0a767c3391d9e1e1ca6a4ecf8d220ce4767877b29ab113c0524ecfa946557a227c907078e0c6c78a86b503523b3a0adc6e711061a4419c815b1602113c4f0cc87160d113e64b844f1615056e7b486ef0dce21f419c815b1ed602944f0853b169a2d445ab87830fce57ac51f87b693c3056c4418691113e3de44f089e9990e2db24f0c88318e5056e37786e710fa220c0ad8c9729ae38ca0adc33913c202943c4815b257a27a44a58b8920662daa4f4cb7b29aa2d9a0adc33902b627a2ae4d53125d238caa67ca0f1655394e43b8e5310e11206240943f967e2d3c92a8b02a2fb431c58c448180021a44240917d287e2becad28b52a87f45f4a1f95ab25d2533aad5cb0715fe20447088b0aa87f50fc92ac89b24a950fe8be869115f256945a1517d99961a448be8afb288e2be457f95630c5a3054543943f2b170f2432a89e4a2fb332c8be833929da4954af18b56a4ab0ca47ff517d966e227c8be5191801a00448c8448180021a442409255160e2bd444f8811244a2b6aa6fcec125b3227c2a052558002120492a52bd8caa011c3c68fa70d6a069c0ce8eaea4f70034008800f135141465889051151d49563489544a323003c5034521901a2d02240c0010a42120458588f924ba533a7ffc8c71a653c361fa905089030004240889b0a421a4419c8f69014a1e2478690ad11f2325c44f8ec11ef2535c7ff88e111ca0fd4633817d0cde16b441e8e5310ee0bd423b838d15c62b7c8d28ae8a15b431c5904f0d93d2227ca6b94971cf127a6a6f8b70890314845a38c97166e27a42404c9791f24b9a4f4c8f9067238e459e80a51d822c8ca6b971d2271120619c889f09024af230ec58d0bbd14864678339089e225419488c10a4234cc29dc8cf2b4e30dc58845218d220d4e8638b0e83271e2443841118bde223a000c07b00022e04ae48f0d02220d4c5c58b090dce2de437789e9171e2e1c4418b55168a226c19c946b197e2bc429d861d07fe04344f78cbf15e20eb44088329146a325c59987570c5e13e40c9873703d2085c38f827f097200f42904c97a476072c1d68651008e1b747848c990b9a03fc055869725b2566229dc339113651acad5923b2ba219ac0458a4b10764f64ac5815122410d4e37386ef170e2de43ef890b161227a45c783ff06522d1419c8353192e252a1a9c89b153a02fc53f834f06a62aec1c581e906361c7c14188790a76012a088cf0d2b9201ec0888b79199e49ea37fc31504124322089c89b017e3754856835282233c34ae4807b1612000408989030221044e37c832917022e3c1ff942f168a226c5aa85e5121646945998c970bb22a74af280bf14fe3754675834f06a62aec265868b071607a437f925506361b840748283035a00f40894f0dab923c3403d8b1f16122e048c88b79127e57b45c55191ab923c3403d8b09163e2d545a28b8100024644b6357018ca2070436f56c7ad8e2e2a8c8c3f5065223fc8d28b330bb2414436d865115393c3603d8b8124f61b9c37986f116122e3c4608b1f168a226c7868b8b194649448c856f789ba01b28c8cb8f118246443448d9ca3230fd41948a3514f227bc0fc4f0d80f62e0493d86ef170e1b9c5bc86f30de22e3c5848b1f07ea0ca45a2889b146a29e44f78f0d186e1a2434581f89e1b1f7c03d8b09000257245a2956f153a39cc194889b06720aac69191911576143c4a589618ca2176478641f9913624ac497891712c202e41a78353073207e293dc07b168a226c5848b8f118249eab55cb6f171e1a041ff888311362362ae4c07b168a2c24b5595c898ff175463f56f1913603043418600ad572e04b5593ff2b495b4644d8fb92d822ef481280c10c015b063e981f518095aae5b79033171e332c5c55689971e4dec5bc506f913641ba2cac0330b2945be44d916e832718bc0c94175803e05d267ec89119f924b640f892ca3e7328c8f951c5808e4712841c8fb21054c1e3be9306a46710a49195613907e584a907c41f241d333e481916b199e309a5f1c37301ea03cc5f1506f873641ba2cacfdb0b2945be61d916e8327226c0c941759fb605d289bc75d226d473e44b91ce987f22ec61f45ff913617faa05c89d281516fe31785bea3e723048f951a5912e469265dc90b19753c0e781806ca38b192c8e2558d91025632b22c0672319579e9f595e6a107191484152cd8da24b32b00d6011fd50c160488304a65722f4995533d88c24cf28ccc01123314a663d89298a4ff241c93f4bc985422f228f0c89923c1028619c80a0a0a3226c82852a98da64aa27bac4611ee9102e448840aac731d54b60563591225aaa927c895249d3ee644b8fb8ac4301acb1a412f80d604ba9cbd3970279045631d8114ac33224c94952fb8c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x450a2e2c8c7168a2e4c5c08b790b8a2e3c6658ca08b8b2d542f288c720fa2dbc51a8a790d0213fc39d88ed22ea208c49b898b0c4246cc39196350b892fce1dc931497871e1498a4b0586a653f252bc44520d1272e3f8930711cd230610590f705c30a0c13f82e104851cf68c98a9c86a701ec348943d06a6000439e88c12b9201ec34886e70dde272c5bd8b892d8e0ef452b49cb80020d4c46089cb113e544403d8f6b2b923da4377887d160a2f0cad38b511c1e1efc4e095cd2d7e2e6c3db8563147e432a5e1c07b0d22534466f4b0580f61a4477f49cb80020d4c460873d0dce220c03d8691160a227c4e54b0595f62bfc5828b00939700041a988c10e7a2fcc373888910fa220c4e5807b0d22241c1de877b117218ac5e18cdf94a62b9a5e1c68119c60fcc5e149cb969a2ba44e58b6697e71b9c1de807b28862cf452bc7df1ce61dec38b86b522b613740d4935b23b91cf646095c900f62b045648acd0e7a34d456c48c180f61a44a1e8bf3247e295c46095ab15f5230644f923f14ae01ec34888c12e7259e2460c07b0d223a4c03d8a570d222304643905294af01ec52b8cdf1da92c1648383bd0ef622e48408e1111e22c1440584410fbe456c66185370e2d337e57d8af915fe18b4a2386911a3e562c5e98a8694af227c03d86911d2648fc03d8cdf0d6a169c2da8f6908e2330c9f68a572e5d330e3bd8907077a21bc3f9967b1001295e66f807b1ed211c435a85b50b4e16c46618907077a1a4452b877b089e22e478a886f06321fccb358ece94af330c44988c10bca3ce43c4878714ae2e74a124f399986224c66f807b1ed211c435a85ad0b6a169c2d88907077a1a4422788b91e2a21bc18c8ecf2b16295c34097070cdd3b3e31591ef1d9e163c1f9938500d9337e6618907247e0ef403d81a9033a227c25084a507e610a49ad84271e724fb466f8b572b4e334a66fd3ed19be5cba79cc77b10021c5c26e94e91285337e18d807b0d22337c3a7878710aa4f5cb924cdf920e22e431588931d9e562c66f8a569d9f1794671956115cd338e4498cdf8d02334a661d23f113e2d1c460807b0d22556c4784bf380f61a44560873d2b4a2b5239ecccb29da02943c4844e86a701ec3488bf306a6220c03d86910002330c56089e1113e1cf2661c07b0d22227c8638ce316290d4e03d869106a62fce8be8b0292e7337c596435380020d4c560889f15ea01ec3488adb0e7a509c583473d80f61a4413a952516150d4e44f83528a772a9ca918adc86a7000403d83530a761a4446393548a7701ec348853b04ea436a29dc89f1ef214ec5ab8f7f16e114ee46088930a7634cc1978add28f630da1a9cb0f00f61a44863400180021a440ad8b4517022c241a986af0d5a4f6401388c70e7a25cc37386ef16f22e1c5f98ca1990e2e2a5f9c90b06261f7c415887092e7231cb87473d82b65614000435382b62c245c08b4500021cf437386ef16f22e1c1a996ab0fce332c4e0956d2b991cf60ad8b0906522d145aa85e51136330a1a9d4fd02b70004348833902b61abc356897311060d4c58192ed0dce1bbc5808b050e7a2784537c77b19411cf65808b0506721cf44f0494b91f63fea39eca6f1d9d0d4e43e88830d5a1abc34883532b921cf45c183ff1e72252c5bf818f11ae3b5c3df87cf16fa57345b994e90f061c5a4a5cb4f167e1a4419c8cbb152e423c7fb473dab9221f444183390dce1bbc39e8f3912963bfc0c78783113e3fac643945092970ce465d9051113e1dec4a58bf2a0a3533c5a64f3992120ce43278f51031e3b461e3878d11710d4e348835311f63b44aa24eff8dce220c6438b769da3325c92e8e3286a7220c34883532a6a23c21a9c69111060ce437386ef06a65514767cecf0ef6252cab588f09d9f557447843538d220d4c35686af2a8a193c377887d067224143c388b91d9e09ac3df87df1712491458d426b8c9e24143c388b90bb2120443c8719001e0af4135820e9d9f0e2c373888b16f62c5cab78f391c731cac6584a6f8fbe12024b9d43f0002056c35686af0d2225cc57d92ed14de242471c953125d24a34665916b16023b441638c272272465c2c7858d1dfe2bda71ccaf911362bec19c946d2e6d29be57c833914de23ec47088e5058e10d40c08cdd0f7e23ec3278fff0dca2c1c2dc881111da525c3f38b010ea2210a537ca6f19bb283c57b4a6fa8da278457a8b0b005212024b9c00102b61ab4348832912e623ec47088e5058e3374a9892e91996309c71c9497232e163c2c68ecf1dfe34cc5928b53169a29bc5a84eff8d5a193c372949b091e22e43c692cd0cde143c00a8efe9d9f525cb8e889f2ab623da66ec8fb11c2239416383f30672398421a8181030633748568ecf0bba1b94329925506524142767c8c721e2227c7bc8ecf2c2d0f3645c889f079943c695c889f1ef23b3ca2850ad961e2d0c46384451d9f204447b4cdd91f623841948c970fc238e4a4b8ecf1a662c44b918cdc9fff193c8784ecf961e5c7466e4973865200040ad86ad0d5e1a4419c94ed12e61cf47678fff16ad3d4665d87871c413b3e35786ad0d22230419c89730e7a53b41948d33113e3a4e5298ae29c43193c2ec91a11a63012490a4cbb92123fac0e583c90ca6562c3c48f5b2432050c0a080fd0d2e0384189846522b11cf68c88b47166e53b439e8e552a5e) (ReplayFast.packedGroup 6 0x2c3c59d869920a127a6555839915c258fc493c327196117fe34386c08a4b2b1c5878b43192e53b45a18c97168e10243bd85252e3a1f7c38c81e901363f2a292cb3b1686325c255ce11168d01064f4804115a22b245638acd159e2b542f2862d0d32188427d84fd1376291469d8e8117ca3f3a020d08700822c5c5b393f7169a18b42f28a6913be2dcc31084fd09f641747e340f1888223d202fc7510c5a1a642f2862109f613f4b608ce92da25bc469d963921aa24bc5cf80f1123d01060208b11163227a458e9087162a18b434c85e50c4213ec27e8a51138e34ec7408be520c5010684389e900be587425589d314ba28645a78b4b16a61b9c3a8881114e240443df87d10fa633c431c84c90b821d443738c071bf614940f684f30bfe1a0c81288e71256249c1f9891718020102538c9e90956421cb0e8a709837158c4c68c1a876b1e341da4c1ba442282a538cb53169e20443a88a1914ba274cb608a71155a0e640f982ff19d2435483f825b09865a9c5de892b124e245c00e832d250129c659282450f1a29c495e83b494e32d2c50c8a5d13a64002255d08700be58748be8a7116d2306c55a83990ebe12ac26481f323c235a41f990e889572ad434c91d50c5a29b451489e30ebe0bfc0f983990bca33a48b7825b0c4202e405f801d124a249c8a99317095651f260dcb690d3218b451489e32c3a091460d85c10eba13242f28dd50c06149416b80b9008224948a9891703da301a60dcb69165a1e3412286990c5a29b451489e30bca41bc69d8621152e03942768047079619548708015289d29c6843961d000229c45e086e70bca304644783271f8129c68be90872c3a29c434c91230ea2306c6088a41073241aa608c62d0bca1a6431084fb09fa41747e2839905fe07cc2f287510c5a43f4674916f2da2096c05f906694e3421c8be961d14e218b43a886e70bca306cb068c111bae34ec6f48e8109f62f946a6c89f15bd29c6843917d13d2017c28887512c3a306c538919f0d3234ec40885e50c5a1b9c3a88c11048a43f4398889f1fb618b4837952894e3584c34c8d4d1a7e29c26a6c62d1a9a1b9c3a8873109f6379c2f28c11183623b45f288c31ff945f64f4908716da120c8be8b7ea33f1e3495e95c0a2fb18b453a89eb0bca443631084fd09f6417481a508793d22cdc59f8b3b1686204434c9051161d41761938449071a2f8a828d2251f95400654793eb20dd017e4f4805f1b3b2b4456792ad15b1017e4f4800107ae49cc6ce8b5717062d1c4f98a7d16f62e34a0e85e50c5a188427e84fb00be3a045f2889f1d253ce62b596489b3b49ccac786811b3a37dc58b4d9d8d0236746fb8b189b3b4174aa149e9800227a447c91e693d34434800961d000227a45bd91ef285615a433781572ce127a645d90511176587479c8d9d0bca00041eb89e916d21b9c8be49e991761a044f4905d8c5a1a0445d9255210e31ca800c89f20022afc5648acd158649e456c50018002400435a81a3034e06a444f81872c3a47745c18b7b0dce4174a158267128615ac7b38ef92142467c05851dd9176414445d961d1e72367445d91dd0bca0f5c373917d24ab22ec4e8907d141a29446398e1105ba463c22e5001a00244365648acd15862b6493c8fcea0035874000910d16ae2dc45c18b4716422deca0e91ef110e50ac800862d0bca29f44f9844917b648ec4fa81d7044b0e3422391d106e6089431051ef97061b9c44f905ca21b22ec8288f39117658748868d9d962e4fd46ce510d917644348eecb192b963672886c5e50dce44348bed1431f81456e47888ed0882202c7d05143917635e2886c8bb13a2463c8314f39913e3ce2878cdf716ad1d0e2b487432ce1436ea158d9ca15b52bca0e88eca0d32cdc59f8b3d2e3a2c8c3a99720a0bb2d5c5a38af320a70c9c6995051ab4e36745884ff7a1ca0254821937f24f2476a7a8c56b054201f279ccb3716762c3c5a3927915c13b3e32787811171330e03d86af0d5a227c1de89090ef6338c45c915b0d9a1b246618313094a0bc443b4cc3907a11c466149e180f6227c34889e12b7a48fc7678effaa862d32767ce93065e39549f688c71dfe34ca749d59f15e5278603d889f0d2256f403d889f13c201ec35688c7077a242435786911d264dfc9a8831310564aa4253935b0c1a3b4a749c07b0d5a338c3488a531cff283c56f4d1f8dce2e724f0c89f0d222782537c653243127865298ae086a701ec34888c706a6278483a88ec93c30514a9894ed158e2b24568889f14de38eca498ad286a701ec4638ac915a2051435686af0d222b3cb0e835315aa13fc56c92e9113e52521a9cac715922b4465d8f511872356c562414580f61a441a98b0315822bd468f8cdf28da278403d8d1f0d5a1dec671889f22b6051268fc07b15f22c0c57d86ad0d222c0468f827511f6238458388e50f7e204488a8e7f2272163c2c68de9154a2bdc276910c9a3f2c0c57d8b0b29b23374671c7870e75337e47d8538960b1e0c84a473b920a193c2ec88b923e24852394c3c10f064c521a9c8c706a51716ace8b1686a701ec348905c80030d4c5a28b5517022c245c985e527fe231c000872911d900061a98b551612000456b8b0527fe009c5b785c5118e2d145c08a5315e20e9487b8d3b141e23b4478908101ca2ccc4088441170e0e245c587df1786)) (q (ReplayFast.packedGroup 6 0x57c8ff83590ac602c47c086709773496c10882c3246d25460e98001000a25441508bb903ce2f9444f824105da0bbc6464be58002508420e841f178e3dac8c64bb9800200140e98951134a4fb415081fd0402227ca1b86bd0f7e16245fc8f6b0cd205748458e9d07e63a8ca0449a58542004c210920728460fbc0ab8baf2bbe5504a1b49518002001444f8727134a25441af8365078603741f783eb053e4b442374951a3fe10742b1895127fa057c4c18671138257324d2c001134a084492d82c5058655041f449a58002081c4a893fd02be260c8c689c10d6a573477c856323fd260e5f6880892a315ac4a888090b1e48ec4a189819f061ad24a8c56b29d51c9e21091e50e4e24a6454835e8e4f1c9c10882c52a824d5a393c20719261fb478145fb8fe63a121ccc06900ce20120e9c001000a074c1cc85fb0ef6227c4928727002e08145fe8069083e055c35e83eb053611bc042856f09191c9e492942b0e4e22f2492c067041a2ff245ed1ff00da055cb2947278fe61c5c2c384d7244227fc4fe8cc7140517ee1cc8001000a074c44f85fb162a2b9c22487268bf750ac34c94f48733000400281d3113e0e643bd8e390fbe459438c82050bf65b8c8ff951708de3be45ed807c8bf7158c26b922113ea280c4fe927913fd0e6600280010e52074c44f83990a4a5b8c22085810e4e17ec5878b431556455454647279782519a2fdc5e50c5a17ec97c8a968bf717ec58e8eb3164117ee31685e50d3257145e994d68b030f0c26645258fd25baa266d1ff24020d8410680d300d9111e3c08ebe87332b9c12dc699294108963f486bc83a7052c44f8421192630cc3fd87fd02ae1af4623909705362f74237414b8fce324a020c71d015e1c62002c00515922c4402095a721e10106002804116222d3c000814b0892074c5358b5083a71f9c858821518364cd20a5c0051f7901162258a6a800b01040028ad116320004022814b1706572c6fb414b9016325caa987e70f6a158c99b404596d25714862400580820004002804510162044814881716da2dac3ef8e730e3245943da87b720860adc0ae8f5127ae36b477c81a7134901160008041000a052c29281d31642205c82f8b1b008a38e20e9c5250c5a074c34c88bb13a232d47e741d380020104002814b101614942f29739283a1deca578efb1c721f7c73991650e322e6c3db90e509c628dc44f8dad15e64af48b4414b9016325caa987e702961ed43db94e905320a845e6414b8fce1e0438b84dd266d045685082a4808b12e46cf401da83a4892002c5250bca0104000800515862c5444d862d003a01145538759163a325c59095ef097238e458d889f0dde22f46bc8adc808b2c54b968b15161a011432a83cb257a34ec0728eaf1b5a074a022cb150bca2a2434c8d5120c5007658a862d14a2271c56185e50d3234ec97e862109da007455390d5113e2b74193838f01ea0884079837108b23e1a00ecb0d0f02039458a862d1136007454481150caa325c22a84b92bdd00760779062800b14942f28041180220fc0028acd0c5a1a6469d92fd0c42039456284ed0f0201143ac801d1541011641f80451542227c55f8e7101530e4c110888b196101162f28acd0d324bf456287810c5a18842768d3b01ca007608a889f2b6d001629285e50002226c0028bc1003a1bc46084005980200143ac8525113617943168c3b008a290434c862109fa13ec82e8fc4808b14942f2862d180200143ab874f107e010402280a90d3234ec31080e509da353408ac3cb008e195475784550a9e074c26e80850bbd0116292862d180200143ab875900821be40549079017e0e6c0da8ceb1baa046c33f80450d32314a054c5e50c5a0c9c1c6869919621c9c3104005800a07bc00eca6513b600045e0889f15ce41f482e40058a4a300402080a92e5a1be400285e50c5a43f444d8c3b2de207bc08a8fc502960a3c1cc82ff21aa19fc112801d1772180a0f7c4fb2d250076492892b003a07bc12d42258df233c42668dd713060cb4691805a82973f1486a8580822b1794316889b18760c9c1c6822319720c9c5208224800b179431690fd113630ec05f839b036a33ac08a8dd5023619fc0748cf12e5a011486a800481531494b96889f008214942f28c01107e226c3168c3b000224a45f283cb0f060f5c0548adf233e011c32a8d3b15da039468a8eaf03a6085c04193768153179431690fd113630ecb7886f90cc20c9c22382231bf619fc05486030166052cb0682258d321124112414b8796011c95e86550cd64f3c09f40a98446179467885fb099a00144c080f3015225440a54dfb844616062f2862d21fa226c61d86f90bfa17ac678858097cb244c5f28ec1113e33a456f4929848a18b437c8dfb017e0e6c0da8ceb1baa046c33f8cf12e5a01160228929099937ee44d862d1876179451e86990c4213f427d905d20f1160648b89810b01375e37c800521aa088c7e24cf189f612bc3984c018082375c29285e50082226c678852511361794020862d187637ec6008be49bf7226c46784090d02367c25c8dfb1c724bd446c4e398ef613ba6fdc8cf21b537a60ab83f09baf2b3456a8c9725c933c65b68c9716e23f04674c327071a38e48a14c01992e29d4241910c97cb29f4a0e8621113e13f427d905d15e529c644f951e8a4b010459f85251022) (q (ReplayFast.packedGroup 6 0x113c92d45758dce1d4c92b40f183a6001402f8ccb27da1d0c4c08743000a017c66581d30002227c0788e9729f22cf2078d3ed0bca03c456689db14ca2d9c5b58b7126422b9c40b91a1064e44e43158b292b162fd4af38a930aea0e440778bd3227e2f5c7708c9f0c4a103c4c240f181e222c434c8a0f134a562c708881712511d0e002805f199620fc3cd889f13ce2682227c90706361e241e3844f0e864634335806b00ce1f9420b815d22ca21e425380770bb64b240e749a1945229b459f8b6915a22e0cae58aeb0c5a22ec1938d3b1fbe38447728c7306d63b9c4d049e780be227c0e980050002279c74b8ac7167a2aac570838f064e27f4ac596ee93fb2b8437391131645279e02f889f03a60014665883f08e600044f38acd14422d9c5b88ae70dce0c9c4f98ab1288207cc3aa838f2c7207c412a83712d9a116c18249f38f12113c5ed923b13fa463415081fb0fca58824f3c05f113e074c0028ccb000203c44588699141e241c4d287870d0218b4708880b20060c649eb80691e465b924d2d425158a22ec8c748b18c5a2ba434c8dbb152a562caaf40f18c5a1794a0e93e92b1622c202fc05f000a0ef4000841506c202cc0e9923f0956227c07844abab1e49cc31693ed2b9634da078c1d3000a017c91f958f24e618b41de8001082a0d8405993ed1a4a03c21dad7311c2103c6002805f247e074cac78001082a3cbc5bd941d171a2bccb9c87511bb24f941da925b01e20fa202fc1d3095626946af92732b1e017ca158d38934b001403280008957074c00292e924e6563c02f889f09562dcc5bf85958f9e49da255c8bb2b3e3acc5bb918f15a9017e0e9958f24e658745c18ad916f627cca0e8a7d14722e34b9c9123166a227c749908f153e017c55e83b5a57a0ed20e9c005000254c40e98f2f082a0ef4102820d09561dec44f89071eea1654b2988bd02be1fcc668871710de135c040883c8b2b1dec45c820d040a39cc71c87df0b2a4f84437880b134a38444fe8c53208526964fa8c5321c912ae00281d3077a000420a83611e5e08347439531095626944f38b3e934b0014a98800103a63a1c797820d077a10541b084ab182202cc4d28a1f16da2dac558889f2622466a255c4150a4a5b2441b844108c6118425590e51e42410a255c5690cdd074e00281d32a62000465c8cfb0956227c3bd8cf116d22b34558944115ce0e3c70d965701de1d6c54990bf165133c6a15889f29da33c467c89e3145229b45688b7d15d63844737892c99f353b444f8cf119f2348cac5862d0bca1a6484095e89a47179434c92fd1b2533ee00289070ef60c6c1e3844f1c3242fc7f04cf9913e38545764cf18bca50ac5c18ad91712500c5794cb98ef654c47398e390fbe12e48b287191962391451b85fb09a64ce491b8cf119f2367c8c88cb9140d33e68218cb913f933c687289f51973118caee4cb1920e1dec18d9269201a21e2494ca991b762bb20e9c1d3000a00044d289291d2e279e5a18b4115561d6468a889f2c7d26965b4941916fd24a6002953103a650aca768929159a2dac7e086ef20a5074e00280010a4a4ce4a9881d3170622ecb50946683a70014000852526725b2422081d328cd096e0ab912083a722ec0029531283a5ce447680052a62227c5799739171a096c0e98abc84b7220c11087590e65074e0029531283a00043c181d322421fa420c80f12d91074e38c82090a4a4ce403696c923f2055c23190e50ad22704338400583a600145a88b4f1622227c12d47278416508212dccfb15c500160e98b11000a000412d8b570e4e227c5718b4f169a2cdc5a58a1914ba274c4d29276939b223c2fe8333066227324d2c8930fb21f6c22488bb11de32d441196c48e4f074c000800504b62d5c45d8b11113e2b8c22494670ef639cc71c87df17ca306c49287190bd34dfc2ca8c531415165626b95172dc5096e13a814b0e4e052c13a89a483a7001412d82750bd2074c255cb3f16765c7425541d383a6001412d827527da17a42ca898196e62df45c195cb1bf11656002825b04ea17a4a15889f03a620fc2ca8b1516d633e45734595a856165469c942b1642331c57945958c5a26042ca8b6b0f8a2dc22cac9810bca30443e287d90fb61a0434c8b1b13ce283caec85950c413046a1590ac93032d9c5bd941f1c212546199891e84b717a40e9825b24e624a6a1595531a4d096e0e9825b000a00042109423113e30442f48013192639dcaef81e3240e11044a8425b83a624a4939889f04b5254634c8c009253000400284210bd225440af92372ca6425c15b892911c525460008005084217a40e989511302055caef8211058a324a608cb691e862db2600d55311e92606b2983ef00d6019c92d964092a300042109421040e22f4b298c930b1e16240ae866713023d9a2f4c001000a25442f48be58542306c9ea8829001e05741f794f123fd17a6002895103a6000444f8c1b0bd230040af94f7177230446588be517bd32c69008563244117a6000800512a2306c44f83c10bd23004a7b8c53284248043f1856310d1314e0af8c1118a60d7477c918c98a7057c0588f8117b5304606480fb01613006000800512a2306c44f82751822300260dc82b053e4f52608c56b000a2544000894318210076590801d15e53046008846f2ce201a4b714c0180fe020403e8ff697cb) (ReplayFast.packedGroup 6 0x3f2e3ef91649f8f0ad415f83e89f8b1b84b51866a9ea33d4402f4fc197b60a6c1488fbdacde01fa7b3d1ff083e175c8d84063a6fe49ec8c8809923b6018c8e94f518ef619ac0ab94609c7f0c443bd880100da064c104906d04f9339604a937f23b6474c63dc24b1f750d4e8c8937f24f6356c04c405f800a017c0ad81450616227c1a989e1247e280e5808b03160e13fc5854353800a056c0a2830b077a242403d86af0d5a1a445e6804b1aae287c9388353292e280c5a98d3f16a1280e2f28c39198a50521a9c353140631ec1719465094e07248904c7b8942127c0e482e505be44843db4a0388e220ec7a5849e86a74d6c21385630fd24bba185c3531581036e185922280bf001406d86ad0d5e280c44f89090d22323c02f91992b1e38642308c7b1dfe17946728d511e4533964848feb0792072c32992190f2609dc252405f800a280c4848c8f01b61a4402f95f4979b3fac1e481cb0ca648643c18f5a94df0f240e58a6e80bf001450189090a4a4ce402f8f2f077a3a1c7ba820d26da0d84036817f094d017e50180db0a4a4ce400286af0d5a017cb7294e90cca11841f7800f05322f325e5c90907925ad2501c0db0d22280c44f89809407227c00280db0d2252844b9c8fb03a51cae47d933081b700140e68f512b1e31ec501872b17b6227c33586671c3205740ab89cf01ba036c4f9897281b7227c0028c7b12120f1c06d841506c1036e0258e192b1e20d44b9874f01b64ce4036933d062a596414181fb27f9036e035855b17964664230829b01b525ce7198d5f27da33944b98b7299cb3bfc79195531c7e33927a8c0050e562424335866702ae53a47a188ab2a593d0e75f87170b1201b2505c3c90396194c09e4a03800a0734505866b02ba280a77fceff169d3ce6193913e9e472a5c54d84ff1529282e002872b1212149491d84e304b615a42ee86e10db607244558ebf00d9096e91d8bdb2c4e096c334472b800a07346d6889f0e56386463d8f3914072f6c33395d1231a3c8c0078bc923f20b0cac0472b800a07346d6889f0e56199c2a9941728565554aa98ea51f2e4abc37787c30f451cae395846f28ca269e3f5918c8e5714945ed96c92dc648ec395826702ae4484b2790ca8e5753b44d38a0713ea27fc4d48019133e282c5018757102213e42f291430e561cda79cd42b1e5b5554790cea51f2e11247904f23a4764ff22e2c5c516313c8627f8b169dcf062423c4bcd8f622f3275fc71b058a1c5a739d55312f939c60ae904898f72e0c5bd920518f538667498aea98f731ec5c14e159c2a05745ed826700f9385604180851e7137ee1068364839b23ec47288e1191e109499a858d17ce1b8436d93050ca607326fcd46d28ad376603480671011375eb8e8b3e9b27057c00680b119a2060c91a4bbf9352265c4ec899f193a27fa4efc9df144a29a45df4d4d9ff22762691c243050133ee1888cf984620a025dccb8316f61b9c5dc4cf182ae33469db83ee99732e0c56c8b21157a29cc5794cb190f221bc172831c993f327c595474396321d0c56e4c9f965a5c7c55480eb15bd327640b86ef0eb62faa629cb47153e2b645bd8abd18522cd2608cb4716f62cd4264930298031f145694bf586220a025e5c21305c12ee63a98c0694db29b475288f093730c9c4dc4a6d9eee433a2efc54f0a9a162c2ef4a4f954a2c040758ada94470dcc7f294ba943f1e0c1e088c093fb01dc9bb49f3949e2dfc55a87631659279e3df88df2705269669f8b749343239c2c8933481c7060c071498198023a946008f77255d22c65768f7715d51e6e2248df28e872a9c7fc8b1a8bd3233ca50444f858e10fa0e9cbcb11c103c634894a080bf53ac12d866e800b017c5a78b37000a00040788b4d03a6241c6658b570bd22b247978415077a3dd41b0844f16a224a43e283ef14460374ac58b24889f3cbc5f2844f1772282c92d82110fca2eda2f4c05f169600140e98ccb16ae03c45a68b370bd24a845a845e980be2d2c00281d319962d5c45d883f169e03c45a68a1908e6000444f8ae3089e2ab40f9875503e20e3c11082551bce58e477288210609074e02f80f1169a2d3c002800100ca550a078c05f000a00040788f2f082a081410681d30ef6227c4838f750bd2594c45e815f0fe6282c26b87168bd308341028e731c721f7c2f441d380be001400080f12a622d5c59b88932b4e2d4c9a3953116ae22ec29294ff2dc503c602f80052a622d5c45d8b371126569c5a7800101e21dec0e9972319f623641f988ef08820fa41f58a3702ae2ff20e9c77b1ce638e43ef8cb122ca1c64722937f146e17ec231815d2c5503c6a988b5711262d4c9a3953116ae22ec29294ff2dc9017e0788005077a000420a83610166074c02f8ccb27da1d0c59f8b692b9618b469b474381e2001400084151e5e017c66581d30e863a5c59d8b4724b622ec64e83e88e8703c400283bd000210541b0805f120e3dd479781d30f362d9c373874312522dac1f7881701ba44e4ac58b288e87074c5b380010bca00140788f2f00be2f944f98743042232f4a518b2900d6473a3cdc0f1000a0ef4000841506c202cc02f89071eea3cbc0e98ccb27da18b4458892907de0374ac5879a92533cb492d48b18c5a0ef420a83610166332c9f687430f3734945bd857516691d0e1de841506c23cbcac580dd07de)))) (q (q (ReplayFast.packedGroup 6 0x212caa64c9f966e4fe459f4c1bae4e2cb2425c06b1835142e2e889052a0602bcb3786e10a160724425806c987b58043578a6e8c1b1834b724575800a037c081932d120a3fac44f823f17b615d40838e911ea2174443b886f0632201c60dd66f0ab63d9a2bac23f1c2a3d442e88dbf10dd08fe35686af1ea1040e4828789187a3d6402540df800a241444f877b1fd6012c0c980df0bae4ce408192891fe1040e2eb9339100221940e4815722b2061206fc86f0fe6200499c81c902ae061437086e50942412406f81030d5a364a0c9c905078e53cc8d0406380be001499689050aea08fc44f806310560bac178942b07d247fc2eb90111f79018e002805f120a018c0c9823f113e15d49968fe105c60ba47fb874f183640042eb885d23fe1af4aa581e91c66490c64f8c0720d1400602f8005265a15d411f80630326241444f8fe1183650ac9c7900120231a445365001a002334436d86e10ca65a8a800d1ff07c616243344ff79da621c48ff86bd246e019c6ad4fe1800a2fa48ff85d71fc21a447e3942b14d92fa61f583e902ae057c92d95de8b7f2fa45b9423f8aea064c02f8005265a018c9f6823f105638cc44f8c11193e41a472c8cbd0b7e2ba211fc19300be018c11f8ff708820014996950518213ff614f8c8c9fef08fc348857500be00149968fc72856227c5364fc7853e3f1c3db4fdba23a3f6a7e3cde91de908fe2ba819300be00149968063120a08fc3a78ff708d20ba46088ffd10ba1edc7e34ffd88d24e3c6df8fc69fef08fc3a78575010e14340c9805f000a4cb40318bdb1fc2522c7fb889f18223f1e64f90691cb350c4a1a423f8aea064c02f8005265a018c9f68905113e30447f085b9047e0b8c4388e591b7e327c8348e330b7e32f47e3423f800a3f842eb889f265a24147e0866b02ae01b4186887105e6113c75a823e9fef3e84627807e9363055c2274575800a017c2ba889f13623f842eb85d11ce211bc00680950022003c04c91db2dc6112453589d89fc324147de4d5b858a59022bac005113e15d4458ce7108dd16fe5a68acf0bca450a2bac00500be4cb40318193136215d43a785bf1016267c44f8c111ab620a464f90692862490a2dfc00500be4cb40318193136215d43a788b11c7e16fa7e3c4c928753f167cc92af089258da2dfc0051f8a16e42e8953926fe49ec8c88099099216fa7e2c0051362241443a8dbf223a113c5f883e89f7b3f1432986da9a9b427400880991a9a476a5f8ceef17e2005c0078f678a1658f26dfd6451de922c602f8005265a26c444f8bdb0aea057445880050ca607048df49b18d221ab435789b08aeb064c031805f000a24146df889f1cfe2f6c71f85751016267c7f08d5a9ea3474c84e953924f646446148fba9b7f064c02f800500c62414329889f1b7e39fe6d6846e9cb32b8c5708adf0c5e39fa6dfcdbf1c7f3f1c18e4dbf97b615d4405899f1ab6174436d4d5ba13a54e4a378098933f021470a883c8aeb4e2443885d10cd605740ab909d0022003ca9c809923b63bd43aa8d4c8327017c00289050f123d6402585750d221ab43578d5b0622064c1e088b905021b2417788768327017c002932d120a227c3c48f590aea1a4435686af1ab60c440258063133e1104845819310ee1efc2dc8dbf161e2d1c7998ac69b7f4fb472c94c51c7e30e42f28dbf1ea22c6458691a5162d3d462f288bb211e2a5ca778a829cb32b8c61c8e7e933f4cb4482899e93530b14109499f86221e244cf81931da626a485e83f1053e44726add37f24f6464404c8c391ab515d6002805f120a1e247ac804b0aea0c4472c83c105020a0c115820717b63ef272cc05f0aea0c440418005120a1e247ac804b113e018c9968e5921164f440c98ed304fa0b148c688069cb3017c2ba8005120a1e247ac804b265a0c443c4899f03263b4c33589a982ae01b4227950e933f020c04382eb20da0fc41f4827d02ae593a2bac00500be24143c48f5900c63d441e08dad17b6396410381fd2cde266c50389a9133e3d9c2ba4f51800a017c48287891eb2227c7a88ce51fc317447e24fdb889e0fa27a8ce71000939fe5718ae115d62b7c57484f909921d4c28e4e3f96222b244dc8a8e9b7f0c9c5418ac515a203bc6df4c3197b622c608381ab037a42f2031c00500be24143bd889f1ea21ab435788b11cfe018c71f8c3121160b8c1748c7d10e21fd435e4c319fb6055c06e8801025e01b42eb8c3118f93f6e1f583f123fe0b7c63e4e3f8d5e1dec48283cd0d9238fc8458fcb85c621da73fc8b1000a3d4435786ad0d22227c02f877b120a394472289b11c7e422c1718c7d10e220040ab866f29d215bc00b900e9c7f4cb471f815717fa593c9444e3f87e20a6c33794e9201d26c69bf927b232218bc1a948b1800a3d4435786ad113e017c3bd89051eb2012c50f8ce5062231f471f815711620fcc66848b180be0014996889f1ea21abc35689050ef63d640258a1f19ca3f2ca7686911f9e26c484588b1032526c602f8005265a227c7a88691120a1dec7ac804b143e1abc3568ce51f963f3c1888c7d1c7e055ca7689b111631efc458888b111a39fc5709143158d39fe73f832715a23ddc5694e7f95c639fc57548b1a85653b47e788b1161e32d457048b191623f6c8bd8ac89fb7179484794449f9f2c845798449298d26c648289b10325) (ReplayFast.packedGroup 6 0x17641358f850d5a1abc90a80f10f0e3b041398ce510ee21e41758fda84d724147c286ad0d5e09ac40081571ffe06041f540e3800a017c0318787120a227c2ec80e31f0a1abc285d08b1f9611ba071c00500be193c0318787120a227c45c85d901be3e14356921501c603c61e681331ffd038e3c38ec104e63394415887680c70014031889f01c61104078955911f626da078c00512e6142c07886bd23fe202403396e11ab51af62b19305211611bc17487bc8a17149407887eb0d7a0a7c3d8930508dd038e44f80e300c6142c5f483f3084247fca0493ed2626502436c87bf1d451b662b19221131a08549fe450b81c6018c002805f0c9e1e04395850b2856212c45885d309ba154436c8048916347fc5d8880490971c6438b8205041a137445e46d9aaa61e042c0806909ba3d0cb0346d38dde1e92306d42b164239cc579450b8a4a5b8a0e6cb7b171a2c8455e8d631711038e031800500be193c3c6889f078222e439488fb01c61104aac80f111620bc417182ed05d209ec3de82070ac62022078d4652a8211bc357918c81c7018c002805f113e03c4071878d0c9e0f0445c88fb28561ca47968e1881c7038c00241938d22041e790921681e3193c394878d078222e447d8e1916421124aac80e38f1a193c1e088b911f65b8c03580f12319018e02f800500c6110444f81cd01c6064c285810711f62394470933507c62fb2285c00500be018c44f80e3032611044b98cb911765284285860d1d5241d45d3905e8c1b1efca32450b8d2239fa071c1cd113e038a0e6c89f00c61104002872b29da073465c88bb2aaa22c4a3287bf2242055c668823f87e63a8a0e6c0050e56018c2209559000a018c220889f0e56017c0c98fcf039a519489081572a0a19aa0e6c00500c6227c45841938c9e011c1e596f508de021c11f41079abe554c7548b8316f6445c56c406380c6227c08380e3800a017c0718eff1c32142c7918f2120262b54a008ad0820f064c0418087113e018c02f8005039a386411f94091e4222eca5086912aaa0a7c1f48bdb247601fc0838f911f4108fe327878d008e3d641e592150db248620e6c89f000a23ec0e681d30d2226020c9c00500be064c071889f00c608fc70c95530a163c84754450b96421124a62425b8b9a1404b2c954e847f001402f819301c6018c06f91990d5a15a45ed823f27fa3a7413389b1240508fe00286ad2475064e44f806300be00140c98e19047e0904a048f211176555406f91990d5a2f6c12d8e9d0542041c0f3425b8b9a1ab445d93fd0a023794785423f800a1e340238f5907964ddc7aa8dcf0485064e47d81cd03a63b0435686af0132003c0069539213a1d546a640e38c9e23ec4728425266a174c8324063800a017c32787810e56018c0718049079a064c04392150d9e2f6c285419381c6018c002872b00be1e0411f889f0482096c67286ad17b6064a11fc063000a227c11f40e380c60014395805f0f02227c306808302121b4c0af80b101c63342369c083010e1b4c03f822b03fe51da369c4d31d7e03c4b37460d80be001444f80630e561e0411f825b19ca1ab45ed860d109607fc1cc86d30e363ad426e94a700d9212e724860c8da70e64227460d974a134c040425b8e561abc0ae8c30847f037c67286ad047d037e3578e1480c70014395805f0f02018c73880df010e096c285801502be334485083f1087e01a42b7884a8a17142c14d83e907e2041c0ab844f0e31096e043829f1ffa0bbc12d8c910a15096e12d8e9c8a17403c269807e84b7041ca3b40df8f02227c3958e710482037c3568bdb0326252cae880de847f15a412d4193847e142c2ba84d309ba1c540c980808aeb4a2438d450ba5121c6211fc23f0e361c5c1cc964e847f134c26e8081020e1c640c9d4a71009041e51b8de92c9d037e008800f0132439400691db012a22ec914801880c7227c3c080050c9e011c7ac83cb00c6020c90c86d317b6042ca274063a6ee090c0ff8eb523820a0a02fc00500be018c0ad807b028a0c2c3488cc313c22bec5818cdd15f1018e002805f120a018c06f8f2f082a0ef41b0810708be08fc285804b01ba0fbc92d87890325142e7f58bcb0f123d6a11fc905077a041c22f8463082a3cbc5e68205041a0374b29866f29d238e2083c415175a12840e580dc81bf018c02f8005265a241406f844108c6117c230810702063d6c6088c3d1ea208fc3068575105236fc2858bf08aeb16fc4cf92cb18362d4457690131531041e00289050ef62f340258193020e1ab42ba8bf0820f041c8c84bf18ba21ab443b84890dc1041e8e9937f24f63eec8ed909d01de18c405f83912721037e02f8005265a018c0838087010632ec06f810318a6227c3068c9f10562fc22dfccbd0b7e2caa64fc05f00c6041c06f80050206021c0418cbb265a227c3068c531f8e2fc260dd41f102e3aea4cfcc1b1c6650c45a68ca916e5212e1f2866e81bf0c4c00289050ef6037c63e82eb2a9918365708ac7064e327a083c05f000a4cb408380630c1a040c44f8f5b187a08fc4cf8f51105230444058e33109632f492c8bf19c66212c65e8e591835212e5a68b2b16e62ba48898ab28c1b001444f877b1fd6012c0c98e45107a1ab42bac5af0ccd041e02f8005265a018c06f81031eb615d444f860d187a08fc5ed81071d223d44285911d17e2)) (q (ReplayFast.packedGroup 6 0xc3c140807909393f6e1e280471e12153c2a681c50b161d1e9ad93ab00d9196e085849783fa08b413f4125878a011c1b083632a1607f40928281061e12542498ec10272125c32d8697114603f401b85012761196e07f88a2892f0f141b08047024a0a042498f090ca204e480f84951d820c3c18d836303fa542c64a84970d2e03ec88b8036892f14143a683879062380a092c3c506c607f41b084152a16325498a804704ba049495c81391e120e1c328849704661d1c3a593b1226644ac2388077094a1724486854b0b1e3e7a24bc3c506c607f47ed4125878a0d8c12e81fd06c210a421384152a16325498a8047039606fc24b8ec1024a471432d91450462228a8a2c0770b9245142a585b31da650ba8a2c4390b1e4bbc43c8e028cb70f14a85836303fa09740e581bf06c2125c0928429238a4c547608427082a290c11987470e9601dc5e38ed30cb6172481b85b6824b011c092914504661d2c03b85c90a9d45161c38243010e0bbc76985df0a1e44fe00a810a9fb70f141b08427082a290c2148c95008e4ae480f81391e120e1c328824305de2f1c7ed8b44a2670f1402380372cce3ae42498280a25703ec0df8eb8a22f140c9d8510d8ed61c5a2d4c5a90b6a1b8a003d69901b201a40039115116a0d82883c3bd1f3943f606c83c30c9a4c6c0a14537a1e21c5c04382e50a6e21ba878c7171e2621e429bc537201943a621588fd11c5439e47d88e0a1bb223419983310c4a1a6c7c350db86c2480406c82c500d92136472884d11cd433e33c8ceaa197060c61950bf8c1205ec8598baf21b942f63b68ce4a14740945a24395872a2a727a4c7e51e9221c2846c0112949421e3b6909493b30044006800f13b141fe0218842a0f31f54899493d837e24f2837cb4715f22b845a1914515553f6e7ed8b7899471fd443949c9994627248f9506b83ca08ea834d0c920cf07841215063874e4c52829c2b7054930ee8838c3b108a210c8b89092a0a3055c619502997163d767ae8aba85932e2c1648b32a04b2ccc2648b788cb710e48de90010cb6151a80bcbfd041201b234dc69b230140068de93a487ef5ae48498bbd07ee11da4a7c02f129d3fde3f3966d2bd53f8624f84a526724d6c163818108793f6e5b79673171d3f3e5e98a9c9f473e8c58b4fcb8882455266dc8e519b623827e3cb69167652745944fbd863221c26f2c8631bc93e162518129093d3d9e023827c9eab1dc40134f5186225222796c047242905860368de902c10f461e8827a9e4b1e149a94f2195ae2c244de8b8e9e171dac75f4f07878a3c9275dd6cb2cc13a46102871c9cff14c47f147a9a1ce0faa3aec75d0f5115e62bf85790d7d39d628184b69ce701242a54e598922125c90c4e45901644e2710cb3516ae31dc5bd4e15909646326f8c20d1ce937a63f794ca82231bc40884de585be1eda6e7c647202d36fe37086472d4536d68518af09b270c547834d8d862e081c1414d478b72351a6adc2030e3134c69ad8a469a0330cc03688e705861c62678c31705060b144394bdb97b62df2672c3bf2629336e73b8cda8f4f442c472475d91061e9a164c75d16f1097e18a849d04be0b22185c30b0021338e0df8df099bb2e1c5bc87c5171d330e2818546993f327c90c4cbd912a4caa65dc80d03bd327e0e8817f0c1d3246373911097b72d445ed8b2e98a71b9c8894c3d819618421fecae707fa2bfa618c7572015306e5858b2129c22dc2608d0d10f792fc68898af697db001c3054be9a7b6239400391cd0c252f6e8898ab6979b444c27c88891cd52f2e5fd900f041e01ac2714bb1a7da4d94b0e4ba591264912505c8330f7927865f392209363020c08a499f964211245794115822a0fc24c0c89d00bd252e7f589090c9e153c76880489163340459b484b85321f943db48398e9221ca3d1c29507dd1b6617888388d7b230c3d14575901e230c6da430b8a0e2e8a12dd2af1d51056e04380852cb2199a0a2cacf064e2ba2071c78d0796423206fd339094101ee48287891eb1018e02383cb289d017e002805f00c6056c03d814506161ab448483bd247e338c76789e11405018e002805f00c6037cac587871c421ab493f40df800a018c484805f0c9e3b4406f8f2f082a0ef47ba936d1d9e129c1b0925b039603741f740df800a018c4848c8f00be193c06f846308c2038c8cc80f18d5a173436d40e388c2118c22089090c9e54c476791830d5a534c007800d0132439400c88bb18c1037e00280631212017c3278ed100ca038c06f87ff01e21ab4357919904b6149405788ad267a4ce42c886e52d224b32292c9090c9e3b447f58d3084b7174c368933901b633c403640f180c60014484805f0c9e019407180df0ffe20d45ed95a1267219ac1f4815d02ae285c0369669299a4ff412d919881bf018c002806501c6563c44f8e1901be03c434886ad23320a7c648810b07e23af450582739dfe423c135cf23153d03c6002805f00c6193c48495a12dc9038e00280631212017c3278ed10f023fac02480e301e21ab435792150ba61b4499c84a307d20b7c15a8d8c81e3193c48487811da2568499c866b0aea0fa40ab84d3146e01b4b4590ca81c71494b724063800a017c3278063120a1e1c2ec889f01e2038c39d86ad225503c628586af03361b8a071c0e3000a017c32780630f0e241444f88b9265a) (q (ReplayFast.packedGroup 6 0x6fc036821304ba599c28184d30a9609bc49e84a7034a060c09c426f90c2443212ec3c5018e44aa07dc06900d6175410984dd100220e42a54039878a011c07d838304ba1de48c793ad04de01b41c0831b277e43241c38077037e04e406480390a06599a1c3c5d5230620b42c788728703038c325865507020e0c137806d01f6097402383c50ef2463c32884cf019244ac00691451d7214148c190010b1e14c4140853d082a290c1c387b91c050e1e023825d0ef20f148c784cf019244ac00680e30ca219541c0864b070d14f61e29135099d14c62498360899f0e0c137806d04ba0f140238779275a038c32a84cf0a62140c4fc44cf899e27e2298c25d078a011c3bc93ad01c619544fc80e3008e09743bc864b0ca237348008e7487030e0c137806d04ba0f140238779275a23748aa80c92376140c267854a84df09743bc899484bb0e0c071864b0ca219541e28047024a10ac1fd825d0a7a14c4137874700da0324095820713ae196c8c895f12e7909be1e28c95004e10ac1e2812b04de0c3c24e82f105d23eb4984858484df032432d91bb0256009c21583c5070209bc0138fad010a20ec2c28baf189b15843da4585adb22e1a137c0c90cb604ac035842b078a058c62a826f093a10ac238965d2ca50e06a95826f093a119c626801084bb0494215838301c6192c32a80fb078a011c1c08315061e01b48aa80c90cb646ec2c28c5504ba228c2338388870304941e28c9507064324103806d03fa0f140238281024a10ac07180c90256599c88b83810b092376215858d11cd0fee21583c506365482092c3c507f602cc023917d01c6192c32a8651024a1e2c013916e8b0b133c0088501230104961fd80b30249126e5a28b55241234da1fdc0e30c96194432a862b16aa51a45a28b8f1a4a2dba1c0c25d0702090a1c2c78519c90e0e07d83c501a6071475c438188ce338a170c3c5008e41a41404039878a011c6c6806d078a011c18d85d52592152c267803881c703ec1e28047027e32641c080b301ae038c24d82e107f60e0c002802707090fee170849b01f63c1c0df8047078a04fc06b8779217a463c00890e087070e0c1c2d2150a9a177c2c58d8d00d90b8607d8047078a04fc06483fb1e0e06fc24d838501c6035c0598c99007612d433382e107071e342c242e181f63c1c02383c5027e032464c838101ae038c1fd849b037e0e1401d8503096a199c0088a4b035a485417083830b72081c03685d51f5a3bfc939958f0c5a1b1224dccf901c6011c1e280fb027e032406b83811932126c002802711ba348c18a806d0b92154426e942e9a4733e407d804719320f1409f80d7000a009c0648381050243240f08039040e14049d8806c99f30e0402387790a0a153c2e4806d132b081c18a90c88937021c07d8f07037e0f1402389950f1a227c7608e590936508c691499581c603ec02383c5027e035c0598c990b0923761e280470636173c14090c90a9e078428080388b0b2dbc5c9946921c50fee071804707f63e9c2d885a70e9e1e143c587790f1a152425c95148a1f13fc5b043fb81f63c1c0df804719321ad21c2c1fd132a003a071c38501f6011c1e2813f0192035c1c0865b23763c1c0df85010022292c187850307f601e407188a287f703ec7838047078a04fc06480d70702196c8dd81bf0a020044525830f0a0610ac7c288fd11450e1602383c501f604fc06480d70702196c8dd842b19320e1496d806c870b133c2a685490f16172430e88e687030f140698123838a3c2208ecb8b17020fec5c340fd93ae01b207dc3c5070203ec07e95130246034c08e83850f1a1e2c3c28fdb285d0e16215952b04de0e1424e4123aa263f6c1c0878d004e048c07283c50a1e3c2207dd5131fb60e043c68027024603941e2804701f64864287c1cb19f103ee1c0878d0f0a3f6c09183c5008e021407d81bf1e1202cc06985850a5e143c25a81a5034e195c36e94ad172623745b790e3a03e2d1246ec42b093a09bc9f94585834a46443c680e511ba02ac26785490ba61614a568cf9972633e246ec1a52322069c3c687850f1603947508b9311ba15248de94ad19f333e45b7501f973a44cc3004cf996c636cc5aa48dd8cb610e4a568cf907e6105446e4cf983fa4fca5cec5e70bca2d2232dc1fd08564fca1c0cfdb02460f14023865b010a03fc0df8383203e0e0400b90e28703048c1e2865b037e3c2406980b3203e3f6c07f80470706021490a819f034a02ac1c082e10a9a081c1ae84b500da26642e9858d07d6320c4738e3311964fb470c958f24e63bfc31685e51a6e2e74ab1465b824a3f6c09183c5008e0324069811d0cb602ac1c0854d0a021a5c085830f19f10e0605584cf26b601b418a83809fb7048c1e280470ef2463c8cd86970a0a3f6c06488a10215466e3bc83c5008e4eb409180fb034a06fc03e8f090a06034c2a7854d0b1646469ad96f300d9463e119830f0501460e28291818b92152a8a2d3c709ba373246ec8dd171d048e8a287790246049246ec65711b945be5c58b4516c62e3c5bc8b6f0f9e45ba46ececd11b945be45f8d38a28b011c1e2812322fa19548b7914506ce10aca17517d80361e141c1516f86361e2c8a290c8a2ab0f1464a51458416048c32a83c5192a50bc3c58124a2673b343398b648703445c140849d0702090a88bc0870106) (ReplayFast.packedGroup 6 0xd4c7dd9261213a2efc71c89d90dde444c9bf4bbf801e00440068a07113a017c531807706a63eec3bd9261177e439433c88930bce018c6ae4bbf8ef623e43f8871709c6162c0358cb086a7003c008800d113a017c5318a0706a619e464b89f486a7003c008800d140e227402f8a630bce1dec031835313ea1fc444d92490bf90d4e0078011001a281c44d889f23b61dec03b80950812413203bc0770022003c00680351856427444f91db113a0d4c3c3877b24f6266c9bf80990e9e088463b435380ee0044007800d006a30ac1a98fbb077a227404c8907113e22e49bf8cf324f6324418c908300be19147ce86b500da199c2b18bbea10749ec0318edb14c533ce03b8011001e003401a8c2b06a63eec9bf83bd120e22e444e889f23b600ec2ef958b0c92410c8e98a0700be2e747d58d50992301dc008800f001a00d4615937f120e227404c909d113e476c3ad84f9044231d47fc87372a72276440587df10e130ae3c48c2a86a7018c648898114c633cc9bf86a1113a0d4a679cc911302298c0078011001a281c01d80350bbe562c82191d30ce633ac9bf4c91a13a003c008800d007600d444e8ccb01324dfc8728895192249ec3c386490a9a40fc25c8df51335324644f91db120e13e45e691d30792193445c8c910ef654e22efc64f2205018e9ec889f00c633cc8e985df211a0034007801127b24dfc01a958b14de49ec319904280c7476c9ec806319e6474c1e18fbb064e0f2c84e838b012a112444e8bd50131018e04a91db19e6474c2ef908d27b2018c3158011001e003401a8697113a050409f91dd02fe27d40e888ff00f649746a64cf38bbe4234006800f002218ac9ec937f007600d431b863524f6440c82145dfa7b24dfc2ef927b210633cc31986372086474c47d890921ca025444f91db23bb47743158011001e003401a8697027e035c05991ef9f76378644a838d1bc133ce84185df24f620fc9ec91dd00c618ac008800f001a00d434b80771172227c44e91db013220ec9bf84f9102218cc31b904323a6050409f8a6f01ae06b404a846f1f761cdc695822113b233cc4cb89910f06022464650838bbe49ec41f91dd0c56420c9bf86330c6e410c8e9860f0c1604a48ddd3c52725420e45493d88bbf20fc8dd91dd27b218ac0078011001a00ec01a903f113a22b445485df23322fb430790830d6e04a436f51bb907e4f648ee8011001e003444e903f133647cc8f7878d012a42748cc88fd23763f347dd8d3d13b147be008800f001a4f648ee903f1336227404c883f08e647bc84e889f280e476a8f9d3d923ba40fc44e862b001e0044006803b006a22e42ef88fb233147be008800f001a00d43c689fca3bb4f64315800f0022003401a8697140e4dfc31686312086474c8f781410396227c44e809523ba476a8f7d3d9001e00440068a0726fe18c48e983b723b60f2404a889d23bb017c53191d58d423112881c7872205438606a81c702753d7e2e98f5e93f34f143054063a7b227e404c874f0c56003c008800d007600d434b90e100321d443ab87592a7249ec4cb854d113e137c50f8a0700c6474c318937ea1c3475493d862b001e0044006803b006a1d3c8ee90e113f202644cd8755132e227c8d0854f0bb2410c9bf886d0c6a474a8eed1d524f618ac0078011001a00ec3a780350a9e1764821854d09be281c316937ea3ab27e404c8011001e00343ad899726fe18cc31b904300f6474a4fcc00f0022003444e89f8a39f3fac48490b3077a22e2871c8c521c547160338299261147067bc8b7090db19340238ec10796327c0428083242a21b49649067a0ce0a0a7e9c6b91fa62d5a8dec58b0dc146c632390888113285c0448278a33f02f43004e9988823a628cdc6951af946469b6849ca30303648f1517d88561fc4948516fa42a3e9c36d473b913a193c3c085d9120a1cec7678087077a47c49c491558b66153a363c63f0d8d4516484864f1da144ce1dc93628d8f1704363512b8c162384472858f184d438e3508c86a1935a04b4e50bd834e0502845c6450c1d41c667188eea0d3202c94150018d2a2d927e9cfd3153d0ff61fe8b149fa72c847e98af29fb72d2c5ab867516913f4ea0e8f99a5f632d27c2c58516ad3de65908af3230a2d927a7cb4d112e2cda75cc6a11fe9363672c8d8c9d1f0fbc1f481a121153a1622083e91cb132665708b371d56412c59c4b9d99322e7459b4e599ef25422701cf9915e5363662c952706ed348e5ad8b650f8a2d7a67ccf4f1691339637484c90ec24ef2671cae508922c4a64ccb9d1d1d31565908679161d30f6043831c932b0534a6d497fa5ee578a46ed33507d521864308ae69197370ca8488ee90c32afc5428add20e22b6a41cc8c3118a2d7a3a4c3f5071a0d3a3a3d5a300d9161607786351b6514f63268c3c8a6b1f444bf4531841a01b227bc4f309ee2e82296d2091689133e5b68b6916b2231464343879d9a2d945b88673168d0e0e29a8f5a8703136c30a426f95f62b6c5608eb1150d097e37f96f684270a0413f83150425097628184d30a9503ee0368c331d09038602383c5231e00e418d93bf219201dc0df80fb00ce0b1415b82c30412097c25396f5034a118c480890b0c9604e4070930104ba1d242968cf084bb152c42b84410f6e4b444658fd281f7011c01c831b078a4efc864822f01f6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xb148cb849b212e0ec481b866687630ec40b180831251126ea5186570166562424d49d796aa412c5b149958856345a39fcc8b1142227486c877900961db44818901085601fc1dc874106c21cfc1af89d7016603740fe91db0cde19ac2c48439232e3da42d68f8100da313c4ca50d99206240444e842b00fe0ee4450836117e60d7c05980dd058a07f48ed866f0cd616248cb8f690b5a3e04036856b132b00ec4ca90d8a3b7195caf2849aa3a73ec447651af901e2e2a881c773063609ea03fc07f082a02042c4910311422274ac491a480ff02042c7858907720d841af80d103fa01f425b873f235d01f603e807ea35f2274040858f0772447c2c48e750c1612dc025918f0a0e00ec31588a112862a745b18af116aa1d1e077904a81030ee47ce935b0e8d01fe040807f007546965b18af116122d548ccc6a114a5440ea8590e58b1e184a273c069222a139a860c1510cdd42763f185d710dd423699c84630945420e0e586511e0d419e3c4864d113e012c8338280a09b20bc416803aa0871b8436f85d90cb93eee3508b64928f251cb468b9e9ecf240c61384a087a33d9c1e84fa3856a0c7a6aecae11a362be26a6c0d900d900d63288047006933ce0f0823a993f2ecc5894c91ac322c3a63dc02f0062386c50242dd91da0b744784c49878a312263bc7851901298e05f89b4940f3c1457149ff877a242445c49fd96622a6c7608ab893b31a845074997911e1b9cb0a45218a422d0a499c08708dd1d0e2208bb2800f26dc47c88fb0af210843a18933000e265c1b080dd07d6227c2208981113a27645a58b49230a2b8a4eccfad27d6133c4ec89f596722b84755904a93b327645d98ae493b31ddc4cdcbb31521265e45489b6926724cc64987fd0fce10843a189b70af20374b2988a91aad24ce2108933136d264638a86149313163c30548b5975e22ce06c860e8e8726dc64984211152436c2c78697914e182a2cfc60b0c1e163c41b45798842239421083c306c203241af911f1302034c1d881e30af20adc03688fb11fa227c7d6859f01060a945d785610f6a202c47688f5118a338a2cfc16319a211bc1f54579810201fc03e800c876310841d8400791f223f447d8421162a001c1e1911f13022c4c34a88c50af1001e47e80070b3e2c4a1d8d33b240d001e21088fd11f62c5447c8b1d15120ec464980070782436c3f6858f113a182c324948c800f108447e88fb162a23e458e8a890762324c7d18697000e19245d7889d29191a5e64988fd0842183c30580d90b1e227486d8baf07561d0a2cfc8fd11f62c5434a88c511fa23e42bcc8ed113a417a1d8cb1713022c3c5898673112e18ec34a85e707622c3435f85b90bfa180425c80b306c247c445988b50aa10ec6339901886a722449d341618d2a431a04ac5790bf901de64488210b3e1cda031c7e7218100ee00693d8806b17643c5854e80330c6c3c58e8a80231dcc8d7400d913a0044007800d0d2e266c03b9043012a27d447d80631f76227c8ed83b10076006401a809906a620440758997078227f40b08cb313fd1a5e03b9043001e0044006809513ea018c66f8fba812b0ec404a889f23b61124007800d002200ec00c88bb113a318404c4063a6fe0ec404a807720860044007800d006a1a5c4c488fb21ca018c44f91db064e378481c80b323a60f2c329813e80c7003c00680111322018a4c4c00f001a0044031898913230ec404a844906d2427403b9043001e0034008803b0032227404c88110eb2353447788bb118e26444fa4989867201dc821937f001e0034008803b003200d434b889f23b6227404c835313b2474c1e58f59289e1e0c871919917da26224ecc3b1012a1124809937e932325cc4c843b193b201dc821890926fe281c7f588b923a60e2c1e383b1077a42748ed8fbb01de227467a8098940f01dc8218909001e00340088035113e227453789ff813201dc821937f001e0034008803b00320584871898917d243249fe416181324dfc007800d002200ec0b0801893b322741a9d37f001e004400680772086191401d80190132058602f90e314c501de007800d002200ec00c889d013220449bf86990d721ad44768011001e003445d88c51186231c4fa898913b226446f4918c80c7227c4ff403b801e0044006803b006a018c93d85df0f0e01dc04a889f23b61ad41a986490a9a11bc26d8a07131250b4006866b0c1e05ec059945902c25b8c8f790e4940f0044007800d00c649ec01a803b0bbe410c03b8095113e46148ed4353801e0044006803b006a018c93d85df208601dc04a889f23b6227402f918514c502a63c3889d10d9018e03b889f0022003c006803506a6018c8e9864d0152265c03d83cb193d02a69bf889d013213e444f91db00ee0254054911080c7227404c937f113e476c0318bcd2139018e1a9889f23b6018c008800f001a03bc50389f511f24d148258a62940f1e241a98077012a227c8ed92792086241432288b9078231ea3b7c69317a50d4e0078011001a281c648876f00be298c1a9899b0132227c8ed8789213a01dc04a8c7713ea23e48f38a33132131de2f38c769923003c008800d00ee025444f91db19e624148219185192133ce008800f001a0d4c4cd8a07113a02648d2937e992326044c44c77912e13240318bbf8cf217f21a9c511113e476c44e877b0132) (ReplayFast.packedGroup 6 0xff2538c4d700d90ff61fe8a71078610ac1b080d3186643a24f4c78113d129c60038e5914e127a64f4930708664cea1feccdf000e21ec7bc95311cb231cc1fe4f7995c6001c57d845314e309d466f883f10f62274a334a1f8416421c61988df2d3512ee0d486b484eb148444b8893113609d45c58ad516ee2e3425d8cdf16d912ee13a8b8b0976260434a8b60897709d45c584bb0d7229c225dc2750a42224c5c6889b15aa2e2c0038b07097623f487944bb8a42226c13a8ad517160f0c35c889716ee21fc22394a3113a505213ac4bb0a42225c9f6961d04ea2de225dc521112612ec5c794ed113a1dec50f8f79120a3b3c2ec864f23e245ba7bcca1f0a42224c5c7889d00be2d945b88f792bfe3f2cac58f84a00f161454f4f859f0a2a7a7e5c52111263de45c7889d00be47027bcc5211126401a50fc52111262e3c44e805f143e24144838b71113e14844498f78943f14844498b3529da2e3c44e8b8300be1dec43e889f2bfe3f2c0258a1f157a444c5ab4fcb9ca22d5c7d68a0e897712ec290889b192e2b5a4e5c537057a0c7225dc7f11a0a1fc425d89cb1b7a2e024e5c7210976272c9a487f10e2e009c95449cb8a424d245b784ef0ece009c3be8b8116c62ccc31c8edb16a912ee25d8fcb17021fc48be820d0e26082c58f93491396228457893172da6162c4a18667209a3da47b2531796de46145b14fcb8fe212ec9a487211f964aa46498000a5532e1c5b78b0516c5272e4e594e89f971c4c3f88fcb1052324cae191c319053f2e3f88efb2da53d9618e8872897712ec3f888e10efa56e447344bb8fe212eca7487190fe234144708ddb17024d245b780271eca2d8c5828b869d57034c7264e9591fe32c447485d7222939361d483609933033403e49e98ffa55923b7c52727bd1c9e06e83608a432d1444e8b450ede2d0c2908aab167e1c9c5a08e952a462b82458c5b50d691dbe02f8b39167e1c9c5a08c99167e1c9c43d876f113e2b8445894ed27da1dec45c83bd2e3a25f458748b18ede227c29089e911620ef44f2931691631dbc44f89e90a422cfcb1f8ae115562204b0e8ac70ef60e3c93388b093d32c3c2908b3f1c9a27a45634e4d961e14845558ae107262cfcb1f8881000e393457c476f80be2ce43158b37167e1dbc591887f09f2374a3b7c521167e195444f8a8d268e2aaa290c05f167e1c9c43d876f27da5874003889f0a425c74aad93491abb3eb447b45218e4e2cfc290889f15c21dbc9f6961d000e37f457c476f913e1dba64cc90516762c1634a8f768edf2c1439494ed15c2017c59c887b19322c3c3b78eab1d811dbe39494ed158e2c1464c8b0f1aba4fac3b74d5d95c20e343c188fb26623d646ae476f8e5253b45828c99161e2b8402f8b3910f61dbc1e584471d574aa465a476f96762b8402f8b39151a2cdc43f876e9933017c1e388fd1426111c9f58c98960b2c8c5828a8d16462b8459f910f166d2c1639494ed0f062cfc39383cb166e5c7458288b911f24c543ab8b42960b2cdc02f8b39167e13e4350887f0c561882393d32129da2c14393935b161e47fc57c93ed0e522aac44e889f2c162cfa393cfcb26424fb439387810c9e53b444f8ae113fe2c3c4c08b3923aa2cda6aecae11d56357298dc53106bd1c9e99093ed29da1c9c98d4fcba6424fb4a768fcb04162c14106806d26762a34555889d167e227c9a3d63f15c20e5c44088b0a6770f0c9ae506f872e369a7e5d32127da3f2c7f8c7df1fe13f2e5a18fcb20de2be27e5cb3b26424fb4a768b051e5e16049008a15161e2a3406e83c107d63f2c555506fa64253b41af83ab077a41ba995c4a1094e0b8c18f506f961e0f5c1e0906ea6434c847fd91e52c394c8644e88f9168621ec02f8b3f1672204495488ec960b227402f8b3f16722c1459b932111f2438c5a15321960a1fb44704b05a7da1fa458284dd0f021c5a582d3ed29da1fa4582931b913a4c5e5918aab167e21f444f8b3709f259f2987c445261d4c5643e8ca8a3a71a548e9531390fa1af208cd1c30b5e1eda062c1190236027c0625311905220ac01d5309a5ba250a983c78101f54c1637386ed04514c0e5d98b5292670214499530195964a4c56352f99e662c4a260c91b09822ef2246c7e1105620a43d6848d00754bb66398b66891b202c220848d25d74bdc47752e5870e2352971c3f311ae2e3a96dc7b70b5e1eea966c7b70f7a16242b652bd835200ea8b3c46922cd4ae632683c301ae04fa956d4eb0b0e340486852a991f61a5459d5137a26e2d6a950cb31166a2cac27f8b2ca5230fbc1f481a108dd4a3673b88e2a5132e744475281918a223a93fc64526ea183c844927b819e01f2938c60b0c1e136c8599269a6720faa930c05f167e33ac03293cca4b313fca078c7492ff25fc5c152579d7a1ea292acb9d29463f1c80f95d4816f56c40e740259126179c31e89b50bfa131405e80b7004948d615083ee9757242c5d5522188fe4e02904c4df1e4947ce5aa8a9d0c6e2cca8f7ca9d2bca18ac6108c25166547760cc86dca3b71c6438b820d09c201b286cc55d0075345e3b69314989f2a745a2863d166524a67a688d68e7f118c1f4465b9062139e419803a89374bac17483fb88c600ea1d8c73f07f60ec42738bae87630ee421583611916240c1dc873f00722274215807f01a6032432d8c3306be)) (q (ReplayFast.packedGroup 6 0x182c30793bb09b620da753d07316d1394e0c987891302191448288b913020f2c1e08c22998b1e241e391a1120e0c6c3249067010e394a0c9c89d1302047c3ff8193015e047cb4e9273198a382e77f83b5aaa638420c9c98103260f2c1e083b51847422cb76969c876b22741da41fb83f60a0a1dac11f2c75064e08f889d2c760ed44c0864521165a7445c889f2c4a4eec05681932b46508c45e84d500f9064e4c0969d2776047c44e8e19121212e48458645264642cc6118e0b0326199a705d0d11c5a168c02395569847357c7198b7b171a382c5c143b5823e22744c083b52d3a12e46af8e3318462dec5c68b830ea23a9c99187029d4f26041da811f2d3a422c44e962523fe136ca0b4c23823e1ffc4c083b52d3a02bc8459625277605740568ea72ba60f041ae936323fe51d426d84d50d5a012c03e8c2300753a9e08f8b751abe3a9a1dad307023e227493983f31abe2dd477f934f076a2dca983c89d198b047c5ba941d198a2e32976c453242d479e826874c9fa73f4c5b84eafa3ce2a1455f839b15b930c62248ac297d32b9c34c8ae2823f047c4c049e193da55ea34bc0691cee5b4a08fc11f1c62278434b4bc183060b0c1ae843493c3047c718962503a3229c307411f91f2278403288fb023e2c7458d8b151c022c4208fc11f13c223ec5b588f916ea2d4434c889d2b2d047e47c811f13c223ec241806502432dd49b3411f93c2229c4f088fb00ca001c47c8b750c16183c25c93bb02ae057c0ae90b303a24bb444e8bc1023e227c0908eaf21a25822090d24311321f048f4846c823f183c003860b277642cc08f812113c223ec0ae806502ae074444f92189783203c47c8acf271a2a84983852a96eb20e4a15949711f226044f088fb17822dd43268649113a230c5c28a9916a22df459795530d3230c25bac8392856525c032800713c223ec4c088f90c16183c25c93bb02ae057c0ae90b303a24bb45f4889d11862e145ba8b5116fa472459793079d5e227c0854be997d2220c43d88c3170a2dd455b81f30ebe1c22976c4e118664cda5f4c8c315a527864c08bed11ca193499a89e117d142d6561832721694ace1768240a51309d435c80a52c624a2457b919b15f94ac639092a9958641d44be52a784ea366c958448fa796123c9c945c58b8a2c82946d30d150d4a2613a952e9c0b2a2c7028a94a503053c1f851f184ea2d0472b8b3ea3cf4e74a068ac2a3831a8455751b9a2262b228bece33111d35262f982750ce635228abc327250143ce5ad85e7167943a65888ae3155a2d3c5198afaa0b322242f68b27155e2b948898b5c9c8f2b8c2f68ae49c57179c26486391c8d341647295370c1d325e34a8a5293970214041883c91f3341463388f911ca38ac217934b23ce1f8464b889f292e396482c93450c1e19144e55059913e38ec44e8e33292e09d402f9288820302c403e4037820200da7e5c275111d3de69308a96943f227456883272189272e7d6889f113a23dc4e58817163243145b4918516b9272e5768b1b16d646145af499788a6530a4c3cb4f0d422d724a9c95316b525b671d899720b1167687889cb0e3112b62ce828d12da261c03a86a50959226e03492b28d7b072c48584a68bf71df42fd4657956e1f145594539893a4c94296d3a1063d148618993c08693301c1a4860287fb072c32886e484eb0ff432b946904ea1fec290889b15ae14e421588e684eb0ff4a34852111362b5c29c842b0a5a195ca5c835f0776037485886bd0a72148444d83fd15ae14b4a5c946908560d7c1dd80dd143e1efc13a4a1f8a720ff4a2694688d7b46e44db427584ea0ff45c3880f107e21f47bc8b630d7a40dc9cd45398a420ff450f8275107e195ca34889b0a722b5a7c2c7bf254d279e1df969a8a73245429c452d93ce0ff432b852111362b5c102820d143e2dbca3482751f0a202c408880f17022e1c3f38cd919061edc5b1852d05461a5404391c3221a51727c2c3fd0a42287c5b789e711362b5ca3486571f0a2e1c66c91d316c53e161fe8a1f27fe34fc13a4f7987fa287c5b7866123a5279e1fe86570a42226c56b8205041a287ca348275107e21f443d89b708423de43f387fb212e2e1c41b8361122a121c40789e69ef314841fe94691136324c56b4bb18f6a2e1a50fc52111360ff456b946917622c2464983fd28d2148444d8ad717622c244db8275143e2e1c407887d10f6279c22089ec9e9f240c4744bb187fa51a432b8275143e2e1c4078ccf2c1d287e1fe94690cae42c41fe852128d246ac58f889b15ae09d41f984211612111450f8a9d17622aec17f839f08ed2ec629083fd11362b5ca3484211612195c3f38275210e2ec250fc3fd0a4251a48d58b1f11362b5c32b84211612479413a8f4f15e2455c55d83bf143e2ec27a7c3fd1f92148444d83fd15ae51a4210827523562c7c9878b08976357b45c049a588664a321fec3fd2c3a4fb413a8521112e3e145ad8f4f2c362ec434889a49e9f0ff49f68521112e58740038f792aba21ec9768f4e9f0b148444b83fd2c3a4fb40038f792aba2ecc7a74f798a420ff47a788972c3a4fb413a842b22d64ba45b38e0116e90ff61fe889d1ef13d6647d8f589ef3148444d8ac900be2b2c350827515a221ec64343fd84ea20fc290889307fa22745ab8b8300be5ce47828b649a9f005c6a743fd913e) (ReplayFast.packedGroup 6 0x2c66f187e70162033c450800f27fe3b326f1c89d01631f9c3ef80cf0f7e02c4a5e8b8c82ab2dbc7598b54816302c43f380cf0f7e017c79040b1819e1f9c3ef800f016240fc0aa941d17065ce45ab8b352d8e378a0aac0cf0f7e4e8c06787e7001e51b40aa837d95fe3acc57d4155902223b46fe889f17d102c63df8f20801f1f9c06787bf044a3c8406790bd1e620894007802722421fa4b4c80d90e2a02c403e90f706ca228c0be837d27c619ba058c0d902aa47ec058837f114542f611287df171609d4112800f0fce033ca368b8f146a2c245a28b8116aa321c8828a7913de1aa435389371391407e0aa807c9e0743dc505cc9906c10a7657c8b432ab62cfc4638c60801f1f7c11280cf1e06407c14e85690f62282c0075047a51a2a0a007c00f046e09d40f3820503fe51aa505c29d0fd64b7214ecf03053a57444a1800e853b0a74505501f9e064484ae8901f2182269e4d3800ea03f1facae891212b6641dc781801725ba1ec43d6800f046e407cb4c96612c061d3438881e6a03f1c540f34f318ad613649784f03844a3c0c03e923b0d222284067929c9e07448411287e7019e0554335869111423b365c78b0925da2bc2112c2250fd61fa441b89c1a11626024d3d343141508963358691113e033c3f387df113a37e2067c7eb2242055c11289a713022704ad9908b24fe033c8e69234934f269c89081570cde1f9c3488b8f1c8b1ec494b83f09383269c89081570cde44b43d884bb07e1089689081570fd608943d886710fd644840ab87e923fe334477c89c10075217e3a688a2844b089442f49c193821fa47814cc389a6330a6d0c1cb0ca21b725c2c42b0762238a4fec6f3111d15e6269807c85670b8c9b64077913a0acc02f8b61168601dc5988b7f13b22d4a241d30316c1084e02f821316c10ace44e8b7f2b2a2b542bc82b316c2120cb408b770dce2264b5644838c9a227c577889d16fe565456a8193163a0acc5b0836f1f2e120c48991d1117208841e58ab8890719341598b612bee15e403b889d023e2ebc956436f8c1e02cc6f08b8d11f62fb2159c1930427227c91e4193913a2dfc03b8b3116a6084c7f58b6d06de15e44fe92f50c9a084c0c984d909c23fac241889d2b2a2b545c688952bee01b415991212be90ace0208d5b0586082415b807d246e5642109cb5313fa15e403b8b31113a2dfc1598b61015e5a045bb87ff1c8a084a159cb5313fa15e444f8aef113a2dfc326807716622e143738b770f063d6c15989d5879227525c2c74f16622dfc5a984f91952202caa980e322221e0c55c49fd8792193403b8b31113a2dfc47e8fcd11722d4c5c295530e9e365a4eac1cb14de42f44e745798c9a182a29ec0d707863d6c87e853d13aa138488f904706c514f695c83c30c9a36840cc853d02150dbe7148b6085fb035ca8c42b39c522db20c9c2b303260acc5c6889d16fe2ddc373807716621d4c3268feb16da2d4c65483b51016182c071d0d101c50ace44e8b7f16ee1b9c03b8b310ea623f47e6925316a5064eaca8b8d113a2dfc5bb807716621d4c3268ad5206a22945a984f903262db40e582b316c21a842f68bb30c520dbc92c42b3a60e5a74ae891ba832722745bf8b770dce01dc59887530c9a064c6548d65101617b45b0860b042702bc7a391c6832758b45c693071abe3ab45b040e39e8e471c3da4077a06a15e40718b61113a017ca898ad5064e0bf403b88c725ea2dd45838baf1e6101de1b48579079222740718b6100be40fc5bb851116fe043453a8a31067201dc55c89fd228a011c3c6819311fa2db4241946716a62e3470894570882202c8ad8ffd0486084a03bc221071e1d546d4963900ee454487d40e38af20f2423986550a2222745bf810d1462227c57780e3064e231476689fd088e22e41c78b770e9e226437381f31c5e0c14159834c9d9b15e4086889d16fe227c57780e3118a19842398a3111fa24245c68b6d112a1a5433a8ecd16ee40fc5a192d9203e2d4a182c755044209548a8963900ee0c12766c89d16fe1b9c2bc88fd171a227c57780e3112a23141938e3516a536a6110838f0eaa36a24f4c415194a3dd49b684a681c715e45a986a1118a2b5444f8aef0cc211cc44e8b7f021a28c4071878113d240fc7f58b8d04ea2d0c76692d916da407e31680f520fa407c36082dd2751038e2bc83c90caa2d4c350889f15de22745bf8ad501c62ae41108b770eaa50449748b8d14a6536420a92330cc24c5c92d9135082a0fbc39f8162a62f3cdcadf52d996da2d4c69d8b428af340d42bc8b6106d248f65a98f97176515e691e8ec10af2233c58e8655113a017c48995d30c1e2b540598de0a47b2ae444e8b7f113e2bbc1108b1d247a15e47cb92d90f02474456a8581207e137413a8b4300be1c5c5b087bf25254b6644f8f970af2233c55c889d15de2c745bb962d1ade2b544938b6117663bfa6b7c393064e35ba91ec89d25b1249ea89805e8af32d4c5c68b1d0a2222745bf810d0af22b5498b8ec113fa227c91e8aef0442249c56a5317913a15e456a931700be2d8447d8483118a227c9aa4579963a15e4583932111f6571a990c89d0af2537a98bc89f163a2bbc1c68327207e2ddc32a8f9717662d84307930d01660fcc8d4530f81aa1852986c64d023e183c06a94dc9f331ae42418f9916a54c1e0c98792a0e7))) (q (q (ReplayFast.packedGroup 6 0x5d2816c6a115f53d3657c8275113a017c57e8f4d08e619e42f383391386293446c88d50fb24c7c0b98600a02b0eb424f5001984e23a2790c69123bd39b62268e6c9c5f205422588ee8453259c11444c191322fbc382870303da13026f2d12123b5378e03f90949afb083426e966a9957183c06a908918664dd46ad80ca99232ecc5b14c55a1c62e0201bc037029a04025e5c6470c1e422406545178f864052289c5130a2e17f24e6c6992879225e44b89cc973322548764a9b912a4522436d58b10d927d644a9142925b225449649db913238ba4e4c2752601266e44a834c932f18d436240a980f602a24bfc893139124a64618996916f17cc9f548a9864e5c3244dc89320f11ebe1728de48d6705644d845e38ea25b020b1c8271f110346974811e80fb034403e415382a601f20a6c14d00f905660ac807c818f031c03e40cb819601f2064c0c900f9057e0af807c815b02b403e409d813a01f200ac01502c5004e0098162820b004c082410b8026042a2eecaaf0cf22aaa247cc5516250c7e0d686dc8163011c5cc4061800a44843f487e70fbe1efc058800d091e17741d582750f0601847f5930125ee09d45d38b1318aa383a030d2f704ea01848a29301063e2e9c5448b1316223154675431f9e662c3a030c89f25ee178c030890913723c8418f8b11102225f457145e3966e2a34591863713e9018603085e32c322d222f1c44104ea0c7c1e381c909420fcc99c892880c301842f1899b151d178eb0c8b4920262b922eec38704ea4bdc46a8fad12fd14b6800897e891f40fc058800522421fa43f387df0f7e14b4816889f25ee123c1d5452d800a1f7c2968b6d16b22da48718b4a8a5b1f7c3f38005075602c43df852d0af332445b0452d9d5a225456a8ad121c62b22247c31f15923ccc588431fa6aa1a8497c8aca856723b4aa294e6837701dc54d400d913e1f7c00287e725ee003424181bb176631845a741bb98c22d72030d07511dd003603087e7000a02c43f591210fd21f7c22089db0af2123c15985dd26723a74296900f179653a4258800d063e22a424e400d8bc60e1c13a87bf02f206ecb15829f0f5e00342db86911c1e2e345a38b351afa2dc2159c48f056615e44ed844100c202c400291210fce1f7c48481c9208e0c7e3f587e90fbe4ce474e84a3201e0c7c8bb82df29d21ef2247c57913b6110403080b1000a1fac89087e90fce1f7c3df848f267214b4afe817907d5123e22091cd091e17740e4932b2bfa22dc18f808711361a4435945dd84ea4532247d1cd25ee0fcc0c085dd094a22dc2478387254e378a247c48f0dca169c36f45dd93e60bd418f80870106177465586b7228d32ae13a9629229658c2159c7df0af227cc7ad89db04ea110403080b1000a1fac89087e90fce1efc03b81c507920acc65591cd1fc2128417a8183230e452cb1451cd84ea24248a6c387014a4a2457f4cab87924ce4452932a856701841e49121038a15e47ad89db08821f9c00292f701621fac3f487df1fd63eb4a2b93390566127475e831f05be58aa2bcc44100c202c400287e70fbe1e042bc914d1fd632aa8a6c78113b6110403080b1000a1f9c3ef8579208f556cabc92d5208e538c56090cf15f915e689087e926723a741f5900f02a615e24edd03f0fbe1fa48908061205a02c400281670fce1efc4ed502d9212191467fc1c92059276e4f989db171a2e0cb9c96871669276e4f992f713b62b5483a8ac519fe2b324edc89513b62ac48a68ab893b722544f989db16c23ab45b649db912a45345ac8a2113b629945b48ae708b2116c46a867b239a2ef452d8b9ea39b0bec8a5514d91aa19d4648cb5d1d662d22030c7e70f7e1f7c00280b1192227cc0308f971d4a338c40891cd1e0a2c42030d2f719723cc48a68b7f15aa2ae40308aeea29b48dc551914d15d548de79992a89e63417c4774c918fbe1f9c05880050f7e40fc4dc8f31133e32447524c3198622afa648cce319224736408844903be2a8a798c7df0fce02c481f89b9000a4bdc3df8f3093732e3403b8ad515362bbc58e89b9168546ee2d691c2a2d3446454850fb957a2d5c54f8bcd16692646ab395d70c46339c0778a8a856706149e78138819b08140f340b1913e033405887e9000a44843f387df0f7e0acc4c890bd19c643ec89ac6a115c643f62248b10a1f74bdc9aa50bda5ee120c798cc611e4309d45c18b3f1d9b4f34707499181b219144c88a14856703343f480b10b021f9c8ff8fd3000a4bdc89087bf230209d497240cd81621ca43f4858123fe1f9c00287eb22421f7c88383bd1e5e09d4ad88d5706c21c5415980b3019a20dc484807d07de0fac3d8849b096e3eb428092549bc72e0cabc954887572e345ab8b8321c62d9214ec27525ee0ef41d5946311aa055414e867916c22abc3ac8b61155e45345894155a79a2cfa058c0050fd644843f487e70fbe1efc0aa91fb0e2a5a64ad88729113e4bdc13a8b9d01624d6cb3582b312123eb41c393eb11aa2bcc8b48b5699573eb4359d2f728ad0ace25382b3094102c644f92f71cb202c20aac729113e1f9c00292f722421f7c3df83bd115e396445980b18906518c13a800f19562c0a007c81111950016890800f016205546f180052d32036438a86b30c1d378e44e81559bc622843f38b8f001e1f7c5c081551715378e00780cf2a8d) (ReplayFast.packedGroup 6 0x233c32a889f1c062fac8d0807b162e2c6c60a805f230a348a32ac62b0ca6193432a805f16052fae5b988cf1c06337471986571eae507c921958b0b7e2faa60acf57113a227c60a89c32485305656d889d283e384458d4c0192164134810904d00760c4c4384bf183fa440a5dcd04d10e52c6e58d8b668493092466e4b1b8f8a2daa580c65123b12bf635490f495b72d443e28b4c84932c041248afd15b60e2c6af8b752b1622747ad8e33113e380c29e8b0b00be348c33c8b1b165f194c4ea4b1b913a017ca518b1b065e000420a958c96372e747e54b018492195c5808af896172d043e28b3c960f2cbc3e28b2a96073f54aaf4249957a092456c8b01871e2bda124cabd15fa2b6c6af8af519ba562c29e889d0b7e09245a34aff88ca119c01d424997062cd4710824917712bf657f8abd15fa2c8257fc65715fe2bf458b4aff8cae1f1458d8afd87262bda57dc89f1c052be66008ace95b72b6c57bce0315eb227c66e4adb95b62af41cb8a9e95b7195c1cb8ac195321f1454a4aa592164d6c250849f0392041e18c806c81332e0c45d90c5113e2b445bf806116e602644c38107154a20242c7969d167e05547034aa5930e2a1e64d968a813301845c190c513025a74845858f016657444048de1058e0aec58c96c90e7e118404c45278c16149ca5b4583925614d40fa87068af73224410915e898301642c1857b0982359c6894a4f8eda009a526c001161128264108c1c912f1dcc18d920b10e6242c852488b8c8e185239dc6a5089a23c230bc1cb121631221bec719041a081493f417583c2083a000c89d0001003e3ac8bd511162faa000c00f0002017c57e8b0321c62bea000c001001e017c57e8b0711f240b4a368175113e29320bac00f00be2bf457c88f9161619e4000902d0bce2a1c1be8aff0c7630540ba8ac086fb003c02f8afd15f223e458586790c2e00043c0864f120a22e457d8ceb15820f0439d4001913e0004007805f15fa2bec72c8bb28003185c44b8aff0002227c1be48978c2e227c1be8feb0ca61e0c44b437d95b62c0c57b8afb09f2003c57c805f15fa179c7358a8684df19cc8cd400f913e2c0c0078aa504de2c1c3ac8adb0442185c81f8af715f62044af0426f84de2b0430b8b03001e2a9456d903f15f62bdc29e8bcd150d09be30b877b1606003c5528adb044209bc57d82b3150e2f3481f8af685671934933426f95b62bd472c91d0801f2bec44f800f07822b041e583c715b62a1c1258af4801f227c1378afb001e23e448389052aed003e57d826f1606227c58382b315fe2704484800e8567227c56d8b0716060df457a82b31daa2a1a137c617207e227c56d8783160622e439486450c9a2bec57f8a8700963b541378af5042e0df46158b06938719148d0958b112f3d6c4ea4617913e2b6c57d8a09112e185c57f8645120a270c3c491a100f622e457a8a870782092c56049c3954a270c5818b01113e2b6c57d86e717e1270e504861715fe241444b8645113e23e4a368b0313863c8473c49c3920a1e1c45c838b15b60884ac589ff2a4e386c5604617913e2b6c57d8b01141223e4585889128da2c0c44b8699149e2bdc6c08aa50eaa08844e18c750c6a185c54390951cf1270e5818adb15f61a6447c946d2c72270c526d58b1cf1270e1108afb138629345439527072e43741ba4d818c922b6c57d88f916164684a724a4f95f61a6444f8adb141223e4a368b031602270c526875309f218cc644862705ae5c5a504cb03160e53644088b0b14122bf444f88971c6223ec57f80d115ea2c0c56d8a4f1b022a1c57d8ed5a5f6331a504cb0329b22c2c58388110cc228243158ed523a62bfa76ac89711f6183c30588e511c2060c163935894132c0ca6c8b0b160e204444b8a0915fe296c76a889f15b62beca93904a9dab2c0c44f9075149d296e47d8645225528264628b0320122c1a44bced5217e2a1c57c88970c622bea44bcb0300be2bf47d890bf160209d457c8a8714b6179c37389c3149a28248a1914711f243b45858af50cf22354928840b0fb2225c497514786d22c1ca6c8811161623ec64588caa2870da458185e70dce5cca876c3bd15f6468c4ec8af694b72bfc33986950c762c0c2f386e7138629345048ee514b60b7444b893aa17f2bec76a8b0315f2017c57e86a104ea42fc57a8fb1196942fe57e85e71f62425457b89d915f5425658086e72b16536458588fd19165cd2000cb030d7242543bd958b24ce2bdc3268afb00023eb45078af8a12b2c1c1be8b02a0f3320c020437d8d722bec1be8b0b21c6034457e42b3a0ea2bfc6c082b315f941d658189c100f62c1c408889f11953606581805f20ea2b0483c8af5212a2c2c6c0908b0166227c6f08ada9b032c2c57f889f1b01425632695f70796047c986860b0c1e55fc5d78bc1086a02bc15f95eb0506011c86850798c9a03448d08b0b160e53643c18feb06f941d6aca805e8e5b222c396837485673ec434a82b2a08f072c1d784a4938351b4a4b89c121ce2c224e0cb09175e23ec472818313823ec27a6c183175d33de365860e9833184c305939f0c8e1b5485f866a91271684168893682eb17cc44e805f15fa1ae444e8b0311f21e1c0ba8b011616224c2f38aff0cea17f425c88bf183223520bac8f91616179c57f8675136a17cc288883f1e9a3ee457a8cf714b6)) (q (ReplayFast.packedGroup 6 0x176466d8611025a446a66dc9050f0e227465e864f1172176466d85df025a4da27d5c08701061ada66dd101010e16cc9c44cbd8bb224143c3864f009222748b74c31966e41ec5a44b4786d22b246188aca8f37260497b425b8f3617cc12d8b470f36096c65e85f30f0222747f5805f16b23eacafa4cbd80ee1e6c2f9825b113e32f444e8b750a7532f644e872900be2b2c5af8cbd16252d1e4c08b648f371e045a38cdb1fd640fc7b7889f15c22d043cd8b0e99b740fc59d4b4780ee40fc4c08275168e2ce45a087c31d59096e12d869520ad096e2f9827500ee096c9bc825b1ede227c3c08b711fd6267c6f9425b9ede227c3c08b6b17123fac12d47a791f6296cb4e87a719b543ce47d969d11ca439c876c58f222943763b18d4aa12b3eb497e503581da03a45d04fd987de00027e2c087296d3e662d8874c9edf2274aa94f578cf2453a78ec63720953c3622d8bb29dcf2c4c33a8b209adf5ce45c14aeb91222c646b78aea8ed31da438b4ee3904e1eda5efcc9902012db65b68cd10cd619bc2d6803a96db05745ef49698e7624dc8b18968963b18dc76d436f963a26041b78b1d03762db444f8f9915dd0dbe322836f206938ae85987a89c0707a41a84d6189f218dc7cd4c41988230cc696c0d90866478a620cd611a5a31026b0c6131a5b1384b694c3198622eca65dc8c51a4514ee29d8add15462bac576953b197514eeaaa8ea5089214ec9574d2395a24ac455f4c2980da1b6c2c5860a982b0bc4a9e40979122025a5d3cabf158a46e45504af9838600ea167cac9059e3c323c7c78f15060e5c55f40258cf2009257bd0cf15152b6e5d98aca8cab19545748aed15b61ba432291a115462274575875515f12b6e576865515ee2b6c3748af9809222745758ae3102e34ac6cb84ed0bbe2b7a56dcadb15ee2be258dc9050c8a22e257cc89d15da2be45718aeb15be2c1ea198aec95f31e1c5834af795ee1d3c5768af9160f192444e88b915d62b8c482881715f738445734af995d22b7c3a98fd895ef2ba432b8adb87822afc56e8ac18c763cca32bcaa30eaa431232acb750c76227c57686550f0e562c56e8657120a1ba65738ae32102431232bc64d021a22e41e18ba71e79195644f8aed15d21ba456f889d15d61d4c6968ae28c77233c66e8afb119e337456d902116362b0432a88910c762c1c1248f6f1eae0da457b8af91ade02a432b4af795b62c6c560863b2a262c1a56dc2491ede233c8108cdd00be348c57b844917662b6a57bc8cf15ed2c6e4678cdd1eae30a44828b1b04923dbc60a8ada9853233c66e8f570c762c1c08682491ede40843df8b9715b62c6c60ac89f24f2380a5cbc7870bb2193c43c88b912c34aec8b74735889a3b8a24bc047092e176432889610aa212c4064969f027d18ee467863b19b90b6e39a82db0e612df62268ee696070ea488f463b8c762b6a3e2c0af2d3918ee2888249119e227c701863b1a463f141248f6f2042017c5ba927911e22c6c34894bf2d3918ee467889f1c062df427c90211c6618ec88886568c7718ec58d85ed119e227c7018b7d09f23d5c03d8e6b158118ee7148b7c8493233c66e8afb16fa092458388cf19ba18ec5818adb0c9a012c56087c515f23d5c5e68eb10cae2c2e10b8c2a96072b6c4678cdd1eae227c70191a10cae09245838b7d204238cc88942498f8a2be44678cdd0c763d5c5be958b0c92227c56091a115b6380c32b824915eb03bc67a47c58c76233c66e8f57077a1f145838a2d8c9227923e2cf57119e337431d8adb0a2221ac56086370f8921ae44f82b30f1214f23e2cf57119e337431d8adb0f8a2df43df8ce710d617b45608d23056619340578b9690d72df44678adb09f21f144358f9b1c0521ae4678af48c7728b4583886b0c762c6c585863920421f14a804a2d8c76233c66e8b0b2042017c69185e70f8a3d5cac5889f158222dc56d8bd31c0521ae31d8b1b119e3374585902100be348c33c8e2a8c77233c66e863b077a2c2c3e28b7d1eae468c56d8a0f160d18ee58588cf19ba408402f8d230bce19e43e28b7d1eae21ac58d863b0f0e2c1c31c8dc91e3918ee4678cdd2042017c6918b0b0f8a3d5c4838b750f7e23b4405886f0b724a3c315863b11720f24560486b95f2233c66e8f5710d628b48a2810290d7233c66e886b1616408402f8d230cf209d47ab958b1ac22c1a516c657119e33744358b0b20423d5c48387bf158201246148b028f8b233c66e90210f8a017c69186a115b51f164678f5719ba2dd42398b7d204238cc41f9095163621ac44f86450f8a1f6c70191a1145a195c1248c15217f0c9c0f98304a12b1a6456d5075819604fa816c90b063617649614eeb8cfa3baa5bed02116f9305660a8af89ac31324ac583c90bce01ec7ad8d61230d4086467889d19b93f560e1890b10b2175c8464ed982ba2eb2710c6791a6d36063198ed89abf413403c874c9a2726047298cc497d721c4789883c96fb2dcc3e28b7c90d722747ab88cf0caa2b045f582751616017c69190f30cf2344c57c80bf136a1814315886b097246842ec80492235344e5f5805f21e6233c32a8ac116e63d5c1de8adb23462c1c27c8e6b15f530561de8adb2346444c5834beb919e19547ab86452342012432b889f1c062b045b989070f7e2b6c5e68b03960e1e1c2ec85df0a4a16cc43746559eae) (q (ReplayFast.packedGroup 6 0x144039804f00a61f763ee8dd08a4702fc5c84091a4ce29442918a4500de01c40288073009e014c92c8dd1113e29241c782210122562c51e8fb314b90246037807100a201cc027805324b2374444f8a49044229141c78091011a29544cbc75b04b1148e9338a51048a227c4cb8a551eb6148c315925513aa297431b8a3c8a47499c528899714aa01bc038805100e6013c02992591ba21d6c2914997811e024c3c389e12b16299451e8a5d0d32265a933d26707260a3a933d6b9113e1124524526189a2182a771c63b11a933663ef8ee28297052c66c5259913a29e292aca650c662972929d1f506014126ad79048a47f0eec35e523d88c64fba4c1c00513060a641f7523b8772329291bc00513d632028f8c31500d9478e3218c5aa3a7316c03651cd82ae2db28dcc719079707fc104927e83f71e341e595f7008e032c0fd806c9c63074c718519da1662db28cdd5b3100145de2d191c2a2df190c8ec515f8c8e4fc265eccbd171a51c45bc514d827204f43288f5aa293072c8a3c5d11e2621dc78a919ca287242c8235135a6221eda895cb3d0cf22d6a293c6c90a4d2e8651a89ef174143a63bf920a8f1f0ce43c78aa307222a02860c773241542f61938bd4a0e35c6438f4f97995a00ea7bac15f07dd3b3665e87169c335324818866e997b1d9c0134bd982ba2f625c6c773004d2dde23095070ac65b925afc6a300812d0e4a186b50ccd27ae3b5802690d3158c3f6886893d3060c860856b0201260696a94528f370b0c0c1806c8d4707fc104806d203e19aa149c82b0f6e0a4c9eb4213913a084a306c99f16ae2ecc5b2453b9eea23b2109c25b0f36048402f860d042623b4ac782751ade204429d460d8242563c12d85c500be1e6c13a860d146227ac53a8ab916ee2d845c68b7f0eaa07c437386a50d4619e4b1a9639126e5b0c495460d8242017c306453b8a762dca306ceff12a6261c35084ff16c9096e090825b1212227444f805f191627a477f80010c1a143e4a989870d42143c5b2460d94a6386229dc4ff0f9e3b32255c8112505096e090923f0f36227444f805f2b1e49cc77f8b9d1f5a18b412d81bb095602ccaa8841528ad12ae77f8fad190e12aa12dcfad1dfe2f4c70c41218f0204843068b7504b6260444e853b13c3193c4ff425b9302227412d453b9f5a565a12dc9e10c1a096c0908275113e14ec5a18ac715964b4c9494b4384ea063c0008b4315c22a1457290cf15c52d0e5ce8b7504ea0c9c8f8944516862d3c72b8b5096870c9c5ba827524c203bc318904b1cae2d7a509c1bb16862d848678b528c1b2604090860d0f020ef487b889d001a1c6438b820d09ba134c9ad8cbd00d9183644e87810a830034509453b96ca2e345ab8ddd1711048644f81210f02260429d8a13113a018229dc9e125ee3dbc44e853a82432604090453b8c1a14ec7cb88ee8243227c2a08f6f16ea04847bac8ef1e6344d467141218242150644f889d0a813c062e984dd0aa1337e7808b368a8300343c087190e2e08341028cdf09ba01b426989330a8247fc0a983ea8a8327842a04cdf80be470cae645418002017c97b889f28c63964798854125ee09d41fc8cdf0bba30da66fc2ff199a5a544654a138e321c5c51b84dd09a60a724f0c98114263eb43c089e102322dd466f9366823357ac3f38a370e2e04643dd4cdf80ca284c4f08275014a0002509c78111f6284c0c849e18f02001c4f095c3023d278691f889f19be1e040038f750002396446389e109053dd6af587e719061c5c8e184dd09a6021c51f829c9b47080c0364d238c1e182c06a8baf266532f664c95509973175c8324c318196183a5f6c1c3211927a632783bd1e5e3dd420a89e924b655441f7873f039603748eb80f1007528be0f98a2e89033fac1e481cb094a12849e582bf00da060c37291870a8a3d6a14ec7b70f7616bc2b6419183222384327889f113a064424085cd0ba622e4096829d00be40fcb4e908b1c32134405985c5281222ec5f68de11a452fb6459835906b601f4036891920825894a5392b31d6924667c8883a853b04b444f829d1f2e120a14ec89f113a0a7440883b796ba3a945d98b4e853b4bdc44f9071113a12042dc829d16422af45c182ff0eb2211a14ed2f7025a227c44e8191090217342e9829d1a463c1477f90e90e2e47fc29d91c323f2368a14ec12d113a0a7481f8f051dfd0a767828c311621064609681910c9e22e41db8e510f7e12042e9889d053a246465c8d9d1e66171248cc96d123225cc99a8b7510060aec742955492db2fb402f49198002231c48c8baf2bee09d45ce896c92331e9c13a8b9d19790a76096903f001a09d45ba825b1a461cac0c7800083231efc24085d30c9e22e41c5812d113a0f3444f8191223640fc006805f100a0a7485e82bb058e246288dc7ff10123bfc03382c505760b1c1b2911b07d23a3c94883ef28f228ec04180ad2532005288dc26b1c32347400050f587d2415e2358469007532f65ba896c8903193c36d864f117232f42404cdb9df200ea240c64f090132f666d804889033e9c099c64f113a4852096c787120a176482b812d00d6163c658412da0ae04b465e864f0f0e241445c85d91ffe1b6c09981c1038e3e9c2ef803b0962120440084e8a0af24142ec864f0f0e22e465e911b19b704cc372412d997a193c3c389051172) (ReplayFast.packedGroup 6 0x2b8c862889d163627fc1e08b971972195c56f806d09f204dc7a448b78ef61c8e40091da832301c4467889f15c6431441f8e931d662b9c3228191157e22cc9ba820d21c62b94845969d219201048448de513fe0b1c15d858180fa5894227c89f252251e41f4419180e2227c57190c5119e20fc7498eb315ce191440888bb06720644572908b2d3a432484484e111de23b4348866b239e02b441b817b1cb20a546ad844f1d09064644f8ae321c64312038c89f15c6431444e805f15ca01c48718aee80e3013c016889f113a017c53c8adf15c62b943508ae1173a09d445d89bf218a160455f88b715d2064483e807115ce40cc47882dd0e462bf422e407180be09d403889e180f6562c09641918f0e18b43188ae7150a241403d958b032122de44f8a7915be1e1c44e805f15c22b9433c8275113e2b8c57286a1218a22747828f7710162bb471c802f0972396c5734581913e29e456f8787113a017c5718ae50d422b8433c8275116e2b7461b800114fa278457485fb0e5216040968a851b0a2b9a53ec62d0c622b9c54289051ca12786862889f116e2b7444e805f15c22b9413a8ae3137e1c8e45d907d0d423c144788ff5009e00b4373867911761c8cb1a88d50fb630fa45bc89f14f22b7c3c3889d00be2b8c57286a115c219e413a958b13c22a1457388b7021d29e644f8ae3113a017c57286a115c2283c8624a758eb632a2534c89f15c6233c4058afb0c8a5a74307908909c21ea40568837052a080c7c8940a94cb22ec4654a618b6a1ada52ec5a90d6e1b7a522ca4514b32af45798bd5170529161c58c0b168e3cf2520c6531eb6241447c880b0382290452286de94ab2b3c58b8df716f529465688ab515d62e0a524cac318122a9a522c8a30ca63d6c4ea81c10d221abc0d481a703464bdc09d87a91cb223da520c1c1120a194c1e18e510282214c0d386e2947b105439f4a398c562e4c6598f44946b19447394a319a9a4bfa514c6370e8d28960d188b085530aa45844a218f16151a50ec8c728ad286620a933c942f021ca7d9190942303241b04a0d85be3e8a502c42b2466537241cd1e51071029e1ec83df02d2029a500c1a90d6d27ee825836b1765277e0e58b00805b00b451a414da4f605340c249a98bf62586492966a805b00b444e8a28910b20a47d046358fe63bf2016c02d143100ce45c896110ed00be48280611c7221bc2e891c30f6900b60168a1d0bda00bc01986a10c5100c625c84ee805b28d44d48721006200cc02f86350c8a00b45188811110a1cda4b6c05f0c8a23ec4b648858ea21d5c5128c21142100b602f8b1b0716227c01695d318f62802016c05f16360e2c84580b3005a00bc4fd80f127922842078c90500be422c32285d91ffe03c40bf852520c918d651086990e42017c01780330c52189c44286330c6a28444fd889f140a277cac580d1146240fc51c84ff1449277e65a8a0c935300c4019874f135228d43bd8a310e9e00c40199194935331d45124951866225423eed01f020112ae150829902b2053c2b0806c892b020c04290f5252111f64808fcc871b1e2c905428f96c223e45b140939f762d5a048c9bd0001023e0008dfd17d223b2046c49500e70a04141822f263101c65718a8515c22b9405f86311c4101be50b89a90f6d014e38d84b117f5014644886891f6d013e028804f00a601bc03880730122290453c92591ba24b2453e808f14c2017c1478645011a29543c69077071a11f2046c08f14c229e492c805f051e5a7425c84ab14ba01bc038805100e6013c0298dd1011a024c27c86370a3d0a3e25592d314b9023e9648a7d14ba023c049828f14ca1a64631428f80de01c40288073009e014c92c8dd114ba29e4350828f0c8a193c52c8a0f14a90a3e3ee92c914fa2974037807100a201cc027805324b23744147867914b20e348718a74871b29e4048838d14810a3e53c87dd012229041478a5913be29d41c6d1a11636294444f83c107191f7653c809114821d3c3c492d4851f29e414784ab14ba29e46758bb3148a11244ff8a5089574b2453e806f00e20144039804f00a649646e88a5d14f202445208a3d0fba017c53086a11492299403d84ab14e9292652e8a7924b228f43ee805f14c22964049924a8fbb29e4326809114821f7453a91a114a2227c659838d94920e3452247dda59229f4037807100a201cc027805324b2374453c84ff14d21f7296ac7dd14e90e369648a7d08120e32969ca650d3218d4ae752c9a59229e447c8a7500de01c40288073009e014c92c8dd10fba1d44534c75714d240fc52a47dd80de01c40288073009e014c92c87dc93bf2974037807100a201cc027805324b2277a964ca7924b2017c53088f914ea2974037807100a201cc027805313bf438c6e8447d93be13fc53a438d871a11f295cc90b094621dc0e192b8a5871fc461396a4a577174478a86daa573174401d52b18c8e32aa957c61309c244541b252a786364a9a956c77f17e54aa602383c50396420c90c81a71b9d4a9e1e292c8a51f0fac946c15300d94a26323936924ff03549ba52678576167a88bc1cb075a19443c29083008e3c2437f80ff1e0201b40c19117007617347d38da097870e9c5e15255918623c27d9c77f18f902460488a78972310aca244091812229d4037807100a201cc027805324b237443ac806f00e2))))) (q (q (q (ReplayFast.packedGroup 6 0xadcb4c86131e8602b45a18f830ccd0ade270871523f50ad644e805f008208140c896812776136480f91da8323498c38b414f803a227402f80050082053c10a8bd11686158c036819101b208143ee901f2dae19aa0c8c89d00be0074002814f17a22d0c2b1821500821994036889f146e083c3db81910002231c047c80b011d06468c681570976099a0a7c01d000a010403882b704060b0c3db8bb710163dd4374401d83220ed415a8829168606441da82b52622202c0a7889f0f6621840ae923d07e21104754801c90c30ad440580710dd337f400042b5876a064444e805f0cae0ad45a186670f6a4bc43748a7a856b0ed40c882b527ae227402f80710cae0004229814f21a22bacb4c80d5298259844df8691242e306a15ac7e514761edc85282b510ea22944394657913a017c42593d702ae19bc5b6818315d50ed644e8657076a2da45948b671d4e44e232bc191113a017c038889f169e2d445a68b252e461d4cb218df30cae43f21dac14f113a0ed45c18b7b166a52bc5c487531b2d0ed634c889d16ea064402f889f076a21842df43b58d3222745ba819100be227c1da886194da195e3c491a11a260f1c18d82b320ce012c62b43b5913a50d41da80010d3222745ba889f14da224431d8699113a38cc5ba807111da1c145ed81e921023cbc55a81f325950ed679a80708323053c44e8eff24e606441da94168323053c44e92731dfe017c03881910c9a09ac76a85c50caa3cd45014655913a017c32a806b0ac619bc8c694eb16863dac2d8858f17f2184c5d180ac8cab2274b72846108c600ecb7c85692bf106460a7889d00be182c07190d12bf1053e44e805f11f2047c71888a70c164344a75866f0fde167a038c89f218a01c457988f915de20440a78001032203446e14191913e2b8c57286a1029e00040388af311f2227450e414f913e01c457988f915de2b8c8628191029e126e21291cc84c723149604191913e01c457988f915de4314131819111f2227408f8baf29d5098e44f807115e623e457790c50322047c2b181d19bd201b20c8cae3029f438c5724071913e2b8c862807104c62b9c32b886115ca053c8e18e292d7a2b7a0a7c89f04c62b9c0e8807103222bbc32a8ae3029e385c7c4414f8cae227c038819115de074432a8885000229a414f803b05420a641318ae710c22b9433a8ae9112222ec0a788d907e60fac24d8add08122afc06c914094d31eec3de8ef5091a4a049884885913e098c573886115ca19d40e88ae9112201c40c88aef0caa2fa444e8c3715ba22144dfccc523420f1c18d882b0c92419a442c0a5220e41a47c44861913e098c5738ae31c2e29a444f81d115d22244038819115de19541318be9113a1edc3da85630ad622140369041056e0ae414c800110c20d940528cc52a492186000807d019602946628860910b013c016889f00e2064457781d10caa29a43da856b0f6e195c8628ae90dce224413188bb15c626fc0b38a79000222143ec87db12562a8c0eb8d0f15d60364b994aeb8c26183c32490d09547019c151901f1ed219aa53cce1505425b5c93d87dc94d3195c44f81d100e20644577865504c62fa43df8ef516861eb4442800102ae3912442c89f03a22ba4448826303222bbc038889d248a2b7466291070149195e44f807103222bbc0e886551052195cb3296712df615a43f1866f0cce20dc0ab859f0c2629ec32486e9802e471a32bc89f00e2064457781d10caa20a4574889104c62b9c57286750cae4afc3da4657805a013c44f826315ce2b9433a807103222bbc0e886551052164c574889111762b8c4df85670aba23543ec8c7311b2110467e83f30002212c442928e83a3227c1318ae703222bbc0388ae3218a227481f8adf0c66195c576806103a2599453441d1913a227c32b8aed00c206445778071207e2b7c3bd826315ce2b8c862900d14f21ba439488b72aca036488381d1196129e63198a699db62b92374c89f157e2254038819115de195c5768e3909b2138444e80611fe2098c5a18665014a28dc00087b723ee4c4499c92d114d119965af820903fe5b5c332806d24f6040232bc89f0dd2098e44f819115de01c445d90c5113a19144828657157e22541318a79100201848cd8aed1846183c3778e47030605fc96b86e5111e3eac2e88cdb1c7529e61318657113e0644577890500e2191432a8ef50fca182c30780d5030605fc96b86e51ffe174442791c71b561adc60880171f563be41514263913e06445778905113a098c4f08b9684c729e444f865703222bbc0388ae3218a2b7c13187170e3246e427084d9146e2a8c3ad8a85160d297638b84e109b22a1438c89050c8a22744e58ae126ea183c9ee817f14b92b8644f889d05860af474783e908c22faa542c29d0f6e4c448248d5b2611098e44f8adf14f20644577890500e219545428263213a3d240364263a18a227c574875304c62b8a542c64500d2019c305860f09ca43440c1817b02fe005c10a8b9b25de0fac52e81a90dbd29e644f819115de01c457190c50f121dec3c387c50caa2b7c5728e4714f22904ad98a7c9483227c44e8a41262129f69d9969c94f31a848f58a848caf227c0c88aef00e2191457190c51166574c54288b70caa3bd432b87870f8a2b7c58e8ae48caf227c0c88aef00e2191445988b70caa3bd457489052ba6) (ReplayFast.packedGroup 6 0x96016804f00491aee016804f22610fde01683f68d3300b461d468f809e25fa332c04f17c5195e027894e83f300b402781f88cab013c48e459d809e41722c0c02d009e424a29bc04f005a33f225fc04f0d1d12ee02789208937013c016969688db00b48a9444f805a013c8b1443b809e4c7a1dac02d14bd0df60278f8686df013c4c242b7805a406a15ac02d17dd0a4e027802d1fcd09060279090844b00b40278f52836f00b40db41fb805a013c25f40f9805a013c07c41d1805a246a0e6c02d123d06460168916829f00b40278b9e823f00b4027893a822b013c016893681e300b4027892281b700b4027893080eb00b4027807480b7013c02d40d1809e24ba056c04f17790246027892a811f013c7b9405f809e00b4496401d913a017c44f801d21165a74322808f277658940ae80910b3e0b1c16282bb07d203448649089239e02b49e881e681a32dd4b4e8e532566529c0af94c929a61a442308a6c8123227402f801d2d3a023c9dd8b750c8a422c44f87c5239e03447298091025a4344808866681a305ec84493751ab602b2048c08f1ede227402f801d2d3a12e44b6889f1dfe394c2e281cd2486224408a846d1b3a13fc89c811f1661023e44e805f003a422c059969d12da01c4047809101b603c49918d9d064e053ca7580d121a200048a287490b89053e048801d011e2274ae8805f0c8a5a744b6858f10120b1c0a7883b0f5a0bc4b64957e829f0074047889d12da024402f969d0b1e202416082c701b603c48458645113e038c7a381fb216619ac5b686911bf103c644e805f0c8a5a7445983c101e2163cb2a91fa81e30f0444e805f0c8a22cc04795d1211625b43e2821529d627fc03e856303fa508c90089190875036e048801d011e2274ae8805f0c8a5a74845896d01b622ccae980f1042a53ac03e856300da080448c904081e3227c44e858f00da0b1c162835f07160ef488d40db81220074047889d2ba2017cb4e908b12da4c8c6ce818f000239c401d829f27ba03442c7806d058e260cb64929905e23d02068c89d2ba2017c738803b053e023c845896d042a53aca3291f916ee1edc2b187a90f3624640564091803a023c44e95d100be5a74845896d113e089486484e1237201041be8a370f361edc41d91f913020002047c89d00be1914b4e808f044a432484484e11fe246e41be8a371509023e44e805f0c8a023c03d8789163603c41e08daa811f227402f86452d3a023cafb89e114824eca047c89d00be5a74ae891010c8a01242ef8dab21a222cc4a193111f11007644e805f00e2227c00e903f0c92024462d80d101b6249c0a7808f0322182c30784d101b201f40368ef5052e08041499404832349cc2e281d11dfd023e44e805f003a19243c680db078222e4068809118b6053c489889f124e3f4c45d860b0c1e134406c807d00da3bd45f2808f2081053e45a96d281b7034444e805f003a192462d8091113e036c47c814e81b7036c068889d00be007481f8071032249cc48985c51dfe3b040e8ced504d50646038889d113e017c00e903f01a2036c0c8878d012221b47e981d1162a2c4415a8a530002385c32b41d180e2192435d8de083231e345648acd1b3a2b0c4368ed51505045645d8ba906dd036e068889d00be00743248c5b012240fc038889f01b604540a7c14f2a3a00020a7c49b03a1045677f9273281249e42e240db913a017c00e86490c1e0344048903f11f2530400086572622057496887a881a3227402f801d0c92316c048903f01a2036c08a94c100024ce4307865516da42cc3c382b2822b034444e805f003a40fc04889bf1dfe49cc34c889f0caa37e206dc0d1113a017c00e903f0c920ef44f28eff24e61a64048889f1bf2227402f8649077a2794068903f0ca9024644e805f003a192404880db022a007406d811f913a017c324907300d6182c30793bb09a2589405691ff052a080422740db913a017c00e903f01221e1c3249073023e227c99180db10da562c0528a4d029e0ed4305414f8f0e227402f8649113e021c2e78933048238fc850814f0a8e13440af8295253e529a0a7c5cf0a0216cc0af8873058a529a06dc01d01221e1c44e805f0c9241cc033806b023e40fc0a78319120e468402494c100024ce45ec81cf01b600ec2e7915510ed053e08f889d00be007481f9323029e18ec5ba864903210ad658a86991621064646b83f31cfa4674307414f823e2dd444e90ac822b0ef44f24091823e2dd444e805f003a40fca0d401d913a017c00e814f023e04540c887bf0fea0b1c15d82c5282e02441af8365115a0ef475f84d90b01024644e852b01223dbc75b4191822a00740208203057a0834104814f023e227402f889f03225a049dd84d9015a057c3078001114e43c44c04115829e047c00e889d00be227c15a811500820644b4093bb09c213640368837203e055c0a8860f03fe000445388af130214dc2ce84711271045600e814f056a227402f811f0f7e04549dd84e10b3e01b445388af0c9a055c15b83b59c5a2d0a15bc0710002114c44f8b75113a53ec49c8fd3137a4b2c4774115803a053c15a889d00be2dd4309860b114e22ac457864d0e36598485986911ed219bc896803b0b1215bc0d4819d0f36005c08a84a124350ad644e805f056a0adc33793bb0b125ba215bc89d00be167c45588af21ee)) (q (ReplayFast.packedGroup 6 0x28dc32988b9071623e4006889f113a1c5c43884e31016290400b820f05862b847428e3b14ca2962006c645013203ac3bd800d23364a2438b8d5b09b230c2006c00d04aa0264075877b16360e2c81f89050c8a0074038889f00960f348dc88010c1e0f2c0c1817f0dca4b5c2e888650d6e09f477c82171b190036199825501d640fc04c8645003a01c444f889d138646840068ac915062b1482c9118801b01c4075903f04aa0ccc44f8099138619148d088f921f600341d5877b16360e2c85e43ab955a26b4550400d80e20074075903f04aa0ccc44f809913860034446832715922b2c5419327158900363228099234201c42298001001a227c199825501d640fc1d58ad30dde2e9a1d5c6450132468444f89c3066603ac3bd8b1b071640fc038889507562c945458af515510eae3228099234201c42298001001a110444f890513860ccc075877b16360e2c81f801d11f24bdc44e834f151e2ab401f82210eb6095c12c81e905ea422c8ac8bfc869f416427c834f179a44443778a98869f395c55b400d84aa0264075877b003a2274017800d1fe228dc52e4333813203ac81f801d11f24bdc038889f113a2d3c5ae8987165a0ccc4e186a4866732d458c425581d6026432288b3116d03ae00e889f113a03ac5a78b5d04aa3a945d94255913a026419980eb00e2574c54b8b4f01de00745ae864513fe1e1c39940eb81320ccc1a789052ba60074322807101d627fc1de874f0f0e1d7c11083ab2aa20d7c0f4925b084e2a2c1cb825505ea127c2538441033631648eb8fd8884f0264199834f01d60ef41d5835f03d201c43af82210c8a27fc3c3874f2ba61e248378a8e875719144598099120a00749ad8427128230a41d581c309264a6c35b478980e2088400e889f113a416427c911918ea2a523afc099066619141a780eb13fe1e1cae9801d113e227455691c115022aa482c91ea869f1e241e08b1a81d7007403880eb154e1d7c55640eb813204b419995d300e203ac5a6834f152903ae0388099025a00740758c53161a475459340eb913a0264096889f06661914459807101d658bc4058a7c8ebf2abc8e08c448e673c74596472d958a4464541454d8f1e15345458a9518a62a022a6c32701de0dd46b0822115510d3e5e68b2a82671e1c2ec85df1d1616cc0994333813223e4991801d25ee1914038889d0c16183c25c80b30a9a0ccc5a78b4d16222b248d08df515590cce44f8071003a026447c92f70c8a183c059854d26460ccc03d89c314922c5a199c89f00e2007404c88f925ee191430780b30a9a4c8c859833315863abc1a78a888667191430790b3113a227c038801d013223e497b80b30a9a1cb42f6932323421ccc56889bb15062a84077839704420dd41bb8331066638ec220845b08b249c41be8e6915890d3e077834e8e67227c3c78071064e0d3c0778a811aaa2a521a7c071064e0d3c1b98fe507e611041f580008e5b0264322801d00e2227c44e8b5d16262b2c4e191a10f1e33e467a8aae8a9b23e40c78cb501261a846f08aca831f2d5c6f08ac881cf4c8c5c18b7b16ca37ac56c4099803a227c44e809901ce063c28794a08a770804a5343ab931201b20c7c0e70c8a183c47d90f311c223947a687a681cf1914073860f11f6239486588e081cf026400e889f113a4bdc0738783237201847b7853a81cf026400e92f7113e22740738b4f031e2d4a073c89d0132007497b8645113e039c135818f00ed09ae81f889d003a4bdc038889f1126244c452418f902214ea073cea517662d7204cc01d00e2227452d80e7071622b41de83c70792026481f872d113a007481f889300e2063c4088b5303762f34598418f913a007481f889300e208844f992f7113e0eac4768913164a2a3ca71803f11de1104725889d0e361c6427080612d16201204cc0e7078e296c44e8099156a2acc55c84ff1579026607383c714b60ef4991889d1b3a19141c580711dfe0f2413580ef031e000400e850f009222b43998b7f17062dcc5ae87cf0ebe17b44ed8e330132412c3148f050c6e13b44058b2d0a9a252c8bb87b48e6733d403840e7913a007452d80e70a1e1ccc97b95968f272ad427f8ab281cf191448488b9003a01c444f889d207e1e0c7ad89d50e5a039c55c8aad21c62aba073c01d14b6191448488b9207e1e0c44f8f5b13aa4bdc0734733910a0914322890911722274399879323c6227400e8a5b1212191448b8f412b522984aba860a922f182c8dd95748e672214122801d14b64bdc484864500e2227c44e903f1eb62754073872d965a2d3c5ae86a594522a5a073d03f048a22e43a7801d00e2227c44e8221114a244c4e98b4916a62c9454786a510220e5c48b8733044623bc22c84f701ce1cb248bce1d00e1244e82c88b58d424ca459388af9cd62a42452d03f00e223b44088b5303762cc40778397007e18dc712860e910b007444e888511272ae45568aaf21c62ad2442c645121222e400e8a5b25ee227476887830a1e305c071969c8a1f143c77f486d81de0e5c1bb402d805a2542027c04f17411306016804f09812186016804f2069160e02785828d5700b402786aa907700b402789688f8b00b485f478d809e00b44494305805a0c1222ec02d009e1172256c02d009e12b229ac04f0a691d26027802d128d1ba6027802d1f6913de016804f09ed) (q (ReplayFast.packedGroup 6 0x9d4016862f165a3fb48d18024805b2cfc5a7815519d62a5c1228feb079205545c18b3f16ba24245ce8275136a17f405984b9230e0e0c7ad92651d9e00965098f5716e5003e003801d001a2e7444f889d005a01dc04c8f5b0142024c0078c391321003e007800d000e00b404c8f5b014201dc00e8071113a274c5a48b4f164a2a3c5ab8aad0cf218f41cb803f0eb6088401297231c96039a012c75b0049024e0068007005a02647ad80a100ee00745ce8071113a261c04988b5164a2a3c556863d0eb6007444e89871eb6028400383bd00e22d245928a8f155a0e5c01f8221136a341c12b40e7803a00345ce8ff11b922d32012c071044200fc1cb825704b2088c1578024801f0034003802d01323d6c0508077003a2e74038889f113a27cc44980e7130e024c110891313a62d245928b53151e204431e8397007e26d42628259001e1cdc05e82fb05ee0dba073c89d003a02640068007005a3d6c050807725ee03ac61c80e681d72d3c6438b5281cf227400e8099001a001c0168f5b01422e7444f89908143001c44f8b2e813301dc0068007005a007413a889d0e5202645a78b2d02aa2f3c5b940998e5201dc0068007005a007444e809923423bfc950850f141d0266394800d000e00b400e8b9d113e227431588ab0ca6012c04c8eff0a1e264204cc3bd12120c6c615828303c25cf4121881b05de3b4a03bc00d000e00b400e92f7173a09d4038889d167e00cc3948e97167a347c0004033913a003459f8007003a2e74038889f1eb62cbc075402d877a45148d18212800f003400e8007167223140388b0f19be32d2003c099005a0074038803316262d2403b88fb000e2b2c1938a73155e3b0481c8a90800f007403b828f0132204447d889f000e20e44654077803a2c4c04c802d001a2e7413a807116ca33a456580a116c2084c27f872916b500ce04c802d001a0074038889f113a231401984491e62396458880e700ee267a073c449173a09d40038973216900ce462889d00662c4435080e711f2417c47b40e780662c44350802d003a003444f889d164201de2478077158633ac54489e10bd101de016800d113a02842e28729042500ce04c802d001a007444e80770066028410987291dfe438c24140a18c9e24143c3812d078222e2019c077118a0074038889d014200cc0738b5680670264016864f003a2274754880b1022120c48287870bb2278401940a180ee0264016800d113e227412a890513c22e5ca6380610142205c7544255918a227c63089b8831f064404840a1971241ec5694077803a00345ce807111f201dc5a981bb0d42354203bc8c518c20262016c01d001a01c444e802d00ee2d3c4c38b3f211e2a5a03bc02d001a01c403b818f044202845928b0d15161124436418f80e200745ce80eb155a2abc5408c390e8d0286038800d003a2e74016807701d609d43ad818f16922a3c588844901422d4c47c8b570cf209546b98b4c84ab00745a4807116221124462889d0ef623bc405802f2e45063e88c8a8923aa2a42075ca8d166e44645914077805a00740068b9d00e201dc0758a8d19be3dec59140eb803a03ac54889d9151503ae61c800d00e200745ce874722322c9a03bc02d003a00340388b37151e2c44592863d00ee2d343948ac9017e063c39582cf000101de5a48b37173a09d4264807711f22efc5ab4077962211245a488c518c22d4a016c01d00e200b403d8077013220440758b49162223144be40eb805a01ec03b80991022007400680eb1e0a2ce2075c02d00f601dc04c8811003a03ac7828b2681d700b404c801d113e03ac7988a0e81d718bc27c807b00ee204400e80eb1d7244da075c07b00ee204400e87831eb24baa04cc01d113e22741db402d8ca6003400e8071113e227404c83c301d6241445c83b7003a01c444f802d08923cc45888b0d141e2c3a016c01d005a327c588402d80e2007419982210ef61d3c47c92f7173a09d44778823104209544e98b49164a2d343738c7509e61cec08f802d111d0956038801d06661dec5d98b5b18a62c9a085c115012103ae03b89f3076e20440758449014103ae5888aa71b6e2c32050c0a11692231491440a184aa204411087372652489204cc00d04ea0074038889f113a026403b89f3079a03ac0858b5d167e2c6455a907b01422e0c395800082170c9c08583ab1fd22a9a085c44919c6438c58840eb81d6109c08583ca884f2d744c38c4516310f2e37383ca879b32ec56543cb90220eac5888ca916190eae5398333955a09565d98aae81d72dcc58b8ab314e62b3a04cc01d001a01c444f889d11f2026430680eb02160ccc12a8adb15910cce8958a5484ab2e7437389f4821711245888b17154e314c58640eb94a22dca04cc90511f23d6c329800d003a227c44e877b11720e2c04c8bfb17fa3fc438c87bf021639640758e3b14b1042e0e388f90ca6003400e889f021604ec92b92d712662802085c017113e44fc0418eef27a503ae4e492f71cfa45ea04cc653120a1dec45c838b003a23e497b800d113e227451b80990f7e1fcc075879b1d7a3a141f78e3b14b239f48bd89c881331dec482800d0e2e026415e8cb1041e175c00b84e281d728dc0f48653120a1dec45c838b11f23d6c086801d113e227440087f5038e083c09d810b27a6000471d8e5914890266482877b18fa) (ReplayFast.packedGroup 6 0x1c4193802f0062003444f889d01321be493991a128820dd204cc007003a3eb42f68b67207e2ca427c86288127003c038839101de01ec018802f003a00340038fad113e22747bb858516d636e431b8b29207e49cc4df94411c3501ee01785ed003a001c7d68071113a2da45138007113a2da4017867513c600c42f9800f112a007400692f71f5a01c454b8077165a40fcac58b73229e064a03bc327112a18cc71a85ed05ae362c6d9869b01e622541938c7305ba0dac08f8945039a076c84283510822030a018c00f112a00bc2f68071064e007400692f7000e3eb444e838700623fcc03b89e316d22cfc5968e350bd65bc46a084c5095e31cc73782dd1b1636cc08f8dd106d6073420781db069901de7d685ed2baa3fcc7e380618bd641f41938895022238d463286f3039a39bc019c2dd023d00c6003801d001a0e1c0078895005e01c4193833925ee3eb444e80330f0e562c336814900023de47bb8e350dce00c46dd8b3d16823a5c2a04031800e4fac00e800d070e2a3454c8a9500623502019c007003a00341c3800f112a4bdc5098da5000e003400e8387001e22547d6889d00662da459f8b730c5a1e04afa806124923502019c00f003a284c871802f80e2007400692f7000e3eb444e8b5916ba00bc59c8dbb152200ccac58c8716c100ce5ae8a0f164d00be006801d16ca22745ae800716b2003c038802f164e15e40198b5b0ef60acc548804b179a3ac45858aae8067007444e8b5d005e2c9c0038b59001a2d942bc800f25ee01c444f86e70ea63594654880b198a4162017c00f001a00745b2889d16ba11cc97b8071113e192481f8b5b09fe2d84ac591a10f1e2abc7e887c4801f00740038fad00e222740078acb077a00cc0178a2d16ba2d64593886b0c6613e47cd8a90805f0074007889d000e2d647d68b9d167218b40178007003a003c59c80331f5a01c4ac5908f152100ce006801d16ca2274003857916b1003e006800700e222740078033012635bc03d90270b0a06ec03b88110c9a2a5a03dc00f0066003444e80070bda00747d6807100f62f4c44e8007001a003c019807b003a0e1c13a80930bda06ec4088b69167e18040599551082a2732049c007001a007497b8fad11d901eea5193eb024a084a03bc00d113a32cc7918a970e5209aa019c01d001a4bdc0038fad006601ec4764033800e0034019958b00ee01c203dc007003a003401983bd13ca19241c3827525ee33bc03d880b00660ef44f28649120e22741af8093013258643df838d24b61eda04cc033077a2794324958b000e01c459d85851519024e12496191bad01ee01983bd0f0e241c2fd892526b601b4ad88743094101de8038b708067007400692f7000e3eb401988ed003a001c7d68071113e22747538b2916d235847e38a93137e14f2019c907077a007400692f7000e3eb444f889d00662e0c59686750c661b0463995bd035a3a62019c907077a007400692f7000e3eb40388033166a19d42c28f3518e62a2c000844100cb0c8420a84a12946416a019c5ed003a001c84a400f8bda00740038fad00e222745668ad10066003cac58585150500ce003800d15b2227469a8acc801b23e400e800d118a2d847d8889d16ba001c7d6807100ca20449128b12801b23e400e80071f5a227c44e800d26a900be5ae8ce7164d00b61ae83590505009644f801d000e3eb444e9354801f4bf4562400d801e23f447c800d1f9a3dba007c8fd00e2114c6478000801b00746ae8007803a22740068275173a001c00791ab199e2dd48be800f11f200340038025228a096c8d58f6f199e01c444f8327143e05145508ad50ea235fa012c89d000e003c66791ab1c6623e47b78b7512120074006807122d6439c0328c8b07e61efc000845311ee1a444c38cdf12a614ac4e792051e723812007c01d001a2e74038800f004a00b4122803300ee3d6c05090fb00f60c9c049875b005e19e48b48b4881272c9457b8b2680f71cb4564402f913a227c038801d001e00940168077048a3d6c050800d25ee00cc87d809300f6088413a8099151e2a2c2a684f9069e1dec39b880b005d026600e8b9d04ea02fc6758d75164901ee97b807a81272e7413a88b516922c945648a8f0cf235da03dc245190e520a03bc007121201dc7f5807b0a8a0ff203dc00700ee562c0e583c90c9e00b4122800f1212003444f8a6f230e5bd475e8481094a28341f84077806601c40168245000e003400e889d009201dc090850f04e501de32789090f0e17648d185df026614942d884990dc500ce0168245004a003c0038909001a01c444f889d166e2b1c0198327071e5bbc1e4958b088e3952016c007003a0034038802d19be2aac74b8a53000100b6012800f000e00740068b9d00e200b45a48b65155e451459384f900ee1e0c7f588ae80ef45145658b5b020613fc509402d801e001c484800d003a2274016914515422ab455e85dd19d62a041e4958b088e1e4c509402d804a003c0168ac913b22b12016c00f000e242444e802d16ae2ab41e380770f0622e47f5862b14c62a3a03bc1031dfd00b6003889d005a2cd4554867919d62a2c7f5807b0f064a82016c6a1141e0096007801d25ee001c006889d169e2cfc5c1815515a233ac54b8feb004a2ad403d87831426381c5b9402596ba2cfc5a7815519d62a5c7f583c91706)))) (q (q (ReplayFast.packedGroup 6 0xfa42c7938b08c202bc7cc803a820707f491d40a1812601dc9dd815f02ae040c14d83e91d1e021c00e8079114651e4100806d09b6163c28480a08207007401d846f252216d42d88eb5052a01b42c788a3014302bc3a6407b8642035cae98b0306ca3da40f1929080ef024c00e810301421ab42da85a70b5a04440438093225a184cb2f807701ae048409280270ee21d043ff807b0a7620da092c54b009207f41af95f104d2217a090c2050241044605086ad0b5a169c00e8093020647fc20a866f0b222444309965f00ee0f941ae81e702221ffc090c9eb0e3504462d385b5010e3d5478a854b04ca4e22050c01d0076024c0818f692d5e4e7c309807d0536044406681e703d207f41ae835b21ea0fa445180a114323a3c3cc874c81433da430586c90d9a4e7c00e84eb0a162e3c3a780a0822308d411b88a2820716c401d85092d5e3da2075d1ff19a1024e07580930d2202a407580930d22005ca15801d020600ec7c185b50b62228c26a88bd010208ec3a68a87015d040e20a846119a20fa40ab829105be01b426a860b1ed21b2c36684a281d7024c34888a12b0d033e0bb824081270074049966f02b6107401d8fc121e9024e333801d2cb215942af84b51c5a3f04b3791ff07d211845c786131146024c9098dcd1b21024e17882ed0e9a1d3c04981e901432de46a18b868127552c9978b8d0ffd007604980a1003902a65c78e5d242d024e00e856b128500760ae866b003a06a40d380cf1285007600e80851b5a06a44a1856f00d205741f886b303ca4eec77c81a70c26182c075880b01264a14098864b0712142445180a90e99024e1f980931ce2057476c8c4701ae0d64a1592cf0712228c7e9902111ad03ae3488d89170d02a60548773206d039e8d78b86815305749dd83f301261e640078ad70c2602cc65e834a81270574042809301520fc43358943034e033c2b786b30b12078c02040cf82ba0fac850856304ce27a403640a98142033c10a40a1802e024c0ae89b08133005c04182a51286184c8b0855f266a060c99c843e812705745ee407b8cce250c2c8803b0b923df2038c3d70842108c0498071041e293c99888df266a21a438b8e1909ae057a038cb0908422b5c049933111be4cd40ff8abb00e201ec2c387171142009a03dd3352662237c4c68b870cce1a44450957080ef057c337407196124cc419c807704ea01ec99a88df09c23b34038407b80ca42c403d4077961201dc0208ff700f730cc3f8807a81274cc446f804080ef2bc41938339048a003c0f48d4506722c2412288e7146e4cc43fd87fd11be01dc107407ba06e5a0a03bc20328aa0fba038c2752902019499893fb084a4cd4211937509c21b2c323966080cb239ca4040618f9a1f2c048403196aa27bc54e8f4510c2275a012c965023d003e55d971315e1003601d807905d20332003c2051e6d0006038801d000e003497b8001001e00945b88cc7164100be44a8ce8804b00740038fad001a4bdc0008071005e01940078007001a000400e92f71f5a01c444e809316262c64773802504ea2c3c3168061136a2b0c05983c319de0d82012c01d00020034049889d16322c4c4e38065021a003c00392f71f5a01c444f85f300f62b0c1938077004a2c3441f903f01522c5c55381f3071e00c2049c00f24f201c203dd59500cb227c0038001001a3f4c032889f000e00040068fd3001e01c45449279152501960078071003a001c000807b001a4bdc7d6806480f72d6493c8b1280cb1614017ccb51629003e003800d0002007497b8fad00e232d45884001805e0f24086800d001e2d5c0038b4b003a3f6c44e8b4f25ee3eb40388a5311e23ddc476800108822d4440588110376241cac58065159222546778c8d05323ff41f584a1127206fc7c490d900d900be006800f000e007497b8fad00e200bc56483bd00f6241c52988f10002110420a853f07d501ee547800d000e2d2c00e8fdb113a3eb45a98eff20321ca4592903f024100be0078a8f00e20e44017801d001e2d240038b4b001a2d5c0a48001113a2d3c97b8fad113e23c47bb88ed08822d44405881122b63ff45a98243120e1e1c03d91a118560c6c2a1887680f7003c44e8b4f003a003497b8b57000e2d2c7d688ed10222d4c5a480710292000440588f108823ddc5a88c8d064e0ce42398aad146e3fc45a681f30063266c2078304805f00740078b49000e2d2c0068b5700e205240008a8f06723f6c44e8b4f25ee3eb4592901916a63ddc4768b511016456c425802f2342083c5568ff1007e36a45a6402f803a003c0038b4b001a01c497b8fad113a2d3c7ed8a8f164a23b44058f7716a240645a9863f0722229c4558659137e400c55682f5044200fc4cb400f800e00340078b71005e007444e8031166a01ec54f958b0a5901ee003800d16e21614038403196e238a45c1400f805e003c00e800d25ee001c7d680710062024c03d85f30c9219345458a93136601da03dc01d001a4bdc03d802f0bda41f4038800f064e001c7d688950222026438680f501e60b7408f89fd03990266007801d000e3eb403d8071005e3ddc018889d01320e3c0508b6b156226fc26740a1912a17b40388327003a003497b888f0bda00740038fad24ea18a204cc00f003a001c7d6807b00e20c9c01785ed01320dd4314872f1c210266007800700f6) (ReplayFast.packedGroup 6 0x2c2458f82590e79033600088a115e22d5444080cd15760534153957d04d623841768a9d01de0e5c16689031926288a176c2750aa6574c12482e990f6239c649842b1cf109ae000957d002e09d413580d72a264dba135c0012afa2bc45aa8881153a0b3413582cf885645aa166ca9d16aa154c43f824905673d145e942a7829a00040668abb054e1efc3f387f1170e02845aa8b8b024a38045b78ccf1a962c7a153c553029a000445082750e2e356c270806d11ce4cd40be82158cde46920a6c0cd00022d54450827529024b3c10290f70e36137c2708b33029a035c1dd8a15163e2c249b4903d16dd05361c5820500022aec4508af116aa2a748f783d501de00fc71294b8819b22840008275045e05345c79481259e37348438bf3040a08e406684df09c20aec025821504fa088c3ef82df142a0a9a0a6c00111422d5413a814d2afa07f49358a9d132a0004147caf1110209ae81c8b1e829b08bc000887d10f607fcaf590bb0e32079c5c380a11f0904961598001024a053413587f1171609d4147891520ee2ccc3ab8b810fce028443d88a11cba23ba159c125029a09ac3f387f1051e00045c58b870aa6240c157c2491a7d0a6e13a817b24de054a147c12504d6053400087f10fce1fec9988b0911ca309c92042738142372a135c14d11c204940a6874f04ea09ac473933509c21c5a135c125029a1d3c2a9826b190657aa135c275029a00045c388e7024a1d3c38b84e11a02309c0be93bb16c609ac5b788ff16aa37745c5426b80022c7c12bc00104ad04960928269800255f212dce7500f904960a682750aa600040928f5d17162de455d87611666095488a875517021d3c12d88e704ea1fe463380d906ca27dc42682750e9a14a4307425b80023d745c5827511ce5a64633425782c22c2212ac7f72dbd04960a68001024a154c13a8255084244542198b0904b2095c12d82c909b6190c2e9906511be164212dd3490299095e58f844516aa21ec12b425984ea2c7c2228b5510f6574c12bcc7316dd09560008125163e2d545bc827504aa09345aa814d153a095c5998753170222845788ed526922dba12bc55304ea095c3218b6f1daa2bc41d395a306c203643048c672daa01b212bc8e704ea22cc633425580022c7c4408b9511422bc412a90391539095613a824d81ae52aa092c14d085600044738ccb171604945ca424996de1a4434a823b8cce2d8a0a6c14d02b5064e4b1814e82b70004967414d84261d3c000947f029a418c000814d1576056c599875b1f91056e0008abb029a084ca3f874f04ea056c06c8c8110022e2c3ac8fc882b7303413a414d84260004a3f8275029a08e40c9864b02b508e606b90a883270004599821328fe09d40a680d70e9e2aec3b1875b17162e044ce892526d2064cb358911037b32c49be8c3d0bb5064e0a680010426064c38a8275250e51fa0c9cb3315761d6c5c082750ec62e2c4ce947f01ae2bc44408a1506c62c241c583bb163e110c1fc8371049a33320a6c00115e2084ca3f874f04ea2a7411c8abb04762ccc3b1875b17162e044ce892500da03640a6819306c50536a3f8275133a249403680d90aa6081412484d90e2a183c32f8255128606f40a691ff234909565aa8c01021239743ee8c90849309d44ce89252dd108ee13a887f02b6190c3158b5527fe2f4a11cc213000251fc3a782750416317c109800128fe082c54e8af10e9e09d402582391b9a378c2708b1f16aa08ec1118a1523262c2211dc00104261d3c10acb5515e22a74a3f91ef0aa621fc72e8bd3042a1a4433391a48473000459982130e9e2e043ab947f11820ee458f827504162e2c03d8223142a2c24578844307163e9417a8d9504f908de58f8275171601eca3f8223142a36d4584422384ea03645fe407b89c201ea10ac27510f6285406c8de5014223ba109c001171d080e0338ca3057a2ff20f2c77f20c5076e298944a837709d4270935b1bf601b20c9d4b907a9056e6108274828b0364b2d806c82230514088415590fe166c3104145986634b413a413389c21fec2c8413189c21642096c0d5030904961d88f5c824309d406b95130c260d94a5591c7058a005c108411184ea5b4c27082750c16184c06c91db0e3a0834102835d00da01f447485911fc6219c29786d50b4a1782073c58f0e2a512a057c8c31022165c47640a9902221141668d1481433dbc073409384160e9c31a920080f71fcc38f401d8126007434880772776057c03d91ff082a0f8c1f284e109b6163c2c580af014202a40f388a103fa0d5c1c4808b2ba63da4458891127120482050c07b082a1a44054809300ee4eec0af81e1042e01ec8ff858f015e10542c584db09c20f8c00e8235045a08e4b198e3f0b7e4f9c35685b510e6382c939407b812601dc9dd815f00f60d7c0f0812c80f7024c03b93bb02be01ec04580a10222055c00e83a702620fa445082950536009c036831d0076138426d858f0b161ab42da812482630dec050412d812601dc9dd815f00f6022c050811106c20d7c1c488a10c12081410081fd271611a4b3f8027063a167c83986ad0b4e04964398121a4e6382ca0b411188be0e9475a83888143024c03b93bb02be055c348942b003a02844518103022252141b280870b6a16c430481210e9a326c90e4121815e1d04a53859e8223078410081e300da)) (q (ReplayFast.packedGroup 6 0x3a65aa86a101523152066c27511ce4cd4211842509c2267430587170e3a184c9fd876d041e191c94240a9aa1a02a454e827510f6228457880cd29020c847b640cd84ea42c40668423084a191c9ba40cd8fce09d49fd90b1133a4cd2054c8a1021a47bc578887f17a62d5203bd2850c2501966138f4e80631fc4480899d2001007634886691f59001600080052afa520403b8b810aa609d443d801d015200c4032907704b102a661987e70fe2109421795532a7d01965998077170204942a980cd0063202c40b8bb0803b007459980052afa520403b8b81024a239c85887f12aa6033200ec0052afa520403b855304ea21ec83b824911ce42c40994005800a2d8c00e92cf01522e2c9a48b6f0d2a332c58f8031084259d2018c00516c6007496780a917164d245b78ccb0062019413a83a706c2036463388e680cb019458f40cda62a2d52054c077170200145b190e316a901968c28af080632aec0028b6316aa00749678077170200c466590e3171500c65aa801d259e01dc5c0812504ea2c7c0188b8b10224c546a58b330f7e2384b6991e3122900c658f800516c62d54350801d16f24b3c03b8b8126924d2c51c81552c72019410d80a911be1f840908b870aaa00c2054c01d259e4d2443d8c9314ae2c22032c00516c61a8400e92cf00ee2e04092855304ea21fc6738d1516662e1c12a87e12da5007603b80a9003a2d5413a95d3153a2bc40328b33221e2e02032d07704e900760548af104ea007410280cd1666137c0328612819b02a4578801d04162aec03b8b810442033454e839703d204946d340cd84ea21fca898cb3166618ac5aa93ff19cd00760548af100ee2e0413a80cd09be138459980e901ae52e450a8b1f161200745aa40e9953a09d406684df16661384002855302222e3c7d48b6f0152049407480ed1716053406c8de50a2e2e1a0a6d4b90d8e2c7a076cb6f171e20fc11194b9046d03a613a80cd09b2137c59984e1000a154c0888b8f1f522dbc0548af116c601dc5c081250e1e1a5480c8b8b0efe2aec1108d15230a2e1c58f87b529724d6c42a80d900fa521c03640cd800a2dbc0548af116c609d430980d7153a16145aa40a980ee001414780cd029a09d417e8a9d16c62e044f7812510fe184c30580d90c561c745aa965f0f7e20048908bc317162e1c8258dd301522aec68a80ed01d2086c1be414d84ea2dbc5b18b8109be2ccc7148b54819b0a3c0028b6300ee2e0413a820d0416081406684df09c2136411d814d1eb601b4b4f83a91606060409c40cd819a09d4102828f0aa6184c305814d00fa39fc38b40cd84ea0814147855310fe1c54309860b00fa18ac5aa93ff01990a3e0028b6300ee2e0413a90772ba608ee5998b5523e63b6a0a6c275000a2d8c2a9887f01ae01f47b08fe309da374c5aa40cd981e3f8a032cb550aa609d443f80d700fa2a747a28fe301de340a013c44314d5007613a910f14662a7411c8aba800b0194967948100ee009c13a8b810aa6199c348801d2682001483c401d8cce44246f2801c80cb01dc2a9887b0cce1a44032957d019a324c8848baf18ce565a066c0652afa154c333869116120334473842b291d03362a986670d2201dc5c0887b019a1f8465040cd8aa6199c34880772b0d01962a982750cce1a443378077004e21ec08880cd0c26138403287e702671fc4acb406580ca05f468040cd8cde56240bd8071267d01de13a823b000201dc066957d0ece2e2c3b68abb15ae5204092855301420a3c6678b1f05fe211c6a585b90f7e04cc0a688e6851f01dc06680012afa1d9c11d8b871716154c1574259849223b211dc00100ee0334abe94810aa61f9cb02414d984e4cd458f8fef16110336000814d16aa033454e88a115e20a3c16782cc829b2d540668a9d029a01dc967876b0eda2ccc55d88a115e208ec1cb80ef007e18ac712423ba59e2d5403b823b114203340a6827505da300c309423b84ea1c4c30940cd829a09d432686470c9608ec03b92cf11422bc412c80cd163d096613a80d707760d8c389965e8477053413a86470c9a4ffc32580770aa6044411d825908560ec4473425980ee053413a864d0c96191c9ff8553022208ec3b9891511ca108412c8b0884771e649a5885b11420ba20a6c23b0aa604440a6426b80fa183a11dc00100ee4b3c3b58b330eda2aec11d8a9d007e47bc4508af116aa0e5c0778e250c1e09d211dccb304e906eeafb8bae819b2d5443d826a80ef00044508af116aa154c43d8077163e397411d407780020a9c9679481019a228413a82f7060a01dc19984df09b201f430781bb0cbe07240c2829b203e4692199c2750e2e3afc8c0806c80ef00045aa88a115e22a7407782a729024b3c8f7855304ea01a42708de50c26275cac480770ccd0c1613a935b09c21c6c1ae861285ef09d406b8a470567184c270935a854f033400088a115e2154c13a814d054e332c6648ccf1716092415982f70e2e0bee47384e1184d0bde13a8c330fce237c06a81c5170e0614815829b16110ace5aa887f05662a72153c00111422d5415382ed851e2a72153c001163e05344508af116aa09d443d92b104d7331c5b7414d800255f44508af116aa154c43f814d04d62a7414782cf049228e45e9423b996a2ecc348823a84d709d406b812121da184a0a6d57d15e22d544738c930856) (q (ReplayFast.packedGroup 6 0x12ae30992af09c21c54b6942279f4232343ef84470f6a0f0c1f541dd815a48c2051c7df0f6e11443da90a52769000e11381dd000615da04fc0a3013d126e1d491151d564c6a24cc1ed0399125e19681cc814f46dc05342d985b21172247c7b5214a21ca241c64b076d084620a836506c20ee41084481889e37f2237c7e7040a5b4c27090ae888f310c8ff44278e6e1bcc066441d822a389c24d440980d2191c06a86151a4613921fdc36506c2082cadd43b7a4c20eda135d26104d50fb643886cf10e50f8e2ec877d10ed091e20491d1064e091a1e6c90b1dee01921e5c31b1f650f262ec877d10dd0f1e48583c7184e175c3fb86e1092621d21e3c90b078e0f2463388651d890f262eb8064878f242c4748bab18cd0f0e14f8299095600ec2ae92df25190e664818c271ece127c0e491f0861711841fd430386360ee424f41e18fb202b20ccc3a515fe127405b819901060e2445081e084c30204182825d1216250436d81c304c211fc138822d020a0e22138cc3504d50986040831b093e2bfc4c4929a84bb072c32389411a61053688281150d1d02c63258123029a06fc058425b86361af210ac0f306f905ce0b984ba82ff00045b1417592de0c0a07dc49309320d9a04cc3c5018e04e203bc1750ed6320403b809901f644820bac76b190202643ef84df1cea1eb410a40fba41249ec606409980ee482426f8dcd0ed6308432586491e1632043df8c0d216605fc04c927b01f650aca40817525c60faa0bac76b1842137c03b8dcd1e163034904809924f603ec7a190770c9642cc00e9438813305fc610864b09be01dc6e68f0b0132303485992091cea384c10a81751cc616bc36c83ec82ff05fc03b84df1b9a48243b58c811e1602646068c210c9642cc32490770f7e22848f6821524f63d0c07d866f003a52045848a2b0785085603b876b09be1c6c281825b04c21d320bfc76b1842192c26f80771b9a30348598649114205fc7a1821482ff01dc3b58c8109be026460692091842192483b871b073205d493d817f11ca096c48a827104da127204cc76b18421924640880102ea228412e809906160fac8d2430b82f6303204cc76b19021fc483b8c210c92228403b880109be37349048f0b0f7e3aec60686911ed249ec1858099161252cc1e1ca5315e509763b58c81114220044ce80772412137c6e68c210c963c2c38d8c0d24f6140c73a825d1abe15c40d48eba84bb53ec96f825c82eb060c60640778ed63084325864920ee137c38d8c8100ee1fc44ce8175040a078ca58825d8c2642cc3cd83ee82eb1dac64080771002137cb4c900e80ef22843b58c210c92320403b8c3309be184c3f387fb0c96012412d90770e3605d448a9331277246920bac0d907a628dc0bf879b21660fbc50b856f003a35aa03bc76b09be01dc0ba96991bc9096e83b84df0ed6320412e8e750b4618720bac76b09be1c6c1028c810732184c7a1825a80ef1dac610864b0092137c785871b190205d48078a37002e0f0c1cc807687871dac610864920ee137c640923707861d3428292cc878720c430e87450a950f060ff876d25490ef60d391dc876f182c30784db24f601b2054c0cb01510ec6b34806c87574abc304871c871f1b9c63a82db01990e1e0008af08707138494343758fe242ec3b3820d1d290dbe13a88d681fb17442eb890b10364d6c616819b039201e407e435983960ea420a845f0942242c29c4357a05a185c32e434f863242321a6d33521610cce1e28f16860b0e942eb85d115fe2a9217bc31b17890bb624e886309410ba62268a6a813f027c1b942e7838203fc0a042cd99120a9a15cc69525050abe0ac83ea854f1cec16e814e853b08b4b25428f851e06e214dc599022a5b3a147c0db12b50966021805b131d090e0db86c4847b0b9c83541e183c208f211dc4b30e2d08de4af814e831f02e4060818e846342943dc4005800a4c4a111c36d18e9086e8d592e919964fec7e687e7175e1fb47ce80d90102121c4d7925b240d067e97491ab1996067c20d822325e6086a111d1cd29b9067e97491ab1996067c7d8821b96de2e2c5c0900916c5067e974819f2356332c10d88e70f7e2dbc5c58b331e222e0210dc05d184e332cb75419fa5d2332c3a7819f059106be243813c82470354091419f8fce1c5c2708c272161048e1e28122833b090c5fb9386832f14142e7854e82ab065c0cf8140829b011c1d9813b007608c40a591d2816303fc058413b808e0ecc09d806d035e13440a5822d2d3e41d20a5c27f057a0a0209dc4db0b921542099cfa72dae1ad40ce8140824b1e2c24b412188a62f5208cd4290ba2175c5f6803a822322445da40ed9026053a074c45921d5033608f8965044d02a60e092b5027501063f380a9182601048588c432da502a67fd87e701525b4c85884e1133a10ac3b48914815303347fd804111fa2dbc5b18695015103363f38e671fee3c3c0a58041006251342f084e12d6101060208001019901063f390b101d201ac033842305860ae4b82804109b20a72074d0b12d6600047fd87e701da1db4af5871709c21364074879b19ee1a8a076d6b300021f9c0768111008203a2088d6b300023fec3898c1901d32d8c0748b8a81db1f9caf58119146e1edc787930909cd0336a4087e71cce3fec48a87672176209c66c87b5146e42949b080cd147d) (ReplayFast.packedGroup 6 0x219c1c348fb91f6042c29f886705520e1c193854d1d0e177c2a285bf0f7e18b464982130f86241447e86910cd622dc0ab91da91fb223447e4905821614fc43383870c5a17742a2888d0d2a23f65e98578916f1d3c3b388b691f7219c1c3855511f322f42a248f3a00a489a460ce010af122f62bc8763211d22ee450852b115f1d8c7bb462d8c564fac610862c914b184c30784df0b2d20762a98666880f114431641b19a7e1692085c7bf0df21b643e088a5149a229c20388a5036216fc37c86d90f921f1c2ee87bf103a22bc19c8a6b021614aa457c7bf0df21b6445288af149922e61f78cd1025522de7fc852a916b020c0958494903b29342df881d115f324c2a6481d8b9217cc44685dd0bb615dc226844b103a0454b788090903b230c40e869d11d922b62109207188e03741b08365074e496a203c1b1080e194e2f28578880f1be40d88653080e16fa426d295070d101e4618fd6821717242a688c30bb623bc30388ad103e042c048884d080d22b646187351157113c47748a792023b0a452c7630f06228e4508780856f0adc4474891920243023cfc39d0a891a0e6e585c887bb1a0c8cf41b18df21f0436c8ccb0361051e461881d0f3e0f741ec814705251a9646188f683631be436c85550f821efc0d886a51121227e2e48a4d113b111444cc5bf112729ac29548918b92293422285bf110b230c43ec5dd10f731cc2bc485f8cce3cac0bf42498b92239c2df86130c1e217c1248a4d088a495242fd0310b0e4344ac1866b2da63e7c0be8e3c8d4b239c1f986f90bba324c99a842510be15142bc886910d621ec30990d109aa199c0bf91272c0605740af88a1279e1a943b9822f23cd21ee05988a110db15341c3877b064e46a2435c5bf210214aa434c64b18b5217e2e4885f0d46219e2ee85bf0af2218e8408861914214aa42fc54d1e4e17720d9c421160506c642f85dd0d2a16fc4308f770a55042e0d981b10215218642a88f30bb9217e2df88c30002215461785dc90ab2284351484d8a9a20ee450865e89f713ec7fa47c18b7e16943e0853e8f8716fc3e185a490331bbc40c8c1c90731c5c38e8785146d1cfe0d1803a87270e1c1c985de827b0f142538183027915f6422857d108d1526323873e88ab1944023854908aa174c2e68089266a43d2260c29f21e9015602a84c08d6f22ec65f4307a4a60c1a349c6931b0114e622f85388d631dac4d444e7a45a139a330c6610d6d004e3308012802b198400a456d8cc215b20b2c66102c919be33086b082ff19bc0bf46678cce05fa335c66b02fd1ff6ad7817e82bf057c0bf47dda03e05fa2b2c56502fd05460a8817e82af055c0bf415d82ba05fa2afc55f02fd1abe357817e8d5b1ab40bf45698ad205fa2adc55b02fd15ae2b5817e8ac7158c0bf47c5919e133c5d4457f912a233c2678eec898315fc26042a7918a0a9a248c64b25510236248808c8f73230c41d4539875e14e229bc1110a6d0b3646282cc842b03d410a42618772098209dc64b02751e9e48591488a4f169c293479980d233fa3a4c8c70e911cfe47f8d048e77190c8e9418f8efe405a00fc01f031d024e3be8092892b1cfc24a4547946a151a374cc7110c11aee462873a824b0ea4092402180421ba212fc78504bd03863bc80e08047008c35d41238c96048a0cbc771032d010602082748f2f1dac66147958c863a8237fc7850dfd1e4e3218f5e8f23191c87045e39132178a1e1c2a107851e3e3f595648edf12c43b7419b833648823c4c4d308a919c6338817e8f0f08b41c447838a563ddc2df478194a60e1a000c00112b10d5e000835687f700041fd477b8002566a007c001001d1da600090288ec700049ff4249800209223afc0011a150aa600082a8809f000402747518002457a3a0c00125391cf600090b88613000418447338002410a1e8c00107a10c8e000832285930004164472f800247ca396c001189d1cae00091ee8e530004a5a471f8002428a386c00120491b660008cdc8dab0004b4446c78002427a359c0012e151a9600095da8d47000472e468f8002591a336c0012cbd19a60008f188cbf0004a4f465d800250ba32cc0012731194e00094988c9f0004af2464d8002546a324c0012a651916000932e8c7f0004a40463d800251aa31bc00128b518d600093fa8c670004877404d80020132316c0011ec118760008f448c1b00047e145e9800233521eac00107a91786000890e8bbf000455d45dd80022dba2edc00113dd17260008b1e8b8b000448a45bf80022e1a1e7c001079d0f4e00083d28b4b00045c545a3800224322cdc001122116660008b328b2f000432f457980022d522bbc001172515c6000865c8aab00045a2454d80022b5a2a2c0011539150e00088a28a8300043cb453f80022de229ec0010f2114ee00087948a6300045ca452f84fa0f14025447580022dbc5c78b45099e09d45c993ff08e914b616e865688eb1a04478847511b114ae0008b808a531e2c79645258f16011c3289214872b00045788395163d145e0008af11f9e2d5208ec0010239143e0008fae8a1700047c644ff8ba6152a273c7b707861ed2271c0f11345133e45d821289930a7c2348f50851b00045aa8c2517a504ae0f19052816f04ac05b4237846e0a32259d1ff21b512be778806c80e31a540bf80010d2201c447390510cd5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fc483820b0bbe29341ba86c70b910dd62df9497149a082c106800706ea22ac2e4821307f20e4c102838707f6032468d80e5245e0402455c2130f7e36f42e48393070e110c2ed84d700da15e40b380611a3603d445543fb841615142e48393070e293422182a906e603bc2bc4021870e001c3df8943004217244a5894f127626743b38ddb210e18b4102839300fa0fec9b4857923fe15140778a4d0552343249dc94f1296250c49d8599070e001c3df852b195e177cae98545179a15e24a7c5bf0f7e001c4a180211296198c10985c90a9a1dec1c383270f7e11245cc81e91127376c449494b804221fe2df86d78b4a184635189ec8043250c0038021028f1f0c66782128043250c010937300421efc4a181471276001c308871d0f361852308cdbd0b7e14ac4858599070e18442a282f7129518469618611016605142a6863f064e0e44701871c80431efc4a181471b7a24ec2cc8387000e16fc32385790a8a1b5cb5282130f96254c4ac96a5042621fc44685ef0be2184c0598021028a1532010c3911dc20d440f480211bb6253a36bc6470a8a15e436b895112b322242bc890b133a14ac88989588daf191c2a285790dae26744a949598796177a36bc6470a8a25442bc4147928624ec1c380070f7e13840a386470af2151436b8951a6724d6c5268e430a991b5e1c386470a8a15e42cc86d71bb614ac5e6894f92a2177a36bc6470a8a15e4304862b09c20e1c38986d7063201b40e4894f0309254e88c852a929f1c4c1c380ef129e300482581508daf242c78988790dae128c253830b0716216668e8a4c828f250c003893b0f7e051c42c852b0b320e1c2df894f1296254648582f70efe0c6c874804b17d60bbc13e494f89c2242c389894f063643a40c78beb05e23b124a7c52b070e16fc4a5cc9d0bbd216626c87671bb630040e1808312161b7c372903b10b20c6c9b58cf30e99051e2df800712860e1c3df814709c24d6c99c8a4d121616fc307879b1bb614ac49486912c9a373c2e890b31c5a19c20a3c4e12586084c99c8a4d05520fcc1c385db028e251e35085788d4b373c2a2414788a61f2c3e681470d49250e00387bf128525162bc87470a8924ee00387bf1276250e36c86630f8124ee83b8006926f17746c285c8926317ec49293ae925f38d42bc48a58bba38a445248c186c20d9410583d4806323042ee4007806216fc003855504ea230c2bc87630bca23b43ce888e8133071404c452f863614bc881482f8d4637ca3b7c76d105e08cc188874d10e61dbc38b492d8efe3922495c77f17d621c417882eb07d108ee724866b02be08ec33349278b7e14ac377855504ea2ffa491c8af0b7d24861c385df07160e5c00785450bf61332488c52b057b1bbc46186b2806317742df8031057a042e52685dd0af23cd448b40c39bfa0e1a018c03104261f0c061810b0a7e001c3df8911123b1d9c316899d267201dc450838709160c6c0c78e491cca054c93d83eb0202110423180e523ce085c1bc448b80ee26743b3862d11424ce46ed891d08c611848268cf323ce4dac732848b10dd24763b38ddb1dba18b490883eb02a6476a488c5dd0b7e0af615e852a91a31a44335423785aa08da442c52b160a1772316c4d90e2d00c606187bf006206f620d88e68063042c2df80c3037a14ac29f80310b4a2934450902b070d06f6061810b0a7e16fc3df862d11c2240447385a50856309c2708613037a15144348599227615e20dec5bf021a06f2316c5dd0d2a16fc39080c31186332cacb44079db615e215ed0810af106f685988510cd506d63b68ee8818716fc2ee85c9037a030c109810b0a7e16fc3df81b5266217140f2c99d266d06d62e48a4d088a2212062cbb30af1030e2e4810b0a7e17cc00385dd0b7e176c3df88cf0f861f343e5859b080e2344469868701a22514061810d036a18b415e854d122224742958a6b0d4607942ef80c5114b11442cc42bd821a0af405988a4857b472c2e440c38b9216fc29f85dd0a8a24842a680c3037b248c29540c388a2233c2cd85c90be626743b38ddb0e2e4df426c82bd037a07fc04e80c31bc2245a203c7c30b92042c29f87bf080e15144908df70a99248e5358f7708924262490c4510b32233c2cd85bf047224442ef852b0002247e3ad891b8dde32a42bc44078f86042c29f87bf080e246a062c7cd0f9603444a2803f0189247608685c9072a0e7c0f285de922301dc8438910923717242ee81b50ec61b02203c10d080d24466ed899d0ece244248cc327122f22841c349159bee1722489c15f02fd243e6e58a4c90c7108424dc36106be037445c40078af2177400388630b7d0e0e1c1849a800f001c2e48887121e0e1a488c20d0379243e2ee890d998e15e2484cdbd1125241e4f685a4920b1a8c75448fb8ec6219e2e482b3a18e2932003c10b0a7e23ec1598007149a219c10985550aee1774340832f066e043444391751fbe14b644688870af21d8c296862290cf0aa452683290a9a0ebc2aa85dd085658445c8849b0166081450885790aee219c440c55f10bd219e44086731a6d001e3df8867070e0c9c2a6841511ce219c1c383270a9a042c29f88fb0776105474387bf000e284426684d70e2e177c2df8213116e1f0a159c10b0a7e23ec4828a4d05520ca41d7854d223e035c159490591f60c842a6832711fb) (ReplayFast.packedGroup 6 0x1b8436d81db00da06b4244862b0a9a094c789882d0e9e1dfc3be852b1c9e34ac2ef859911ee435410f839d007e33040c580b509ed0dfe2df864106fd0f2e48585d10b5e2eacb28437f92160dfc01d85d1175601b418c8253093e3c4c41683ad0efa14ac1e585de86ff242c0e184a106fe06aa320c6410f3a00ec0b285d117551e7648581c30dc21b7c2ec862b0b3215e476d88608c83242c3ce81c302a219023cec90b007617445d5806d24fa094cb8486668043001c485800b0f7e117c45386d90426110c010881f056e4e541f481570f3a01b418c8291023200ec2da87c88f3b1e742df481f8b7e4ce43cec2e50bbe22842fd852b079715e4175c5990dde29d2172c90b079500863df88a700161b640109339114217ec2958579054b16640fcc72f1db502f63b38c0081370c4c17588748043001c00587bf114e1b64010845f0a8a0fa405e831b013502f622f890b093e0eb404dca3711421c6429585790efa17b43508027a3d61662010c45f12160e9420a8ca5093e08341028313054a45e2005c0070f7e0e1c01380bd0016026c66782130f86110c01081f912161ee4600879d0bb20f2443c82e500761ab43e4c5af0ccd1e7674385df0a5608842df85990eb6393a0fcc93b0b7d05a606e90052ca500861c3854d017a002c00380270136333c10984430b7e1f0c01085550f7e07e422081690f3a3ce42a247c7a9d23d0a3dcc15d0d5e19aa3cec90b03961cb43ce803b0d5e0adc37085d726711e764ef85990396242c18992230bae31f4ab4874f123614aa396c5d10d5a1b820b4c0bd070e07e422d8459088215340058007004e026c66782130f86242c01085bf0bb61efc1f9841100c204542c98169039613ac1efc03b056f05741f5416992160adc01d816903860f4c25042b78626127c1e9876f125507e6003800b0136333c10984431be616fa0a3c54d12160e1c00783910efe0c6c2a28f130616185a04dc00b004e1efc36c88a70f81002e2df88c30042155413a8387000e1efc2e481470a9a1dec193800b0db214fc39e87c10f8e1f2447f88e907e6388c19385db0122026c15b400b870e051c3bd86a30b7e009c010855504ea001c37c800b04264cb4483400b8a9a0c9c2e488c30bb61f343e5868f1b623784822800b018207e20a3c1470f7e009c05e8c9304261f0c36c86a323fe0f7c35185bf0b0e135c0bf815f040a376c0008df287bf24242df41e38ece479a0a3c7bf000e009c05e8c9304261f0c36c814703c60fa424a83ef126600340ab815f00da157c2eb84d70b21078e0a387bf004e02f464982130f861b641ef8ddb1b7a078c45c860582ae29c40af43df8d4622620a3c7bf004e324c10987c30db21a8c2df820d112502f62df81470dae009c05e8213265a001a0a3c027017a084c00387bf08363d3a095c4eb007502f61c380070b7e1efc31d87c3028e177c1ef890b116e02f40e481c3180214ac1108d1518ba1d6c27685990bb221e42a383192ded02f600380bd07be16fc2ed87c3070e008401385550c76051c2ef8061116e1efc22186051802061c464812b0b3215e42f386a10c5e23dc6c5861f88b20452095c3df000e1f0c2df8387004e18ec0a385df116e1efc302890b0bb221e418c8c010256118c99c8e9f00d918162df83870bbe22dc485852b0e5a088499c84eb1a2a31743ad859912420f2441e85b50b525aa431585450af21a8430f40bd87be1f0c00381470bbe00842aa86790b7e18ec2f38027070e1efc0b386050f3a01b405e88b70e5b175c2df852b1216177c43c886f0626272c01d85b50b6646f42a38c9d0b3102f62eb890b0aaa070c0e58545009202f4396877d09ba0f2443c84ff062616cc01d479d921615542f3806b06321e740e58545017a1cb43d0c5d91b891cb62aa82750e5a18023cec90b244642345f581190076214c94d86e08c0b059c3e1800707be242c31d80270f7e1d9c60081c30c0a0d3c036460587be001c3e1863b0f7e04ac01344818822030489e412b8ece300423181c30106242c6ed8dbd025646f40d183f088871f0c003890b0c7616fc2ed87bf101600043b38c0110e221bc0c383190bae113c036816700c10f7e01085550b7e23242ed85c9120a0f7c928806087bf207c3dc4147828e15e20b4c77f12160c6c0e18c7d2119051e3e1863b004215542df88c9004e0e1c00386a1028e05a429583df0a9a3a1c35188f687bf1a8433c85e7005e33ac47b85c90a8a110430b4169870e1efc843854d064e155433c87cb0f9a179c46482750f7e411444786f7003e0f7a0a3c0210aaa18ec2f385bf119209d41c387bf00021e748438d790a99009e22182130db2051c01382a9149a525c0108387000e16fc4a1894d1f961e843df87671802061c2ed816887bf155413a8605097236f20b4c45307be0f640b4848100c12536526838708a6226249dc77f1275252e0a88670928700843298554927722dc2ef46c78722151225ac4b51299110e0138007028e242c3df88e0828f009c3e08147000d009e52683870b7e17242218907004e1dec2a68387149a1724221802104ea16fc36386d90df222ae10985c9070e29ac12346c7800e0dd63df8662813707b404d4027800e009c36c93490f81009e1c38a4d0f7e0dd43638ddb0b9216fc013852a8d8f0e1c52685c908860fee48385be86eb0e1c52685c90886)) (q (ReplayFast.packedGroup 6 0x1f3440f487b856e293240fc579103e114c74f8a4c903f23c45d98691100b054433547cd8f7e1f2e18587a7937a293234dc7e70d3611041fd469b8fce16fc3bd838701421fec2d2800f07160e642ee8071918640ac476807114990bd618a82c71789014e3d380530d721efc3bd838b05ea44843f3863f0426168c34d47ab990e14aa34dce0f0cea15a412f817f29f624e217ac7a70b4a16fc69f80530d721d8a121c6b90af218dc34d824284ef011c3c285cd0ca23e9c36e40538bba014c3d39121014230cc267877b070e15341c885450396003c1c5827700d60c543ac88ee84ef44842df87a70b4a01b42c4928b0b4a15e46ee866684db191c30540538bba1dec1c3854d072215140e587a70b4a02143df800f071601a403387cd199e20142bc8053243218ac3e5836b2096173a132d0e30d6e1ab42b487aa80a70bd4023827704da09942cc80530a561d5c8a5405390621d349448052903358642aa47cd870e15341c88545001e1dec3e68903102f10bc19947cd80d2019c3d3880507161dec1c380690a9a0e442a281cb0eb21f2e2bc87cb17661ab23e5c57917661f262b486668f4f0e1c007877b06361dfc3f888010fe61f242a685dd07221e9c2a247c9801e1dec18d8387099e0e2c2a683910a8a1f060e2875910f51eae338815714991d662208453093a4ce452646d98ad21ed22e7c5690b5f1ab43334523882e10649ba450982ae04b223fc5630ccd0f364858c27085e106c63385d729f64e3c95e83cc88cb021c17885090e990bbe953878b06360bbc170882d01c111363c5831b010e173c5dc82e086a70d4c29f435792061b9212fc15702fd026602384d30132097a192c7590bbd0bce03b852b0b7e41dc457423b97a60e1a0cdc5c511c902d62df806180621692005cd79070d001e003800b00c21f043e182130b7e169405a819b0476415c5268ccf06ae172211dc7bf000e002c03087c10f86084c2df85a50af202d40cd8ccf0b9220d4295880d0dde08ec4738357149a4cd421182f322761662179c8c309ba174c2c885530abe08d414287aa846b0fc40ae815f00763c9411a832505e50d5e295880d1b9508ee03085bf0b4a15e40cd852b101a3c1205ac061014202d43e087c30426001c11d85cd0af229343df88e7266a13744d08f050ab508ee03080a1000e1f0c109823b0f8102d603085a50016228405a423b999e1a0a05ac5790b3216fc89d852a80c3066c05a819b0b7e1efc003802106ae198c29585c9000208ec2ef844d00c21552226c5790dde41dc27b40618a5615e4535844d0896084c26785db08ca018483e811488cb084c2679250847717243df890f0efe15e4782823a888718ac618872e880f057c33543a9995e17643be892519610dd64ec859886af001c1ba86d885c741ec2aa421f85c60bc41f6419b9142002a098ca0f0aa9044e1d484cc81773c142bc40b58d221e0a010c19b0aaa02ec003890b00161efc6e785450042044c10f846515fe11fc24485d12d4a50a436c880b0b5e04c405a421f800e1efc331821e84a718ac203421f8b7e1efc00386d90226070c05e852b0dde066c2aa82530af1044e0cd85550176001c4858dcf0042002c2df87bf0dc20f342e886d90426110c089890b0dc2174457f85d71b9e151425183130169066e05d80071216002c3df819b11d2084c10f86e1060a17442a68aff09420e2c1d78545004239ec526421f83361efc003890b11d21b6405d800b0392070c0e585450042293405e821f08ca2bfc244848517d61744a14877f0b5e1f242a6835f02d6076a10fc1c90be6087c2a6830503b617ec334421f8396151448588e9042617cc1ff85230db60d5c10f4523839615140e481ad121617642eb859900da148c18c90150bbd1f2610983ff043d1e7653a85de8da3153c2d99214878f012c6c9806c850340b40258cfb17d5087e89285de833717cc05d800712161efc14085d1043e19a437086d92d52066c2498c2718fe0f1caba85af0b211906507859889ef29d42cc4281801616fc089c1130dde2182089c1130af202ec003890b0016155414084f708560c1412e935b0db241dc397899d09c21664370852b0386184c76d94590cd513de2aa82810f7e001c005857915fe13dc03288a104a513de33193ca86ff070c82642818176001c4858dcf0041094e000852b0016001c2df86d920ee166427c8ca914ea31743a785df042e0eb418d861700960a02089c5f30176002c00387bf0226153421583050db2087e48586e10cd2124c6e241138176001c0898a4d267200842eb890b03961b82089c3390af20fcc0058aff0176001c48587bf07ae0ca410f86d9022615140e583af208e148418c803b087a03fc49c81aa8227044c53f877f0bbd087e2f983f31216309c2eb86e10db6072c1ab854514fe177a05dc0070f7e02ec36c890b11c102ee0038ccf042602ec3be87670a561dfc2ef84430b32247c2df418b8c563c6c39740bb801616fc450852b102e002c3df80071216087c57f85bf0426228429587cb0f9a133c34885db031600ec189914310f215142ec83050da216642a6863f00424f0c29084a3149a177c1c583f30eb6206447b82930176371a10fc5d10b6a21ba0c5c52b0d22242c04186af13962fac2bc83c90632166476d8a0f0e5e4a242aa40b59216525c2df85db06fe110457f85d11756) (ReplayFast.packedGroup 6 0x133c2d285db09221a1c34284648923153410985dd0c7e133c2d285db0921126667085be892323543ea87d7091b15fc0564471995a48b43da85690ad6158c185803b26720aba226c5a50b3217742e08213099e176c2bf86c30d0a1134232cd83015911362d285dd099e10f2076c81501d910f60748ee501da23b21c6c5dd042615fc2ee82130b4a0434239838d0d3e1a7492681b6871b177426785a5021a11cc1bcc0e91dca23b440981b6866720c436c428385061ed2055c1cb0ca202aa070c0e1010a113217ac7b510960a0e2b1806c847f48640d381a50f2a01b4248808d2de508963168e49080d01e6177838c80bb23b46a386be80a701e42ee877b001e0c0402e851904261efc0298135a4ee1552029c77b001e0c0402e851900f204d42ee82130716014c18d8345070e08943f18ef5038a03543ac92170d221a5433390d10c2908963bd800f0602017428c8079047e084c1c5805306360d142a684cf0a7e09a43df83870e7a05220e8c45908b608920a4c5dd0b320c9c2ed838b0af21d8c31b886b0ee6223c38582d70be2074209ac0790bba08fc3bd800f0602017428c82130716014c18d83450b320e1c2a683270bb6133c29f82690f7e04d442d85790ec6052439e888f0bde17c438581d183d207b4141921703a200f422c845b0b76053a0a4c38b0fc61f0477a413580f217743bd800f0602017428c82130a9a0c6c1c3838b026a1f8c77a81c5066610640be8759149a485c0a488d0826b08fc3bd800f0602017428c82130716014c18d853f0b7e0bd46248fe1026a01ac92f874f0ee6335a17ac0790ef6003c180805d0a32084c2208763242d01e611f877b001e0c0402e851904260e2c029831b0a7e09a448581cb0c2e1af417a83790aaa01e4315875108ca10f418585fd0cf21cb2232c30107161dec00780530a7e017411f831b068a146430b86bd12160bd41bc855500f215e43a8862b04261664134911d02fa12342328bbf0cd5119634886c9141e21dc3b9852a80f30c6c35e890b0c2e072c1a2859904d21efc4a092d70dca4ce40d485d110ba11c403c827b2632005c232852b0dce38da1bcc1cb0c8e2504af9423f8716003c180805300ba1dec18d834509721c7c11f890b0396191c17a8941261e01b2176c4f50c4d08fe3b1857907161dec007830100a601741c3854d064e0c6c1a283790bba166429f84bd098e146410985db099e09a43df823f035a07142ff86c51dea146c2df873d18d6223c06885f109321c1211fc77b0602017400785190716084c3b1823f252e0bb211fc77b001e0c04029805d0a32084c134823e8a330c6c6338901102d0de6180805d00a60e2c007877b063618dc1a2c0470f16497c162828286030e1c363854c856f1c7c38140cfab5a2932037c0f501e6013a02ec77b08e6003c122838700a609a429f854d00de15e4067805d0b4a0c046258e6f056d0c0602e80e8856f1dec239800f048a0e1c02982690a7e15340378579019e017416483270bb61efc1c5814f056e0c0444785ef0be207440f6870486030434122811f12ca053c2bc85db08e61cf415a9305175e1fb40798167036e0c041cc844106f10c062ee87630c6e1b1215bc77b00a601bc16485990a9a16942ed853f04d21efc00785c10b7a17740e5890305ea0adc32385550e3e1c0c39e8baf02ce35a40fa80ac819f0b242cc85a50bb61efc267821308da3f4470788d7068a10443838d69098e033c0568e111a3225c440a830088db084c26785a50bb60d5c33d867d1fa2235c04883450e0e146438280f308d914660568519102a204c786814e8a333b2428c904a86af084c26788d480df003c029877b071601bc328830f23560d5c32e430f83960c3c3ff44ad8e06211469f8dfd0e0a31ac3d2857523ea07b4256449d949a17741c8cf350af101be3bd800f070e014c03785a50722017646188c7118a16fc5268baf00ba0f060e280c68723003c3b185790bba0e1c3bd8d3f18e616fc1b58baf1a76048c2aa406f8bba011c3df838b099e084c3ff865d0ef215e43b18d390aaa192c4768f3518e6202c52684411f4201bc1418315101216342c7855086af011c0e5865121064864b7a81a70ef21b7c36e808d0ba65bcc404430f92060bd4401858d06ad031e0ab9235030a031c2b5817e856f240c1ab87990b1a01b2055c0471e123c1c1e080ab0a061e2211fc7bf047d06fe40081c508320bb2029c053070e003c3bd838b0a9a0e440df87f1100218fc10985450f7e1f2c0e2831b0f7e08fc24e41bf870e15341c8854500a61efc007877b07161a6c15b85a30f9a06fc0e2803b22420c3c109863f099e235c32c83f30616127a3e6c69b056e168c2ee82130c7e133c2d283870a9a014c3df800f0ef60e2c44c830f00761f3425088a708a6293420c9339224216242df8d3f1d5a22de3488666914f17744f688f10b7e1a4434a8805224122662ee84cf094e12941638441061623c421e86910d2a05f433542b78d36133c2d283870a9a0e442a28053001e1dec1c581cb056e00ec18788a7093a110444c48a78d3618fc3df823f0425226647888ef0d22202c408852b0eda463c1198579008e1d34350881fa0aa199a15bc69b042618fc3df823f0ef60e1c029854d0b4a1a6c10987cd103e44842df902b149a0adc449cddd0af1207e3bd83870a9a014c34d84cf0426))) (q (q (ReplayFast.packedGroup 6 0xb6e665806105af240c0e5838c8597134473a427b800e16fc2cc853f19ca155213cd2770bb909b6b3585710dc908ae13c827b0f16012a111d34d00f90676641885f06cd05261c5807f223e177c1cb8544828f139c5d6408d882a0ccc029ccad06160f7a019c1570bfe3e2c0af400f90161694050881108e214aa005c77b001e0c04029808d063615e400585dd006618dc070878b254e0b84295822b033a01e684085be8067002c3b1800f0ef6023418d8053060200cc070878b254e0b8403c822b1202133c476819d000100ce00587630ef60234019880b028e11f419141478066202c00587631b1216fa019c599028e002c3b18579011a014c1c3800f0ef6088c2df80330a56000427c869b0c4d00ce46180210bba0c6c2a68327112218fc1098d390aaa00cc29f891d021500ce2bc8327118617742ed888f0be21d8c2cc82d7029209b431384f50a2a1c140f681cd1dca00ca136c36b18e5088e0468053001e1dec136800b0ef602342cc87630af2014c1808387001e13e41a3874f0efe14fc1118626828f002c3b1808d00a60c04007877b059618dc0a342cb81c20bbc953852b17ee3ddc3db85be828f023400782db05961dfc0a342cb8016220c3b18c16828f02343bd8053001e002c18d8873214a16644448763028e15e41c387b50b7e1bdc37a86231b1601bc333817f0596169c39f42db811a014c007877b0a7e1cf437385e904db14ac44b87b480171dec046838b001e0c0412d81cb028e185c1e6826d267253ec029902d0b32242c35c8579107e04341c382450016430496290e90a561d3c29f84f918ea1b9c89c82db06da282400085ff09ca1074315862f0dbe155435786152b32032a20ec41d0d52189a005c77b011a0e2c007830104b6072c0a38617079a09b499c94fb099e11044858053205a202c17888f700761a440d086df1b9e1b84338875110a653a400585e90e2e14fa005c77b011a0e2c007830104b6072c30b83cd0a9a18fc267800a8d370db439c426d92164f2c396830a828f051c13643e1a54629320a3c00f0ef6023418d838700a60c0432c8a4d0d36051c1f080e10f164a9c170852b04561bbc0ce85be87c315e431b89fa828f02340298301001e1dec1c5825b0c2e051c1f0830b25b61cf234dc3870a9a0c9c44a88bf125d19662bc9199070d17fe2b587b48b9711646364347863621cc18d90a5068e01a42e585ff149a37f44058f888bff0c6c1858f892622215c49e4347a14a4df442b87b484db02343bd82131202014c470423f8b5204620aac3530b4902362ff821304da0c04007877b0716023405081550cba15e41a38555047e38442ee423f8c96048c3bc8047039608fc84143478bfe0554046873d0c7e133c1c3854d064e1aca0aac08d0b7e17fc10985a50602003c13683870ef60e2c69f87850dfe011c2bc87631bba072c3288f0101563c2490c806d0a565bd40c186b710f5023604686910602003c136877b0af21d8c3509083279e19aa099d0e30af102362ff82130602003c1368047070e1dec1c58133039619448419219034a069c0aa97010dba174c1a3865d0ef20234b79806d0246155433c8a53018e29321a3c26d060219442ff82130b4a014c1c3800f0ef60e2c0558c210a56155433c86b708ca29320aac26d060204cc007838b0ef617fc10985a5099e05543e7853f01561eaa0aac5ff042618fc70741338bfe084c2d2863f0602003c136804700a61dec1c585dd068e192c853853f0cba1f3c3bc918f0266383c33a83330cd6055401d43478bba15e42ff82130c7e133c2a685550aee17943408601068e236232acd3f0b7d17fe3bd830100a609b424c87630ef60c041368053093218d43a045bd94a629322ddcf351499164e2ee8e010b4912664818f4f07fa174c613426d84da12642ee877b00a6240c470451b8666158c977817f0cce068c4d3449984da169402983870ef61ae431a849911ce309c28c85bf0ac61ed40bf8a250ccd14668158a4c89331ae413680530c6a2934236cc97070d116e2b4830a876b408c1c3438d8c8e27e2136c63f0b3216941c3854d00a60c04007877b071a09b440580a1102214ac1da81b50a7e084c2d287cf0af211b423887a6836b1db40da43b58e9e0b240dac7b50e2e06d4a74426d871a133c2d2854d00a60c041c3800f0ef60e2c24c83b50e9e0b2428c88ef0426133c220845308b2116c5268c6904d906d6323860f036a49fa136c1cb0bb617fc11286790cfa1554056814f0c8e09b42c9904f0db90896112866729d21c5a1dac499071a084c26785a50a9a146c6c183010ef6072c10984cf0bb6014c1c3800f071603a447688ef1bfa1a442208a4d0bfe16ec2dc83b50dba02b4323868b0aa916ee22085ff0bb6091423985bd0b7517fe0e585730d124ce42aa96f3251116f633e884308ca001a2ddc655108d146e109863f0b4a0e1c2a6853f0f9e210c10987cf099e16642ed85bd0a32235c20880ad076b03a447683b511dd146610984cf1b0512662a6863f04260c043bd838d0b4a014c007838b0932084c6768a4d099e11944a388ec83ff07fc263c22f2c950c5618a841705325c42232c1cb0b9e0c2c23284172de511960e5844d0ac64ce4063806c889b541c01d86af0ccd0e3626785a5070e1534180877b0bba0e34226869f0d3a1194248c0e9029d11962a682130bba) (ReplayFast.packedGroup 6 0x239c1f99335084a07ac2cc85790a7e177414b80b30c2643440b1836c852f15e400985dd002a166443688a106d907ae2b1817f006700cc0ae93108377004c2e485790b7e17743b1886b1186060e65a891682531dcc093c22f0e9902260ab81650c26182c06a8596803b022400985c5024e23944708baf030605f430990d1003a219a093c0130169022600985c503a602d2009c0130a92004c093893f0111049e47f864307c1022600a8013265a17242a685790a7e293419483f5088a049c5d9861321a24cb400a817f03d6198c0be87f90869004e14b82fd0c86005483b860f0c1609a42688013149a18f42e4854d0a7e0ca41fa812701aa032c02383b30e7608b404495b4824f15340598545073646a2009c6430c16134426d860f20ee4cd447383a10376035406588a107560b841ed8013058a0b042e686ad0cce1b7425a8129024e153cafd853c8743182c26d83a121660eaa17ec0150b920a5c17e8a4d0b4a0c066e5881110c10bf62bc85a5083a2284295830121c60bf220ec5790b4a166429f840991420fee8e4852a8603191c20e42fda6620bf485888e70602055c61943db91ce499c87a43838c2643440bf42fb91ce109499a90b30c120f6c8b389a10aba00ec23581aa852f0e0c323829707f623fc2ec86e5038e0bea1fdc2970706429c43f853f002a15342e482970706191c9b481bb016629341fa886c837721a40dd933685f7319c3314297852e15241c14297802a17241c186a300160e1c1fd82fb149a102400a90b11cc21f9c8d888c7052d10262a68a4d07ea0c9c1348ec726d10bee2bc8647083a074c3238d23081253745d7933517660bea16dc9ed0b7d0a5e323936905b6032c14b87b71016232a17dc56305f6480c065441d8c1632ac270870f266d0f862ec8f8f20c90f7e2e483870af215341e6c327207215121d5d33505c2430c47343a1a1660e7c0c18423250a0eda1cfd4dd246a019c1db43838d4600543264381830605f40b28612860319ac0b2939e85fb4cd41808be7221643340bf42b3928a0e1a139c80b1e0a23b434a8b4a82cb05fc818866a80270a543d18495002502762b285ae802b17240b28015013a108488a91e504e65acc2bc85a5114214ac871856310be0bea139ca4d0493111407bc8c710f9027600a809d01ee190c45994dc81ef00548f296db0b8902760b28b030a8a00542e485992db61694a6e80d906ca0d840f483a718de177a00ac5c902ca027407b80150842066e52682730b9100560cd80a1121e14fc05085bf0b4a1a5c00a938d0bbd00561d383e12be207f41b082232ca622d400a841c836709c4036419b8142169400391fd20ee177c86e859881ef4d2404ec5bf02ca027406b81b316060e0c88a85790ec606c452685c90fee2334124409d813a17242ee85450566066c2a285dd0b92027415980f70b9205944738c6701b20d941b083a724b615e43b190c7149a0fbc903874302ad0ace1f984211bfe29320b2c2fd2ba60acc17e81650c8609ac1c0843108661cea1c0d4dd01b20d941b081fd07a9059615991e505fa1a8c0b2838101b2537421091150af22ecc2b1885e870315e45d9860f0c261b2c868866685fb0bf415985c523c90db6714852a85fb0acc2e496b30fc2177464983cc8587464c2bc42b38b7e0e1c2e48449120e4d242ee85bf11860e1c12ac90d0b9105960b290b10fce12ac2378421222a2f041d5827082cb16fc36b80f78fe25b4c25588e700d201ac1ae8f94813b0db42e482b307160954072838105fa06cc58182c3149a15e404e89f707121104ae98f7f0bb902761c080d706da2c0c17e8433222a06cc08685c905660954072836906720914a8981fd0742184c4ba84d5126a027408080f7030e05941ef43818b920db41c58545073e177c1f08381222a01b406c836087030e2c27a836109ca10841c044f580d20e2c1b685c90a8a0e7c2ef83e109ea0d7c0fe82710a2a1cec473806918ce066a28ac36d0b9215141cf85df114214ac1c5859911ce319c1c088e50b8a094c20e43818702293227ac421149a01a41b685c90a8a0e7c2ef83e10702231c22285790e7631cc2ee43818b9211142bc836d0b920acc5d983de85670e0c2a2839f0bbe006c10591fd01b23e4c88a42558b920db415982550bbe0e7c2a280d71606192c1c0911484ab0acc1b6838b07c2544c45084e50af2036439d806d0c3a412c27a85c50fee09546498563113d13d64728be70842217a272c3610c26136c88a42b3856615e2236c55f00f90f8621896fe856717241b683df0d42412c39781b305650f7e29f85c907160f7c06c80d70a8a0e7c2ef83e12692169420e885f0aa615d42df94dd0ac6445220ec0d908424d8c64988e5044601b42c484d5273e199a1f0c0d70b2e19b4868885f02fe4d8c2cf8c9287bf0e2c1b0860f0c26108488a90d10b1e05fc33388e103461b2c2e288b10f6a09221b6c38b072a0db4ae985c90bba0f362bc903d14990db6210911e86d70e4c2e4414986d2002c215814911cd0bb635382ec86cf000489c852a868f072c3238940864706546ef430185f642cc0bf866b0b0e4e7a17dc60f0c261b2c2c3866685df0bec6e042e190060b6e036860f0306239a16bc3e1070d00c666585a505ae0b6c17080310b7d0b86035806929ba2ebc20d851a85b701a416d85bf29ba106c52688a108d9)) (q (ReplayFast.packedGroup 6 0x3bec3bf81d882c7000c009857701ee000c2ee85c904ae03dc00985550bce000c2ee86730d2a058c13a84210c0224dc0598e4d0a89058e07b80030b92058c2ee4235814a29320fbc0370d69075666c876f147d03de0c181d303ee17240ea8a4d088a000c07b41f78d4607dc11a8c1f149908d60c181d30fc207ac0e996dd030507de001876283ab1f8401981eb22ce4cd41f583ef08d60a6401d806d0ad2097a04ac67f0129074e0e985bf000622ea0e9c3870b7e230c00182550bb9060e0c185c9121e075400185c503a50796450800a8307000c2e281d503ca1d8c0c141e5918e074c52641838b4a204429581830b9107663f387b70f6a28dca7490ae83ab000c05a40c18842238a001c0032d6603020b8c52b0dce1aca060c0030026155413a80c1149a05c42df93490a9a0ca448841719142000c47f925d02e106e6357913482e3000c47f92e70e7a16fc009855504ea03042bc82a9118634ca060d32d000501562ef83251a95000e06085c90b4a000c1808a4c800715e42d2800300aa0b040b8819ba1c614aa02ac5790182000c02a80a1114220d478285bf1186228499895550882075464988e708464cd42e984dd0b22157c2ad8839046903062d285790d460e1c06089ed0b7e2ecc00187e70756004c2e4805504ea239c0ca91150c7a1e14680817d203a19aa0cac5d309ba0b6a060c6a30006030443f417180061f9c02a910d09ba0d32021c19505b1000e02185c9149a372c2bc804300061694408852b10161724526844500aa2ecc0b8883b0a9a066c45083952d0a0e4a0b8c5a5102a204c2e482fd022a255c5268445102214fc00186b910c20e1c0b8884108f645cc8c981b882e3169440a88130b920bf408a8957149a11145d980ed218e2044295880b002615542ed80550a221ae413a8171048a0bfc31e819b07c2059c3df81e51c1a11ec8b88631037105c61c38a4d088a176c0b8861b1fc905c64a485e502e214d41fb805909961c0c30187070dda0ad405c81f683372ebc141806b2da5010e2bc83fb0336010a0ddc5550af2179432781ba8087153400985550a7e16942e4800300aa09d478283db0a6214ac021839b0c6615142ef805500063c141c5865f07b614c40098c791d0213b410b84550872199c12f86ad175e5732021cf0507b614ac37396cd0bb63c141ed852b084a144435c8c791d0207bc2ce804308960be40049173080a0962021d1b51e0a102447a844126ae04544c586e70a221ae42f1843100ae059c0218baf00da211c2e985630b220bfc25c80cd03b21c22204c115110e186420442598afa0962218c14f022a02b429a84cb23d110968da88ed1c5e312c08a811f18f207bc30c82e10813388c21a419b87f6004c2e4819b00050fee2bc85a50006204429583db0a560bee42a8bb285b7158c2c8419b8336231447784410892120c503419b8842324ca6e87ef02ae0bec6688ef90d5a00ea001c19b05b6004c003827506da38cc29885c90b7e169429f85790a9a358c2df85a50142230c256852b015e3c148da8e2f029e01d44b18967000604721b6c2750b7e155439e85790a9a230c2f28919111d0b6e00982db0b92001c2df85a50a7e14ac6b185df192639dc29882752d6e10844d7835f077e005216dc5a510aa0b6a0f2c98b06d901560f285c900aa0fec2bc85a50a56204487182c1121d0fee0f280550b92004c42a85790fce1694060937b0eda177c17f83e1949a239c1f98ccd122d03065d982c080ab14fc2d285990af2015420486a280ab16642bc853f0b4a0fec2bc8bb3002607942d2855505921c3429f83e100aa1f443e9801304ea16642aa85790a9a18bc2f285db0d72233c30180c1097e17f202ac01304ea1c0c00982750b3215542bc854d0c5e179430180c111421bac376854d0c5e176c1c3800b202622a40c88d4100aa160a1f0c57907c229342e48425086610c46848282884b004c13a85990b4a1554164870d0a7e15e41f083ab11ce53743df8425114229348828c4b070e0dac38186ed0dd601bc7f2442591420eac52685c9070e1c0c3768d6903d210944f3839523151096122833903ee25246fe8e6d01d90f865d983db87c20f6c35786ad238a0a0c01d842502ae334224ac15700d9120e21088ad1d5653721edc833106210741ed446fa2ce00ea21ac5350d311076357803a87eb1f74335425984b2211a1f0c3db238a0bea1edc833106200ec0ae86710ac61eb499b43ab918e27021b6c53506d90e862f384cb0ced0db6021858110910bf63548e6d218e2702141cbaf05050bee33385630ad64cd4036840702ae48d2162c2a1055d0b063f385cf11ce11342b193348493138c41241e58b7e16942cc861103ca1d5c43041e58b4a16fc30885a50b3215e42df880f1142365c29541d59866237c16241bba48e151200ad00501ba425a009c015002607540dd87e71ff611442e241d58b92075400985dd03760b0400a8ffb0b8a079412442e18656125a0f2c0150fe2079209bc4ed026d09262bc836d0b3100562e4801503ab29340098248803b15ac1654015802600743b181bb058219bc00981d30b8a1f8416088c5002a23c48ad84410d46239c9ab9335084a120c1db84db0baa075417d8612858b055c1f542c183a617143f088e703d64cd214bd0d110bd058e8c28386803b007400988fa803b007400981bb0fc2) (q (ReplayFast.packedGroup 6 0x18c2a6406193be1512020c30b0076070c25040158ec6018400a800300e2086c52680410f0101c603080151882018400a80030856010403883c10b4a239c1c385bf148e15140ec80310bbe2934060cbbb0af101c62df85dd0d2a0f040d84015800601842158015216201041c385bf00e229341e0902b0b4901c62df80150bba018407985a51d960d3417740158ec601043a08015059e018400180150aaa177413a86730bce01c40598601140a4faa038c0030d2a231464a83bb19360b6a00ac73d0b7e001c29f8041070e01841e085a50a3200c43b48275000610ac38281e91e6e0d7c1b280dd188e121c4d280150181018e66581230c19018603085dd00820e1c08e80710fce018c34a81630b7901c608e85dd00820e1c2df83c10b4a0284038411d80c2153402083870062000c134853f029211f47e685a50c7a15e420d82cf118a17b4074811d02c62ebc3f7814b0c56187431b83b7073e03540e28e9d279e06ba0a5c6eb0dda052a0b1c1bd0005052e2bc88c518960fda08ed157059d01862bb814b0aaa1774018800300c211f42d28579023a09bc2cc90e3065e14aa030c275006208d42df814b00c203ce00189010fe203ca0a5c53f0aaa09d42a685dd006201041c38003029211f42bc87630c7a1ddc2a2814b05f20bf20a5c5e5064e19cc2f582968293153401883c10b7e177c091c53f1a7a1692020c3c1008103ce7618002808302d402080f32952000a020c5790082164c2df404181e600c42d28579023a048c31e80410335048e46280f30fce000c50d827309cd047601882cf00c60e62079c0f30062000c5c8925b061e293446385a5114214ac40885791a4e1772079c5790a9a14fc01885df0b4a03cc69e85be81e709a4018863d0bba16944308301118a4b8204cd08f0a8900c61e080990b7e03cc0184099823a155401886f90af2169400188cf18261f9c2ee8763024614ac3b688a11b8239241c38d3b211e03942a280990b321b5413782ce824700c40018c130ec617743f3811d0aaa15e409183871a76423c50780e50a8a16643c28e4901321c5a091c0310af21694871800318260a0a08ec031033e16fc079c1d300c103362a2872f17a500c609185bf023a000c07983690a7e00c429586e70a6215e412281490d42052c4818c8f149a16fc46180070b4a14ac4088d990f4a23dc27e828b0512115c066414b910a16fa0a4c5790b4a058c0a5411d806214ac09185bf115e15e429f85a5006214ac4088123000e44e42cc85bf1186000c07983690dce14c412289030582323c52683fd1b321e9427e828b051206ec066c0cd0239048e2bc85a5006214ac40882550ec6438c1679679149903ce2d280310a5603cc2df8579024605240a5ce010bb9052646185a5101a000c48182d6824700c429580f30b7e22bc2bc80f30a7e1694018852b0b7e203489c85990dce09642df800703060e1c2a6800b046d03ce018852b0af2169412a876321c60b3c3a040658bba1d8c89140319142019405a82430ef20e1c03285dd000603cc0a483c5008e00c43258123175e01b4b73814b0e96153a0a4c579000618742a280ef056a0b3c0a48fe514990ad6825857881e7019412183870ec6177429f8579000609d42aa85e51a76423c07985450072153419382c7052f176c2d288c5111e231415a843c848701943b185a50caa0e1c03285dd0af20a5c163810d0bba16942cc85c10ec615e400184730bda231462583e1216e090a1fbc06f20950f8646280e8858f0b3c2dd429780ca0e1c2bc854501de0b1c31b85dd1b660a5a163c5dd0af234ec2aa406591420f8403282598ca20b1a032c3e104b209a41648255000e1cf415b864700c90ade15b853e87c30e1c12c800b00061534481853f0af2095400385bf0e7a0284461823705af058c3508c8f05ad08de46185790a8a03bc19385550c9e02fc2f28bd70f4a0c8c22991ad14ce46a4156823687b71c7c6ea43c38386119c25243c19996000a1d5c30b09450e8610b8dee873309d431e4393877607140698142871b13643ee4297859e165c14b434d80060eec26687fb0c690a0e00187e7114242c4613842d085e158c14195cd2b5222c43e440579fbe1afc360829b00ae06da031c003033e42c461384e10ac6018a197c7e70ed6434c88695eb106213742698a370ada1eea177c003085626dc431848707d6055c6198634833f1f9c0018c7705de067a187c00308be45fa180c00308be286c9ab917f053e0f0c0ae815700762ebc03687b50b6a11fa17ecbaf0c690be6001841b07810b6e001841b1d3a000c5d6935701ba0842053c8c7204637bc7f2832f08a6029a16cc7c90cd6057401d411f823e37b487f42cf8006106c47394dd04be15a43d8830b22fd0a5e30582970c1d0b1e001849923560c3a160c003075a17342e98aff07310196001890303960c3c1c6806484b3000c4818b8481570f1405542579a7e15d4348881c84ab46ac00141d99a7e27b434884410cce5a2c8cb41d3999e000a0c1c2cf0005058e0018903191e46ac4708ccf11ca0b1c8cb8c2710be43920b0c3d5093503de6a9859880270e9c68b40038026000c0c181d301ee058c2e485770bba155413a82570a7e231434a8161149a1f8447688f1101611040ec825484af177441f8d490ce6231434a86bb05ba1afc1d0829a84ab139c46e41d98bf6) (ReplayFast.packedGroup 6 0x360a199c0151fa10cbe00a8c4a865b000c88e432b802a41f218ec0150c0d0c3e00a8ee48603005473742fd802a31ca17cc01519690bbe00a8cc685b7005447642d7802a23ba167c0030bc10b1e00a88f68583005447842b58006168a158c0030b35084e0018212855f00541ec4297800610da145c003087d0a2600188068507000c404427f802a1e92139c01511b500f600180150dce153410985db149a0ffc2bd803d22ea053c46b857f03c31f6c0f042438cce0b642b1824284df00ac134845b02fd09a60f5802b24d109660f5802b2d1d07ae3f181ea84ab1a443384251a6221322121c29f2a9908de1588704846b242c17b83472671086e32180192b264c420f6c90b262221bc43885d101c107661998f9683a721bc0e8d0a50f6906f636e96a30cd506be3db8f4910e20b7c18e4023904e1edc3b885d9004621cc3d792aa833f0614366866a833715ac3de401f8f7e007c31d41978ee61efc31d882725890646157803a83071abc4024171a2de0dfc00c41638ba2052e0e480f28293032c30a413792160ebc0e586470a421cb4173803a82471dc432189df2b26012482681971d160386189803a804717643b8886e8023000c008865d002216942aa854d0a7e000c00a82130bb6493c01188a10af20e1c7378c4b092102e600a8b7c804700547e8889b0159004605c80e10a560044239802300160da42aa854d0aee000c00a82130bba1d8c2bc85e520fa40cc47882dd15fa1172070c1e50047000c109855500221774340854d0046245205cc0030b9200442ee82130a9a27442aa405b800600542ee930b0425008e008855500461c7c00182130bba367c2bc4023802215542bb8003002a056c109853f0a9a1774011868100b615e42f28d390df617f202dc00300b5008e2a680230bbe22841c388f9006722840a480e08047000c23982130a7e07cc4508387064e04744cd840f0006005410985dd0bb61d8c2bc85e50eee3ee40e888f0803f209c23840118aaa00cc0118003002a14fc008852b0dce15540ad86b30006176400f80330c5614fc008852b0dce15340ad833d02461724319839b0bbe15143c580470aa212e438580b90a7e14ac373947d0a99048e2a6801f0066048c48585d90bbe0e741fe8544803f00cc2aa801f004716643178578803f00cc29f8555003e008c09b80030a9a084c2e4868f235217dc6fb4137802214ac29f87550bbe00cc091c1230c9d008e001801f0bb20044019862b0a7e14ac2aa854d0426056c01184b90bf217d46fb83510b9207cc2ef8019026e2882011c0030bb20044019862b0a7e14ac373854d02b6008c6fa85df0f16011c01a855109da10e4258850f09d2163c398880b0f69048e0a4902c8047000c00f80110a7e14ac2aa854d0426056c2a280bf1aaa177c0118a9b0b91008e00186e702b6361c816401f80060054008852b0a7e056c01980230eaa177c3a7854d0bb218ac10980b90c9e011c3688019003d02e6001852b0eaa177c2ec862b0aaa084c3df80070dfa40b42e480b90a5241ec2e740b98006155410982510a89008e2a680b9002a000c29580230aaa17d41098c05067e236a011c00306560cb42aa85f904261f6c380802308220d2a05cc54d0a561b9c19383870c9e51f429586e703d207cc2ef878b008e00d41d9827f09da48aa019c0030a7e004429586e70aaa15340ad81230b321c7c3a9814b0066194c1a440338a56000c41f86b90bb6084c32987530dce372424087030c061a243ed80b91412301c0f6803282971d4c373814b067a1c220a5c555111a180c3a983430682478209fc015111d048e0018123002214fc0ad813e82930c6c1e28344827f155400a81708247000c00a853f0a9a084c7e8854d002214ac29f855502461d5400182130aaa0474001832d065622342ef853f0aaa056c01186030af20c9c1c3888d0aaa02cc05f85450ca2011c01a83b3027e13b470f41238006153402dc53f02b6016a08ec015249d01ce20781f51c11016e00a85790bca14ac373907d15fa00f435985e50bb60c9c195832d06fa013c31284c31baa195a01ec0151e3d00ce02d8091131e06442e384bd09e61472015c1571dea00ca008c5550a9a14fc01585790bca0044315862f0b321dc42ec88a1070e00f4413811d00060e1c2aa85790c5e166410981230bbd00f600182130e7a27d200fc68f06dd004600180150aaa15e42f2854d0a7e084c015836d0292166438f88a100160e1c193814b0bbe00442e48a9b13ea2e6469086eb03ea007a008c7730a9a0c9c413890b03960c6c1e282f7213a1d6443b80730b7200f41b8851f042e13b4008414b80061c7c2cc85550bca14fc109876106aa052c37686eb02c6007e028801e82c71f6c6b3414b8006166429f87610aaa1794109815b1b9235c446982b682930db42a6853f005622840a581490bbd052e2ec86510ee2209c08e414980060e1c109812393be28bc2e4411d808e00d42a8850308723a2427440718cce15ac203402b9142002c29f854d0aaa15142bc83870496172403888270056177c00c83da81e710641d5402b864e00aa038c3270aaa15e42f285450a7e193c00385bf0e7a08dc5eb88eb17a500c648588270ee21764745909d1e920c4c03681c917561cb420e4015899e000e0018015199e00c2031c6e9209500c600a81830006005448180310bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x15c2e4803d0a9a00440fa8241870e084c6f080b326d20f342bc41f59142015c2e4854d0a7e084c2ed852b0dce15e40fa83870d460c9c01785ef2d9a19920fac0570bb6084c29f854d0b921a3c41f817503ea15e42958a4d007a056c0f986a11e66334c33e824082b317640f987bf04a2021423583bd081e185426884db0ada480c0ac810084a31e2c2ec87bf262248b44398317076d09060f082cc83470044120846b01fe07049cb839f0346139c42b86dc84834c44128803b0f6a0604868930e8303212c257413b8bb21e2c023852902763e9cb7e41798af207cc2f686a10a5605e4323864307ed05e62bc81f30bda1a8429582130482151401385d920ca1b940bc8181252e0faa120c24105c2094414442e188d603fc0e093970dbe068c1cf4289a62200ec2e886e50db6071c2d68f888483176401a91df0b6214a20fac2130b922b042a641f38f7200ac2e7846e82eb0ca42228c1f205e0b5c5cc80b90f1a0b440f981f502e904b62bc80cd8bda1a8406640df83960d1c99c806d0f224f3c09640cf88be072c1a383af01bd00ce2a68d1d0a8a00f40088033019d045604388290231041601e85790022153418d8773114205c41c380cf149a1ee48268c011da621dc14485d105760c2c8b6803a819f0c9c3b9831b08a60dc41b98bd7042e03942a2852f0c8e0d1c5e2879b26bd01ce18d83ad15fe411c1158389093e0f0c082931880af11cc2a6853f042615e402b80070b7e01cc06785a5014234fc19788450d520d0408a896f1a7a0c1a067c54d0a7e084c2df80cf0d423c1440580011146090452640cf807a242c008854d0a7e084c2df8007019e10c452687b9209a090612084368527117c1f44241807a242c2a68011046a0c6c3b988a12182151476983870512404c99c82bb088245b495c40cf8b7e14ac1b38f771e42166202bc579007a153402b8349019e059c109853f0b4a1f3c03985db02b622841c380030cf619f405681979e0a0c0407641678f72173c32d803b06163ff2067c2130a7e153402b80cf0b49015e2bc8473007a153429f82130022056c41f816700ae1a840cb88a3149a058c2ef81230b3222841c38293064e084c0f98e09082201cc2ed80ad12e2359c87c8351097200fc059888b0a89058e413890b06361dcc860887702c63bd20cbc8270a7e084c0ad87bf032e048c2ef81f30f6a43444508387064e2f843094057807a153429f8213006209bc52683ff048238240f481f30bbe1dcc45080570a5d090629f8213032e0be20b3c54d0426056c120842f149a09bc0b382938cf6383a0b3c53f0a9a14ac12081670b86177a0b3c579002200f429f854d121614ac120842f149a09bc350821300e6176c11a831b085a151477a8167039210641ec84a7075a0e1a120c53f0a561b9c2bc803d0a9a084c008815b0f7e1f6c3ec82410d4217b4149842d027e177c0f982130bb60db4170842301a110b62bc85ed007a004411a902d07ef009c2a2436d89520db4897859886db242c32191df0bb245bcac989df1ee2072498880490f265942149c6a10426176c52683f72cf219f45d988210525090629f82130a9a004401e826f149a0ffc3ec87db0d7217cc0ad836d0a9a29342ed8edf04810f66048842d064e1b9c1ec43f78c92084a1ecd12907ee045217ccf3b0bbd07de3e285a4807b14fc01e81f70b921d8c134c2f9122d07de29582130b9217742a685db0ec6017a0aac1eb00560e7c850806d05b205fc2b5856903ed03e61ec82130652372c22290c70b42418454d9099013e03e205ac0071e65017e1ec83e12bb207740a7403d80221d8c01e805f06920b244518a4d016a0d243b185dd02aa0b0416d8355088209a20aac155042509a64058c8d001e00743d8891283bb0ccc088848c80bf15340ee876305b6056c10985dd0af2228c526854d04d210d42df85db00be0c0447e41dd8af2177429f815b0a5601e421c8a4d0af21d8c2ee82130bb610d416084410afe077221cc7630bba084c2ed843387c20d5e29b82c0807b153429f803d06921d8c2ee82130b4a0ccc2ed81110afe02b41ab8916807b15e43b185dd0a7e056c01e88a3149a084c29f81110a9a056c13484350b7e31ac2ed857f012210cc48b4437a922177a134c21302b61efc003801f104e19d427382c12312334a01ec54d042614ac01e826900f210d6756826e84d3084c3ec87db000e176c2bf809104d20e1c21683e106020452134c57f08be077641f82691c520772219c30f00be0b6c16b869d0c3d10c62a6842f937a084a0eec1e10d2a19d43ec87db07c20b740ee814f03121b0a1d0c7290425015e1d08386802b005402b442d802a172a1bcc01506f10d5e00a843c80bb005402e400380060d5a215c01510f9109600188aa884700547754421800611d220dc0030a150a6e00a829a86df00541b740e9802a03a2207c0031c5510260018dd8880b000c3af43fd802a3b8a183c015060d0fee00a86aa87ef00542bd43e1802a49b21edc01515f90f6600a87348783005473643ab802a38ba071c00301c50c26001830885bb005416e439f80061ea21ccc01511950dfe0018fe086fb005444d436d802a366a1b2c0150da50d5600a915a869b0054359434b802a565a0adc00302b50d26001865c868b000c31f4343802a321a1a0c01523e90cfe00a9150831300540c4433d802a) (ReplayFast.packedGroup 6 0x17241cc8425063a002412441d38bb2084c4ef86510b9211148638c850d220c7a0dcc23317e906b63dc809b035a074c8268767007622840db8107037207540ab825f20aa1d346af823d07e107563b3880107da087c18682df05160fa20e9c7670d5a06e6335866702ae1f1a0dbc767036e00ec119876f23ce200482a825e836f1ab43b382250cd6055c40041ada09a026c08387670bb219443cb81ad0bf6080c0e8806d2dfa097c356856e835b19442ec8767114200d402385050aa200ec119876f06221c541e841078f72242c3b3904d035a072408341ad92161d9c826812b020f200443788710bae041a095c90b08321cb4095411b92160b9499c82f681372674323919b0c1e376c5e580d51b45008602e80330042084c2a6809b0b9202d4079c7df0b9e45943dc803a8137026c295854d0042017401981370b7e000407986ef0bbe15e427b85550bbe15e42f281370b7e1bbc2ec877d13be15143278049017e26ac1c381ad0a9613b43108691023634aa0d6c4dd09a64ce4b47829302ae1dd40af411b93be193c4858739049e046c0d68732833f1764292419188820b5a09bc7df0b9e0c2c0c887b92621008604d805d0d7200cc1a282130bb615342958555149a0ca405c81370b3215e42f2862f09f2362c240819f0b7e008400086ef18ba09fc16982870e921314056418d92161dfc18d818c833f00cc3ef83450a9a155409b890b033e0b5c40590e90f6e1ed451b94e90e39067e4858453009a0e1c2ef877f06360eb40c6c3c3011102e610983ff0b920474ab784451b9602e423c831d10460a3a09bc3290a5604dc15e85be826f242c3be85d90112070c35786e081f31f7c69784ee813701741a2809b04261a3c07c8183000e3a8a07cc2130d1e172401990770b3214ac2a686b9149a0a5c194844517322a6c0f480b3205e02e46e5860f05a20fec000864709f21f7c07c818d026d060e0f9854282e3466c4968bca81f31dfc3ef84ef125a18b4270818f24f61f740cf860e8137017401990771216026c526852b0b3215e427c80f90bbe1d6c69585bf0fbe173c09b8dcf17961abc84d41378fbe177c83b85990a8a1cbc72084b90c261c748598a37037219aa07cc90b01f205c41c385bf1252347434886a4813709bc07990771eb6150c48581830f7200ec189814b026e117c4858801036e175c270809b2cc6184a0dbd33900da0a4487a41838ba21ab45d586671002156c1e540f386360b944859339125620040e4872d01e505c63bf82e50112060c0c740f986361dfc1729077075a03e40e581c9078d03e6485872d15fe1292044c7df03d90176109854d0bba022433a8915011203e42aa817100660d1402e81d10209017607c805c820b084c010929281f3177404482130cea15340198171122a17741098345020a074407c410580ee177410983450636041407cc0211d5902262ee854d042602242aa868101f2245202dc05b0aa903e610985dd01121554019817101f2074412040f9842617742aa8033036e0902044c5dd0a9a084c01981710ece02242e480f9149a22841c38327173207a47ee871b02022ff2044c03302e20d1404480a503a2074c5264089806601dc4ce831b031e228408283870ec6294c0448a4c835f209c0d741d380ee122c044880083a3336451b8fdc836f209c3ef847103aa3f72082c767104e04120b8c033068a05c40e980a5042615342ee85550d0224542aa85dd042615dc1208a4d0fbe11cc2ee82130d0214ac1f08189070e0c3c08e81b70af210ac1078e10836f1a5416e86c1138a06da0c4c3e108e60da40e8869505820b7422e81890d81074e0b882130a9a17742aa805d13a2172202ec5550bba084c019857703a60174120c02124ed017618d85dd04261dfc3ef805d0ec610ac16d820f8882202c0c8405d8d2a1a0402e41f78fbe0c6c2ee82130d021dfc3b1805c83a7177410986810c9107463ef845f005606441f8880b0f66095416d41918056099c3db87b505ea17fc14f8569083206420b8c033068a15342ee852b02e2177c0528a4d03a217241588a73070e15e403c85790bba1f7c22880a30b3218dc414882b09f2415c4f8802b04ce05520e8c345006605c40528a4d0a5617742bc876300f205663ef82db02b20b020b8c52b0bba058c158857902a701e43ef8c7702a6150a07cc44505fa03e20b1c31b0efe14ac2ee82130af2420470885bf10161f7c4398c7703a105661aa84411016212c273820f1f2a10641f541538efe1f7c277871903a6392431684e104124c44036927b006d04163ef848e8203055c0b2405788be0eb43bf81bf1c9218b4b4f80cb02021c5c0a984e1031d010e5358f7700863452019c15900ae00f42a680110066228412085c8806700f429f8011121607d44508387006629340b18235020a15142bc80ef209605c4397403391420e1c01e890b006615e20fac5df02461d842cc4175a0da01ca0acc52b00ae15340ac838702ea17243518db10e4a0b5a0bac0570a5600f4008853f0ea616643aa85df121600644058f2105b5056601e801100ae14fc29587530b32190c3aa85df0a9a084c0ba8a4d03ea1a3c20d82130b9215342ef864302ea293409d81591e6507d6485902d06360eb422f91e306fd05d62ec883f04260ffc0ba85c91216006440582db0d221b6a02bc54d0a7e084c02b85c903ee)) (q (ReplayFast.packedGroup 6 0xe2c017854d005215141ce839b0bbe172418d890b00220634172877f0502242c400837f0392451c57f4011805e153400480290a8a0e6c2e4839d0bbe15e4295853f0022166439783670a7e15e427c8753121600240058edb18ea085c2e78072802300442a680090a8a0e6c2e4890b073a177c18d80190c861e2c95d80090716242c005831b078605d2014c5790a561534109802f0012002c01986330b92177c0148035009a02d42aa85990efe276407980f8809b02e43bf87df0c5a24b406593688053153400480330c66177c2bc802f0016004429f805d0b320d9c29585790012002c017854d006618cc2ef801100ba166427c853f0ea6191c10985c906d2013452681790052068a026c647088a431c5d986910d521a9c333838f21a215ac0eb8148806715e4004838b001600bc02f803300c23d6c04d852b0bbe16643ad84f9009a34ac2df404d8aaa179431784f90012002c1c580331216072c29085df0a9a0d143ef8ff50c4a276434880e5026e45345268ebd009a0b5c40587b50ad200ec57f81aa8137242c0e585210c8e0d1c1738143007603542e885a910025942030c9df005d017e01781cb006615e4004800b0716004429f864713be16647ad853b06ce0b9c0a181ed01aa3bd202ec647027500ce485831b0012002c30b81cb15fe451c2e8877f0022191c372402f80120d14109854d0bba15e43b1802f0a8a18741ce839b0bbe172401981630aaa02fc69240338a9a0024295800b068a00ca02bc4f90c4e31d416080e5042e11048d340338a7e0e6c2e485db042610cc02b402f8af21774295854d042600241a2802f006618cc34782b10bbe054c02d4033805e1d8c2bc852b0012002c1a2805d0b3218dc01985df014a1d6c02f85bf0002365a02fca4d02b204c2019c5dd10d600cc0fb855480bb00bc2ee852b04260024005838b068a01740528a4d08be06fc22885550aee248c340818880bb144423986f9021a0da441f8245214e4a9c1d185550aee085c4bc896b0eca34540fb85be805f04343b185790bba14ac2a685db04260024005853f0dce00bc2cc875309f221ac654880b00ba017c31985c90bbe1a4c8638a4d0992002400582c106aa11040aa405f8bba00240058369068a11cc1d18245014a2934714825880bb07744bb402f8a7e1d8c2bc85dd0a9a176c109802f00be1722017c53f002217742a682130012002c1a2802f014a015e52680790dce096433a85ed19a60cec09f4033a14e015c3bf831b0fbe13bc3168719125a1384b4f80cb0412063c52582a3006e4c441188020805f1e2c05840218fbe4c444394009804200bc0308008804300bc0048021042615342a28555219e15e2010c0cf001200bc010805d00660d1408d81d1020a1552030c2130a9a0b8c2e4402f8066008402e802f013602a41e783df00ee3d6c03040a9813600bc019805d02e20f7a030c061133a1d9c3239219038e20040368d5b1795026e4508020805f00cc02e8009004200bc450807701361cbc159409b933a191c03095f7031d018632380770ece3d6c8cd92890c5a356c054402f80ba242c0198021133a00240178061019e4ce42458801039213ac04d803b10ca2eac2d881e3114208f41f484410189033e01088a10012196452640618066008402e904d121626743b3831b031e430443b87bf0ba2052c1d0402fa09a242c3b3928923363ef2010c00900ba00cc01082130a9a14ac03085c901720b8c2e482130a9a15e42f6802f070e1a843ef90770b32033c0fc846b0c8e070407f9397073e139c40582da819f15e483b85990fbe4594988803b245a1ed42b384431db502e605a821280c314ac004805d0af21a8405c85550c82084c2aa86790af201842a640b9801215e4295802100ba00cc83b859903f241dc11a80b91eb6033a01ac77d0bb219440cf8035008e0ecc2d98f0119e201b40e38276819f070c48580cf068e0d3c06f40b99216191c067823503960d1c7ad933901be13ac3fa8319047e00ea04dc4a70946117c1e940218012293401080898b9211140624021949a1534194852b0042002402e80331216070c04485990af21a842f684f91db618a4315872f01ca250404d831b027a063a044c2130a9a00cc83b85550af219e4030cceb00c1008600482130bb61534526832907fe00842e48445218e1aec6e58a9b1732321423b918b02da1e34048867b1b1d0086019805d0012153404485990a5600842aa89d90af10086019805d0012153404485990a5615e40108eda8137177c7ad8141075e04841c34089865214ac35c877d20ee155405c8089124d0086397890b031617443308dce8013017401980210a9a002408381ad0af217242a2824b122d00260108a4d03aa00cc02e80210a9a002407a81870426293419486b9021a026c2aa848102a21724222902f218e07a46e5415180661d9c0e0809b0d5e293448588a10cd20e1c2eb8def042e074c427866b0cce05440d094e920e201b20e9c767103e1d3207aca4d00ee1554357821303a61514ab785c91216070c39940098a9a2934019802100ba0d1400480f483d332143c6923881eb008407a81d58a8a15e468e891681eb166401080330ece017404d85790aaa179431788a1070e37bc10b91e709da415445b86208013084c52683ff0e421be441f857911420e1c2298d1d1fca37bc2a280f513be) (q (ReplayFast.packedGroup 6 0x14042a540e18006242c1d283051f3a20040ed84e11d22184c2c8807d0ab21c7457f835d0942127c0e180e0820f03fc06f40a7820e0414400810d0006138426c8713014d0436001871d0c26051403e85d70abe05aa083c003039210a406c81850c26489c1c641058e46000a07fc00312160e9403481c9154a1cb457f40df80064ab406a804901be1df4182890b1002076c3d083c909ba0c4c27f85910b5620f207cc003060a0e947ce880103b6138474880f58b2211b430940ed800602ac0ed40df80060e943be90f70f1e13bc2fd806d09a64d6c50540d580060e943be89308197000c1d28f9d1002076c27084510cd902e62b587dc816b000c1d28067085256c48fe932a815701ac890856325dd02a61af8002814f01f4a5c40a58006199c2b5856314624bfc3f2904100f901ce348866880c3000c321826a80bb190c13040538ac6217c6418362808700244ee8173136900d6001830512160e941e180338f7e18ec9888874805315a42db400b8006081c0fe81b280130ce4001c003006a002a001c03500121be400185c90a9a084c0148721068a0e1c3518246801300242d2821300061724019854c806b228401440338f8a14fa014c0290aaa084c00185c90a5600242d28579102215342ed805d075646d4197814e805300242d2852b10220d240528003059e15e4004800305b63c1434890770cce19aca098dbf0db50046408800f8bba01cc10940038006002c45080330a56003c00180090b4a00d42a280110bbe15e405a864f008616648718053149a00a405840538eae0cac4088ca90de21bcc74691050dd1010e01a800f000600442ef80b50aaa193c2bc852b00121694408803300160da40218a4d01ea3c1406f40438a5615e42f2832b0bb6084c1ed814c806b0024019852b001e000c00585a504260d140e58579006a18f4871853907e64ce407987c31d4500d600485a5021a003c001800b06d215342ed821308e6091405a83a30aaa01744bb403380120d22001c0090b4a15342ed8213006600d42bc86a100061554450838700c20b6a001c0350af23c140298003006601dc7ad8599006a15e435085ed0086003c004880b0142228405c8387014e2f2c916923522424f3c3c84061864e0cfc02e80ec80a7010c01a80030066003c2a688a1070e15e40298f050012084c1a2880b014204b40da87bf00c24a4c2aa40a7851a1512029c21300ee02ac2aa90cf0a89010e01a8033149a00f62bc86a1114500d601e85550af200cc00485a50a9a00d435486a71142010c1c34035801200d40d885be807b003c0198003001200d4050803d0b7e169403b8d3f0d2219ac33381572826014c859861309c2136499c806d080e0a540c883e880a7072c32386dc8087176c0548212807b29346fe8916806b000c019800f006a03cc99c803d0b9e014a01ec0f32672035489040358af200cc00485a5068a18f45268245005e4414197807501b6259c4aa88a1014e0e1a001c035068a084c00485a50066153445083870a7e1f3c2bc80030cfa19ec2ed8213032e0ccc0564035842600242d2800f0066153429f95ad149a059c12b85be806700242d2852b0af2438c00485a5006a15540658a4d0af214ac1a4800f0086166405885790b32169427c8757102200a42ef80f301ca38741c340298b4a15e41a18691042600cc01e857101e600a40368387039209949b840f38fd2158c2e7844c80870d142a680090b4a00d42aa80cb0af214ac1a4800f08e603cc2df80f901ea0c94197804281f314ac3778327069903d62df800904261f0c2bc85a50a5620442398387222e0cac0dd82d708ba0b541b240f3868a153400485a5006a15540658a4d0af2179429588110692003c2ed80df0bbe0c9406780e5070e0c9c11080e9027e1bcc70d82150e6d039699c802905320a4a06fc03d019e4ce403680d582ae334402640cf8fd20652065c5790bb6084c01780c7865e053205fc4171de502a6074805d029d00d600485a50a5620441a4800f0af202a405a85df064a00d405f85bf05e60baa05fc545015200242d2852b102202fc2cc8bcd21c6402c1c3869108be090a05fc00920ee0d2201ac009006902d62bc80a900120d242d2852b102241dc2cc8757016a1514871900b0d2219ac0ab90b32276184c2df84e1007a01b205ac52b0eae15e440880b51b2e16fa05ad0e3006502c689d85be815300242d2852b10220d241a2863d149a091483b8dfd0b321d5c27c8ca9005e44141978426807b1fac18a400f8bba084c00785550d02029400485a50a9a11cc3b1857711420e1c45e811d06f21b02007c5dd042615e470885dd016a00242d2803d014a01dc2cc85791c0216fc3b183450c7a202c4508387017202a42cb8d7b042619d400780b10fd6167c91a40b988324ce45e3912109c23cfa05ac5dd042615e47088009007a02943b185dd0af222841c38a53149a01dc3b685990b4a202c05081ff1df64ce405485971af602c605082130cea183c844800f24f64482054c00914a629342d28d7b0142084c33a800f2242071428440a58bba00242d28213013714ac40880739c2215e2030c1ff1795017e22082c080bb0cf41be811d015901363dc85cf007500d632381cb0a4614e42a14033878a072c23291210832031a017c6a908ae307a014c4952d1d00463cf854c801300240f280090016) (ReplayFast.packedGroup 6 0x36410741ab805603ac0f582b1014606ac2359310853300ac9ca8542810b02142a1429781be013208ac90b01be07140d98114852b110417e428f838a0a34081826702be0274185428d99a205ac335411b859e046a145c5cf098201320c6c1b5098d05860e281b30206063c0b0826b044618242af8591096e0b2c333852703190a260e281b30206063c03f816104d6088c3048561189a1d1425b425780fe023212ac2d902fe31442b181aa847b05743b8931d23ce5214281815e8303212c0a3922d0616084406c8180841b08842a140a983d600ac10083ef07d6496c106837b015108d60e2823508c60b12110c1c50526496c11e41e381ba074208ac1e3063601040e48ef50229037e230829f04ad01860d880df04aa074403880d904463be403684d50ac23e0c25b86b500c214320b0c2210421000e0b080028027004c001426d84da000a143ce91000502360468002828f051c0014281a3fa000a111c223000509de4608002816f02dc0014227844e000a138cca700050936126800281f703ec001426f888e000a135c2710005099e181800284cb0e1400140fd81fa000a108c21100050986182800284bf0d64001425d84c2000a12dc25d0005040e0818002847308e400142599be2000a073c0e700050036006800283b7076c0014257a2f2000a12ad6ff000509469068002849f489c001424b9a52000a049c093000509262668002848f4ab40014243a47e000a120c6b1000508fe91d8002847b51240014235947a000a118c78f000508be5528002824b0494001422d9932000a064c0c9000508ae6a7800280ff01fc0014225a10e000a110d133000500e601c8002843f12cc001401b8036000a004c0090975086e9b18002842f19b4001412f825e000a10ac3210005083e50a8002841b1914001420ba896000a104d35b0005081e5238002840b355c0014203801210ea100d1ff000507fe907800283fb480400141f9a1ee000a0fbcf9d000507ce743800283db373400141e9994a000a0f3ccaf000507964cc800283c730b400141dd874a000a0ebc4290005036606c800281af035c00141d5975a000a0e9c009082507461b08002838f107c00141c5882a000a0e0c35b000506fe1068002837b082c00141b583fa000a0d9c3b9000506c61d38002835b0efc00141658776000a069c0d31b7a03ac302816481a7000c3ef8801083e055c0699227212d06aeb3b80028353000c3ef91650f1e3d920d2c0eb00061df42fd892523fe01b40ab80d3244e594a089c0030bf6044a075c003005603aa0d1d513000503ae0bf804d0ac603aa06fc00303fa0a72033c00303b64d6c033920d106e037c64c419f8ba601a41a586911b41050e00181db00ce59aa040c00300fe050c040419d8006072c552806d182a034c8a641998ece242c0cc85d70fe621ba0ccc0030ece25820cbc00312160c6c3b9803904ba185c12d935b0bae3b4c82681a90cd106560018271031f0204001418d8006162c336418b97be000a07ac003030e0c6c3b9807f0102000c2ea84db10e6202c15c80f48313056c1fe4187800608bc5f841858006574c321826b116608b40fe873b062e08aa0bdd3111dea21d20bcc6231bce3a0c163405d80ba000a00bc0031216477c03080171ee21e4c9ad945f241905d6001825d062605ac09c97150cd105ce001816d01fe242c189831902d601b43998123092600ec2ad87270ce105c6001864300c2182c30784db28bd05b600183051216072c29086e102d71ab420e40838636242c2ec80190f16190c10d92bb0db6020c41e416380064d6c40d8f6329f60bc457c415981fe000c9ad96ff00d902ae00187df01da10a41b080ab1931014e0018ef500a501f60018f9d26b6512c0368361063208040cc807d0aca217a016c00301020c6c3c584db0c26182c0ac835d005a08ac299822d00fa157c25b41598006020426d86131102088a09dc77d1d35002e005813a82ab59ac001415380061db45f94145aba6000a09bc003028a184a05ec7670e2e53a43b38717010e242c05e86af038604dc8de806c82a3000c3b38bf2829b000c31583930e55029e001899d26b61d9c043806d01b2489c05383610c1e0eec2cb414b8ece021c4138cd91fba13bc5218a3f1f8a1d3208ec67d023904e6001890b077648fc0e5831306321cb4250803b034a1abc09c866901a645720a4c8f30005050e035851a8283000c3b5910d1afa1c62043c9250005020e04380830cc104f63ee81648277000c2ec87710c8622cc03095d30c161cec10083d5037a136c32291fb0d5e0afc5dc400b800617643b886432ba606f445980610d5e002c39d822f209a079c18b82bb07d904de357894a8263000c3b889250bf601b40e4890b0242048c396904d00760c4c1f1412d8ee241346008e8b065a0c4c18c806d0076163c8c141239216070c35787328243000c091807f205904762018272806f1dfc01b411bad461b82086c3f500d900de83180028043000c2ec877d0fbe033c277878f07521c64269806d040a32642e7803700761ebc01040f99786000a065c003019e4d6c0ed920d02f619aa042c0f9019501a6034808481bf037c2b5885e81bf23441a540ab800615ac0ce40858156158c04291212b99021604286ad1ab219c206ac003060a0e94956877d01aa012406f806908523c0c55284d315fe)))) (q (q (ReplayFast.packedGroup 6 0x101a013c0270bb900ae010800f002e14ac12385df005601142df80070dde15e401385dd09ee07144ef87b902563ddc40081490d2204ec2034045801e071414c402b801e005c40580010a861f7c0ff82f48043003c2bc80170a5601ec2ef8021005616fc37784f70efa137c08286128057005c00780850356150a010c017001e02144058001030600aa007ca4d001e17246848213149a003c2e4804504ea227400b87df07f2016c3da85ff0a86158c01094e9218e0964143869102190116526800f0b92372c0078579002e14ac40580010fbe09c43da84510bbe158c2cc81370eb613e425c802b028a15143978e4080570ac4051400f805614ac00785bf000e293401385dd008a55cc1c340458af215542f280170a5607740b6810704c215142cc807323d5003e022880b0056293400780570185011601580170fbe1ed42a1856303ba02ac0a182048057021400b4027826a084a00bc027002e14ac2bc8f0502b614fc01585c88087202c782403585de0e1a015c2130816208441180351c1e334c206802a806b084c2ed867d0cf602b42bc86a1054d00ae10985db0af207841e0814e804f14ac00b802b0b92009c01685bf0af20f041958035008a053a01ac2130aaa056c01a83fd0426176c344868b015900d610985c9081614fa016c0eb084100ae10980270af2005c2e4852b0a7e00ac01a85df015207c4b1c85bf005a1774428866b2d460d9c9638598806b15e401380170a5614fc01a80eb0b7e000441781b1030a44e42cc4035802e009c2bc802b0a8a17242ee8ed5070e15e4295807903d60804030402b828a035c0d185dd070600ac435402d8a5616fc17482130b7e14ac0ad83fd0426176c3438685015a053c34e8f76804f005c2e48a4d088a15e45d980350bbe009c0ad80170b92293444e853f008600b42aa40438b92293418482130bb614ac3aa86e72c6a15e4b1c81f10d1602b486386a90d4e053a01aca4d002e17240218545006a01461618386806b005c01a804300a2009c2e48a4d113a431c348805d009615c40d885cf0cce19ac2b596a3011646fc0298cfb007501763c585d90362173c333866b0ad60374045805300764d8477a817d03a1014e0d881a10f0e1ff2028c2130aaa172452683f913b9010e01a8555004e005c2e48a4d0a5614fc373815b0af201942f282450a7e0da409285990ea613e419590c70d52010c19a838e808714fc373815b027d00d600b85c9149a111406280170b92293444e8027005b431c3488d090149009e47d80178a5600b40218027006a005c2bc86a10aaa283c2cc890b00a20e1c4ef809880a307140ee845f04be0a4c9ca849f0942496c06e80fa802f00b40218027006a15e42f686a1002e150a01ac1c51216045413380010882098c2bc4027808600b42958a4d004e155401a85df0af21a84507859913be15e4350852b0a7e1d542aa85e70a8a193c27d80510c4213f4b1c904b21aa1ba2028c52b0af21a8429f815b09f61b9c4108823069a0cd403140358bb6084c01680270aaa179c33c8a4d0086242c295853f02b606cc18d85790d42283c0298599006a0f0c09280190c9e4c4427d8927066e0cd40e6805104e6047420080d080a7179c0ad853f0dce0aa409f4027949a010c016825b0a8a15e42f686a100a6177c00b83870552588a00bc52b04b601242bc8545002e009a029c02d0af21a842f6804304b614ac029851701061cba029c25d00ba094c2cc40438426176c01684730a7e177433a805300be0f5c047855524ee04443ed85770085023e2ee869505b6202c0c086951dea1f9406c8355042101f66a4853e80bf00b42ee852b04260ae45268695104214fc10985db06ad014e1098a770b7d00b6295853f005a014c02f80eb0b7e01f41c3808f252a177a047c0eb00020714485853f0a5606cc18d8267267a0c2c0b58579227216643c58cb70ccd01f60e281dd272a05b40f1406585520d3202fc05f0552014c2aa852b0a7e1b9c0ad834c80bf176c52680530aaa00b4295853f0dce056c0ee816d00ae16fc000805f0bbe1d542bc864f0bca05e435486a71a2a07bc04783370699017e0ee816d0a7e15e489c8599205a05642c4805f1496022c0bf405f82d6199a02bc1dd02da098407f890b024605cc0bd4053805a242c29f852b00a603ac14785bf0bbe08844264053805a150c2bc853f02e216641b381dd01fe173c57f8053045d00b610985dd005a015c2aa868100be00ac0ea82950af1017e0c4821280af00b4106802d038a06cc081823f031e07440f5826b044622d405b828b03ca1a4402f402d805a12741c3402d8426176c52685dd0a5614fc373815b06d200b42aa868100ae177c0f885790aee1d8c2f2813f065645d416e8337066a07ec1ee852c80af00b42aa852b00ae1664032857880af084c2ee85550d02056c01c85770a8a15e43b1810e805b07742ee852b03ee00b402b857910d6014c03e405783ba07dc10382090af2014c435402d805a14fc2cc875306d2177484c85790c6e015a016c1dd007200b2159c3c1089d08a61988228854733441f58c510cd504ae0e4812a820b0364082429d9142089412ac7e9224208040ab8cd104a906be3b382710fbe03ac15881ae83cf08040f3428b8abe199a0f3c3eb07d2055cb5d41bf81e60804145406b80d606fc0fe407b837a1dfc0f3807b1002) (ReplayFast.packedGroup 6 0x21c00b800b0032172413a85fb00da003c0108023000e0dbc92283f3149a055c02987b92ca624cc0064023802e006400a80010fbe09c40114021842600540008017003217240058555034a09945268ba50f7e008c0034019801e0e1c00585550af2000400a876700321a84010822b0132005c4858001002a05443b3808702ca072c0cc882d209a06743f985d71b7a1b8426b81a701924532010c57900321a840058555001e0e1c00a80010482026200cc019001e0e1c00585550af2179400b890b000200540a880211eb602f440081d7039204e4399921f0a89008600b80150002090409840198af2005400585550002193c31782410b31005e109800b0aaa17743408275107e15e43b185770bca0b741ed8ff523660254289829a802b005400780170d46031200ac2130042002c2aa80170cf209d400c80170af21a84010800f001615542f3851713be0052010c0150af2002c2aa862b0c9e18bc0e591d90b310056109800b0aee1d8c2ee800f0af211cc1c38555002e19e42f3883f176601f41918459211e005200cc71f09e1005e1098019002e17240058275000215e400786a30042209c0758a4d00560a144ae87b68057084c2e48a4d07f20aa41574021842615542e4853f0b7e00ac344868b0816176c010402b842609d41fe402181221724159882e8033008400bc00b001e005c2bc802b0a8a006402580310bbe00cc075827a80670e1c1cb88588063242c00580010ee60c6c07e803310ed006601585450af2005c0078387000200c400c85df00920e5c09687b9149a0aa4a394019802e0004015800b003200ce091904c8057084c00b890b0a7e002c13a800102ca065c2ef89df0b323d6c3b081750486075c10485d70cd21abc019817b0e7a0ada00bc00b0aaa003c1c388f90426002c2aa85dd0d0209d40b285790aee34dc0598017038a074200bc5bb070d002e2bc800b002e17240078027a3aa0e1a005c001001626743b3808700da041430984d9004e04f41c0824e804f005c000800b00ee007e0d7814a802f000400580770ece04144ce820904a20e1c043806d02a23d6c0a680a7128a0e1c10a8a4d233215e2005c01f001e0e1c00580270b91002e00f85c9006a00ac00b85450a7e00044508387072a1a8c2bc80ef00161664025872f0082177c01f8761022e0ddc10c8d1105da0f0404f821d009d010600088a100161ee48268041006e06d4094948520aa16c433340378d4600dc0af82a2808300043b9809d00760c4411981b904fa479c0e084b10c2500de1098201242e1a441458406803f00d400b85450002048400f85790e5e1a842f6800f0475007e1098035000200ac29f815b02ce007c016873d03ea00dc6d787b90256242c00081e9290a1ab43968667090a156c1d840378f7204ac0e2828d1216057c04e830b00760fa4275829100da0a2c366826a806b005c2a285dd001e0e1c01a85c91daa15e201ac00f070e177400b85450af2161410984730bba00ac1eb853f02b6000400f84350b7e1cf401685df006a16643b081110426176c29f815b1c1e10143438237001100d610985db000200ac016815b0bba007c21a85bf08e60f5c29f81111c1e10143438009055600d403680d90202184a01ac0010ee2005c02481c509b617548c1854b06161d2c1f583e924b608f2016c07f02c100ae016802b149a005c2a280350b92003c028403580021dcc18d88a100fe242c96288790bae058a015c02b005b177c52680170a8a003c06083868057084c2ee8a4d002e151401585c9001e0e54855402b842600042ee81b3030e03d42cb8194802f051400b4027a3aa15e200bc017004317742e480010af2228401a4017801e096c2ee8215070e0e44526400f914200062958017001e00840138555000200ac2bc86a10f060dd4138877d0bb2010c0d4402b8002172401384208003009c2aa800f0a5615e41ba8213001e15e4350802b00020ae42ee8017004e155406a8387005a1fcc3fa8155013100b6109800f0056000415c85dd002e03541c385790d42242c013855507921e844e58313007616d4b548098805700840e28027001e005c3ef80df0056242c0169311105208d40e18fd51df2010409d86e302ca15c2016c90b01be1f7c3da884b028e04641e4830b091217442ae826c8057084c2ed84730aaa19e42f3827507ae177401586950b3218e404a927713ba1b040b78202804f003c01380010175009e010801700f6177c007852b0fbe11442cc875b0af21a84013802d1016402c0a28544805b15e43a18226804f1f7c45240218426003c01382750aaa19e41848213004e155400780170a5615e40108001124e0ae415485dd01aa0dd2010c00f0af2009c2aa852b06ea14ac00b800f004e00842bc86a10aaa179c3be80d50bf608c41c381550a8a193c5e94021804200ae10985550cf209d43be85fb046213bc0aa84b927d613c2013c213004e003c00b852b0af20ae42ee9077028a0a92013ca4d001e000404480170fbe1144007852b0af217b401087df08a216640a280e10a8a44641c340218af21a842f6859925fa1772007c0170a5615e400780210056172401685bf00021bbc41780270b3200dc3ce4027802e003c010802b0b9200b40038001004e024c08980450322014e10083eb02ae0374097806c808b17643be87f309ba04ec14385471ee2)) (q (ReplayFast.packedGroup 6 0xcbc18081930aad0016000800b000e003405080050002002c109800d0006003c2bc80a11c22005c1c3832f0be60f5c2398d3f0d5203a406d899312f6003410980031dae33840bb868d00b2074a007c003001a005c28c8386801b002c2df4007800e002e00785c90af2002c00b80268017002c0078011001a228412a800b001a00444508387001e17240ec8cad02ba004c079816b040248d403840138af20bbc2ee400f8426002c008800d038a15e400b8387001e1a8400982750aaa19e4847854502ca09240e887e90166050407b4013801e005c1c385790022003410a85450e561d1a007c00b0426005c00881c5001a023414b87bf0fd244843f585dd03ce055c0aa8463061648d408485690316141c7f18134801b084c001853f0f9e003440c8213002e00342bc86a1001e1a8c90b400f802215e400b8387001a003c10a80cc801b000c008800d0bbe004c14b85c9003611042e79057003d004e00180010426003c29f85dd0b2a15542bc8e111016038c10b400f8006084c29f87cf0026206400580130af20bec00980110af2003c2ee8743038a190c05f8e9d076d004e0018011001a177c00a80190b92004c00d8441003a007e1b58d6d07e6007c0b59291054201c200fc00b1066002c0008cad053e33440cd87bd02be158c5e48282803b002c234905702d6141441885cd0051006e0008003042600342ef82ff0ed214fc00d880b1f7d006e646829f0099004e1098003002a004c2aa40198006084c2aa80110a7e1f3c14b8278802b002c0018011001a177c450801d034615e41c38545072e00542e480190d460f5476a8d6d054217741f98e8f0f6e478c10f401580160004008800d02ce071406f808d046a0ad4204865b0076073c7a5856909461ef41f3817e802300442aa8a4d0af2005c1c382130bb6000c18080c6802714fc3e782788023002c52688a105520044005800d0af222841c384530bbe0514b0f85448023042c005400f80060d4c109400d8016084c00a800d0eda08940de8f2902a64484007829d041e036440c400f8016003400981530d4603140058213001a054c2e48a4d07f200541b7800b044a44840a981ed00261db403b823909b2036413b817d0cd605fc7c096030f5a049c0c5400d8426005400688190016003400780170af20a243518bb2801f002c526803d001b000c109853f001a003c2aa85950bba0a5c00b86a30016084c0c6950500e1003e0058213001a228412b86a321be002c007800d0af2095c2e488a1070e063400885451daa177401b804d053e066a008c0d7049a0e0c0e383e5178d00360078a4d002e0e1c0088dfd0af20004001800d102620542aa82c90b3214fc0ad8015048a18bc2f282b70dd61bb40378623256e1aa408f40118426000c526853f0022020400540179142002a007c2130016228400b86a31d52002c001800d1142005c351800f031a00642e48579070e091440588151026006c0dd8545072a01d4077903904520dda00dc00b1142063400c85550426002c0d680470ef2005493b85dd009a3ff411990d68033002c00e8036801f000c10980170b92003c29f40178016084c00a8017052e00b409a85dc802f002c4508387007209145268081055237f400185790aaa17942a280ef0a7e056c40a8813027e4adc0dd802526090056001821300161efc3e782250a7d0036390800b80060034005852b0d46204416b400b8002084c00a800b002e1f0c00c85df00460a0200cc2130002000c00b87c30a56204400681df0b91005e001801b0bba005c00a852b003215e200dc2130136000a00bc0030a5600342e48811121d002e0008213000614ac408800d0b92005c526801f0f860154109800300020054295800b0b32005c526801f0b7e397c2ee81450a8a20443ab800d036206f400d8281043607f406c93750af209bc129900b0b1a1624348811b0ce1007e1098003002a14ac2bc8eb30bba006687181be802f000c2958811001a1a0a005c003002a00342e4852b1022002c07c8054801700041098003001614ac4088015001a1f0c2bc80171e0a06fa00bc90f0b91005600083488023025c2e4400f812e2932006c003001e14ac0068599002215e405880028023150c00080030692003400885410a5607740fc83430d2201c43358667017203b2008c001000614ac1a481f3149a0ed4000821300060d240de81f30a56082c2bc80691d661772006c003001a003e099852a801b0004001852b0692003c2df8011070e005452681f3001900568118002802300040078349001641dc0ee8015002207140ff806b02d20942008c00100060d24005907703ba00541028011001e16fc29580f9064a02bc2bc86b90a222044526910500ce00bc0788573131e41fa00ac0010692002c07c825f033e050a007c0010692002c2a18001019e082412590770196076c0a1820b001e02d4024871101ce1b2c3678550802300041098349001641dc3df87c3019e150c007c20903ba09440ed8143041603941028c830ad608b2006c5df064a3fe2005c003002214aa001c5a5000300642e480010af2000c35082688007084c0058017003200540008767010e0034115800f003e001c01080d30f7206dc001802387e60dba010c213003e001c00c800b0b9209d4010401f801a0064000801f002900869228a4c801b084c00a80010ece) (q (ReplayFast.packedGroup 1 0x3400b80a1105e000400582130bb600340018007000a155413a800f0af20f5c23980a11dae33841be817700120ab43ae827f0dea000c00b838701d2) (ReplayFast.packedGroup 0 0x6003444980010016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473639 : (runProg 6 (evenMask 217) (s2473639,get4 s2473639 0) p2473639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h60 h63 h64 h107 h110 h122 h123 h173
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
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
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2473639 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2801,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z876,Z3947,Z876,Z876⟩,Z1490,(R Z2140 u170 170)⟩,⟨⟨(R u71 Z310 71),(R u57 Z2918 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z4015,Z1002,Z1002⟩,Z1617,Z2341⟩,⟨⟨Z512,Z3305,Z512,Z512⟩,⟨Z1184,Z4083,Z1184,Z1184⟩,Z1773,Z2560⟩,⟨⟨(R u70 Z673 70),Z3632,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1365,(R Z4155 u60 60),Z1365,Z1365⟩,(R u6 Z1924 6),Z2687⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z2823 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3963,Z907,Z907⟩,Z1514,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),(R u123 (R u121 Z3040 121) 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z4032,Z1048,Z1048⟩,Z1636,(R u63 Z2394 63)⟩,⟨⟨Z556,Z3327,Z556,Z556⟩,⟨Z1213,Z4100,Z1213,Z1213⟩,(R Z1823 u164 164),Z2594⟩,⟨⟨(R u71 Z726 71),Z3824,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1399 u60 60),(R u7 Z1978 7),Z2707⟩⟩,⟨⟨⟨Z162,Z2866,Z162,Z162⟩,⟨Z949,Z3981,Z949,Z949⟩,Z1534,(R Z2249 u60 60)⟩,⟨⟨Z440,(R u57 Z3112 57),Z440,Z440⟩,⟨(R u70 Z1099 70),Z4049,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1699,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z578,Z3390,Z578,Z578⟩,⟨Z1275,Z4118,Z1275,Z1275⟩,Z1842,(R u123 Z2629 123)⟩,⟨⟨Z772,Z3910,Z772,Z772⟩,Z1416,Z2028,Z2754⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2899,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z3997,Z980,Z980⟩,Z1562,Z2276⟩,⟨⟨Z472,(R (R (R Z3205 u110 110) u122 122) u125 125),Z472,Z472⟩,⟨(R u71 Z1142 71),Z4066,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,(R Z2485 u110 110)⟩,⟨⟨(R Z627 u69 69),Z3491,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4136,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1884,Z2663⟩,⟨⟨(R u65 Z821 65),Z3926,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1456,Z2062,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3951,Z884,Z884⟩,Z1494,Z2158⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2926 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z4019,Z1019,Z1019⟩,Z1621,Z2346⟩,⟨⟨(R Z525 u107 107),Z3309,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1190,(R Z4087 u60 60),Z1190,Z1190⟩,(R Z1794 u107 107),(R Z2565 u178 178)⟩,⟨⟨(R u7 Z694 7),Z3668,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1369 u89 89),Z4160,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1941 70),Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2835,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3967,Z921,Z921⟩,Z1519,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R Z391 u137 137),(R u123 Z3085 123),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1055 u69 69),Z4036,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1640,(R u63 Z2401 63)⟩,⟨⟨Z565,Z3359,Z565,Z565⟩,⟨(R u57 Z1223 57),Z4105,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1827,Z2606⟩,⟨⟨(R u71 Z732 71),Z3868,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1404,(R u71 Z1994 71),(R Z2724 u181 181)⟩⟩,⟨⟨⟨Z188,(R (R Z2885 u64 64) u184 184),Z188,Z188⟩,⟨Z953,Z3985,Z953,Z953⟩,(R u63 Z1541 63),Z2263⟩,⟨⟨Z450,(R u57 Z3122 57),Z450,Z450⟩,⟨Z1105,(R Z4053 u107 107),Z1105,Z1105⟩,Z1707,Z2466⟩,⟨⟨(R Z602 u5 5),Z3422,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1283,(R Z4123 u107 107),Z1283,Z1283⟩,Z1847,Z2639⟩,⟨⟨Z781,Z3914,Z781,Z781⟩,Z1420,Z2038,Z2760⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2903,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z985,Z4001,Z985,Z985⟩,Z1571,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z478,(R (R Z3210 u110 110) u122 122),Z478,Z478⟩,⟨(R u71 Z1150 71),Z4070,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z641 6),Z3517,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1322,Z4141,Z1322,Z1322⟩,Z1892,Z2675⟩,⟨⟨Z845,Z3930,Z845,Z845⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2072 57),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2811 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3955,Z894,Z894⟩,Z1500,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2951 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4023,Z1032,Z1032⟩,Z1626,Z2382⟩,⟨⟨Z532,(R Z3313 u127 127),Z532,Z532⟩,⟨Z1196,(R Z4092 u107 107),Z1196,Z1196⟩,Z1799,Z2580⟩,⟨⟨(R u7 Z703 7),Z3727,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1378,(R Z1952 u110 110),Z2695⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2844,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3971,Z929,Z929⟩,Z1525,Z2227⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3095,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z4040,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z569,Z3376,Z569,Z569⟩,⟨(R u57 Z1231 57),Z4109,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1833,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z749,Z3902,Z749,Z749⟩,Z1408,(R u71 Z2002 71),Z2736⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2890,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z965,Z3989,Z965,Z965⟩,Z1546,Z2267⟩,⟨⟨Z457,Z3175,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4057,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1721,Z2470⟩,⟨⟨Z610,Z3441,Z610,Z610⟩,⟨(R Z1293 u154 154),(R Z4127 u107 107),(R Z1293 u154 154),(R Z1293 u154 154)⟩,Z1851,Z2648⟩,⟨⟨Z789,Z3918,Z789,Z789⟩,Z1424,Z2045,Z2765⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2907,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z991,Z4005,Z991,Z991⟩,(R Z1586 u127 127),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z487,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z487,Z487⟩,⟨(R u71 Z1156 71),(R Z4074 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1748,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z648 6),Z3546,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4145,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R Z1902 u69 69),Z2679⟩,⟨⟨Z858,(R Z3934 u60 60),Z858,Z858⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2080 57),Z2790⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2818,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,(R Z3959 u107 107),Z900,Z900⟩,Z1510,Z2175⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2955 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4027,Z1039,Z1039⟩,Z1630,(R u63 Z2388 63)⟩,⟨⟨(R Z552 u140 140),Z3318,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1204,Z4096,Z1204,Z1204⟩,Z1810,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1386,(R u7 Z1968 7),Z2699⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2856 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z939,Z3975,Z939,Z939⟩,Z1530,Z2234⟩,⟨⟨Z431,(R Z3104 u122 122),Z431,Z431⟩,⟨(R u70 Z1091 70),Z4044,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2435⟩,⟨⟨Z574,Z3384,Z574,Z574⟩,⟨Z1269,Z4114,Z1269,Z1269⟩,Z1837,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z761,Z3906,Z761,Z761⟩,Z1412,Z2011,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2895,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z976 u148 148),Z3993,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u63 Z1552 63),(R Z2271 u107 107)⟩,⟨⟨Z466,(R (R Z3181 u64 64) u190 190),Z466,Z466⟩,⟨(R u7 Z1127 7),Z4061,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,Z2481⟩,⟨⟨Z618,Z3470,Z618,Z618⟩,⟨Z1307,Z4132,Z1307,Z1307⟩,Z1879,Z2654⟩,⟨⟨(R u1 Z795 1),Z3922,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1450 u157 157),Z2054,Z2770⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2911,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,(R Z4009 u60 60),Z998,Z998⟩,(R (R Z1610 u64 64) u160 160),Z2335⟩,⟨⟨Z496,Z3301,Z496,Z496⟩,⟨Z1172,Z4079,Z1172,Z1172⟩,Z1754,Z2541⟩,⟨⟨(R u70 Z661 70),Z3585,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1348 u59 59) u155 155),(R Z4150 u60 60),(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u6 Z1918 6),Z2683⟩,⟨⟨Z868,Z3942,Z868,Z868⟩,Z1485,Z2132,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2802,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3948,Z878,Z878⟩,Z1491,(R Z2141 u170 170)⟩,⟨⟨(R u71 Z311 71),(R u57 Z2923 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4016,Z1003,Z1003⟩,Z1618,Z2342⟩,⟨⟨Z521,Z3306,Z521,Z521⟩,⟨Z1186,Z4084,Z1186,Z1186⟩,Z1775,(R Z2562 u178 178)⟩,⟨⟨(R u70 Z676 70),Z3641,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u123 Z1366 123),Z4156,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u6 Z1925 6),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z2824 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3964,Z913,Z913⟩,Z1516,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),(R (R u123 (R Z3050 u107 107) 123) u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z4033,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,(R u63 Z2396 63)⟩,⟨⟨Z557,Z3328,Z557,Z557⟩,⟨Z1214,Z4102,Z1214,Z1214⟩,(R Z1824 u164 164),Z2600⟩,⟨⟨(R u71 Z727 71),Z3825,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1400 u60 60),(R u71 Z1988 71),(R Z2721 u181 181)⟩⟩,⟨⟨⟨Z163,(R (R Z2880 u64 64) u184 184),Z163,Z163⟩,⟨Z950,Z3982,Z950,Z950⟩,Z1535,Z2260⟩,⟨⟨Z443,(R u63 (R u57 Z3116 57) 63),Z443,Z443⟩,⟨(R u70 Z1100 70),Z4050,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z579,Z3413,Z579,Z579⟩,⟨Z1277,Z4119,Z1277,Z1277⟩,Z1843,Z2630⟩,⟨⟨Z775,Z3911,Z775,Z775⟩,Z1417,Z2033,Z2755⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2900,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z3998,Z981,Z981⟩,Z1563,Z2280⟩,⟨⟨Z473,(R (R Z3206 u122 122) u125 125),Z473,Z473⟩,⟨(R u71 Z1144 71),(R Z4067 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1741,Z2486⟩,⟨⟨(R Z628 u69 69),Z3498,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4137 u60 60),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1886,Z2666⟩,⟨⟨(R u65 Z824 65),Z3927,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1457,Z2063,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3952,Z886,Z886⟩,Z1496,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨Z315,(R u57 Z2927 57),Z315,Z315⟩,⟨Z1022,Z4020,Z1022,Z1022⟩,Z1622,Z2348⟩,⟨⟨(R Z526 u107 107),Z3310,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1191,Z4088,Z1191,Z1191⟩,(R Z1796 u107 107),(R Z2566 u178 178)⟩,⟨⟨(R u7 Z695 7),Z3689,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1375,(R Z4162 u60 60),Z1375,Z1375⟩,(R u70 Z1944 70),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2836,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3968,Z925,Z925⟩,Z1520,Z2223⟩,⟨⟨(R u65 Z396 65),(R u123 Z3086 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4037,Z1057,Z1057⟩,(R u1 Z1644 1),Z2404⟩,⟨⟨Z566,Z3372,Z566,Z566⟩,⟨(R u57 Z1225 57),Z4106,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1828,Z2607⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,Z1405,(R u71 Z1997 71),(R Z2726 u181 181)⟩⟩,⟨⟨⟨Z189,Z2886,Z189,Z189⟩,⟨Z957,Z3986,Z957,Z957⟩,(R u63 Z1543 63),Z2264⟩,⟨⟨Z451,(R u57 Z3123 57),Z451,Z451⟩,⟨Z1110,Z4054,Z1110,Z1110⟩,Z1710,Z2467⟩,⟨⟨(R Z604 u5 5),Z3424,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1290 u154 154),(R Z4124 u107 107),(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1848,(R u123 Z2640 123)⟩,⟨⟨Z784,Z3915,Z784,Z784⟩,Z1421,Z2040,Z2761⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2904,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z4002,Z988,Z988⟩,Z1572,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z480,(R u63 Z3231 63),Z480,Z480⟩,⟨(R u71 Z1152 71),Z4071,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1745,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z642 6),Z3519,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1328,Z4142,Z1328,Z1328⟩,Z1895,Z2676⟩,⟨⟨Z847,Z3931,Z847,Z847⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2074 57),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z2814 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3956,Z896,Z896⟩,Z1502,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2952 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4024,Z1034,Z1034⟩,Z1627,Z2383⟩,⟨⟨(R Z549 u140 140),(R Z3314 u127 127),(R Z549 u140 140),(R Z549 u140 140)⟩,⟨Z1198,Z4093,Z1198,Z1198⟩,Z1800,Z2583⟩,⟨⟨(R u7 Z704 7),Z3746,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1380,Z1958,Z2696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2845,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3972,Z931,Z931⟩,Z1526,Z2228⟩,⟨⟨Z421,Z3096,Z421,Z421⟩,⟨(R u6 Z1077 6),Z4041,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1673 65),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z570,Z3378,Z570,Z570⟩,⟨(R u57 Z1232 57),(R Z4110 u60 60),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1834,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z755,Z3903,Z755,Z755⟩,Z1409,(R u71 Z2003 71),Z2742⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2891,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z966,Z3990,Z966,Z966⟩,(R u63 Z1547 63),Z2268⟩,⟨⟨Z459,Z3178,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4058,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1722,Z2471⟩,⟨⟨Z612,Z3443,Z612,Z612⟩,⟨(R Z1294 u154 154),(R Z4128 u107 107),(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1852,Z2650⟩,⟨⟨Z790,(R Z3919 u107 107),Z790,Z790⟩,Z1425,Z2048,Z2766⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2908,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z994,Z4006,Z994,Z994⟩,Z1587,Z2330⟩,⟨⟨Z490,(R (R (R u63 Z3235 63) u64 64) u191 191),Z490,Z490⟩,⟨Z1158,Z4075,Z1158,Z1158⟩,Z1749,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z650 6),Z3550,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4147,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1905,Z2680⟩,⟨⟨Z860,Z3935,Z860,Z860⟩,Z1481,Z2117,Z2791⟩⟩⟩,⟨⟨⟨⟨Z35,Z2819,Z35,Z35⟩,⟨Z902,(R Z3960 u107 107),Z902,Z902⟩,Z1511,Z2177⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2956 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4028,Z1041,Z1041⟩,Z1633,Z2389⟩,⟨⟨(R Z553 u140 140),Z3319,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1207,Z4097,Z1207,Z1207⟩,Z1811,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3797,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1387,(R u7 Z1971 7),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2857 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z3976,Z945,Z945⟩,Z1531,Z2236⟩,⟨⟨Z433,(R u63 (R u57 Z3106 57) 63),Z433,Z433⟩,⟨(R u70 Z1093 70),(R Z4045 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,Z2436⟩,⟨⟨Z575,Z3385,Z575,Z575⟩,⟨Z1270,Z4115,Z1270,Z1270⟩,Z1838,(R u123 Z2625 123)⟩,⟨⟨Z768,Z3907,Z768,Z768⟩,Z1413,Z2016,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2896,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u148 148),Z3994,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u63 Z1553 63),(R Z2272 u107 107)⟩,⟨⟨Z468,(R Z3183 u190 190),Z468,Z468⟩,⟨(R u7 Z1129 7),Z4063,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1730,(R Z2482 u110 110)⟩,⟨⟨Z619,Z3472,Z619,Z619⟩,⟨Z1309,Z4133,Z1309,Z1309⟩,Z1880,Z2657⟩,⟨⟨(R u1 Z802 1),Z3923,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1451 u157 157),Z2059,Z2771⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z2915 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,(R Z4010 u60 60),Z999,Z999⟩,(R (R Z1612 u64 64) u160 160),Z2337⟩,⟨⟨Z501,Z3302,Z501,Z501⟩,⟨Z1176,(R Z4080 u107 107),Z1176,Z1176⟩,Z1760,Z2553⟩,⟨⟨(R u70 Z664 70),Z3602,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u123 Z1355 123),Z4151,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u6 Z1920 6),Z2684⟩,⟨⟨Z872,Z3943,Z872,Z872⟩,Z1486,Z2135,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2803,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3949,Z880,Z880⟩,Z1492,(R Z2142 u170 170)⟩,⟨⟨(R u71 Z312 71),(R u57 Z2924 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4017,Z1004,Z1004⟩,Z1619,Z2343⟩,⟨⟨(R Z522 u107 107),Z3307,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1187,Z4085,Z1187,Z1187⟩,Z1778,(R Z2563 u178 178)⟩,⟨⟨(R Z682 u110 110),Z3651,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R u123 Z1367 123),Z4158,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u70 Z1935 70),Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2829,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3965,Z916,Z916⟩,Z1517,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R u123 Z3083 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4034,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,(R u63 Z2398 63)⟩,⟨⟨Z560,Z3351,Z560,Z560⟩,⟨Z1215,(R Z4103 u107 107),Z1215,Z1215⟩,(R Z1825 u164 164),Z2601⟩,⟨⟨(R u71 Z729 71),Z3854,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1402,(R u71 Z1991 71),(R Z2722 u181 181)⟩⟩,⟨⟨⟨Z164,(R (R Z2881 u64 64) u184 184),Z164,Z164⟩,⟨Z951,Z3983,Z951,Z951⟩,(R u63 Z1538 63),Z2261⟩,⟨⟨Z446,(R u63 (R u57 Z3117 57) 63),Z446,Z446⟩,⟨(R u70 Z1102 70),Z4051,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1704,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z580,Z3415,Z580,Z580⟩,⟨Z1280,(R Z4120 u60 60),Z1280,Z1280⟩,Z1844,(R u123 Z2637 123)⟩,⟨⟨Z777,Z3912,Z777,Z777⟩,Z1418,Z2034,Z2758⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2901,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z983,Z3999,Z983,Z983⟩,Z1565,Z2317⟩,⟨⟨Z474,(R (R (R Z3207 u110 110) u122 122) u125 125),Z474,Z474⟩,⟨(R u71 Z1146 71),Z4068,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1742,(R Z2487 u110 110)⟩,⟨⟨(R Z630 u69 69),Z3501,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4138,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1889,(R Z2673 u60 60)⟩,⟨⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1462,(R u57 Z2067 57),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2807,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3953,Z889,Z889⟩,Z1497,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z4021,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1623,Z2351⟩,⟨⟨Z527,(R Z3311 u127 127),Z527,Z527⟩,⟨Z1193,Z4090,Z1193,Z1193⟩,(R Z1797 u107 107),(R Z2567 u178 178)⟩,⟨⟨(R u7 Z697 7),Z3690,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1376,Z4163,Z1376,Z1376⟩,(R u70 Z1947 70),Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2838,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3969,Z926,Z926⟩,Z1522,Z2224⟩,⟨⟨(R u65 Z399 65),(R u123 Z3087 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),(R Z4038 u107 107),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1647 1),Z2410⟩,⟨⟨Z567,Z3373,Z567,Z567⟩,⟨(R u57 Z1226 57),Z4107,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1830,Z2610⟩,⟨⟨Z739,Z3900,Z739,Z739⟩,Z1406,(R u71 Z1999 71),Z2729⟩⟩,⟨⟨⟨Z190,Z2887,Z190,Z190⟩,⟨Z958,Z3987,Z958,Z958⟩,(R u63 Z1544 63),Z2265⟩,⟨⟨Z453,(R u57 Z3124 57),Z453,Z453⟩,⟨(R u7 Z1116 7),Z4055,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1716,Z2468⟩,⟨⟨Z607,Z3425,Z607,Z607⟩,⟨(R Z1291 u154 154),(R Z4125 u107 107),(R Z1291 u154 154),(R Z1291 u154 154)⟩,Z1849,(R Z2643 u113 113)⟩,⟨⟨Z786,Z3916,Z786,Z786⟩,Z1422,Z2042,Z2762⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2905,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z989,Z4003,Z989,Z989⟩,(R Z1584 u127 127),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z481,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z481,Z481⟩,⟨(R u71 Z1153 71),Z4072,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z644 6),Z3524,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1330,Z4143,Z1330,Z1330⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨Z854,Z3932,Z854,Z854⟩,(R Z1478 u125 125),(R u57 Z2076 57),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z2815 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3957,Z897,Z897⟩,Z1508,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2953 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z4025,Z1035,Z1035⟩,Z1628,(R u63 Z2385 63)⟩,⟨⟨(R Z550 u140 140),(R Z3315 u127 127),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1200,Z4094,Z1200,Z1200⟩,Z1802,Z2586⟩,⟨⟨(R u7 Z706 7),Z3749,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1381,(R u7 Z1965 7),Z2697⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2853 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R Z3973 u60 60),Z935,Z935⟩,Z1528,Z2230⟩,⟨⟨Z424,Z3097,Z424,Z424⟩,⟨(R u70 Z1086 70),Z4042,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z571,Z3380,Z571,Z571⟩,⟨(R u57 Z1234 57),Z4111,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1835,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z758,Z3904,Z758,Z758⟩,Z1410,(R u71 Z2004 71),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2892,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z973 u148 148),Z3991,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u63 Z1549 63),Z2269⟩,⟨⟨Z460,(R (R Z3179 u64 64) u190 190),Z460,Z460⟩,⟨(R u7 Z1124 7),Z4059,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,Z2478⟩,⟨⟨Z613,Z3446,Z613,Z613⟩,⟨(R Z1295 u154 154),(R (R Z4129 u60 60) u107 107),(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1869,Z2651⟩,⟨⟨Z791,(R Z3920 u107 107),Z791,Z791⟩,Z1426,Z2049,Z2767⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2909,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z4007,Z995,Z995⟩,Z1590,Z2332⟩,⟨⟨Z493,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z493,Z493⟩,⟨Z1163,Z4077,Z1163,Z1163⟩,Z1751,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z651 6),Z3581,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4148,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u6 Z1912 6),Z2681⟩,⟨⟨Z863,Z3936,Z863,Z863⟩,Z1482,Z2128,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 Z2820 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3961,Z903,Z903⟩,Z1512,Z2183⟩,⟨⟨Z368,(R u123 (R u121 Z3027 121) 123),Z368,Z368⟩,⟨Z1043,(R Z4029 u60 60),Z1043,Z1043⟩,Z1634,(R u63 Z2390 63)⟩,⟨⟨Z554,Z3320,Z554,Z554⟩,⟨Z1210,Z4098,Z1210,Z1210⟩,(R Z1820 u164 164),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3816,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1389,(R u7 Z1973 7),Z2701⟩⟩,⟨⟨⟨Z141,(R Z2858 u127 127),Z141,Z141⟩,⟨Z947,Z3979,Z947,Z947⟩,Z1532,Z2238⟩,⟨⟨Z434,(R u57 Z3110 57),Z434,Z434⟩,⟨(R u70 Z1095 70),Z4046,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,Z2439⟩,⟨⟨Z576,Z3386,Z576,Z576⟩,⟨Z1271,Z4116,Z1271,Z1271⟩,Z1839,Z2627⟩,⟨⟨Z769,Z3908,Z769,Z769⟩,Z1414,Z2023,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2897,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,(R Z3995 u107 107),Z978,Z978⟩,Z1555,(R Z2273 u107 107)⟩,⟨⟨Z469,(R (R Z3184 u64 64) u190 190),Z469,Z469⟩,⟨(R u7 Z1130 7),Z4064,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,(R Z2483 u110 110)⟩,⟨⟨Z622,Z3488,Z622,Z622⟩,⟨Z1312,Z4134,Z1312,Z1312⟩,Z1881,Z2659⟩,⟨⟨(R u1 Z804 1),Z3924,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1453 u157 157),Z2060,Z2776⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z2916 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z4011,Z1000,Z1000⟩,(R (R Z1613 u64 64) u160 160),Z2339⟩,⟨⟨Z503,Z3303,Z503,Z503⟩,⟨Z1178,Z4081,Z1178,Z1178⟩,Z1763,Z2554⟩,⟨⟨(R u70 Z667 70),Z3610,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u123 Z1357 123),Z4153,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u6 Z1921 6),Z2685⟩,⟨⟨Z873,Z3944,Z873,Z873⟩,Z1487,(R Z2138 u170 170),Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2804,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3950,Z882,Z882⟩,Z1493,(R Z2143 u170 170)⟩,⟨⟨(R u71 Z313 71),(R u57 Z2925 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z4018,Z1013,Z1013⟩,Z1620,Z2345⟩,⟨⟨(R Z524 u107 107),Z3308,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1189,Z4086,Z1189,Z1189⟩,Z1784,(R Z2564 u178 178)⟩,⟨⟨Z686,Z3663,Z686,Z686⟩,⟨(R u123 Z1368 123),(R Z4159 u60 60),(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u70 Z1938 70),Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2833,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3966,Z919,Z919⟩,Z1518,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),(R u123 Z3084 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),Z4035,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,(R u63 Z2399 63)⟩,⟨⟨Z564,Z3352,Z564,Z564⟩,⟨(R u57 Z1220 57),Z4104,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1826,Z2604⟩,⟨⟨(R u71 Z730 71),Z3866,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1403,(R u71 Z1993 71),(R Z2723 u181 181)⟩⟩,⟨⟨⟨Z187,(R (R Z2884 u64 64) u184 184),Z187,Z187⟩,⟨Z952,Z3984,Z952,Z952⟩,Z1540,Z2262⟩,⟨⟨Z448,(R u63 (R u57 Z3118 57) 63),Z448,Z448⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1705,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z590,Z3417,Z590,Z590⟩,⟨Z1281,Z4121,Z1281,Z1281⟩,Z1846,(R u123 Z2638 123)⟩,⟨⟨Z778,Z3913,Z778,Z778⟩,Z1419,Z2035,Z2759⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2902,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z4000,Z984,Z984⟩,Z1566,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z477,(R (R (R Z3209 u110 110) u122 122) u125 125),Z477,Z477⟩,⟨(R u71 Z1148 71),Z4069,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1743,(R u57 Z2490 57)⟩,⟨⟨Z633,Z3505,Z633,Z633⟩,⟨(R Z1321 u122 122),Z4140,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1890,Z2674⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3929,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1468,(R u57 Z2070 57),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z2808 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3954,Z892,Z892⟩,Z1499,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R u57 Z2929 57) u59 59) u185 185),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),(R Z4022 u107 107),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1625,Z2353⟩,⟨⟨Z528,(R Z3312 u127 127),Z528,Z528⟩,⟨Z1194,Z4091,Z1194,Z1194⟩,(R Z1798 u107 107),Z2579⟩,⟨⟨(R u7 Z701 7),Z3696,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1377,(R Z4165 u60 60),Z1377,Z1377⟩,(R u70 Z1950 70),Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2839,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3970,Z928,Z928⟩,Z1523,Z2225⟩,⟨⟨(R u65 Z405 65),(R u123 Z3088 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z4039,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1650 1),Z2412⟩,⟨⟨Z568,Z3375,Z568,Z568⟩,⟨(R u57 Z1229 57),Z4108,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1831,Z2613⟩,⟨⟨Z745,Z3901,Z745,Z745⟩,Z1407,(R u71 Z2000 71),Z2730⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2888,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z961,Z3988,Z961,Z961⟩,Z1545,Z2266⟩,⟨⟨Z454,Z3158,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4056,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1720,Z2469⟩,⟨⟨Z609,Z3427,Z609,Z609⟩,⟨(R Z1292 u154 154),(R Z4126 u107 107),(R Z1292 u154 154),(R Z1292 u154 154)⟩,Z1850,Z2647⟩,⟨⟨Z787,Z3917,Z787,Z787⟩,Z1423,Z2043,Z2764⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2906,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z4004,Z990,Z990⟩,(R Z1585 u127 127),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z484,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z484,Z484⟩,⟨(R u71 Z1155 71),Z4073,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1747,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z647 6),Z3545,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1339,(R Z4144 u60 60),Z1339,Z1339⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨Z856,(R Z3933 u60 60),Z856,Z856⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2078 57),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 Z2817 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3958,Z898,Z898⟩,Z1509,Z2172⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2954 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z4026,Z1037,Z1037⟩,Z1629,Z2387⟩,⟨⟨(R Z551 u140 140),Z3317,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1202,Z4095,Z1202,Z1202⟩,Z1804,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1383,(R u7 Z1967 7),Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2854 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,(R Z3974 u60 60),Z937,Z937⟩,Z1529,Z2232⟩,⟨⟨Z425,Z3098,Z425,Z425⟩,⟨(R u70 Z1089 70),Z4043,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z572,Z3382,Z572,Z572⟩,⟨(R u57 Z1235 57),(R Z4113 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1836,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z760,Z3905,Z760,Z760⟩,Z1411,Z2005,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2893,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z975 u148 148),Z3992,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u63 Z1550 63),(R Z2270 u107 107)⟩,⟨⟨Z463,(R (R Z3180 u64 64) u190 190),Z463,Z463⟩,⟨(R u7 Z1126 7),(R Z4060 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,Z2479⟩,⟨⟨Z616,Z3469,Z616,Z616⟩,⟨Z1306,(R Z4130 u107 107),Z1306,Z1306⟩,(R Z1874 u5 5),Z2653⟩,⟨⟨Z792,Z3921,Z792,Z792⟩,Z1428,Z2051,Z2768⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2910,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z996,Z4008,Z996,Z996⟩,(R (R Z1609 u64 64) u160 160),Z2334⟩,⟨⟨Z495,(R (R u63 (R Z3237 u59 59) 63) u191 191),Z495,Z495⟩,⟨Z1170,Z4078,Z1170,Z1170⟩,Z1752,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z653 6),Z3582,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4149,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u6 Z1915 6),Z2682⟩,⟨⟨Z866,Z3940,Z866,Z866⟩,Z1483,Z2130,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u63 Z2821 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3962,Z905,Z905⟩,Z1513,Z2185⟩,⟨⟨(R u1 Z370 1),(R u123 (R u121 Z3029 121) 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4030,Z1045,Z1045⟩,Z1635,(R u63 Z2392 63)⟩,⟨⟨Z555,Z3321,Z555,Z555⟩,⟨Z1212,(R Z4099 u60 60),Z1212,Z1212⟩,(R Z1821 u164 164),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3823,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1392,(R u7 Z1976 7),Z2704⟩⟩,⟨⟨⟨Z161,Z2859,Z161,Z161⟩,⟨Z948,Z3980,Z948,Z948⟩,Z1533,Z2241⟩,⟨⟨Z437,(R u57 Z3111 57),Z437,Z437⟩,⟨(R u70 Z1097 70),Z4048,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1698,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z577,Z3388,Z577,Z577⟩,⟨Z1274,Z4117,Z1274,Z1274⟩,Z1841,(R u123 Z2628 123)⟩,⟨⟨Z771,Z3909,Z771,Z771⟩,Z1415,Z2025,Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2898,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,(R Z3996 u107 107),Z979,Z979⟩,Z1561,(R Z2274 u107 107)⟩,⟨⟨Z471,Z3199,Z471,Z471⟩,⟨(R u71 Z1139 71),Z4065,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1733,(R Z2484 u110 110)⟩,⟨⟨Z625,Z3489,Z625,Z625⟩,⟨(R (R Z1317 u89 89) u122 122),Z4135,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1883,Z2660⟩,⟨⟨(R u1 Z806 1),Z3925,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1454 u157 157),Z2061,Z2780⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z2917 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z4012,Z1001,Z1001⟩,Z1616,Z2340⟩,⟨⟨Z506,Z3304,Z506,Z506⟩,⟨Z1181,Z4082,Z1181,Z1181⟩,Z1768,Z2557⟩,⟨⟨(R u70 Z670 70),Z3613,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u123 Z1358 123),Z4154,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u6 Z1923 6),Z2686⟩,⟨⟨Z875,Z3946,Z875,Z875⟩,Z1488,(R Z2139 u170 170),Z2800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473639 ok2473639)
