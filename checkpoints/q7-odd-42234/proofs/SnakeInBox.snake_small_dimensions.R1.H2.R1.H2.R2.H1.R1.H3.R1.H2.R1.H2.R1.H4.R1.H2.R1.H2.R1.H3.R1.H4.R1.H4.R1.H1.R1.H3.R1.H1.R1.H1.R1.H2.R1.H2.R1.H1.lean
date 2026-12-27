import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1071986469458690250) (lf 286739) (lf 286739)) (node (lf 1035927981531652258) (lf 3195205) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 33539064504349) (lf 51132995624981)) (node (node (lf 954848893111279762) (lf 2040055) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094042157) (lf 3473785) (lf 4094042157) (lf 4094042157)) (lf 140200551866543) (lf 68725718556701)) (node (node (lf 4093911069) (lf 1153061708850118846) (lf 4093911069) (lf 4093911069)) (node (lf 12282405043) (lf 105565330604086) (lf 12282405043) (lf 12282405043)) (lf 125907840311491) (lf 123709890896033)) (node (node (lf 2886000675) (lf 3293461) (lf 2886000675) (lf 2886000675)) (node (lf 66524279136281) (lf 128657893703776) (lf 66524279136281) (lf 66524279136281)) (lf 129207314768067) (lf 131407277777095))) (node (node (node (lf 630813) (lf 130307900350669) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 3277139) (lf 92919941079177) (lf 92919941079177)) (lf 139101174472891) (lf 14899789974)) (node (node (lf 12282224791) (lf 140754200477880) (lf 12282224791) (lf 12282224791)) (node (lf 8707709976289488486564) (lf 3506559) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 96718788228420168508112928) (lf 139103053717709)) (node (node (lf 8117414157133615939732) (lf 141304359002337) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11363446580124630417428) (lf 123157785346106) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1468229558448218178) (lf 7181459523)) (node (node (lf 29139809902627) (lf 3309861) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115288719513) (lf 1917034) (lf 106115288719513) (lf 106115288719513)) (lf 15906480331) (lf 57731273498697))) (node (node (node (lf 1812111379) (lf 69826438324303) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123428) (lf 3342691) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9298023808194401632412) (lf 1794139)) (node (node (lf 6789122479188201341064) (lf 14020102025499227553884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11745452199) (lf 138548666662936) (lf 11745452199) (lf 11745452199)) (lf 9445602264933595545776) (lf 12913153249393756454942)) (node (node (lf 10671579287) (lf 3195139) (lf 10671579287) (lf 10671579287)) (node (lf 34638441930791) (lf 136352327729216) (lf 34638441930791) (lf 34638441930791)) (lf 7047028745) (lf 13134568226422340206660)) (node (node (lf 125905692598437) (lf 3522861) (lf 125905692598437) (lf 125905692598437)) (lf 9150449853405433594024) (lf 7449862223) (lf 136904835899561))) (node (node (node (lf 29139004497941) (lf 1076488969238724782) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167038635) (lf 3342701) (lf 129205167038635) (lf 129205167038635)) (lf 69823216705567) (lf 122060556427418)) (node (node (lf 120409073885339) (lf 70927023726655) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751766697) (lf 139649252048936) (lf 106114751766697) (lf 106114751766697)) (lf 15235375299) (lf 17114587295)) (node (node (lf 106113677910169) (lf 3178765) (lf 106113677910169) (lf 106113677910169)) (node (lf 7010591510958326464662) (lf 126458065109076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 50033081294923) (lf 1062977070778040484)) (node (node (lf 10847144907794660253730) (lf 3506487) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 103916399648923) (lf 114912858317001) (lf 109412288176133265261609034)))) (node (node (node (node (lf 1335443) (lf 1071985919098699946) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 3211591) (lf 57727112241189) (lf 57727112241189)) (lf 35738221977645) (lf 5704818709)) (node (node (lf 1237015) (lf 17114783927) (lf 1237015) (lf 1237015)) (node (lf 7315365933) (lf 3375485) (lf 7315365933) (lf 7315365933)) (lf 7084410014100092207262) (lf 139103322218715)) (node (node (lf 6241624093) (lf 2105473) (lf 6241624093) (lf 6241624093)) (node (lf 12550856883) (lf 123157516910646) (lf 12550856883) (lf 12550856883)) (lf 125908377215173) (lf 1153045214564941984)) (node (node (lf 87650737709102135901454371) (lf 3424537) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 31339638497305) (lf 139653010145376) (lf 31339638497305) (lf 31339638497305)) (lf 1679437) (lf 131407143526567))) (node (node (node (lf 1679533) (lf 139104127590605) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 3359067) (lf 101716168335497) (lf 101716168335497)) (lf 139100906021037) (lf 135254830006422)) (node (node (lf 1677910037) (lf 8523849851) (lf 1677910037) (lf 1677910037)) (node (lf 4228259887) (lf 100065759117336) (lf 4228259887) (lf 4228259887)) (lf 106115691389089) (lf 9298167940976811344028)) (node (node (lf 4228128799) (lf 141304358772929) (lf 4228128799) (lf 4228128799)) (node (lf 101716973740181) (lf 1523770) (lf 101716973740181) (lf 101716973740181)) (lf 13893181639) (lf 15772459235)) (node (node (lf 55528357437477) (lf 3309863) (lf 55528357437477) (lf 55528357437477)) (node (lf 136901614297241) (lf 2031736) (lf 136901614297241) (lf 136901614297241)) (lf 14832738501) (lf 57731273269289))) (node (node (node (lf 5570224147) (lf 13503516619794991923246) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034107016) (lf 3457381) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356244535) (lf 52232909905947)) (node (node (lf 828750302635278472) (lf 14020088513050138345532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16040452263) (lf 102265856147496) (lf 16040452263) (lf 16040452263)) (lf 9445602263833815416992) (lf 123710025195679)) (node (node (lf 14966579351) (lf 3293443) (lf 14966579351) (lf 14966579351)) (node (lf 11437233557518980268054) (lf 119860189937736) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 128107132035271) (lf 13134568226422339960868)) (node (node (lf 1026915284316102818) (lf 3260721) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9150449853405299277976) (lf 14966989007) (lf 1117020816129425576))) (node (node (node (lf 10182981046451145187346) (lf 1007699) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129205167022243) (lf 3342703) (lf 129205167022243) (lf 129205167022243)) (lf 106115691405495) (lf 1810525)) (node (node (lf 120409073868947) (lf 14093889002893577273406) (lf 120409073868947) (lf 120409073868947)) (node (lf 105564995944616) (lf 109963242962996) (lf 105564995944616) (lf 105564995944616)) (lf 55530505150531) (lf 6510338129)) (node (node (lf 123705863938201) (lf 3293453) (lf 123705863938201) (lf 123705863938201)) (node (lf 9076653869361651826838) (lf 138552693194836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 58829979607107) (lf 1892455)) (node (node (lf 127004935774371) (lf 3440955) (lf 127004935774371) (lf 127004935774371)) (lf 105015911211163) (lf 114912791199944) (lf 109412288167125515646877738)))) (node (node (node (node (lf 1122313) (lf 59930565189677) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 3195211) (lf 57728185999397) (lf 57728185999397)) (lf 68723839311901) (lf 14765695124)) (node (node (lf 87421443301523) (lf 2039929) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992683) (lf 3473789) (lf 12684992683) (lf 12684992683)) (lf 9371810785588483047582) (lf 121510733455517)) (node (node (lf 12684861595) (lf 70927023808609) (lf 12684861595) (lf 12684861595)) (node (lf 12550824083) (lf 1490998) (lf 12550824083) (lf 12550824083)) (lf 1026937276696404162) (lf 1859683)) (node (node (lf 15235063971) (lf 3277083) (lf 15235063971) (lf 15235063971)) (node (lf 66524816023593) (lf 136354743648356) (lf 66524816023593) (lf 66524816023593)) (lf 7315497035) (lf 9076870068535266394310))) (node (node (node (lf 647215) (lf 1067481769849749676) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 3178845) (lf 128104984289445) (lf 128104984289445)) (lf 139101174472885) (lf 8120868937)) (node (node (lf 84122774184073) (lf 8523833451) (lf 84122774184073) (lf 84122774184073)) (node (lf 7449468971) (lf 116558433779736) (lf 7449468971) (lf 7449468971)) (lf 106115557171377) (lf 1826911)) (node (node (lf 6375596059) (lf 141303956119745) (lf 6375596059) (lf 6375596059)) (node (lf 101716973625493) (lf 109964048269376) (lf 101716973625493) (lf 101716973625493)) (lf 127007486173379) (lf 15504007363)) (node (node (lf 10773348923201055662114) (lf 3424553) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 101716973658265) (lf 139654620758136) (lf 101716973658265) (lf 101716973658265)) (lf 1695823) (lf 66527500509225))) (node (node (node (lf 12013707411) (lf 131407411994831) (lf 12013707411) (lf 12013707411)) (node (lf 10994520702001000833058) (lf 3424615) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356211743) (lf 104576584816600607743361050)) (node (node (lf 50031738740763) (lf 141304224522429) (lf 50031738740763) (lf 50031738740763)) (node (lf 26941189365801) (lf 119858042454056) (lf 26941189365801) (lf 26941189365801)) (lf 6644342851) (lf 140202833862863)) (node (node (lf 35736342749209) (lf 3449251) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107957911) (lf 128656283091016) (lf 101717107957911) (lf 101717107957911)) (lf 128106595131529) (lf 130307497681093)) (node (node (lf 1368103) (lf 3391797) (lf 1368103) (lf 1368103)) (lf 94905178124558541550665770) (lf 16040714443) (lf 1925227))) (node (node (node (lf 99516339626131) (lf 679987) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053944578930204834) (lf 3424627) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691372719) (lf 53332555816989)) (node (node (lf 981886983818403986) (lf 141304358953183) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (lf 55531042086981) (lf 106390194929471084095471648)) (node (node (lf 1008894837821505688) (lf 3244303) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 31339772813353) (lf 126458467762266) (lf 31339772813353) (lf 31339772813353)) (lf 120410416455883) (lf 13208364209916567371846)) (node (node (lf 100617059360931) (lf 3277117) (lf 100617059360931) (lf 100617059360931)) (lf 855787295844221082) (lf 5704933443) (lf 131407546245291)))) (node (node (node (node (lf 11275534473) (lf 68726792429613) (lf 11275534473) (lf 11275534473)) (node (lf 89464347826477860678582280) (lf 3178833) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 95509714830349899919622172) (lf 16577716423)) (node (node (lf 10671562903) (lf 136905775456441) (lf 10671562903) (lf 10671562903)) (node (lf 15906250925) (lf 3383707) (lf 15906250925) (lf 15906250925)) (lf 70922862583857) (lf 139103322218709)) (node (node (lf 14832378013) (lf 70926889590849) (lf 14832378013) (lf 14832378013)) (node (lf 33538661834773) (lf 105565599039546) (lf 33538661834773) (lf 33538661834773)) (lf 56629748359235) (lf 6778806307)) (node (node (lf 12013887651) (lf 3391779) (lf 12013887651) (lf 12013887651)) (node (lf 101717107974313) (lf 1884262) (lf 101717107974313) (lf 101717107974313)) (lf 100344827939109294114947140) (lf 9076870068535266164902))) (node (node (node (lf 1695919) (lf 1957999) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 3408225) (lf 128105521225897) (lf 128105521225897)) (lf 139100905971869) (lf 6510157849)) (node (node (lf 101715094462601) (lf 8255266875) (lf 101715094462601) (lf 101715094462601)) (node (lf 11879702699) (lf 126454038577176) (lf 11879702699) (lf 11879702699)) (lf 141300197728433) (lf 69825498701903)) (node (node (lf 10805829787) (lf 1157564758855778496) (lf 10805829787) (lf 10805829787)) (node (lf 828761849185206420) (lf 125357211287616) (lf 828761849185206420) (lf 828761849185206420)) (lf 1646665) (lf 8634112179769926238370)) (node (node (lf 99517413499043) (lf 3195179) (lf 99517413499043) (lf 99517413499043)) (lf 136902151184553) (lf 6375989323) (lf 136904835915977))) (node (node (node (lf 801725406134829203) (lf 140203773452495) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 102816082665643) (lf 3391851) (lf 102816082665643) (lf 102816082665643)) (lf 34638576148527) (lf 121510733373595)) (node (node (lf 102815008792731) (lf 140754468700348) (lf 102815008792731) (lf 102815008792731)) (node (lf 1369129474381430828) (lf 128654135607336) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 13624713411) (lf 14967070879)) (node (node (lf 53330676293657) (lf 3178761) (lf 53330676293657) (lf 53330676293657)) (node (lf 101717107859607) (lf 139651399532616) (lf 101717107859607) (lf 101717107859607)) (lf 1044945627757707400) (lf 130307766132901)) (node (node (lf 56628540153895) (lf 3359031) (lf 56628540153895) (lf 56628540153895)) (lf 94905178124557991190806554) (lf 8781650092566125297862) (lf 59930565173291))) (node (node (node (lf 117108525703317) (lf 1859763) (lf 117108525703317) (lf 117108525703317)) (node (lf 3020251173) (lf 3375481) (lf 3020251173) (lf 3020251173)) (lf 140200686117023) (lf 68725987057749)) (node (node (lf 1946378261) (lf 141304358756543) (lf 1946378261) (lf 1946378261)) (node (lf 3691405331) (lf 136351522422836) (lf 3691405331) (lf 3691405331)) (lf 112713432342723) (lf 141302345490641)) (node (node (lf 2617548835) (lf 3178773) (lf 2617548835) (lf 2617548835)) (node (lf 35737953558553) (lf 138553095848026) (lf 35737953558553) (lf 35737953558553)) (lf 129207314784459) (lf 13208364209366475784230)) (node (node (lf 819750800968704162) (lf 3408193) (lf 819750800968704162) (lf 819750800968704162)) (lf 1548349) (lf 12470404363979179180050) (lf 131407411962059))))) (node (node (node (node (node (lf 548883) (lf 1071986469458690218) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 3227973) (lf 1384489) (lf 1384489)) (lf 68723570860085) (lf 46734814781461)) (node (node (lf 954862087250813074) (lf 16712130743) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7315267629) (lf 3539321) (lf 7315267629) (lf 7315267629)) (lf 140200551866527) (lf 105180088500219139439820828)) (node (node (lf 6241394717) (lf 1153061708849987774) (lf 6241394717) (lf 6241394717)) (node (lf 12550840499) (lf 109963377180726) (lf 12550840499) (lf 12550840499)) (lf 125908377182403) (lf 141302345474209)) (node (node (lf 3422871587) (lf 3211543) (lf 3422871587) (lf 3422871587)) (node (lf 35737953542185) (lf 1835104) (lf 35737953542185) (lf 35737953542185)) (lf 981897982156300482) (lf 131407277777063))) (node (node (node (lf 147339658756124) (lf 130307900350637) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104447402149) (lf 3391829) (lf 128104447402149) (lf 128104447402149)) (lf 103916399665325) (lf 16510599318)) (node (node (lf 819742003801809042) (lf 136905708339384) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1433647) (lf 3539327) (lf 1433647) (lf 1433647)) (lf 106115691421881) (lf 139103053717661)) (node (node (lf 1302559) (lf 141304359002305) (lf 1302559) (lf 1302559)) (node (lf 11363464594523139899412) (lf 125356808634426) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 113812943986883) (lf 7181459491)) (node (node (lf 55528088969251) (lf 3162407) (lf 55528088969251) (lf 55528088969251)) (node (lf 136902151184567) (lf 136355146301546) (lf 136902151184567) (lf 136902151184567)) (lf 14027432133) (lf 57731273498665))) (node (node (node (lf 3422724115) (lf 69826438324271) (lf 3422724115) (lf 3422724115)) (node (lf 8560081976655523119240) (lf 3375461) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9298010295745849426076) (lf 52233044189211)) (node (node (lf 720660063086346376) (lf 14020102025499227553852) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819226795) (lf 139648178307096) (lf 12819226795) (lf 12819226795)) (lf 9445602264933595545760) (lf 15101321435)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (node (lf 34638307581975) (lf 138551351017536) (lf 34638307581975) (lf 34638307581975)) (lf 114912455614661) (lf 13134568226422340206628)) (node (node (lf 125906229469349) (lf 3178801) (lf 125906229469349) (lf 125906229469349)) (lf 9150449853405433594008) (lf 100949364644900102929465414) (lf 128108474212521))) (node (node (node (lf 46732801155093) (lf 1144045712696787118) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816082649251) (lf 3162479) (lf 102816082649251) (lf 102816082649251)) (lf 69823216672815) (lf 999920078253801626)) (node (node (lf 102815008776339) (lf 69826438225983) (lf 102815008776339) (lf 102815008776339)) (node (lf 97318457409704) (lf 100067638165556) (lf 97318457409704) (lf 97318457409704)) (lf 1017924579749298371) (lf 9371954918371161129118)) (node (node (lf 123705863954585) (lf 3195149) (lf 123705863954585) (lf 123705863954585)) (node (lf 9076653869361651925158) (lf 128657088397396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 58829040083011) (lf 1044961022799544484)) (node (node (lf 10847144912193109418018) (lf 3522871) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 103916399583387) (lf 123709085573325) (lf 109412288176133265261609002)))) (node (node (node (node (lf 1597587) (lf 1941613) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 3227975) (lf 57727649128487) (lf 57727649128487)) (lf 35738221977629) (lf 12544200348022960848916)) (node (node (lf 30238247673875) (lf 2023655) (lf 30238247673875) (lf 30238247673875)) (node (lf 90673421238059478307651620) (lf 3391869) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9371810785588751548590) (lf 123709890977949)) (node (node (lf 85837127663781805736280084) (lf 70927023841401) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (lf 125908377247941) (lf 9445746397716005126304)) (node (node (lf 11208532131) (lf 3162395) (lf 11208532131) (lf 11208532131)) (node (lf 66524279119913) (lf 126459138850916) (lf 66524279119913) (lf 66524279119913)) (lf 5436448843) (lf 127008828350631))) (node (node (node (lf 13691617436) (lf 139104127590573) (lf 13691617436) (lf 13691617436)) (node (lf 128105521160359) (lf 3391835) (lf 128105521160359) (lf 128105521160359)) (lf 139100906021021) (lf 6510256201)) (node (node (lf 2214797335) (lf 8389615723) (lf 2214797335) (lf 2214797335)) (node (lf 7449485359) (lf 102264782405656) (lf 7449485359) (lf 7449485359)) (lf 141300197744825) (lf 9298167940976811278492)) (node (node (lf 6375612447) (lf 141304224751841) (lf 6375612447) (lf 6375612447)) (node (lf 103915996995733) (lf 136351925076026) (lf 103915996995733) (lf 103915996995733)) (lf 127007486189767) (lf 15369789635)) (node (node (lf 55528894308389) (lf 3326247) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115288703145) (lf 2064508) (lf 106115288703145) (lf 106115288703145)) (lf 15906480325) (lf 66527500738633))) (node (node (node (lf 5570256915) (lf 13503584176538449985582) (lf 5570256915) (lf 5570256915)) (node (lf 1400875) (lf 3539301) (lf 1400875) (lf 1400875)) (lf 35738356244511) (lf 104576584825608357357961290)) (node (node (lf 828750302635262088) (lf 14020102025498287898684) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16040583343) (lf 105564391079976) (lf 16040583343) (lf 16040583343)) (lf 4765294659) (lf 15101321423)) (node (node (lf 14966841503) (lf 3326211) (lf 14966841503) (lf 14966841503)) (node (lf 11437260579666835849238) (lf 123158724870216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 114912455614601) (lf 130307766132963)) (node (node (lf 1026919682362613922) (lf 3309873) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1531963) (lf 16040730831) (lf 1049465172316979368))) (node (node (node (lf 86321931657363) (lf 1007667) (lf 86321931657363) (lf 86321931657363)) (node (lf 837765199746654370) (lf 3482023) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691405487) (lf 53332555817045)) (node (node (lf 837756402579759250) (lf 14093889002892771967038) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (lf 55531042021443) (lf 6510338081)) (node (node (lf 123708011454621) (lf 3326221) (lf 123708011454621) (lf 123708011454621)) (node (lf 9076653868811560468630) (lf 139652204838996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12175256455500821782594) (lf 57731273482279)) (node (node (lf 100617059377319) (lf 3522875) (lf 100617059377319) (lf 100617059377319)) (lf 102816351084699) (lf 123159329751244) (lf 109412288176132714901618730)))) (node (node (node (node (lf 40134926082057) (lf 68726792478797) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 3342667) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 68723570810925) (lf 14295793812)) (node (node (lf 100615582834835) (lf 1693423836756508728) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906218155) (lf 3506557) (lf 15906218155) (lf 15906218155)) (lf 9371806279240076607646) (lf 139103053766861)) (node (node (lf 14832345243) (lf 70927023808577) (lf 14832345243) (lf 14832345243)) (node (lf 6863008549520194945170) (lf 136351656640566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1026937276964839618) (lf 6913040483)) (node (node (lf 11476983971) (lf 3490077) (lf 11476983971) (lf 11476983971)) (node (lf 66524816023577) (lf 138553766936676) (lf 66524816023577) (lf 66524816023577)) (lf 6241755205) (lf 9076870068535266394278))) (node (node (node (lf 148439304618014) (lf 1135037413930401964) (lf 148439304618014) (lf 148439304618014)) (node (lf 101716168319113) (lf 3277149) (lf 101716168319113) (lf 101716168319113)) (lf 139101174472877) (lf 5704851481)) (node (node (lf 101715094462613) (lf 8523833435) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228243495) (lf 119856968712216) (lf 4228243495) (lf 4228243495)) (lf 106115557171361) (lf 53332690034767)) (node (node (lf 4228112407) (lf 1157564759124410592) (lf 4228112407) (lf 4228112407)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (lf 15503777987) (lf 15504007331)) (node (node (lf 95119098552483) (lf 3457321) (lf 95119098552483) (lf 95119098552483)) (node (lf 136901614280873) (lf 139654889193596) (lf 136901614280873) (lf 136901614280873)) (lf 5436465227) (lf 136904835916005))) (node (node (node (lf 10403111059) (lf 131407411994799) (lf 10403111059) (lf 10403111059)) (node (lf 10994736874783114616866) (lf 3457383) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 69823350956087) (lf 104576584825607806998102042)) (node (node (lf 50031738707987) (lf 139104127525053) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737416622121) (lf 123156577386536) (lf 35737416622121) (lf 35737416622121)) (lf 5570617411) (lf 140202833862815)) (node (node (lf 53330676293663) (lf 3482023) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015777091751) (lf 1638472) (lf 105015777091751) (lf 105015777091751)) (lf 1044949476249747652) (lf 130307497681061)) (node (node (lf 30239321546787) (lf 3424565) (lf 30239321546787) (lf 30239321546787)) (lf 94905178124558541550665754) (lf 14966972615) (lf 61030211084363))) (node (node (node (lf 117108525670547) (lf 1666398938913718322) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053944579064422562) (lf 3473779) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691372703) (lf 68725718605909)) (node (node (lf 981886983952621714) (lf 141304358953151) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (lf 11953868503918762827842) (lf 123710025212113)) (node (node (lf 1008911880453079196) (lf 3260687) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 31339772813337) (lf 128657491050586) (lf 31339772813337) (lf 31339772813337)) (lf 129206509478091) (lf 13208364209916567371814)) (node (node (lf 127005338427555) (lf 3277119) (lf 127005338427555) (lf 127005338427555)) (lf 855787295844155546) (lf 5704933395) (lf 130307900334283)))) (node (node (node (node (lf 13423018121) (lf 13429720636300764741676) (lf 13423018121) (lf 13423018121)) (node (lf 89464347826477860678565896) (lf 3211601) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115557187765) (lf 14966907031)) (node (node (lf 12282175639) (lf 141303956185273) (lf 12282175639) (lf 12282175639)) (node (lf 12684992677) (lf 3408255) (lf 12684992677) (lf 12684992677)) (lf 96718788228421268288241712) (lf 123709890928797)) (node (node (lf 12684861589) (lf 70926889394241) (lf 12684861589) (lf 12684861589)) (node (lf 31339638464533) (lf 109963645616186) (lf 31339638464533) (lf 31339638464533)) (lf 56630151028807) (lf 7181492323)) (node (node (lf 15235113123) (lf 3457315) (lf 15235113123) (lf 15235113123)) (node (lf 101717107974297) (lf 136354877866086) (lf 101717107974297) (lf 101717107974297)) (lf 14027432139) (lf 9076870067985174806694))) (node (node (node (lf 13825851550) (lf 69826438324327) (lf 13825851550) (lf 13825851550)) (node (lf 128104984289417) (lf 3490145) (lf 128104984289417) (lf 128104984289417)) (lf 7084401006900703232156) (lf 8120967193)) (node (node (lf 88520954912905) (lf 8255135803) (lf 88520954912905) (lf 88520954912905)) (node (lf 11879702695) (lf 128653061865496) (lf 11879702695) (lf 11879702695)) (lf 141300197728417) (lf 69825498701855)) (node (node (lf 10805829783) (lf 1157563659344150720) (lf 10805829783) (lf 10805829783)) (node (lf 846776247694688404) (lf 126456722931776) (lf 846776247694688404) (lf 846776247694688404)) (lf 40136939708425) (lf 1876069)) (node (node (lf 125905692565667) (lf 3244331) (lf 125905692565667) (lf 125905692565667)) (lf 136902151184537) (lf 7449731147) (lf 136904835915945))) (node (node (node (lf 1220629) (lf 140203773452463) (lf 1220629) (lf 1220629)) (node (lf 129204361732267) (lf 3457387) (lf 129204361732267) (lf 129204361732267)) (lf 34638576148511) (lf 122610245001371)) (node (node (lf 120407194837147) (lf 139104060407996) (lf 120407194837147) (lf 120407194837147)) (node (lf 97318524526761) (lf 1376296) (lf 97318524526761) (lf 97318524526761)) (lf 15235326147) (lf 140202699612367)) (node (node (lf 10625612834976808796184) (lf 3211529) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 105015642841239) (lf 119860995244116) (lf 105015642841239) (lf 105015642841239)) (lf 1044949476249747592) (lf 128108474179749)) (node (node (lf 56628540137507) (lf 3408183) (lf 56628540137507) (lf 56628540137507)) (lf 105016045559987) (lf 1712209) (lf 61030076801099))) (node (node (node (lf 117110136316053) (lf 16510632114) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009387) (lf 3408249) (lf 4094009387) (lf 4094009387)) (lf 105015911309487) (lf 68725987057741)) (node (node (lf 4093878299) (lf 140204310257855) (lf 4093878299) (lf 4093878299)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (lf 117111478853827) (lf 123710025113761)) (node (node (lf 2885984291) (lf 3195157) (lf 2885984291) (lf 2885984291)) (node (lf 66524816023607) (lf 139652607492186) (lf 66524816023607) (lf 66524816023607)) (lf 120410416439491) (lf 128108608643271)) (node (node (lf 1035923583082487970) (lf 3440961) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 35738222026805) (lf 1744981) (lf 131407411962027))))) (node (node (node (node (node (lf 548899) (lf 1071986469458493610) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 3293509) (lf 26940786663461) (lf 26940786663461)) (lf 68723570860077) (lf 6241820741)) (node (node (lf 954862087519248530) (lf 17114783975) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094009381) (lf 3187075) (lf 4094009381) (lf 4094009381)) (lf 140200551833775) (lf 123709890978005)) (node (node (lf 4093878293) (lf 1153061708313116862) (lf 4093878293) (lf 4093878293)) (node (lf 12148170915) (lf 116560447045686) (lf 12148170915) (lf 12148170915)) (lf 117111747322053) (lf 1153045214564942032)) (node (node (lf 6644097059) (lf 3227927) (lf 6644097059) (lf 6644097059)) (node (lf 35737953542169) (lf 136354475212896) (lf 35737953542169) (lf 35737953542169)) (lf 1053955576194228418) (lf 135805324288167))) (node (node (node (lf 1417373) (lf 139104127639757) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 3424597) (lf 101716705222823) (lf 101716705222823)) (lf 103916399665309) (lf 16510402710)) (node (node (lf 1253401) (lf 1153058410315186360) (lf 1253401) (lf 1253401)) (node (lf 3288719403) (lf 92369177608216) (lf 3288719403) (lf 3288719403)) (lf 106115691421857) (lf 9298167940976811344076)) (node (node (lf 2214846491) (lf 141304358969569) (lf 2214846491) (lf 2214846491)) (node (lf 11363464596172608667668) (lf 126456320278586) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13490512067) (lf 106993846205060452603936802)) (node (node (lf 55528894275619) (lf 3211559) (lf 55528894275619) (lf 55528894275619)) (node (lf 101717107875993) (lf 138554169589866) (lf 101717107875993) (lf 101717107875993)) (lf 14832771277) (lf 66527500755017))) (node (node (node (lf 5570207763) (lf 69826438291535) (lf 5570207763) (lf 5570207763)) (node (lf 8560118005452542083208) (lf 3391845) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9298023808193998979228) (lf 51133398278171)) (node (node (lf 828750302635278484) (lf 14020102025499227422780) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16040452267) (lf 98967321215016) (lf 16040452267) (lf 16040452267)) (lf 9445602264933595480224) (lf 123710025195727)) (node (node (lf 14966579355) (lf 3227907) (lf 14966579355) (lf 14966579355)) (node (lf 11437260579666835947558) (lf 139650862661696) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 128106595147973) (lf 13134550210374361710628)) (node (node (lf 125906229502117) (lf 3211569) (lf 125906229502117) (lf 125906229502117)) (lf 9150418326558640242840) (lf 14027448523) (lf 136904835670185))) (node (node (node (lf 46732801187861) (lf 1144045712428351662) (lf 46732801187861) (lf 46732801187861)) (node (lf 129204361715875) (lf 3285391) (lf 129204361715875) (lf 129204361715875)) (lf 69823216672799) (lf 120960977551514)) (node (node (lf 120407194820755) (lf 14093889002893577404510) (lf 120407194820755) (lf 120407194820755)) (node (lf 105564995961004) (lf 102266661453876) (lf 105564995961004) (lf 105564995961004)) (lf 1613893) (lf 1843297)) (node (node (lf 123708011454623) (lf 3244301) (lf 123708011454623) (lf 123708011454623)) (node (lf 9076653869361651925142) (lf 1736788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 58829979623499) (lf 1062975421309026468)) (node (node (lf 96218610196643) (lf 3359035) (lf 96218610196643) (lf 96218610196643)) (lf 105015911276715) (lf 123709085573321) (lf 109411845445267746617638954)))) (node (node (node (node (lf 1597603) (lf 68726792478821) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 3342663) (lf 26940786647049) (lf 26940786647049)) (lf 68723839311925) (lf 121510330671253)) (node (node (lf 30238650343447) (lf 16577781943) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686315) (lf 3416479) (lf 11879686315) (lf 11879686315)) (lf 9371810785588751548574) (lf 121510733455565)) (node (node (lf 10805813403) (lf 70927023841377) (lf 10805813403) (lf 10805813403)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (lf 954875284611965122) (lf 1153045214564843680)) (node (node (lf 11476967587) (lf 3195163) (lf 11476967587) (lf 11476967587)) (node (lf 66524279119897) (lf 128658162139236) (lf 66524279119897) (lf 66524279119897)) (lf 5167996997) (lf 135805726941351))) (node (node (node (lf 385055) (lf 1135037413930598604) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 3440987) (lf 128104447402121) (lf 128104447402121)) (lf 106115557138605) (lf 8120967253)) (node (node (lf 84626873552489231146975240) (lf 8389615707) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3154468903) (lf 105563317338136) (lf 3154468903) (lf 3154468903)) (lf 141300197744817) (lf 9298154428528259072156)) (node (node (lf 2080595991) (lf 141304224751809) (lf 2080595991) (lf 2080595991)) (node (lf 99517816152213) (lf 138550948364346) (lf 99517816152213) (lf 99517816152213)) (lf 15503794375) (lf 15369789603)) (node (node (lf 55528894341157) (lf 3375401) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288703129) (lf 2080894) (lf 106115288703129) (lf 106115288703129)) (lf 15906611405) (lf 66527500738601))) (node (node (node (lf 10134659219) (lf 13503584176538181550126) (lf 10134659219) (lf 10134659219)) (node (lf 58827831877675) (lf 3359079) (lf 58827831877675) (lf 58827831877675)) (lf 69823350956091) (lf 104576584825608357357961242)) (node (node (lf 1269787) (lf 141304224653533) (lf 1269787) (lf 1269787)) (node (lf 8781505959783715651750) (lf 109962437656616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5033730115) (lf 17114603743)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11437260579116744491030) (lf 125357748158536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 128106595147913) (lf 128108474425541)) (node (node (lf 1026919682631049378) (lf 3309875) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 34638710399019) (lf 13893198023) (lf 1117020816129196200))) (node (node (node (lf 99516071190675) (lf 811091) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053937981860438178) (lf 3359091) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691405471) (lf 53332555817037)) (node (node (lf 981871590655615122) (lf 14093884496544365527102) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3691421747) (lf 119858847760436) (lf 3691421747) (lf 3691421747)) (lf 55530505183301) (lf 6510321745)) (node (node (lf 123708011454617) (lf 3162383) (lf 123708011454617) (lf 123708011454617)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (lf 12175328513094859710530) (lf 61029942616103)) (node (node (lf 127005338443943) (lf 3178813) (lf 127005338443943) (lf 127005338443943)) (lf 7010609527555859234970) (lf 123159329734856) (lf 131407546245347)))) (node (node (node (node (lf 145140366901257) (lf 68726792478765) (lf 145140366901257) (lf 145140366901257)) (node (lf 89464347826477860678582308) (lf 3457357) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 68723570810909) (lf 120960574849172)) (node (node (lf 10268893331) (lf 141303956300009) (lf 10268893331) (lf 10268893331)) (node (lf 11879686309) (lf 3539325) (lf 11879686309) (lf 11879686309)) (lf 1581121) (lf 139103053766813)) (node (node (lf 10805813397) (lf 70927023611969) (lf 10805813397) (lf 10805813397)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (lf 1026937276964864197) (lf 7181475939)) (node (node (lf 12013854883) (lf 3178785) (lf 12013854883) (lf 12013854883)) (node (lf 66524279021593) (lf 139653278580836) (lf 66524279021593) (lf 66524279021593)) (lf 7315497029) (lf 8781695141208057757862))) (node (node (node (lf 1433759) (lf 9298226494919463764140) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 3318163) (lf 128105521160357) (lf 128105521160357)) (lf 139101174472861) (lf 8120868889)) (node (node (lf 88520954929289) (lf 8523833403) (lf 88520954929289) (lf 88520954929289)) (node (lf 7449468967) (lf 123155503644696) (lf 7449468967) (lf 7449468967)) (lf 141300197728441) (lf 69825498701915)) (node (node (lf 6375596055) (lf 1157564759124410560) (lf 6375596055) (lf 6375596055)) (node (lf 846777897163571364) (lf 119859653066816) (lf 846777897163571364) (lf 846777897163571364)) (lf 15503843527) (lf 15772442819)) (node (node (lf 99517145063587) (lf 3522857) (lf 99517145063587) (lf 99517145063587)) (lf 136901614280857) (lf 6376005711) (lf 128108608659657))) (node (node (node (lf 12013723795) (lf 140203773485263) (lf 12013723795) (lf 12013723795)) (node (lf 10994736881380318609451) (lf 3539303) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 69823350956079) (lf 122610379350219)) (node (node (lf 10404224882845128286226) (lf 140754468831452) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737416605737) (lf 125355600674856) (lf 35737416605737) (lf 35737416605737)) (lf 6644392003) (lf 14967070927)) (node (node (lf 35736342732825) (lf 3547567) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015777091735) (lf 136352864600136) (lf 105015777091735) (lf 105015777091735)) (lf 936859236700815496) (lf 125909316706469)) (node (node (lf 56627600613411) (lf 3473717) (lf 56627600613411) (lf 56627600613411)) (lf 94905178124558541550600218) (lf 16040714439) (lf 61030211084331))) (node (node (node (lf 117110136283283) (lf 2023651) (lf 117110136283283) (lf 117110136283283)) (node (lf 1417261) (lf 3539315) (lf 1417261) (lf 1417261)) (lf 140200686117047) (lf 68725718605901)) (node (node (lf 1286173) (lf 141304358887647) (lf 1286173) (lf 1286173)) (node (lf 3959873587) (lf 128654940913716) (lf 3959873587) (lf 3959873587)) (lf 11953940561512800755778) (lf 141302345490653)) (node (node (lf 1008911880453079192) (lf 3293455) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 66524279136309) (lf 1785946) (lf 66524279136309) (lf 66524279136309)) (lf 120410282221763) (lf 13208337187768711561254)) (node (node (lf 127005875298467) (lf 3350935) (lf 127005875298467) (lf 127005875298467)) (lf 846779546229620890) (lf 6107586627) (lf 130307900334251)))) (node (node (node (node (lf 13423149193) (lf 13429788191944845393964) (lf 13423149193) (lf 13423149193)) (node (lf 97318121824421) (lf 3162451) (lf 97318121824421) (lf 97318121824421)) (lf 106115557187757) (lf 16577716375)) (node (node (lf 10671546515) (lf 140754200477928) (lf 10671546515) (lf 10671546515)) (node (lf 15906218149) (lf 3441023) (lf 15906218149) (lf 15906218149)) (lf 96718788228421268288241696) (lf 139103322218701)) (node (node (lf 14832345237) (lf 70926620958785) (lf 14832345237) (lf 14832345237)) (node (lf 11363464596172608782372) (lf 116560715481146) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 56630151012419) (lf 6913024067)) (node (node (lf 8338730055520019054755) (lf 3178789) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 136901614297269) (lf 138553901154406) (lf 136901614297269) (lf 136901614297269)) (lf 13758980293) (lf 1908841))) (node (node (node (lf 1204243) (lf 61030076833871) (lf 1204243) (lf 1204243)) (node (lf 128105521160329) (lf 3514795) (lf 128105521160329) (lf 128105521160329)) (lf 9298023808194401697964) (lf 8120770585)) (node (node (lf 101715631349909) (lf 2072701) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819243183) (lf 1245208) (lf 12819243183) (lf 12819243183)) (lf 141300197695665) (lf 69825364451407)) (node (node (lf 12819112095) (lf 3162371) (lf 12819112095) (lf 12819112095)) (node (lf 846777897163456660) (lf 128655746220096) (lf 846777897163456660) (lf 846777897163456660)) (lf 4899528713) (lf 59930430972003)) (node (node (lf 125906229436579) (lf 3260715) (lf 125906229436579) (lf 125906229436579)) (lf 136901614182553) (lf 6375989319) (lf 128108608430249))) (node (node (node (lf 29138736029715) (lf 1144045712696983758) (lf 29138736029715) (lf 29138736029715)) (node (lf 102815948431523) (lf 3195245) (lf 102815948431523) (lf 102815948431523)) (lf 69823216705591) (lf 122060556427466)) (node (node (lf 102814874558611) (lf 1153060608667254972) (lf 102814874558611) (lf 102814874558611)) (node (lf 106114751783085) (lf 136350717116456) (lf 106114751783085) (lf 106114751783085)) (lf 13624729795) (lf 140202699612319)) (node (node (lf 10625756950164884652056) (lf 3227913) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 100617327796375) (lf 123159530176596) (lf 100617327796375) (lf 100617327796375)) (lf 1044949476249731208) (lf 130307497435301)) (node (node (lf 56628540203047) (lf 3424567) (lf 56628540203047) (lf 56628540203047)) (lf 105016045559979) (lf 53331750412365) (lf 61030076801067))) (node (node (node (lf 117110136348821) (lf 17114800375) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315234859) (lf 3424633) (lf 7315234859) (lf 7315234859)) (lf 105015911309471) (lf 68725987057693)) (node (node (lf 6241361947) (lf 140203773386943) (lf 6241361947) (lf 6241361947)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (lf 125907571876035) (lf 141302345490593)) (node (node (lf 3422855203) (lf 3227925) (lf 3422855203) (lf 3422855203)) (node (lf 31339772715033) (lf 125359358771296) (lf 31339772715033) (lf 31339772715033)) (lf 129206509461699) (lf 128108608643239)) (node (node (lf 1035927981128999074) (lf 3522881) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 68723839311931) (lf 5704933397) (lf 131407411765419))))) (node (node (node (node (node (lf 141841429446674) (lf 1062978719843958954) (lf 141841429446674) (lf 141841429446674)) (node (lf 31338833174565) (lf 3342661) (lf 31338833174565) (lf 31338833174565)) (lf 68723570860061) (lf 6241820693)) (node (node (lf 954862087519273109) (lf 2089207) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7315234853) (lf 3219847) (lf 7315234853) (lf 7315234853)) (lf 140200551833759) (lf 123709890977997)) (node (node (lf 6241361941) (lf 1148553160883421374) (lf 6241361941) (lf 6241361941)) (node (lf 12148170899) (lf 119858981978166) (lf 12148170899) (lf 12148170899)) (lf 125907840344261) (lf 1013431976714698912)) (node (node (lf 6644129827) (lf 3277079) (lf 6644129827) (lf 6644129827)) (node (lf 66524816023605) (lf 138553498501216) (lf 66524816023605) (lf 66524816023605)) (lf 1053962173398221003) (lf 128108608413863))) (node (node (node (lf 1679517) (lf 139104127639725) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 3178841) (lf 128104984289447) (lf 128104984289447)) (lf 139100906021045) (lf 135254830006422)) (node (node (lf 18143619768341) (lf 140754200363192) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288719399) (lf 98966247473176) (lf 3288719399) (lf 3288719399)) (lf 141300197744829) (lf 8265136760400524181660)) (node (node (lf 2214846487) (lf 141304358969537) (lf 2214846487) (lf 2214846487)) (node (lf 101716973740197) (lf 128655343566906) (lf 101716973740197) (lf 101716973740197)) (lf 127007083520195) (lf 15504023779)) (node (node (lf 29140078370853) (lf 3227943) (lf 29140078370853) (lf 29140078370853)) (node (lf 136901614297257) (lf 139653681234026) (lf 136901614297257) (lf 136901614297257)) (lf 15906513101) (lf 66527500754985))) (node (node (node (lf 1812127763) (lf 69826438291503) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123400) (lf 3424613) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1564735) (lf 51133398212635)) (node (node (lf 828746454143238280) (lf 114852675792889672121417788) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226791) (lf 100066832859176) (lf 12819226791) (lf 12819226791)) (lf 9445602264933327044768) (lf 140202833862875)) (node (node (lf 12819095703) (lf 3260675) (lf 12819095703) (lf 12819095703)) (node (lf 11437260579666835947542) (lf 116561655005256) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 110514274869385) (lf 13134568224772871192612)) (node (node (lf 810742502202319010) (lf 3244337) (lf 810742502202319010) (lf 810742502202319010)) (lf 9150449853405433495704) (lf 14027448519) (lf 1117020816129425608))) (node (node (node (lf 10182836931263069331474) (lf 1007715) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 129205167055019) (lf 3309935) (lf 129205167055019) (lf 129205167055019)) (lf 96111964126363120197550110) (lf 122060489179290)) (node (node (lf 120409073901723) (lf 14093889002893577404478) (lf 120409073901723) (lf 120409073901723)) (node (lf 105564995961000) (lf 105565196386356) (lf 105564995961000) (lf 105564995961000)) (lf 55530236715075) (lf 6510338141)) (node (node (lf 106113677893785) (lf 3260685) (lf 106113677893785) (lf 106113677893785)) (node (lf 9076626847213796245654) (lf 136353669906516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 58829979639883) (lf 1062977070777794724)) (node (node (lf 100616656707747) (lf 3391803) (lf 100616656707747) (lf 100616656707747)) (lf 105015911276699) (lf 123709085556937) (lf 109412288176133265261412394)))) (node (node (node (node (lf 13020446866) (lf 59930565189709) (lf 13020446866) (lf 13020446866)) (node (lf 57727649128485) (lf 3162443) (lf 57727649128485) (lf 57727649128485)) (lf 68723839311917) (lf 14765695172)) (node (node (lf 1252017190694215698) (lf 2023607) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11611234469) (lf 3441021) (lf 11611234469) (lf 11611234469)) (lf 9371810785588751483038) (lf 139103053766869)) (node (node (lf 10537361557) (lf 70927023841345) (lf 10537361557) (lf 10537361557)) (node (lf 12550824099) (lf 128655075131446) (lf 12550824099) (lf 12550824099)) (lf 1026932878649893058) (lf 1153045214430625952)) (node (node (lf 12013838499) (lf 3244315) (lf 12013838499) (lf 12013838499)) (node (lf 35737953443865) (lf 1867876) (lf 35737953443865) (lf 35737953443865)) (lf 6241755211) (lf 131407143297191))) (node (node (node (lf 647199) (lf 1135037413930598572) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 3490139) (lf 97318121808009) (lf 97318121808009)) (lf 106115557138589) (lf 6510256153)) (node (node (lf 88520954929301) (lf 8389615675) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228243499) (lf 109961363914776) (lf 4228243499) (lf 4228243499)) (lf 141300197744801) (lf 9298167940976408625308)) (node (node (lf 4228112411) (lf 141304224555201) (lf 4228112411) (lf 4228112411)) (node (lf 103916265447573) (lf 139650460008506) (lf 103916265447573) (lf 103916265447573)) (lf 13893165251) (lf 15772475619)) (node (node (lf 10773132750418941878306) (lf 3408169) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 136902151184565) (lf 138555109113976) (lf 136902151184565) (lf 136902151184565)) (lf 8707854109071898132676) (lf 57731139051561))) (node (node (node (lf 10403094675) (lf 140203773485287) (lf 10403094675) (lf 10403094675)) (node (lf 58827831861283) (lf 3408231) (lf 58827831861283) (lf 58827831861283)) (lf 35738356211759) (lf 104576584825608357357895706)) (node (node (lf 50031738724379) (lf 141304224653501) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450033) (lf 116559507521576) (lf 1450033) (lf 1450033)) (lf 5570601027) (lf 15101321375)) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (node (lf 105015777091763) (lf 126457259802696) (lf 105015777091763) (lf 105015777091763)) (lf 128107132035269) (lf 128108474425509)) (node (node (lf 1026919682631073957) (lf 3375413) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 34638710399003) (lf 14966972619) (lf 1117020815994978472))) (node (node (node (lf 117108257235091) (lf 811059) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944579064430763) (lf 3391859) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200686117051) (lf 68725987057755)) (node (node (lf 981886983952629915) (lf 141304358953199) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (lf 55531042054213) (lf 6510321697)) (node (node (lf 864779649745649816) (lf 3211535) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35737953558581) (lf 125358956118106) (lf 35737953558581) (lf 35737953558581)) (lf 113813212455107) (lf 61029808365607)) (node (node (lf 127005875314855) (lf 3195197) (lf 127005875314855) (lf 127005875314855)) (lf 855787295844221098) (lf 6107603027) (lf 131407546245323)))) (node (node (node (node (lf 110512261243017) (lf 68726792429645) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 3490127) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 95507501207548606221221916) (lf 120960574849172)) (node (node (lf 100615985504407) (lf 141303956299961) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685025453) (lf 3359103) (lf 12685025453) (lf 12685025453)) (lf 35738356260913) (lf 123709890928845)) (node (node (lf 12684894365) (lf 70926889590881) (lf 12684894365) (lf 12684894365)) (node (lf 33538661834789) (lf 139650191573046) (lf 33538661834789) (lf 33538661834789)) (lf 1630279) (lf 6778806339)) (node (node (lf 15235080355) (lf 3211553) (lf 15235080355) (lf 15235080355)) (node (lf 106115288719541) (lf 128658296356966) (lf 106115288719541) (lf 106115288719541)) (lf 7315628109) (lf 9076843046387410583718))) (node (node (node (lf 1695903) (lf 1135037413527748780) (lf 1695903) (lf 1695903)) (node (lf 128104447385737) (lf 3342687) (lf 128104447385737) (lf 128104447385737)) (lf 139100905971885) (lf 8120967241)) (node (node (lf 101715631349911) (lf 8255266907) (lf 101715631349911) (lf 101715631349911)) (node (lf 7449600047) (lf 125354526933016) (lf 7449600047) (lf 7449600047)) (lf 106115557105825) (lf 53332690034719)) (node (node (lf 6375858207) (lf 1157564759124213952) (lf 6375858207) (lf 6375858207)) (node (lf 846777897163571348) (lf 123158187999296) (lf 846777897163571348) (lf 846777897163571348)) (lf 1035941177416278210) (lf 15772442787)) (node (node (lf 125905424130211) (lf 3162411) (lf 125905424130211) (lf 125905424130211)) (lf 106115288604825) (lf 7449747535) (lf 128108608659625))) (node (node (node (lf 12013756563) (lf 140203773485231) (lf 12013756563) (lf 12013756563)) (node (lf 96218878664867) (lf 3359083) (lf 96218878664867) (lf 96218878664867)) (lf 69823350956063) (lf 122610379350171)) (node (node (lf 10404368998033204142098) (lf 140754468831420) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1369121227842879528) (lf 126455112319016) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 13356277955) (lf 17114587355)) (node (node (lf 53330676293661) (lf 3383707) (lf 53330676293661) (lf 53330676293661)) (node (lf 135802505339063) (lf 138551887888456) (lf 135802505339063) (lf 135802505339063)) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 56628003282983) (lf 3522869) (lf 56628003282983) (lf 56628003282983)) (lf 94905178115550791936065562) (lf 16040845519) (lf 59930565173323))) (node (node (node (lf 99516339658901) (lf 2023603) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703019) (lf 3252619) (lf 3288703019) (lf 3288703019)) (lf 140200686117039) (lf 68725718605853)) (node (node (lf 2214830107) (lf 141304358887615) (lf 2214830107) (lf 2214830107)) (node (lf 3691405347) (lf 1474612) (lf 3691405347) (lf 3691405347)) (lf 11953940565910847266882) (lf 123710025212065)) (node (node (lf 1335331) (lf 3326223) (lf 1335331) (lf 1335331)) (node (lf 35737953558569) (lf 136354072559706) (lf 35737953558569) (lf 35737953558569)) (lf 129206375243971) (lf 13208364209916567142438)) (node (node (lf 127005875364007) (lf 3375425) (lf 127005875364007) (lf 127005875364007)) (lf 855786745484361882) (lf 6107586579) (lf 130307900137643)))) (node (node (node (node (lf 368669) (lf 139104127639781) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 3227987) (lf 101716168335525) (lf 101716168335525)) (lf 106115557187741) (lf 16510599366)) (node (node (lf 12282159251) (lf 1153058410315186360) (lf 12282159251) (lf 12282159251)) (node (lf 15906349229) (lf 3473791) (lf 15906349229) (lf 15906349229)) (lf 96718788228421268019740704) (lf 139103322218653)) (node (node (lf 14832607389) (lf 141304359002361) (lf 14832607389) (lf 14832607389)) (node (lf 11363464596172608782356) (lf 119859250413626) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1468216364308684866) (lf 6913024035)) (node (node (lf 1351717) (lf 3227941) (lf 1351717) (lf 1351717)) (node (lf 106115288719529) (lf 139653412798566) (lf 106115288719529) (lf 106115288719529)) (lf 14832738507) (lf 66527500755045))) (node (node (node (lf 1543675923) (lf 61030076833839) (lf 1543675923) (lf 1543675923)) (node (lf 6789194545579406164104) (lf 3309923) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9298023808194401697948) (lf 1549304248956157976)) (node (node (lf 101715094446217) (lf 68726792364093) (lf 101715094446217) (lf 101715094446217)) (node (lf 16040468655) (lf 136349643374616) (lf 16040468655) (lf 16040468655)) (lf 7121298999747529801888) (lf 69825364451359)) (node (node (lf 14966595743) (lf 3187075) (lf 14966595743) (lf 14966595743)) (node (lf 1499191) (lf 1572928) (lf 1499191) (lf 1499191)) (lf 4899512329) (lf 59930162520101)) (node (node (lf 99517413531813) (lf 3309867) (lf 99517413531813) (lf 99517413531813)) (lf 7084382990303170461848) (lf 7449731143) (lf 136904835899593))) (node (node (node (lf 46732801122323) (lf 1144045712696983726) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204227498147) (lf 3309933) (lf 129204227498147) (lf 129204227498147)) (lf 69823216705583) (lf 999920078253801626)) (node (node (lf 120407060603027) (lf 2089087) (lf 120407060603027) (lf 120407060603027)) (node (lf 106114751783081) (lf 138549740404776) (lf 106114751783081) (lf 106114751783081)) (lf 15235342531) (lf 17114587343)) (node (node (lf 106113677910173) (lf 3293449) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015642742935) (lf 125358553464916) (lf 105015642742935) (lf 105015642742935)) (lf 1663051) (lf 1062977070778040516)) (node (node (lf 10846928735012546469922) (lf 3473719) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 105016045559963) (lf 1513254010252525640) (lf 58830516477995))) (node (node (node (lf 810733705035423890) (lf 16712130791) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288703013) (lf 3449251) (lf 3288703013) (lf 3288703013)) (lf 140200551866551) (lf 68725718556749)) (node (node (lf 2214830101) (lf 1153061708850118878) (lf 2214830101) (lf 2214830101)) (node (lf 92484965266054652776169490) (lf 102266795671606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 117111747289283) (lf 141302345474257)) (node (node (lf 6644080675) (lf 3277077) (lf 6644080675) (lf 6644080675)) (node (lf 66524279136297) (lf 126458870415456) (lf 66524279136297) (lf 66524279136297)) (lf 129207314800843) (lf 135805726957799)) (node (node (lf 1035927981531660455) (lf 3547567) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 33539064504365) (lf 51132995625029) (lf 129207851638955))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x111c1f7493f927e2ff26dac40d123223126d9c063063d36c6019884912ea28d4533424d849a093c326864b019e034c2b4856517e936be65a8742941f2a14507443f89b21674289443d887e009421e4dad87f213226d5c055014536a60f78246997f10d465f4da78b4e168c3af4da583e61e5a6d1c39f06c536766ce8da18d3a20a446a4d9d99d636726cfc16b0d3e1c226cec8d511ae1a7c65f4d9b989e160a6ccc8ff120611e463448358b5a00ac34f88349b2f16a42864d958b52144a6c5cd8b171d36466c68829105636426c9c7270ec5364660b802b1b1f10d446c4d8d91aa235c2198c169b172d4c3d78ada9b1304ec0a384c4982f1a5460b4d8788ea240a6c2c3b702da03226b2c431066d27466b289d09abb112424e49d793ae35744494d8389fa1d8a6c0c8b31ac135fe17082489afb07941224d7b83160cd26bcc6cb0a52189a6bbc1d10f3535d634c85090c2d35ce14d802a9ae3114c4734d6f876a22826b6c36d114135ae4608d6999622a226b3c75f119a183a6b2ca8d135d358e54c8a429ac3114c47449f3949a290a233c03308ce25cc53289f293df2a1c4f74d5f886e235a4f6c72910f516d62da89ec9abb25545414d5b85be12fa4bbc30308360cd24a6c033129a25da6acc40307a5355e43c88029aab03a43334d53910222826a8c4d70a6d353e42288e49a9b0bb41904d4b873a228a6a4c42711b5351e07483f69a8b1b5c3114d43884223626a0c43111b126d64aa89b49a7f0e8c68f49b194fe26c269ec8e91a7732c45214d3982960b1c2474d379a5e231269ac431066934ce284875e9a63222423a8ccc9a5f2f544e94d2d8e261dc2695c7130ee933ee2348cfa9a530c2423f83f09a4f29144d74d258dbe348e42c88fe9a4314b43c84d1f911e228268ec2c70075346e1ce88a09a3334544fc49ed8b6e239220cc9ed0831345e1d788a09a2b2a344e84d138d86188a522ca8d1489344644086229a1f14b4313477990761de2686c6971a1714143074a7d93b22a644fb495192a229f24c5ca85131534263e28cb69a0f052c2484d0591d217044734d038066035c4b7898d950e2632680c30908420fc267fccb311d133f621383f099f70c241b24cf98a1600aa67bc88306020e741b24cf587fa23124d9c9d5042e254e4a989b299e721cc4e78a9914d933c636a857f0ccd33be361866099db13fc3074ceb905600aa665c887199533a63dd8ce78772227a672c8c519c729ec670ca8d1515337e4408cdd9262227254bccb1139d26b610b89ad152d336e367862299b30ebc44f4cd797da273a66ac46f17c9253e4a78a4e99a72444668c6b511d1333e3588622999b0c041cb836499971b343114cc98db218a2663c42711ad33162c0866699871a143304cc192aa275a65fc433005532f653d8a8d13a20c8265dc30107320d9a65cc92d1141288e5468a22996f0ecc4514cb594922752659ca7919632a6454b4caf949a29e2656c6d70c5132ae33788c49953146c3b849a794ee269a653c3a3113d32961e889e592ae2792651c92311a932861d188a0993f145c3124c9d903e235a64dc52d0f2d282e53b8a0a99331c6c4394c978a2e1dc264ac9290d9a1c32620cc4113a1324e1808883073a0d9a648c923191f10c446b4c8d9116322e2968624991326444deca651379321e177840306393216485889299070bb41b881d906421dd4640c9cf149b2a645264c7f8b5200aa63ec4ef0e8931ee389874298f3047c355859f0b5a201a63bc87d124a228263ac0750c2131ce216802a98e322dc2f78872989f167c6274c6f85da2a5c54e895712a2273c4fb89dd063e1274053834698db0a941284c6b8ec61d842d5850c98d3175462c4c6790b6175401d4c6584d22022631c1e90f761e5a630c87f10f5317e48588e698bb1c5440687e098b72a2452bca9914ad3166165803a98af103448788c298ab16843324c53842a29344d6ca991359314632e8c4f8b422352626c3e10cc1312e12c83f29893120c623c48100753116396887a98872914620ca8d14f530fe1a28773187b277c529ca6b14a530ee0ed81dd17b32f640034c39833e1d9261bc88709061b844834c35823e0fc2619c3f11863052c3304c2f801e30b60748660985711b41f84a4992a62922614c1d90689309e2d68800984b235c477887a98471b74610c6db0075307e4428c1d8e5e21ea60dc941000d30663b2875f0f82071a5f9c007035a2fca60bc693005530562158bea982710ac608c4290055303e1878c0d8622003a605c80310120a7c604c5a10055301e2bc802a980b215c42a803a980725bc600c02317ff250c4b14bfd927a001a5fdc7350b02201a5fcc73517ef1cdc0074bf5800e2fce011893d150a25825f8c34517df29e45f6ca9913b128664b68a8514312fae413882500552fa62bf8be78db619725f2c30308360fc25f1c87910ee2f325f0c45d11cd2f7e20688c297bb14b430f45238a462f6e2bd84e297b300cc4a08a8712dd2f5e4b7803297ab25445474bd389b613644004bd186f62cfa5e7c09b0c492f360f7879697971e2c1b54bc980ea184a5e3c1b506712f1603d8612977b2ef45dd4bbf870e2c025decbbd177e070c5e1cb0117830e445634bbf977a0dfc1bd81c315952ef61b6833517772ee4580838715c52ee61ba837b15cd2ede5d48b8f0f3e2e625dac10f0055) (ReplayFast.packedGroup 6 0x1c7c00381b1127a2a144ce4f85851a0b927c1c3091dcd3e060ac838509393dfe08f86af1efb00a42224f7b8afe19727bcc57f100d3dde2f085549eeb1b5432e4f738a6a1e6a64cc16d0e1d29be5468a6f19313dc62bf88009edf15fc397885110013db62bf85d89ed7135c3cb4a5b94d6296a687c88b1a1d3da611085569ecf005c0654f65877222927b1c5d70baa18a2674c87f19d134864458d209ec31fdc3324f5f863a274e53f89d29ebb222c43d4a59951a29627adc10d09853d1e43e890092df18f45a3496391523d2c420803312de2a1c4b18f47102a204c0114f5989fa138a7abc5070ecd2a2e5458a7a9eab05141f84f5384c20fba4b6c96d00653d46149826c9e9f221c36689029e9b18dc5ae4f4b8cfa3d2620a88c49e8f230c4608415082619ec0114f45856e0ad41a24f4388ca3d0635d88e89e7f018420a831e9e7b041c18f4969804628d44b44f3b823a1c1a79cc66f16b53cde1dc88a69e6b21f444f4e899d120d22799c8a911853cc6361861e928325040034a05946a28125ffc02317fe2712797c4d30a3d355e6ab83ee940729dc5014f2d85520a9c1a24f2b84ce0fba794c05b063d28065438a009e4f108446b4f25809e043c0424f23831a0732790c19503260fba78fc01701913c76456866f11813c6e1fc8a8b951a2a2c4614f19851e0fba78bc1d106913c5637e84be9e27076c38f87729e2320ec4724a198bbe28640194f0f84d20fba786c5250c493c2e35888e4914b22044524f0986060fba783c5a70aa93c164408f038f8a228a780c88111453bfe27e875e9dfb070c4bb4e73862239ca77dc5250c3d3be636b89069def04e408681709deb005c6c24ef38f82227a778c3f9118522963e288a49ddf1b2c30f4eed8afa138a775c5070ebd20be1fb83ef0222302a416c82d005220ba774c7430e921c5c2794ee783de0d8a772c2f508ba0f4a771cbe111ce3b862268b009dbf07d41b54edd804e00944184edb8d1e236476cc6610cba0a7c76bc111189e00aa246c1470917052c3114369891a00d4245436186d221dc1b04de18e6622346f04ed598820c72769c6a30d4200aa768c69d0d3e00aa767c23504661572766c4b5094e0d8a765c027005210ea764c14b091d3b1e3cf8893195e1dd2762c339066a046c0404ec388e6025c1b24ec1964e0ff459e4ebf86ee0bd422483449d7b29bc4394c3f8e3630fa75dc1b70ec13ae63158b309d6f051c3114eb589462282638c2ef05da2bfa539c4ef18e21d045248a729d67121c37089029d5b06ac7568d629d63002c0068e6a9d5f1c4c38a8b969a4f349c10b496d950a25b2756ccb506393aae26c858493e71dc44f987409d530dec1a34ea7920e23fc237893a94c72a145314ea585de0c72751cc3d06893a8648f887d11fd3a7e455880d11813a7645488c09d3707443ba4a2594fe289274cc30910f53a5e5ea8742948f29fc523498994fe262274ac92711413a4e3ff86669d1f0bb472d836f1d1d382e38987a31c153a4638d883b1c013a3e5478e8d93ba0d1a745c075066d278e4ff89e29d1302243144e878016014c6ed4e859162239a741c7ff07ed3a060e1823e9cff015c0754e7d9116002c29980a30c5139ee180887a9cf320e44014e77876e12fa73ac86b11cd39ce02983f09ce3222c5ee4e6f99662392736ce5911d139ae189887a9cd3145c30f4e679bf6239260ec88b1839399667188929cc7114c6e24e61888e0d8a72fc30313d939763d987929cb710344624e599966224a72bc8870c3d3956183887a9ca71c9c0e187b70ec5394622688e69c9f221c47f4e4d870a392e1fd82ef063d392638a87429c8f1edc3af497192e200ca722c8e91c8737f41a34e419246361a51dca3d147538fe02d86129c7b002c0748dda9c77221c43d4c5b98b61f8a71cc58117f60fac3334e37910e188a71ac3f9118938ce4578403118933d64578cf49c6311fc4804e2f83b20d226e4c7131b9138b646281ab1c572a54660831c9c5321944004e2786060fc2712c07b0195388e6b488c49c43230470fcd6911c9387604d83a90191386e30685549c330bb418e4e1786120fba6f5c5171bd5383e02d8e0e9c2b111c41c89009c2701d419d4e11878201ec1e34e0f89ca184a706cdf510f5358e0d58c7a93b3358c4ec4e0b83561d123fdc7fb07ed3826440889c9c0f202c3a04e058a5a1ee42ad4e0380c60c82700c1d90ee5253e0ec88730ee6253c5374dff868a37f654e89dd94fe27726fdca9d14a329fc5284c7d83560c7465a8c7c92af21cc5368957139e290c19086090e8937e604d83a1019137de04d80c89beb002400587389be7137c26d85569be30c04393887a9bdf06ac1924ded8a2e155268dc8831a3537ae41c87709bd30e9c6d44de78766227a6f2cc430e85378e0fa879a9bc307d43cb4ddf8d1223626eec5850cb9376e2c2866699a311346684cad910e32b26ecc73910f527f6551849d12ab25544fe4dd790761dc26eac2f5068d2f565ea8a469ba70e7418083349ba320ec3b94dcf8cd218526e6c449068d372e455880d118537260ec8774983717c42f98bf492832a1c4a04943928613ac60d4c03980600ca6e3c28504fe12826e2c2ed068d370e458883b1ae13706030831e9b7f0fec24e4dbd870e0bbc1fd831c9b771ef43c84db98d6219824b0c961004536de277874097fb)) (q (ReplayFast.packedGroup 6 0x3b4c6cd906320e620ec827871b1ba21dc428b861f0c4a052437185b120e211341fd831f1d4a0f441e9849b02f20a9424e804509a604945ec5071914241d482f90710c7240cc55483bb160141d65658acd204a18e4552507395b22d4482f8639161e0ea455d507196620e8c5814d9b90561ca446b829b05221d9440188070a0617446cd506f8ada283c4b0506d910222841b6889d20d71844307805b0eae0c7c1fc88dca0d323a4472844d208e20ec5cc50678e52207c40088d511ae313c08f86a6a0cb251c4c350638f662e62830c9551545417e7db845d06e207646fe8ffca0bb1ecc43f889ca0b7117461450598776229a82bc3711851329e4418ca6a0ab0c7c1e98f81093a03dc020812501ae01a4829c97d131d414622e8346a09f1c6c41d8a15209b2a6c472504b9f8e41261d18b3ea08f2e848148b3ea08b1c9c3d9887f0f21410e2848b58a083140c271503f8e4e1d7a81ec74317ae203c600503b88c2117c6015039a0522e8a81ac217206a086a81bc069128e25fa81ac2a717fe0b62815c87f205540ce44188a107460ea4556503191060ea4450502f81a62fd2816c97d12c940ae3dc889ca053407435186a117d632fc46b502785de2852812c3bb1141408e43e8902a043402406a501f916a22ec5bd501d91aa236480dc43517d540664c28970a02f0c2c0fd50159f6e404e50a8a9aa023313c27185ab0b522352807c713142940364cb815aa017113453a8a9711d140264c68bd6a00f401c1c883871589401e565838b15cd4016802837f07162b8a802cac506ea2b1a801d0011dc129d61fd8a74a00322d44598b1e9fff22d47704ffd85ea0d127fdc25b10093fe65c2866f16ed3fde36f8ff58dc200ea7f9c5c90ba6156a7f8c00f09be18927f7c44907fa126a7f6c269105d3fae03e842f066d3f367e68ac29fd33fa4563839515513fa61c0837f15493f9e587880d16153f96569863715993f8e0a280ec9fc30e54009821a9fbf2c0c7db8b1a9fbb04fc0b84fdb858a0b240ce4fd983e61e6a7ebcb1316563edc5d84fd58072173c7e9c80914ba09aa7e8c8af11562c9a7e7c5d30b9e138a7e6caab1f6e2aa27dec1590de1374638d8dd09dc33b847de4fcb889a11745804ee191d23edc7704fc39f863f265d3880d17293f1e7db8b109f8b05140754fc3974e3eec5ca4fc19d5e3efe40687409f7b2c646b08afe9f771c543a04fb9974220345c74fb788ba23a27dacb9515c22e7c6e48b169f67175c3718035029221943c086249f631cdc7d7c30510f53eb645788a9165d3eae39a887a9f4f3e9c7d4cfa90c6e18f455a4fa9969618ec5574fa7970a2afc31c8b549f4b14142aa4fa389f615527d0c7310f213e7e182887b03220cd27cec337067a0c140e44f9b9f362b1c1bc8aa49f370e3c1bb8aa89f3303ac3324f9796fa18ec55b4f85801a06642c18808946b3b7c51a8f8511813e567c986ab0c1d3e4e309811d0c1d2a363468a8c9f23027c1b24f859186100c577866f15d93b7e45688af163d3af61718299051a200a756c4d909fe3572543c009060e2a1a6cec02701d535764008a5d106d28fe0c68a3e9a030db41da839d157a2c440ac8d5c98c706ac6434a9996160ea455b4a8d8caa1a4452e802a950f01d4542c339066e0a6c0e44a7f8b0215e432a850f0c1d28d651a8b1f115a230253bc7b9114529d6177838303560c72538cb0314db0c2c186800e94d716042714a658f7e228a52ec80105262022520c159071e128251fc28f038d28f617a844906ee07641a28a7d093528d6590866f163d28be0d48c7a94571e8c7564a29925e3672510c88d1dbd287e2348d00943b21fc63149f585723e12011c9f50045001e4fa8006935727d44d54033946a00ca4a4ca351291257e51a895e930328d44c0496794ca259a4a5ca651295251e5328946939329944e4497394ee25ca4a2ca771289267e53b899e930b29dc4c2497d94ee25f24aeca7712b9285e5438a5c94232a1c50849b9950e26e24bdca8712f525d65428974936f2a144db49a3950a268a4cdca7f133528565468ebc92d72a344b549ff951a28aa4f3ca8d13cd266654c899893d72a64514428b93fe0a2a4e6c9ff13d5170e51e85c2821728f408549c1947a28ba2ccca6b0b310626535818890e729d4439499b94e221ca4ccca6d10e51c965208724932728fc39245f9944217e24baca1d0bf125ce50f85f88b87285c2e14599942a166217fc9cd05fd0a2e4e0828a8313266c0c4496b93320622085c993021500ce4ba803292cf25cc019402392d6008a4b2c9650045252e4b38022800f252c00349499292001a4a3c947000d25164a280069f1f1e743d38adb03861e945a985090ec61cac396800f00ea185443c833b023e1d9c14f8f8d8b5a00aa632c73718c9093645c824c94e71c545394c6f86e631ba63ec7af18f927ce38989f29c1b015c7064ec78e263b1a6e1c9131b851de638d87789f170ef44524ce78f82339a76fc30b1dbd3e0e4468f829dcf22347734ec387423b0a67ec30319f937c64468df09ac71e8c6b14da58e6636926cfc92f1b3d2f8645a8be098c71ccc6314c579152315a62fc8a918bd31764558c5c9f131efc7804f23851e3c8a246c88109193c9e4968f269dfb0ebc4bb4e4187563bf2636c8891c8109de13b8c6c9d5716747554f878f82228a49ec7130e3a) (ReplayFast.packedGroup 6 0xa2c5d19067103e235c46a8807023e0a4416286a704d616a40c687648517135454d89ff1546093439185650ace1f5c4a0893f12c22f5c1ff81a705a20a2a003c4d520161c5438c8941000e265c509815b0de2162c2d9856c8cdb203c3368b74953317c42f9893e8cdb22046b68a990cda2d943178eb9913a22848198eb907762adc55487b320be2ae275cd03520be2c02336caa312aa2a6c4ff89e7153a274c177844d07f60e0c7c083d31d4a0c7c1e8849b019e034c0d081a705a6094c4df89bb130225a4034866d0bde192c4cd84d512892a664408a9905de22744508eb90bde413c317903507762adc3d98ab8a06b2ce43d98b3a9d732d7c59987b307462d8482f8b04953322045518955153a29444ee89d305de11341fd83831f02126c752820f040a37441a2889d1142418c54c4d6d9102402c6b681ab11022a744e98ea507f23ae481a879d11393ae64408713153a274c177832111422d940318eb907762ae4815862b155d3ae63898b3b20563ae281aca9d148e429c3a149b193a626c4752840107fe40d2850cacf214242ae3168adca153026c06250a195a22b3c33585ef21422b2c44088a1077618bc55250a380c62a92850c8810d6a0bbc22683fb11d22a7454d8aa313ba266c4f389ff12aa0f4c1e8864b1f02034c068818709aa2a944a089831142023c1b683a9068e2b1a0c4c1891705420e35880891a2106260c48af69cdb425c50a8b6f8bee2512327c44d072239b20c4cbad0312407c177864f2142428c1c590a917262dbc5c686b520522ce422683fb11d22a7455189d312a2255418e9083112542a61c587ad112629ec68a8a7521521ad45bc8b7320522cd2854c1ab07160bbc3d6889314f6345418e8a79196223a41e790a916f23454190805b13fe1844576866910da1932854c1ab0716345418e83f90f5a3454190805b148a184c2728749214f202c46b50a5903a008c53050a3971e428c17786b10d6a2de45bb8b7311022284688902906da022459a844d14ea0fec4e78d1517da27e41a38f81160e0ea455950a39756407c8059046a143193c1778bad031217ec80f8adf15aa2b4456c86b520522b2c22683fb11d22a7454d8aa313a627744a889e712aa0f4c1e88f81019e034c8508add200e224c3d5879f0f3a2b3456b872f2101428655283fb05de2204450836d0752126c752831f158e09fc79681a500d2094c4de897e8c9f193c56d509f81363232825d005158e224c6598fb68c9f2eb40c48bab0c9e203e35a8b748c9f193c407879d1c122ea2407c64f171e203c54d904aa13b40ac5cc504ba03e402c80f8ba91102412c450480f8c9e2e3c407836d1aa62ea2407c1ab0e2a0bbc576464f85de17ec80f838b0c9e1ad45b7871503561eb44498a7b148a345450a87430e8a0c741908045101e2044267840112ea2582327d01f0c9e42743ce87ad0f4e2e2c7388c8d2102052439887330dc6003c7f98095003142761c582ef112629ec5c78715213306ac576464f8c9e1eb481cc7b11699193e1c582ef0bf6224c53d8a79148a345465888e911ca118422f88410c9e2dbc5a487150356259c4cc87450642011427385f88c9f0e2c4498a7b1a2a27fc522864f0c6e2d32327c38b05de1c540d58743063a202c3e983f9079e2374334864e95db291468a87451c1e0c820c4c1891705134e04d8622831340e435884d303121ad45688aed16f22ddc1c58d9b16e642647388b710f4e20ec38d8893150229e45298cb10ee22f8428b8b072137223c30f50998c6e2d220c4d0390d62134c80f8bb115c22ecc5bd8afd1b360e2c35986b7174e41ec7388b9f0f4e224c53d81891501425e39090958bea28520c4ca5305de1c6c50a85f70bea424c3b9883f12e2251412781a10311424e0eb81d517b140e681c8baca11f0fec18f507b8c6e2d6281cd039170539be7378892a073134c5d5901f20722b1457c8d9b15ea41ec57987a710761c6c4728a9d0c7629444a88aa70ee2224c28b90052113223c5e7507ba0f618dc31d8ae9154e41fe2848c8d0a5a184c0588558a0f71ed4834c63715d140e680f907b211241a454e8aa313a629444a8895520fe2b7481c8b41089a0fec84783830936083c7525039a0be2c4c447903910761c6c8488b550f521dc47d38517179d4246284860f211b1a847698cbf1056235a83fd07f0a12183c769882b0ece0a6c46b507f9fca1e9c83f50698ed241a2844d07b0f3a422454e8aa313a629444a88955211a423c1c38892a11f0fec2268add1b360e0c5d1849b1d4a08146e8508da0f6422454e895114a21e7480f908d15ba2d0482f9039162620ec38d888f0ee2145c30f86250292026c3718fa7003217242848554a11b1e74449908b87162b6a844c769203e41a2843cdbd2107083c24d507ba0f6407c841872721022ea4842c63716a5420e1778b9b15ae41a431b838b153a2d3c4e985090c1e184c769805b10560c840cf8766a10339c46468d210bae0524371507d8ec61d7c14e81c6a0f71e7480f907b153a254483e87b5175241fe449838b1fc941f65cd8ad70716224a83dcba90c6e41a43da8b52a0f3026c1b2507787fe41d60d3831c89a72eac2698bad20e72dd4838c6b51705366e40f8d9b20db3b4c46a44d395ee2e0c5d682ef110222841b6889d0f7e1ecc3ce901f20d22a7454d8aa313a629444f3895520da))) (q (q (ReplayFast.packedGroup 6 0xdc41c190ef21ba134c58049bd8562274c1778ea519ae0c7c81981a10bfa26444cd89bd21971f7412950ab80ca0c8a269c88309a5429e35c86bb0d6242ac33c8e33151e274c32084030c5a18bc55f8bd7131a40cc1b890caa0670bbc861831f00be035a645c3cb000e3eb422e844d191640cc5848d3f166d40ce226845d2066439c5635033889a2cfc85386791c662a3c4e9844d08ba0bbc201831f00c643bc86e90331f9543be8198aa89917322c8558ad29917117c22e84610c8243bc5848b850716442c64286350c621e9c4478ab51696322c5bf510b87160bbc2018a7b14f2338468a89e71c66230c6b68ea521860c7c2cb81a100be18044b08965128a26644c589b70e42035c12983d6a1df1174223910b06da0e2c1c48b1321de2afa885c6791c662a3c4e9844d08ba111c1778403063e018c3168b13157e2d041d090ee800f001c57b50038d1e235446c90031db1442643f879aa20f236446b882b182d250e88289990e8a0bec4a151058e321c5c4a04007800e2e0a51bc83b17011b064a68a370d81440e80c8135068d001e0038baaa20318bc56050ff8be217cc4a050fd8e521d8284ec19304d541de4ed8a9b068e23a4667c089199d001e83b8007213a22d45d650fb9b1e2fac6c6509da13a2eb287ccb4521ba2b0a867c3fb219d43de5a28449162d322e04d8c8aa1eb223c878862921e71b5401d50f18a6a00ea877c62b111e026c8718b54a13b4274872c62d1751438e1b2862521c30c2c18690db8a4a003a86bc2ab056a0852268c4d1142940661a38f452032023a865cb13217f223c26950b5a1a6094a84ecadb213a0dc41c1838921c22b6c853c38921ba2af284ecadb217e435c86d909d0d62238c17783cb214e23641fc8ea5139e279487750a79b1e18bc60b86931072432a84ed0b515b63634405909d214e23641fc8ea513aa292480e8fc7194e1e743a187490e2a3abc27787b916a1429e56d8d8d213a234c4748447182e0a648538fc6a13b202c1778a9d148e274c84e50db95b642fc86b82ef21b61ac447190e313d227ec87288d907f243be1e990e9819a1982375c6eb0939439641c83cb0d261a5459f83fb21ca305a86dcadb21ae438c54e90daa1c7274c75283fb167d435e0d590b521ae06ac86d86b121c62e3c4158c171db1438e1e588d711aa3b2c34a843b167e235c46a869507f2238c35888390796438c68a89f921cb3e0486550e391ae235434a83f910720bbc1e5831f00c6432a644c0d71912094a865d0cb1579436e87288e8a1b318bc55650d7835642d486b846121c5435e3208aa312aa2a6c4f38a9d21ae2cfa85fcadb21b61ac485f90d911ce2f8422390e91b1a3b644698c170532130431790ed87760e8c55450eb8f7e227286cca9d13a63a941fd8b3f216a2a744e98ea507f2235c4058a4705de427684e8320a17f2b6c0d590bf17c243a469f90d8a1d3239c2268ee321cf18bc81950bf95b606ac86d86b90d7642d485f4d8f8d2a363a872c44d167d42fe54e89d32186190485f8b3ea1c340cc58050df85a62f5a86dcadb05de239454e8aa3148e274c4aa90df08c2431486d8ea506420fe403188d71016427487050dd8776354a84ed09d21b9436e23088e521b6438e5518955218a2cfa86fc64115b6239454e8a9b13ce2a8c4aa90d713a60bbc86f83f91d4a0c7c0d5806321c3220475c50df8c822b6c4728a9d1536279c551895521ae274c17788d7167e436c190806321be42743ce8d9120b22ada84ec73b0f4642746c550df90162a7452390b521bb18243a450db835642d286ccd911615435e4e990c305de11341fd849b1d4a0c7c1e983d105a60b540d0805f01ae43564c78991137a094c4a290d38be24346390899aa19f018c7c090cd9a320c7a865c8810c46187c04c809501d6199c2e684dd0b0a003c864cbeb218f1cdc12f8802a18b0fec0a9849c9393010406b899113920b5a861c2ef08024306032831ea17f2a8c4aa8a9b13ce2a744e982ef089a0fec1e983d1063e126c02080d7054a402285ec31f01f20f4a85dc63b158142e64c689b904a60f5c02080d6a16f1ca44118764a0ff224c3ce87ad0f4e1ec431d8b93173a2d5c83f8ac0a07b1c54421903ca16b36445c749d783561eb44eb8ea4a16706ac3a450b1a1622a72801c435197e313c2d5866520061852858c9d3215f0c7c856c05b0c2141de00390771755415655189551536279c54e89d305de11341fd9054a0ef41dc5b24d038562340a853c3a309813b6646c8ed911a942865f588d6a0ef0f2c76d50678b9e3aaa827cfcd07a53b6e34788d911aa0a7c76d8fd7023600ac62786652007013c7e24fd78d1e1842003c00715ed16ce04d85b2800f001c5c14fcd939a2a8a003c007175906263178ac2800f062480f90a11942001a6b6c38b19af0bbc83b4ca18c5a2d92509c3210c0721b4301874485a30c3443d40079756407c003880f05a126c626884f48cdb335c53a42d1a03e23a4226844707960b445b38fd7168218bc4478abf01360e842d9c36506c20c2c186800f0c4a188c299852f0dc600d40fd42d1a03e23a422683cb05a22204450862f20663f341dd900285a32204474844d1f6e2ccc6508b0485171d1427689b0800f2a8451d8a9b13fe2a7417783cb0cda2d9c5bb85ef0cd61ad44cd862f0c9a192c38880cf01a603442af80071722) (ReplayFast.packedGroup 6 0x40c485e412d825a011c06b50e396d6410c5d883cb1f5a2a841778403063e318c5ca910b151e2a244ee89e507a6438c0208ac300d240c44bc8b1713160d1c09680d6a217100c17790f9863e016c71990af8cd21842717c9bd030a2dac5708b8905de001c2019043176242bc54789d313ba0c7c631805b172a38bc56190e380b62dac309850921f138be57086132062142458b801d08922d1481283bb10fe031c5cf80891c5d42be5b58ae120862ec42018e33215e27545248b6b21c642f65618669217a43e631c8b58a1c740c458b844921ba2d1285ec60f09ca1cf48158b951c162e7a858c7130f461d12857c669215d410e5b582ef0806275c5ca90b1151e274c18f805b0c6e410c30950b18806275c5ca8b6b1c6619a431b873d16b142be17790ae830b06145c1504985de100c71988c30b2e26944be80fd020e0f4c652c31f13a627a24bec683129628ca0c2c9bd0c82001c1e58fad030a25f4652836d217a23a454d8ce11c6619a4858836d159e401c802838d20922a9285ec36d1f5242c66a98adc9f5340141c686e9154932961778403154232944748a9d1536274c67089e71d4a0c7c71983d307a209e40bd80410cf625944b4894b133e26fc4c881b101ae372c0168252994b2a8417784030d761ae46528a8f1512274c4f28cb1063e0f4c1e888e70082340a4bec3cb1f5a2d944be836d06e20e2c1c183891f5223a454d8ce11c6619a46a990b0a173067401a81fea1632c4c5a08abf209342fc37686d9205b1b54806c47100753ea66a98b130dd22afa4becb650c820bbc2018aa112fa0bbc2018e330cd2329485888e8935726ac550c2ef08062a824beca8f1512274c4f28cb1063e0f4c47480410d76035c4c7897d140e01a2652c6e71c652a867a58a8f1512274c4f290bc943319041778403143223a454e8a9b13a6277467089e7068e38cc1e9812d0cf643e250cc64105de26ac670888120ed28267a58d2f1e7d281e35c86bb05de100c4d58a8f1512274c4f28cb1063e0f4c1e888e700ba340a4d5c6b90d760bbc2018e33118619ec4d28c0112d22f5c52f89ab11ce2a7454d89d313ce43e41e949ab85de100c42182b107a2206c4f489d318c526961778ca48fbf40b4034418588ba11340c28ac715961f7c4afcd3f15b91f7e22e8ac7089a111c3ebc63b15962a941d08fe5111e026c8714185937a0f2c0038fad030a0db46a9800707963eb44de818507120e2c1b6845d088e2d9c5898abf0dd21f5c5448cb111ca1f7c4af49938e521d924afc6ed16251f7e41c90bf111e026c312836510f20c2c1868a8d001e2e8c299883b17351f5e5b3845d16262afc2238e330cd21bb2390c1a706451bb6447809b06ca1894185830d0c1e135c00746e98d6242fa0c2c5b5030917764418a648b6b113422e8b1111064124450456388be118417784030d72238c4b88bd7128a300485c856310261c843f04599960a134c558418588060bbc0c28a8f13a60c7c02d8c63152628ec5448cb112a2113422f845d08c219042cc84f7990a13dc3d380210cfa03fc31b85dd0de216d450c45dd8c761ac458890bf1f5239c455c45c38a121d9a2cccb6716262d045c886130a1200747d383a10a43026c06344f788062a3c4e98ea50342318c177831f19ae2a4c51d8a8919622794548845f08c213dc33d86e721f230044b088e507ae2f5c4db884104a513de31d844d08be118427b8c01132e2f5c0ad86b90b6a1bc227bc63b089a117c23082ef080613dc47285210bba210437890b9201914864b38bd712fe42e403480450082266c3ee83d689ef18dc31d845f08c20bbc20186b90dd2259c4a68bd712fe281c85c80691026000c022804109ee266c1eb87df0b31061622f846105de100c7198f4b118619a433d818513a625447528cd7063e318c0d08c0112d2252c02d8a0912fe1b9c37685c30c7601a40018045133614845eb45c38c222d9a290cc850c6e1e9c290899312c61f5c47285c3154106160c2863b17511cf6284860e8e4b3a9466b854183422fd2109c5030c1d061654e89e91c6619ec20188c31e96117c230864105de150437388e512c606141eb827d12d226fc52f82531036061c6798c62830b2394226845f08ba1184177840321f227544e7895313321cf40d388190506061406b8001000626946a789930e4a257c4d581e3042526960198971132625743b78212830b263c4c8895d134e259c6a78213030a078a39ecc0112d2252c4d289c517ae297c4c88d4f01ae0b6440d800103561cf40f18214a1f30bbc66b831f129601044c880d68a832a744f48e330cf6100c4618f4b08be118417786e711ca258c2a083d704fa25a44a589bf04a617e600080050bf1150622f845d08c2012c06b898f132225744d3897312ce252c0028d4f034e335c14181e313aa254c109c2150426150400a49bd937a2eb2645c38b07060e2487c8bb0937b001c1e58fad191626f45c150ef85de2a3c54489d3133627941e983d1030e1f74129801f034e035c02f8322a1cf0bbc20190a71a0a2a7454d89d319c2279c8618cd71c660f4c33f903313162582853c2ef0806259c4b68991214e38cc461867f0d022584652ccd704fa32944e750a785de2a3c54489d313ca40cc1e949bd85de100c33c8e331512279465883d307a2239c47482b10d621aec853862f15b62a3c3208403137a)) (q (ReplayFast.packedGroup 6 0x274c45a82ef16ca2cfc22683fb0706431424d831f1d4a0f4c1e88cd705a601040d090d52065430e32088b505de2d9459f8abd089a0fec1c188e911ce3414358888109a62c4483b8d1513ce430c681505587122d9459f844d214d203e82a880f1755432643f8a76901f17ec27b8007125a43244078a9d15362a8c4e9895513ce22d41778b75167e11341fd8383093a126c18f8ea507a60f4466b815705a601040d0806912f226dc49f909704a5203e003880f09ed334645a8b7519a22cfa890c44d11d1432600384f7125a203c551895522862cfa64bc711192d41fe2e385ea901f448445a880f11d141565d5907f0c8213dc2fd88b5000e24b4864905511cd432600384f7125a19042fd88b5079620e482a868f11d21ac432e86610c22183c2ce84d9223a01e40378bb501d600dc00790c91d55415682a8b3ea25f3f143325125819a36e2390c2ef07fe1c8283fc00720fe13da890c44d125a2cfa83fc44d20fd433e2e68584a0ff2cfc4968baaa097449432e44f7800e13dc45e893289ef13dc5c14fa98eca2d2651f880689ef433c5d48b49153a254427b907f15bd13de5a48a9d20961ad435889d305de0f2c27b8fa922422b4227bcb49227a13da825d04b175119c6338912ea28711348a0c3fb1f01412e82584f715b544fe2e986e2a25326044e544f796922a744a8838b112618dc3d38b990f5a1e745c784f716a5421e1fd9086a0972d2454e895120962b7c5d7907f871641fa825cb4920962ea282ac8b507064152825c68f153a277445a82ef079618ec89e8aa522522b1c802904b08ba0d1c0448fe50e7a32345db51298d1e184403780790c1e42fc36a888f0136189426b9128a27b2a744a8868f0716224c31b87ad0c1e2d4c2848b8e96932d245c1513b801e44e618591378e6e21ea89ac66122674474308513186163112897c0cf0c99163e326858f0ca52d265d48007169224ca896c14500b140f6420903ca25744743325125828a19925a4c00722222d24892863b116a23a42238fb7157a2c4489585b3074224e2895c8b51f6e2c441e5868f0c6e183c3088b5309f601e403786d5111e44a60078fc50616199443d87371d55449e0fb879aa24b22d45a488e90c764462891c1f106c54476087804f00fd2d265d4863b0d62444431b8b4915be2b045ab838b217e39c458a8b9d08ba416e3d381d911262fbc7fe4b498c6e1ad435882ef07962d245688fa9154a3f9489090bf1ce2273c6608ac715ae2fb4541845d17c20d143b6889296931ac41c5905b11261e9c88c911d169239c45b8511d85de0f2c89089cf17da447282dc6b105de0f2c53d8a791a2a2fb48908ab3169242fc7388b0720b62dc2890c68f0c1e1844330865d00b6043c02780eb09b2167418f803707f2161488fcbeb11b5442e177910aa07b06ac3d6903ca23b44545a98ffd1ce2446e0ec8b98a233117488a5117960242fc5565115957a444e85f8b10a223433c5c1510f8f6a3482681c2ef063e0f4c1e8805f0262340a886c81f11b5442e2008f3ca1cb165c60050e39372094a867d0e516c942f640f87649b830bbc2008dc0a14f0bbc8674cc9911a026c1b2836114420c340fb800f21ea14cc664506f8496200a828c47108e6174c01d427d880a230c13e83d09fbf118422f8bd69e7320645174d1f85ea41424dec44d0fad257e31d8aa6800f001c57b47d787fa056424e44d585ea41da003c007175906163df8e08800f06141e580071f5a13541b687d715a62b443ed844708ba2b1c4af8d1f15b9257e1b6838d0b662a923ebc4d5030a001c1b8838b07121f5c4de83cb1f5a1f6c4af8b76937b2c245c2903115691f5e26a836d1aa61f5a4afcb0720622aca3ebc4d506da0dc41c58389030a111c5898abf0b67223c2d945b58cf23ce226ac185000e0f2c7d684d515a62b443ed844708ba11345638acb12be1f5c56944d5970606141e580071f5a13543ed8b7489ef1c9c84044d58b6a113422e844709aa0bbc20188bd079613dc33786b51c662a3c54489d312a232c418f8c6300b626f45c88fdf014a3e9c821c5090c253f7e5a08b13157e0e8430886130b521424355801d14e3046406549bd990a18ec31b87a7137a184c28485031f4e3f7c5988a7119170e8459ac09b111e0d924decab716162d3484f8b8a89ef117c22e84610bf60bbc2018b77137a2a3c5448a9313a625446588a3b09ee0c7a4dec44d166a117458384471c6619a431d8ab307421bb226ac2ef080613543ed8b5b0cf238cc54489e519620f4447388e91a0a0ac435d90a68fb719bc35a8e330b1735a447444d5937a2d94226845f08c20bbc20186791c662a3c5448a9313a627ac6588a3b1d4a430c66b831f18c606840318c8b0d6a17bc472864b133616ec3ed84d520de162c378815b1d7325b44ca4e2f87523e22645c06300be19e47198a8913ca2a4452d844d08ba2c1c2b188831d7126f620189bd16b62d9c33786b513ae38cc5af8a8f151225446588c8511ca18dc3ce87a710722d1c5b087271a4126f622f846105de100c33c8e330c5a2a3c5448b7713a627ac65886b50bde3a9418f88e50c96266c0d0805f0b7613545ec4185830a2b8464589bd030a2dac5708b890c820bbc003840307963eb47178aa120862ec487189d5139e33045248bed13ca2a541e983d11c66230c13e867b129626440968347162e) (q (ReplayFast.packedGroup 6 0x43743ce8abd11420e2400983a31f8e2c4454e905f148e2e643d98b8f03561c54145501d926222d48158b9920be34fc58846038c062b6a6cfd01d0d3e367a89ec6cf21df1b2c01d46038c0644f430190ef1355452e0d58216a2932d443188b6299d720a46755147822a1c3a877cba917562d4c1c587b1112629ec68a90ef21f22e3c1c582ef03560c8402d910f228b18c45b2510f8d32184287cc6b121f143be5d4838b16a61ec44498a791962007445a8fb71622189c843c63d1579189e0b68df88c0726ac3018bab0c4e37065d49123116a2cfc226864f11d22a7455189d3210d180e4d586031b81367e80e90a1138b10cc76849598d3223624a1c96d12b20052301c6b1116a2ea45d5838b1b3e180c53d88930f5a28a45c746038716125429c82ef148a34546b690ef16ca43e45c781ab0f5a0c8444980630c06017c5408a791286254c4ad89c5002a086e10d8217054e0b6287ccd9f145143be34c91170c1e39c45c784e51c162e626e0d0ef1b8226aa848c6890d861c226e0c8b517522eac1c58dc111d22a744ee895111261e743d387ad17322e3c3939091157a14b4445879703a23ff484f8b10a12318d488b8b649b83111c22e8b111b822af40b683a1098610cc65f8ed10bce1c3a6e0c8b5212234546e05091871629ec54d889311ca1e9c3d6883917322e3c81ec727221d37061c588b5148a37044728a9d12a2224c3d68635171e42445b24dc18716370466b8461092a40f4823c63516c940f688b9047207a2e3a877c9ab21f243bc89ed13d224622d41778ba9167e2d4c22683fb0f62224c53d8a791a2a279c6588cd71b7a0c7c1e983d11a0a239c0d08131008203e4158803312ce2f5c4a089bf1322094c84b80d6a27b22d45d48b3f16a61ec432750f9935643e487786271269448e1c583831681445e34c873c8c4f1ac445a82ef0dca2ea459f838b089a0fec88b8abd0c4e224c53d8a79150634544f38cb112aa0c7c1e983d11a0a239c24e80ff02620ac427b462797520e2c59f83fb13ae2e3c22686b1116a0bbc3ce87a717321c9c4458d210a5a20e431388e70112026c88cca9d1d1b3a34588511797520e2c59f83fb13ae2e3c1779117112629ec68a831f0ac6016c6ba8b64a22f2ea43d38e711731421e4aa9086a1ff1a1439e50f9916a43e44748a9d1546274c4a88955175624bc5d4838b11260e2c843cba9210e2cfa87cc44d167e43be4978baa8ddf1bbc24e50ed871e26f286fc67d080e2312861c30b22450ad615582b5043142ae04d8360a0c7117c23088b5129a40ec53484051092205446141d58e3e07543b94fdf8c6e2bba75cc60f1a5f1364652c59d0a1d26ae4d58af69543447430a4a199802054c86f4a0782b201a24d5c00717591f6e02d86148b331a3c39e44f79d720572003c0071705093617786690c8618441e9805b1949081e4e9831e82b733844ed400795b6093427b8007040e056c45a87db080626ac35d86b90b3219e47198a891962239c1778a8913ca0f4415883d3151e274c019896717ae26fc4c890ef0be643fc06b81a12155166650389ab0d6222d43ed8b5b0b320dc45508a18935722d44748a9b19c226aa664c7610eca1efc2864a07916a332450388e8941334bc7194a07871222d41778a090fb6281a664c2ef08062a744e9856316c9056e45e815b126d158e1c48db282b7056c2b1845d0d622c442698abc936334bc18f4563916a0bbc1c48a090d6a100c2d98e33151e2a4454489d314b62794643831f19ae158a0adc45d199243b40ad45dd908a2c4455e8b53213e2e620adc9ab152628ec45a8a89196223941778403151e274c22e85b316ca056c0108065064606840d5862b0bba418c7ef45dd944a280487f899b1362182a0adc8b511ca0bbc20189d3089a1174230862b0bba06ac191805f0bfa266c88289971fbe056c2db86f08bbb2c445c785dd16a5418e4228b8f16a643e45324cc988060bbc1c489ab151e274c18f806316c926ae71985b38cf22d92103c24d117a001c103893684230e0c1b89116840f13dc12682070d6a2dd410885b30d6a1ac445a82ef222a22041b889ab14ef338483b45b38d6244622b1c05d0342158a108c8b505de0e2450480a50d6a1ac450388810c3e344422e8b110746027c45191350d2201fc3098545214d081e27b824d040e084445a8abd16ea0eec3ed844708ba16cc58847218cde38ca108c8b505de0e245048b750cde1f6c719845d15122c446588a76840f13dc1268403116a430c6648a9d1536274c5288ce11c663d2c46186690cf60bbc55e83bb0c22016c390831f064625a41b88211040e06ac52f8b11171e206c4418dd120c6228a664c8b51f6e43b466450f990fe220c5864cc9916a239441c88e9088e3edc5888abd110642fc376809b19920d945cc887910762a345d050c3849a100c177838921862a7454d89d319c243e2861c4f72186093286ac7b31e01430e45a8fb711d20bbc1c48a09162229de44183a314ee429e31c8b5294ef29dc5328403116a0bbc5cc8b8f1a9e28ac7ef9055902e2064600480f870a429a126cadb09ee001c407824d175540ce1d48f0099a31ee4690424d925a40cc45a82ef16ca2dd459f8cd10d6a17bc335844d07f62a6c8058a1513ce27fc5c7871107a20934325824b1742157c40f8806a067190482a90c3153a2a6c55189e712aa) (ReplayFast.packedGroup 6 0x248c6cc4101893e040424d51f7924223fa8fac3b71fb947ce0f682df059947c643b846f125247be3638902a3db24bc46c51eb83d611c41b051e9835a102418e51e788c63d1447351e584ce200a8f1c4530689394645a8e50a3c322a472d4de58f5a06ac6f28892a3bf052c0a283f2a3bb051c06051db813205ca8ecc7170e3224fa8ebc24504920aec17251d5877a22828e9cdab23a300dc29b51cf9b5618928b8c8770d9a45c28e6c7170e322fd28e5c9311a2d472606580c7238f04ec0b9507f8ab241fc2ae51c5a36e030a8e1c46f124e240a8e0c4f109d62fd28dfc999151146f60b98139236e19828ddc8511fa546e62e78664a36f04fc0b951b590ee2282724c1ad1c9146ce4118821005546c603d8336a35f0fe419d51ad886e10e40154c7f91ae235421b843918fd35ce46b88d50ec2047c6b951a9885210ac8d451ab93c621ca8d4ced3005616ac46a51a79db61a3c46c88d5085210ac8d2c5ab0055468e3178b6aa3430384332519f85260fd28cec87707e20fdc1488444a33706ac570519987e20a441fb519782721c1a156c2ad030209428cace2707ea0b0c7a8519383861d828c8c40d070606ac8c4518f8e2241243a0518d88220554250518b868e458c228896ca313291c4e98743230f21bc18e5183a29a1a1488e866114fe1992259c69911aa236414f91830056169c382870f0966461609f816ea307046c887518188fe0fba8bfc58d09e545f60e1917b9046208419a833922f3046c0154bf3834a2fca730c1d11cc145de2098819118545d638c82f1142945ce1ce8362a2cb30048b251719b32187a8b7c3ad12ed45b644386df10b2241a8b5c92721b945a64948f4ea2cf050405151658b7a04dc5eb5163868e0acc1a4516183de0e9c122515f80ba0bcc18f515d8c22184c08f8cf8a2b73fac6395159802e1562889c7590eb616ba7e9c8791fa5440e3d68892a1f31a6438250e782da032a871c6bd1a9d434e3198b5493af0e2c4eb50d1911a21ea85ac6250ba63542854c61f20c717546a8504989ca183a80eccb5216139b635e88e499af05b41d080ca988317bc32649a5809a01fa392ca7b1125180e0c38ada849b310418f420982f609e4129417f82fe06c20c3c1871356093410442b192624092126ce6d20c6093480e8403116a0bbc3018a8f1512274c4f28cb1190e0c7c66b83d107a6239c68281a100be04c41588971006625144df90b48c07100c45a82ef1c66230c33f8681134a25a46008a5f0c06206c63189cf13ca32c41e883d311ce341409882b117ad180e45a82ef0c06274c869831f00be1c92301c8b513d22a74301424da03a2d9420188b505de1b941268a8f1512274c4f28cb1190e0c7c66b83d107a6239c68281a100b6010409882b112e200cc4a2914d137e2dd4129864921a109365b28403116a38cc12690489cdb100c45a82ef0dca418c4748a9d153633844f38e33118609f41e883d31cda40761c18371203939b607e859712d2297c4b289d308060bbc6318c87063e206c0d080410fb2251473690d312f9418e22e844d203b2c44321cb3f0c0f24c469f45dd89860aec14b82e28413061c4d582090bb9180e1e887d511cd08265d4838b080622d417786e5203a08244e78cc113ca32c454a83d107a6239c71982b10262190c873904884132ea480e838b0806275c5c786b105de0c7c02d860316ca158c55e91130716100c177831d0412100c1c582ef063e017c2b188b511ce34143038e33151e2774881460787160bbc2018607063d180e1c58602a03b0e2c358845d162240746608a83190a1ec43d38b53173222345ee501d889a2cfc22e8b110716100c177831f00b640745b28563147a2af280ec38b05de100c18f805b08ba275c5c786b1222a184c2848dc18c7a2d4a2eec5dd1b8128f60b68a3c8bbb061c2ee89aa9b672a244f5864a939b273454a47dd81a6033c03445dd916a2ea41c587dd16ca36cc4e78cc119622a5454188e91f6e23947198c850d0219fc3d887a70c6a17748314db38716100c45a82ef190e0c7c2b1805b157a05b451e8b1108ba3edc104ca9d13ba25447fe8209190928f61d090a88fbb0e2c20189d7171e0bbc3ee831f00b6180e30886130cd214247198b53151e1ec430147dd8716330454a8a831c66321433487b10e7a2d4a301c9511909061e0c38ada85170e146d941878c0626ac14590f917562cfc1c183fb089a24ac35888b505de0f2c8ac8b750d7a1afc51e89cf1a2a279465889f907a20f4c473849b0c920ac416a899917ae1f740c390e2947b24ac440889d07060fec1778a751d4a0c7c5c781a120ba40745cc8b650bde158c02f8abd20622c4451e81d905a63ff45eb89db12821c7450a51598d121c2446a88d9022e455e14f843aa1f343e45d551558c22184c34b91538a8a454626b850ea29b1a1430850f9926234fc588837121f22e3c0d58881126234fc588845d116a0bbc45083bb157a45348a7cd1520ed453617783211d4a018c1fc900b92b22d92145c60313560a2c8058baaa0d71a7c46c505f8e121c3c2e485e8a03b1a64835500b925622d417783cb167e11341fd8383201623a45c78a9d1546274c4ee8a5112aa3a9418f849b041e08147fe8b11110640c444e8abd0f66018c5cc8b651ba23b6c6cd8ba08517180c4d58931092a22d45d5901d16a6367c5d08cdf1102))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0e2e6934a8ea31d449815291831a4a428b3c05322cd4f2e2ac85c70ab94f260378058a78f071c3b253c5911221ea9e1c39708ea0d8a9e0c45d1ff94efe00481bd1d8938661b78e18a77b0c3c43d53bb925a23529dcc889061211fc1b153b78602223c04d839b06cd4ed6004807e9367004c4d98e02a7670c04762932300124bba9d8c90d1d394ebe457840324294eb60318373063d4eae1da8f00a7531b5c32e53a788a631bc6b053a58d72353a9d1c07b27430ec419c539f881a38aa9cec6690c1d4e6e20188c2a7330eac19a53978c2201346885395877a3c029c9c88510f54e4618489eca71f06540fc538d924e22729c5c371035642cc65a8ea4a71306340e4538784d2200a9c2c07b06754e0e0f38362a70300240424dd5889237529bfc49d09420aa416b537d88de24029bcc00926f14dee4918d40a6f3062c762537789f6183a9bac2ed069105e638c81790e854dce23a8da2a6e3211c62f82b326b54dbe52287409d37294474d536d801601fa9b5cd3f21ba028a9b4ce2311cd4d9e33c8e9ca6cb3454192536385060a24250536185020b5a9afc39b06694d764418d4aa6b71c4c3b95359860245ca9abc88f10f54d5640687151b961d0c1fc819f06694d4e3378e9ea6a3062c0e4534f8722440a73ac37708a61c4c3d181d90ee6295452989e3153e39d48f1534d910221ea6c0c9150d6a36029a5c4dd0a6d4d26081849ca68f10349a2c2ed063d4d0e4478e989d5b140c756534188224cfe34088c4a67b032c064804d01094cee1d488a2a6730dec1a5501786ca405c1b04d879112361a99bc08919ed4cd60318324a6670e7c7735331837a0cea997c84718bd4cb645783fd11854cae040833aa653103c24d53278b02197267fc8b5089a33fa5e6c7b717994c966598e84a6470ce40268ec4a643137c29b531f8506126a98ec92111b14c6e1b5822b06c94c660a8849ca62f03a41fa5315901a1d0a989c87910ea0e7c1b25311a4961272987c6e30c454c3626d8512a61703a433253099bf6239a983c4db0a1d4c161b88a2aa607136c94c53019e4207e23ccc8750f314bfe03d8610a5fb208428092fb9002175427152f988d24bdc0878be4a5ef0e5c19b52f587fa2bfa6d7c7b7106d1ebe3d781ab1b5e29d2979c4271e1149ce4429272994b2f4c65252f195fe2cbc7488b26a5df0d9c9268364a5db04746cb800b01014bae1348806a5c30ce419a811b25c14ba618192e7866a4b96211842500554b8e182872d06720cd43b08763023616ac970c29f00554b7e3dd8cb6a5bb21dc1f883f7023e0a4401552db87660ed400c52d981c2048296bc2cb092600dc43152d58e5a1d92969c5ad023e00aa5b7c5f516dd4b4618191b0a59f043407552cd8852235a810c6530c9604bc07e9020a5972fac21c88d8a59318543ae833aa58f291c4e991870e894b160f68792a5871b84960c47912054afe491885b08ee240295ec92719d14aee44091caa5731cac396800ea56f39c464692b58292028a375c6eb0dce2312375ca9512aa1baa959c30525630c1c00752af91ce341492a82ab17ad4ab69558b4312262eca955c90b12322d12954c3070e5e21dc182800f06020c0c7e985a109b213743cd81f91ca620da953d23f05ee2512952c02314c2206a951c73f230d35de22e8be1068a20e46bb52a180ea01f407651b9a372198294fc2ed06de0d1294ec11b00fd4a6e08f811307e54a662d5850ea52f16842c252958b3a160a949c11101d5386e08e8e1b0d4d4a46147826aa51f10c408c88d8a51b04640b8528b822603b276ac37505da3b544494e8187563a02944c72f110a1e6a943c33706760ecc0e452858e5e4a0e445879aa503248446a4bf3881a232a517c4f109d62fca0d1cc7b145e068a93fc1d721ae1dca6cfc92f1b3d068e0d18bf4a4fb0e7c2348f82a4f706941788320a4f30e7c1b0527781420d9293ac47522d128265048c86a3cb1cbc42991e4a4e7213c480527192562272204c409035a0c92937c6d90c4549b616a81a9042949ae1fd82ef145549a635f88e8a4cf02841b5522ba45607ea932c92f1bbd48ae164922aa4c724cc261526190763a1292fc4e70e2e1d1292ec457180545863dd9160a4b7197492cc5d71001495e42a86db120d4956094812b11d1494e15e82e4a4a30e8404d8cfaa49f026c689524d858e07ea925cce113f149260b684bea48f22bc461524591562312921c1650e0d0a9e15982a6a483060c0bc831c854f0a9c24d50bd8e5242f291fc2f90be6285291ec03f17e948ee213833aa47322ac53752378ce622b446251afa35e127283ac40920e948d624083eea467102418e827f093548c633c88a91b6948be13383f6a45b16f43b8522b8582200a914c2cb0921489e133848107ed4896206845305da0dbc54e8aa32447274c4ee8955063a0d141029221881a243c24d521f84da0fd22a0c1a70a81430620590c09b7f0dbc2248dbea43b1eec451521b91d2341436052198112332a90bc8a1113a1f041df52159362230a909c1f90f35484633488c4a41f21044b6520d8b76194a905c465068e04d44745209902e42cc2c988c0a40f010406a5205858209b2901c465011a0d1a900c33909460cea2b5c4cd0ad527c64a589f1082d47fe21083eea3fb106c1f751fb8e36253a862c2bf05c5112e22590c4a3f322d42308f409b33) (ReplayFast.packedGroup 6 0x127462b8e5b05064abc08190e4aa2b0dd41bf837b15e62b5c59d81c322dd544e1d483a700315446440861eaa1f10a47a9531d8d324c72a86c7c52a170e9c4515509aa122ab41bd8aa8aa130e4c1c08b00aa0f2aec1c98b3ca30b1c3c8c28704aa0b22e445b8b1e8e43246c390550391ae235435091aca47b10341b782ed11ce2a7454d8aa313a627746708955068a0d1c72d8bdf24660c7c92081070b2e48f2a80c88d090a5132a7fc163090e025c0a654fd886221dc19a88d729f7350414e85ad106153e60db87629ccf20ec7338dd0a9ef24b481454f599c2530aa79c1b5066953c653a871319e553be00c8554a9db2544449426584ca00eaa75c699250153a642d8900a9cf07d40f387cca9cb33ac46d54e387ea050c07654e182de1c1aa6fc3ef07ea120c07654dd883e107401554db9826236aa6cc8d911aa10ac67554d78aca300aa6ac3351c220cea62dc7151b96203462d54d388d20d8aa68c8e71a0a36c298fc289263d533e1bb82f703a6478aa66c0ed0056050c21494cb84ba0fbaa64c89319663942a63c3e928d153161b683392009530e3208edf195553060378610a97f52fc56a87a7171552fe3cf87ad15ad52f614489f0a5170fd41f78143251552ee2f885f318752fc63d381d917e2224aa5cc52b0f2952de389879f0e8137de1d28df6a96b1bd435254b38d221a3401554b1867252be0da800ea95b01eca55c1190c2152361cd807b29194c5638a9314a9530a6c0e654a7847e326c00d54a58612221c66586cd013e0284483861f0baa00ec20c82c507ee044407654a3874a41e2a50d1ad11ae527e14e833aa93b24049cd836aa9373b4c41954998b5616b430a54978386464c3b185ab25c152565d68453167d524e2298346a92321d4a30548f8e121c342d285e8a91b46c419c915b29170a6ca44c11f0881521e14f829d06795216925932c9f3b01dc1d68f9ca9072fac40154818056305c2ba865ca6cf24349b353cf911a0d9c3cb93cf0f2551fe2e8947d8cce32b432e927f822650227aacba9122e2e0a4dac919167d1dd63118497809a028a20cc48107de0b14483428182963d52099c37103b21e8c38981ab0e8a290c5258a4d17da26d4660935b0eea0d141a4927f042a0c7419085bf02660a0424b810512da1062a3dc87710f21e5c7d09479859207e2a3bc6970d3600aa953c86b254d51d6186800919260e740268a84a8e71a343325471a8e22ecc4568b7aa8e322a44598b78a8df2eac4548baca7bb221c9ee546d900e2004162826aa8d72004a35880492f725ec4c1546b8e6e51a6161826aa8cf2ca445d8b74a8cb1a4c34a91ad21414b2e96588d4a55b4ab45d75463925a43eaa30c5090e7a1d7c3b18f930b5a517e14e802aa43b21fc90e4e9590fa3a52a2ec1d90f521dd2896c879029244b2a2dc75f0ece15743968017038d51662e684dd0b05515e006857d04d951562bc802b0d16036c330545390fe1eec3c94c9b8f7a326aa28c09f06d5513e0db8fdaa89b216c483540982825022a25c11502dd51260a59444a88f19cc74e544582861982a21c0e107e951061308802a87f1b2ca1ec5290c3d50ee41d8af4a873005c11f543793462672a1ac16d0e19481e328864b0262481aa19c09d001d50c60a38058a85f2a6c5f0542d88ba0bd41a652cf8282014c967542b8bd21c12710c8a91c41368e0f58da2a85307a4122541d89de5072a13c8ab1c3e3a7aa12cd692241508e41d8e74a84332c44f588e911ca192c15b85bb1b61507e0fb83a306c53efe38a8fbea83b1e844f9541b95ca0bd457154198b3e1612a0bc36f1b9950568df88c0a8272c8c0d58ac8a8230dbc1c18ac6a81f051c244540d8cce197408980eaa8170094357540980a603aaa03c903279e23faa02cae715c62a9c572940386f211243eb54018f422d4a9ffd3ff16c14fee38993faa7ff2dfc3178ab8a7fb18bc55e53fb8ee22db63d18ada8b6b16d45ae867316d94fe604a808501954fde5c18b6527eb18ac5a953f384c60fba9f8d3ef0cce197408985a50d5d4fbe2e2859b0bd54fb621f86670cba044c2d486aea7d7026431153e983d60d8a9f3c17302ea045400b80c6a7cb046c22253e3874e0fdc0c981faa7c305249cd53df890a4f629eec6df27b7215447f53d990ae24029ebc2cb10c14f562ac855b0b46144a9e9c9551f014f4640588011f714f3e0a38c68a79b005c124539b859200ea97ec0a10c453fc63ce88a69aef0bd46bb4603862a180a0c3c203030d3f0646f939a800f0c540034f918e6a4bf2724c7d11f81217e4088e4890bb21d47f84799861a3e423cac7990f291aa642e803910bd1a9635280270d514a9e43792a68c07080c301418791be061a9cdc3150c0509f6457827c800f237c0034fc7916a3f1a97ec56f25f937961c58de4a1db245487649bd923626f23ebc91b0fad3ab626d8eac9f0b21e47c24fff87963ffa771c8b51dc5448645a9120a4d70e0c9355075870641d286fc8af21bd08461c48210a28724548a14671917619c284bc8b7212d3f562eb8fd49fc31ec47f04dd78e36375a9a5c8af27353ce63d18f389a4b221c69250e39166438a8f0c90f23c13f663998fd89f6f22d47db4f91911e3e42772c8b51dc94bae39b92eaa513213c944524f911e493a8f5c39f23d545fe266917ea3030c248c050418e56410284ec2c12139)) (q (ReplayFast.packedGroup 6 0x58ce5d08adb171e2ea457b87151bc958c601c80370c3e39c444787c9092206cc17082a0ac5f46e41ef88db029e1394975865d0d8a2eac22396210d621e747dc962eaa2f1ccc0dc9516ac5f2eb45d08b8f28de1c544748d3b0e8158b646d88d5084224e2b15c679170558a633c8b7cac4f0cd419d83b10101545e0ce878510f5089e3168b82829f0c3c36d8227029e21f462286db044e053c43e846f061e00248dc83e907be038432e887b0ae2064498387c52a2d089e113857129b5089e33183df11b5053e187814f0e5a1d6cb1391b90a12142c1f483df01c24e4c3e6819d0056089c1505627829e1d6c39686db08fe0c3c01c96271a4658a43e181ff033a0fa43305629801a14342ce865cac4f1cb418788f310f558961c3962385da2fc20a7c14f07be46e20a7c6db029e348c3e487c70a9e588c38293ecac471b6c18791b90a0a0fa4070865d005617440d988ff054221d4113819cac433d545d5518f97be23045998679166d348e4428d22829f1b6c3ce865d11e611bc49d89090db611fc1878037088e15c42bf85c5087e46e48a683e910f61c1ca258bb500f606440a782a1059e2ea457b8bab1f72463c91ec8ab1741463e38896211492463c59c8b0b247a0e1c24f562195022a444498bdf06ea2c02b0fc303223958764458624ac37038408d83f4ac33202c4604c2784c2309c01580e119e2099c33396178db200ea613c26710ea15e461388010b5a1994b0ac0e70075309e2bc82610daa58546138c06ac2b15e4130826919e21b542ea80e9180e003c2d484e2a8874b94a215613828e05041fb5611858e1242b07c6910c21583601380290885582e0658f870039085e0d58383042d58263cf935b195e224ab03c62d1711581631686c3171141ae0e183ab067928a6497906b1451580e39386250c4658062e99320abff075c41f8772abfb168c2d4870eabf70b7c23884c6abf3130426283a102e148ee181923aabef46e47558664abeb1a3c88388d5103e33ac088811b237219947558614abe70fe463988c525574aac5a0890f176157c627c85570b36138aaf7c02b18e6546aaf6c1b5285157ae2d48c72abd3213c48355e7a56621eaaf2c8790671561639381e92b09578e39387910f361edc0fc55e1813a18a2aefc72f109e3482aeec7270f6e06dc63555db978a01ec30885a91da646b4aecc1bf0679575e72b86230a6a575604c803aaba72f1458255d18f361e5439387ceab9f1c9c3db8792a05f033c817553d8a5a54f2ae6c2c703f1572e7fb8e70ab93025402c55c781260f22ae2c4870da6241aae1c7270f6a5182ae0c14506120fdc140829104d956f65c1866f16e9558eab1958f8dbe56f447c88f51fea1b8436f95c103ee570c43c830b2b1d570e0fb836b2b22186c7ec55c1861a00ec0fb9450ab7b558c36f86e12b7a2404adfc485007556f6ab1885b1fed558eadf95632b7956feab995bf090a121c87855bfaae60c34483878f28a1558eab189072b262884aca8628aac7121424388f72ac643c400787312a5e0d7c3cd55bd9a4a56bc48149cd939a0f4aaddc09b0c423d3c727848718d156e665188d9086a33aaadbc09b07420d82adac4db0c1d56ce4e5937eab6307ac1b555af890a56b6243803aab57184c7c9807eab53026c85f83a52b4f3fdcad2c1eb06c1568e3de852717c5568637a860eab3f1ef4a5c51f78da247daaced4770c22552403f559b85be08faaccc19b1ea154be01d852f2a5d52e642c94b8ab2f121c04b8360ab2b14cc0075593814254daac8d26728a254dcaa3958fab02003aac6c6350c622aba933c48724cd562e206849cab130e9400e80c2ab0f4e6c3cb4bcd8e4e2f32ac2c7b70f2d560e239847121e15606299879aaaff11a41f8557d89c63f3c2c3557b8bd21c3aabccc8d013e551aabbd3cf266555d673885c91f4531662eb814b18b155ce04f8628aae30b84137500d88e64032ab7d5470f3555b64298851007555ae4cf8964aad31b84050878f0c51559e2c0946caacb0c041cc8ee6aac707d4399803b10b23dcaab0c11702dd557e18083991d8555760fb955ba1e218a2aacccf507a643a633490e8a9eb0ff43eb94f513f1555ea25870caaab04740405553807612149cd8906aaa3091c122829505c9553e180839927d15536015954b8a16183aaa4c027022a17a438355478e665516398800e9d8b3b14aa1c081004a0722aa0cce11e3954fe14a82e2aa7b1ef43ca553ba8ee1842a9cc1f7090a0d8aa9bc85910b600eaa9ac339066e2a148898c72aa6724ec47f5531838a4b843b2552f9fee18a2a96c5290c4154ae00e80c6aa5311fc48354558d925152a93c195031e090aa92c305001d548e15d82e2aa4316b44969521098a130408c83bb00560a4c1f983ef1dee04e4188868901d954862d682990056547e94d82b905c5483e421920eaa3b2444003551b80ee0cda761c1ef111a0d9a6bcc301111e4edc04d90791d8635e468e5519912618b41ba838d16fa2c2c9278ab6aa2f00e401b802b01da15fc173882d054131ce2178c72a86f07440ec93b716154696308860f02364692603c6610cba0384603523d85da10341b789fb13a60c7c02d89f919c2255472d866910e618043088b5e854f1034153849b063a48cc10281e1286e06c2872c90f1152114c3b7871d24790a0e206890f115227ec5478a9d2442) (q (ReplayFast.packedGroup 6 0x2352252c035087e053c33296891b3a197435896d5088e13943ce86d72dc611c4b7287b90f8a5ad448496a90e1e12940b580eb0016015c2898029250e4e2c57b56e59fa20b1c165912f088e13943ce956faade2d92b44c04f2d0955be3588bab1f721b0cb54956f1d5e59445d688e9153a291c3a09688aadf587444580532add5b8e21f865d0dae0da421f8665225e223c312805306b6003c26d887a9fa33f4459688b917495b7602991672d0a032ab2fceaf2dba23a454e8a9b148e33845d58fb92cbd5b867dc88c2adbf2f5499656dd96d65b6e5ac862b17115b665b4862d170d5b5e7e18bb29b3b144428a800b1b395b562a785a30a295b465af96898c5a2df2b3dc02700521102897c54509ae14420a7c14f289200ecb3d96cb2d1244bab65c72d0eb65ab2897d67b029e44bca24803b090257dc1ef88db1d56197435880e1061e11ac15e82c3088e1394b6596412da25adc75787850f3a2eac7dc8bad11d22a7454d8a4719c21d0446196d3967210345784fc9972a2bf458b8ae1173e2d147e482ed06e2103451556d1ac82591c3e58505005606e415056cd913622547cf56cbacf644bcafb83df11b6053c755865d0d620384a24803b08f6120423582bd0586111c272879d255a5b2cb5a87c70a0a00ac0d982a0ad9759ec0a7912f289200ec24095f707be236c23592ad0f0a3aac32e86b101c20c3c23d82c3088e1e7439996ad033e5b3428287bd00562eb4a8b8bab11d25b2cb67ca9d12a25962b66d67b029e512401d87332d5a1204afb83df11b63aac32e86b108d60b2c22384e5033e4ab43c2879d0f9e2eb40da8bab11d22bdc9e88a9d1536291c670874918ae2ce2b65cb9117622e8c4748d3b262959ee0a794492cf600eab64cba91756242c5d656c788e20d54b62c93711415b0e5238744ad8318ec56156bf9a7a5af63a48b8ead77594c7d3567bacf65a2639b9694acf700d489780092cf657da897c14f001a44bcb44872d0eb63124b56803b01ce052c3318eab0af209a428688030f6a2192b56c30f058e5a4e131819cad1344bc0a7800d088e13943ce843f0a224bac2a885450cba052c62c803b08d6120423d96ad2d121f14b4996b98d625ad4b5bd63117555ad63c28eaf175a5a9c4748a9d148e1d04b59cfb917555a260a5803b057a12042358d1d2d265a22b58d50911255abe7578a7b14f2291465887452c9e23aab49c8db07be1992b44d2eb1d5e1ac4223879d0f0a4ab4b2887c916ca2eb44748a9d12a2224c316836d047e1b0c0cf969316f9310e5d98b9518865a22b56c88b1fb15aae5ca8ba717621c54b4956a9ac762eaab47ceaf2d1e5a9e56a8b8b171a2c2c93096a59bf63a42b47c745148632c4b46cb9924c22e82b2ac9350e091e163c29654ad132b849a78b44a25f003400496890e9a144c21f8027225e1972b44c14f2d1e153c2a2879d2d121d6c3da87c30f7e5a3475596950076052cb51d69500765a860a38620ad3f3eb445a8b2cad3b2a945f88aa8ad372cac58e863515555a5616582c310055a36223968d0cba1ac40a58c590076347440082c3033a0bac182830b0cca044408688db0dae5a54b4d870f12125a5c4748a9d12a2596456e8b2b030e2be2b4bcae117622bf41c59696ad375884b4cc9ab16562c743168b20ad2f2b845cf8bb117e22c5ab44c00d0a2610fcb4580272d115a567d69655acaa2ecab49c6b10e8a290c65888e92c0b58145b55651aca22ec2b48ca43149232c454088e911262ec2b47c00d0a1a009c2ce968dad125a2e0a581430cc55a260048f98ad0f0c2cb33807d037200aab42c10f01d55a0e3e0967ead03181cb3fcbab2cfb58ecb30c9ab165155c618587cd29ce55c41cf8367003602c4308557186161f34a73839f033a55c411f5649ac922ec4b308bb28cbf0c2c868414f8cbe053c01b8009237259ee0759679821e1842b3bc2ef1ab14e2e5d08b29171e2eac56d8b11101a100c9c55675910a1e6c0ca887aace721ec0ce888903fd197e0a78039006e197c2e685cf1cae426c2495671acd62d92b37c0c701920454042566d8e361dcab35cb29167e2bdc5c1880f157954ce44484752a65197e0a7803700722f9c24986d50cbd59a665f88daaccf31ccb32c397066909be185800d0a1a539c137465f806e0034004888f0cbe03ac013850d2cc7151430f426f833a00a41375661922e2e22b2fc741118258a6b148b5eacbb236c25388d4acb71d147248af503562b62b2cd0051125595e5d18b911f7e2ebab2ac8a911622e92b24d6552c922ebab2ac90b12222e1ab29c3ad23614ab695592acaca32e8c5c88b9b175e498469d8e489887310c7e1564f971a20ec5c5564dac0e2daab25d63d171959264868b84829f1b540a75647876653cab22c3b30669053e0a7865d0b9a5442b21cb93173a2b7c58a8afb02670bb409956418e663182733cbad1732399c5d0563f83fe0672b1ec8b11ccd3abe7578b8d0e362e2ab1dcbad121a2e0ab18cbad2c5f243c59f4785915222ac5d3414f829e0c3c01b962f0e5a1d6cb1891b90a12142c1f483df01c221ec0ce802b0f0a539cb0882a12c730b843e656318daa58c4b175637a5d61aa42ec56318eb61cb41878039001a4d0c43d865d0cc2222c2b883e90a1a06743e181feac5f053c8dc83e907be58bc2e6865b001a15c428780e12c6200aab1acbab1f72) (ReplayFast.packedGroup 6 0x53c2d48515261a3654897843f09ca5d84bbb814b2efa43cabbcd77917555df67e886690f3a5dec3dc8bab2d663f44223976d0d8658eabbdd77b1755162e2c58bacaef70b1c1658669088e1e7436192832c925de67dc976caeef053c21f8d9500165dd62528666aee71c3425488a0aedb3abc4608a8f1512291c65896d70e82593c47357618016129436b8666a88b29ec652cce111822eaa252c113028603aa0a7c14f094a3294a22874d2d2a5d8428194492ee630babb3c77f10c95d8625294450e9a5a54652814f2eda052cbb084fd2ee55d86bb6814b194a1294a22874d2d2a5cf4bb3568ba5ca0ceaa22d68b28923294bb69445094a053cbb084fb2ee759740075761a89234bcbb35445ad16512465284a5029e0b2c23d9695288a5d8443a8d2f0a8a53043089771892e1892bb7cb1115b62cfc9128af6aedb3294252814f2ed74c9c617576986f6224ab45cca5094a053c21f968b26161974a229767aec25d962eb803aaec71ee44325761900a0fa4332544585962f4c0074ca5894a32943a69695029e5114baac14b1faa00eaa22c4a5194a1d34b4a94451ef73dec01d546bae7a5d542864ca5829e1294a3594492ea23294a2490f2aebf4c1ca365751adce1982652c14f094a51ac16596952ea62f4c6528875001e1514ba88610aebb2cac5d88b4115f24484177975b840e2a72baccbad112629ec53c8d15196223a443588b52eaf0c7c572546b887e5a2cba9803b0cba3f542eb930d005251aabaac02928d95d4e1658ffb28d55c86afb96ff81d2003a740cdfb24c112960a784a50eb63a04b7f972121e65c9e61697110cb95bfe01c82c3057a3aac9858665001e0f7c07085012e4d597601d85cf26153a06b7f965d1d015d460268624ae9f2ec4b848892ae775b24b30571398e6384e1838e12a2b70c041cb915b06691f563ea83d09d035c4cb7f84a50eb61d340a7973b1d021f0444096ef2e9e1b0cb3f574fae42124c01c8eab075e5d0c2538d16ae9b5aa45d688e9153a2a6c5288ce1170616ccba5cba5162a2e747488ade8b6716cc4625749ae3a2eb2740d7132e425cec24980391d565bfc252875b088e3a0443b865d0cca1ac4b4492012e8d5ce6b2c9734ae633f44b984e81ae265cec252814f088e5ce43588e812e8f5b247e8879d2e8b2bdc5d688e9153a25445d4889306ea2c42ba0c6b10f3a1edcb9a96590d8629e44d58cb111d22cba740c14f094a5bfcb89973b2e725c8424980391d560b1c16597412e8a0af4163875b0f9a0eac7409743003631cc280800f060e01b490057458eb6151427e800f0c4a0c1c0269200ae870cf4b448664ae831d6c3a687b50f36186caca8d13060e48040368fa6a5e32c949788ac8ae7f2cbc58b82f52d2d5cee44796ff2e4240b4b9d573d8b3a136428657038c465c0c84d573b894a053cb9cc74d2ddd5cde5968bb315be061c57d573596562ec47e08af8ae2712940a7874d110e5c4ab99cc7306755c4e36b96eeadff5c84252874d2e260da424780391d565bfc46d8665022203ac1869356ae5b401c4495727854200aab7fd71306d2223cb9397212e26123c25296ff0f825cb2b98ca7919625cbe4748bacae5b0b1c1b486c32d525b1c6499660adff5cb4b899727029e0da425296ff2e5e2eaab7fc54509fa5bfab97c6c32e42123c01c8eab057a0b1c1b4875b088e1e74b97973101360d9c186866501d65a2408680c4ae634ab400d823f13562bdc58c8b2b070e5cc2b97c6c306d2111c3ce836d06aa5cbc1d28ba92e634ab4b8d89ab15ee224c58c895105055cbe1e487b71aa21892b96d713094a1d3473d8368ae530da436193b72e525cae180932306cd5ca61b483551f4e15143125727ae425c4c24780392e4b3aac32e57138dae5c4ab91c3fd167d5c8601b8eab2d155c7e17783fb07a55c7657b8fc116515c6e4d58b2eae332cf49308b3aae275c4c330865d02863aacb8ac03909115c4e252874d029e2224b77c87b0cc2197402b9710894b053ca2496ef2bee03a4b88865d094a4ea623590f2894b1294b77814f2bee03a4b88865d07ce5124b8993a92452584400784d709f6136cb8a5717907623b2b61d6c315395c56941934d0f8d5c4e23d90f2ae231364007570fad123f5ab86d2ff0c22006c03a807d047e003c0df84ff00555c2e1808338a827504c572543ba8762bcab84cb1706ea2bf2b83c39715095c1644786230c3e00ecb81c09f0a5e003ab80c88f0a8a13ecb7fc6252dfb027c00756fb96524ebc57b56f7adee1842b7cd68922995bdeb4495f6adeb2e9441d8b9cade72cfc48d8b82adbf3ee45d08b29171e2cfcb6f9314ade30ec419b56ef894a57dc0a196e7ad121842252c4a52dcd5ae63dd887f24255a4654d88e89d33220c74c44a5894a10fc0a7844705960b1c235848108f6199432e80e907be003c46d9690977f2efc589836f16812efe5dc8bbead23136c89784e50f3a5a44ab787b90f8a5ae2ab7c7852add5a463ce87850d621b0cb5492832cbd595e3c296912dae23a454e89511126595ab76c89510f5129625296e6add72eb45d4891192222e0ab74c3011ac95b9e21f968b1b3b3dd401d44a5894a36746c684a711b54e2e94988da9b3b10fc33284a50cba36741b4912f27155b960889408adc75b8c45a88b1164d5b8e59788b9174d4e2e44786252812044446d4d9d91f2)))) (q (q (ReplayFast.packedGroup 6 0xd5e344830325ca4ba4bc3887b067612a41ab8935179e0f1a816cd95205a5f4cb4a97672d4615fc40383e90ccd5f560a3803aafa75d1c9a184471752596453c8cb1170618b4b9f57559752596453d8a7919c232c457b8db52e322eb2816c5a90606480497486af18fe12ac49c4f7991fa053a1edc3e507b60a825e7c0bd0e1923f636b902c91f7053c47d874d179e5a5447e97551ef25f442468492afa3220cbd75755801a5d548ad57cb829600ea7bcc14f179e23ec3a696952f961a147bc814b21e55f2e0a788fd179e23ec3a696951b2e1ed4be597678caa20042eb88649ef323f45e788fb0e9a5a540a797cb0a121834a598f792f22124c0a3813d2ece1edcbe7c5370c415d9e00e80c31f4d3de6b4a97671ef25c12be5cd970a8a426cb508492ae8f2424b248d912eed23f65e788fb0e9a053cba3865511fa2002be4c335067a0c1c0404bf186fe2fc2bc1c87b1f624ac2bbac8891cf55d1e5e788fb0e9a5a540a7888710f6456c81694b30c46051c02a8f79001d456e00585812ee940b6bc18d96979f23ec3ad874d029e16a48ad902d09ae140cbe59747179d5dfe4968d90ae8f052c361977f2e8d5dde5d68b83122a2cfaba3c8810f821abc08e811f2cfe39ec19e83af06d12f3ebe588fb205a135c8ad814b029e1d6c3a685a92eee2f3ab57d6af17595ca64898b3e979f456c36197cb11f640b427e84d70d62111cb948bcf2e8d5ca60a788fb205a140c2d4915b0d861abc08f811d02961b5468e97c92f9613f43ad9201067a21dcb9483ab0f995f2647d902d09ae456c3a69730ae831a2c01557318296222c36a8d1d00760b2c3cd502da2b6053c47d874d2f92142430697cb205a1ecc0a588810daa21ec29b862506b636ac1b483bb21ba12bcb05502daf9640b40a797c90d0a1a3cb248fd12966183447d850922b6052c358875b0b5219a4223879d0daa14dc3e68bcf06d2124cbe682e105862ea4b9882a12e9e0fe44748a9b19c223145ab8637170d2f3e4478bcf1f4d40b647d97cb029e5f24342868f2c923f44a59915b02961d6c3a6844711161b5401d82c3057a0a84af3843d205a5d02be5c6d722b55f268ad814b029e23ec3ad874d0b52365c66485450f861b5cbe49777982e5ddc1b484931b2232fc25682c305415f260a586b1088e1e74b6497872e625cd4b9c8893205a401abc3c6c30d5e4acc900515b829e5e1c8ad573f96c65cfc5b557c79c662bdabd0cd1d0f355e4e41c9282aec35b24b9b573fa4c22d82900c11d023e0cea8adc8fb0eb6053c2d4973f0d0a183434797612402456c1b497c72d05456e3ad968322b65e82900c6850d22142490097c92f2214dcbc95791806e5e42be4d0bf1f4d52361cc970aa4031a3c34296a90c1a1d6c2d487b7291a0da4b3097132a4a4802a46c7b70d1e1a1428485a92e761a3c3428301291a3e9abb0c14f2e7e1a4447d85090e9a5aacbe597612f915f36639906aaec35aac0a794b30d1e1a1447d875b0e9a22143d9887b2f9a11dcbb08d23095a129c150819904e55f3649d8489059623fabe4d7c91cad5f2e44497aeaf934c0c71d8e7f0ccd5cfe47d875b0e9a053c2d48d97199215142a787b50f86395cb9f86952f255cfe2d484472d92426c1b497c9023a1abc254973f18e60cd40289524895312a4255870caf935b241b484472f8e5cfeb8e973eaf8f4804bd59524accf0c04b3357c5833a003abe1cb1d16d63f0457557c194f65efe67097bd95ee5eee7198b28af73248c6c85435925250d2bdbcb652f6b18d455e49b5936a2ea2bd9cba9136a2eaabd8c39b2e155ebe536887aaf570c1c9005767806e00d4bd4830b0e6e431cbb3887a9ef3097c01d87371ef15c1e1809706af53051c0a1800f061a0162bcdc40307fa2b9abcac059001d416e5968b15173a2ebc82d8adeaea72c8c67a8b3891f7053c2d4915311f65b1e44386d70c3d23ee47d814f2d8e052c32a86d52ea600eabc2c88f0c495b1e47d814f0b52454c30f909b0c4221d40a39695092523eebd497950296053cbc288fb29661a3c30686850b52454c334844709ca1e7436a88811a3a189401d82cb2d525b1c1b497ab09f61f143dc979b25660ebcbd6cc73066d5eae4409153260e143c941887b001600343e58313077206fc639833caf535e543589785029e23ec3478fd10d0a19a422384e50f3a5924bd3d6b3175623045478a89148e32c447496d6af4b0cf4bd1c1b9001d5e861b4979f926e346abced79d170e24545a1579d921e243459b579b9fa226ac5938b23165a2034bb6579983de1e6abcbd76d17555e560a788fb0b52454c34897852f275e3c84d86211d56051cbc8c03909255e3e310978da812199abc2c6d72f095e2eb598fd12de62304bc4ca8f148e1d045c75785829e5e14bc3c00b09b25dd2bc2c14f0b52143cbc1c5451cad3296b598ca4aec300ecb55c03702863aac33348fb829e16a4272843f225e3654986800b094a5d84333814b11f65dfcb555781925a34fabbfc8810c4a21ec1ad8dab06d25df649690dcad5723ec0a590f30d12305c3ce82cb058e4a0c3e496eb2d555abe59f891317515aae3588b6505960b1c9418eaf057a0b0cb7184472eee0da465f82a1033e06fcb5596af11d22a74523874517225466a8c8af0aeef223c9ab835b0c4923ee006800b11f223ec36d95af11ae39ae8d68e6aaec3) (ReplayFast.packedGroup 6 0x27c5fb581d8cba6034332581b8cc22ed40279819a18e003aa0dd689067531c6638941ab02f0d8c00781f10075605622e8b04b02706ac5635811ac0a2ec2c07d5f71fae60360a29688b017013c7eb5809911a21ec3be836aa9db0db4a76580796562e445d18baf162620347db8d3b1f75595eb2b88932ff629ec5228fbeb00b1b5436c888f0f3200ec861800eb007223cad85801970a2afc3178b66afff2ee45df8ae2affb2c6c31b8b20aff72cb422e8b149f7f3f9c22e8fbeadaf2e545d38bb32dae2f5474f57f98a9e1c12bfbcb2d173a2e9458a883b17c15cfe5ac973f17613efe7df8b229fcf3f9c5854fbf9f7e2c9a7f3cb0f1fce3eeab43d6872feb01d400757f18cba355421f579796462c9ca0987150e895e26591844d16715d96697850f0b521972ba9cb27089a2cf2b28cb2b16261174b2853a98d1e365282dcef709893db63428d949d832cb45d78adf162a2d0c1bf844920b5355632e9751184300dc75548fb8a8a5b1a478cb630c5a2e022c5c8f11c190c66ba988c51d3e3b020a7c79d029e16a447d83191aaa136426d97652d563db43ad85030f661f0474c8c21275200942c5803b09223c9c35786c50cce0f9c9a6576d973220ec5d0458b8cd2111c23597f307f20f7c21486670f0a5adc3588bab0b1623129d4c447182e00ac3c280e1023a1a2c3338f79175a5aa435888e9153a2944ba593a92edd3db647d8d552eca5aac26d84d709b2003418c814f0cd2111c272879d1eda1a1434796b318425aa43c2976d00765e5c74c887f2d7221ec2eb9788aedb1e14b5496b3088e1e7416582c722125e5ab1cc3af066d3db647d8d552eca5aac26d84d709b20c640a785a909ca1454b6a87c50f721e740068c211eda00943548669088e3a64b1c86af2eda5adc235803b2fa71b142ec576d975a1e14b59976d194a293cba556399d323c9c214849111ae5fcc8e896ec9edb111c60b802b01c21a2c08f8667243e5aa435896b49843308443e97d29aab0c6447d814f0b5258e46aa874d0eb61ecc3e08cc929665d145e74d55ac72053c2d4831911f6454c289850f2966153c3dc82611eda2f3c39b8d550caa54426aac80505965d8c2eb8d55001d3db624084831eda00eab1cc31911f658e43a68c0f26995fbe0ec8adaafb343cca88578987ce199aba2c48108de21f417383db10f558e60a785a9063223ec1e5866909ca1e748a985130a1e1a14306868f29661f143dc96b32e8a58e423f846f2c865bccbaa88c115ee22ac5f98b3caeab3abcbc4574586064b947bc8337037222646ec5639ad525acc1e584472eaa1e14bb69642a3a30c0cbec431991f6053c2d4831909b2135cbb296ab23a21d6c27e9639182e1a2421491072fe600ec2f69745127212b415083e90daa199aba2cc2111ee1762b1cc31923a2140c27e875b11f65d94b5584db09b2053c2d4879d2e8a1a2c01597ef2fe258e2bf9c2c3057a0a82b1cc6c30cce0fa41ef83e7054221ec15e888b2c721242bf8c4db26855fbe610866707ce38eaba2c00d088e1abcb10802501c2047408f86671ef2487c3588c210f0a5d1290fc47b0612487a8e8c8fb06325d9426d84d723a213ecbf787c6aecb136c26c88072d2a2f4c1f4866702965d928e8c14f2daa0c6426d84d709b223ecb5591d1182e10a4bf797f30d525fc4235803b0daa1762bf8cc1708521a24bf857f3890200ec36d85d911ee235abf8c93911ad5fbeb9897eaa3a323ec18c96ab029e136c26b8669088e13943ce96b323a25b1c3c296c92f2e5fae445861eafc31d045248a9117563a7c5d051d1a3a230862408c20afa7199cbbdc3e710f55de6585837515e15cfe31b8b88ad970c2486853c984c2201a8e8c14b0f0a1b54bbd803a863323ec0a783190d0a183434794b32e7e5f8449997790e9a1d6c28487b7179e4d0cb6591d108da107417082a107b60fa412e82012fa6132411f928d016a4f2400757d3876e3e9ab65c75b0e9a23ec0a785a900720af4b65800f07b603a402c8e3d0c3a21eabbcc14f06325cfc2d497e111f613943ce91530a1e1ef4be994b3083a1a3c34296490cd2111cbbc8261179e1cdc43c9317001d5f4e34786852c9252cc33484472ef22f3c43a94b32fa60b2c7fd86550c3d5de63c29778aeab11ecbaa57e1863223ecbf588fb2fc2053c236846b0b52143c3e497eda1e639c2bf0c31911f65f84bf5c74d0a125f9c3e657e989225aae0a596aaafcf222cbf2cc0f10f55f8e187800eafc3053c2d488fb06325cfc33486850d1e5924272879d22a6143c3e484471ce25f4c35891e52f4f1e14bd357df972e2b64b118b0ead2f2c5c57e82ed2d2d5f7698186190ccd47469a197d323a21242bedd1670c415f6618781caafaf21e439b9794afa75d54248814702961882baac47d21e6426ab9fc14f06321a3c34288fb08de120c49d96a38dae5b1c6348e4ead3b16a4b45d1532d8d3db636d88551ed940b6b598bab112622ac53d936f17193de6181968a8633053c47d85a909ca1e746ca8d970e9a1d6c2a885450a9e1ed43e18f79205a1a2c0158bcf06314cf612e800e979f5a541308803100e0d5e2bf886486331a24b64868b0cd2111c3c2835726862ea45d590052cb25d5453d8a79144633846588af7118a5cfc5d688e90d6212a418c816d26790c6618c860b0c6a21c45e743198632018c5e7d69d1571)) (q (ReplayFast.packedGroup 6 0x629c30e803b3106196c02c811b00da1104b0382911cf1581e7f48b6530fa581ab72c6612dca1882c57c03730da1b6433058ad8d865fe2bd7c88d2f5d62ae2c5874d14da4d5ab4cd6c90a121f0c2838c732d3162a62bf86c50cb9629ec528265001d6296401939b2f89628e3649242b133006c1e1823e855f0f5c1e982af04a560d606d802aaeb322bcc1a5725b1321b74330814f0b165c940a095e9006e5d64284853719596286a6283d2ae4b1b7401b9724b13f00ec06f9863005562762068b18b133162c3a6975931322fa401d8857313762143085899adee5d627adc1111eb5625ea628b28b12b03ac013810d0a1a153c383585780e25ccac2ad73d3093620c01d57f1898213141db8ef6af7f58847e883f917565d6e2d98b82aeb31b5c443865d2cc65cf2babd56b035d531659f84491621465ec2a8b049fff0e64c0b4fd980763f64007458ba98a4ea42c5803720963aac2bc8d2f11b632fc2a788d51ffe24e436491970cc13ffea6293a90b16412c01b8eab0af25a2a126c24d1125162ea6293a9029e1e742c598572f7e625446d88d52ea2367c1fc89090d621b148a6805b303a046c2bc8d2f005646b42a8829705360a44bf887c92eae60bca41983110ea21e498d8c712eb22cac5d88af91ffe2efcbad575997f25304a8497592ebb61245d6575790724e6c11f836d2eba2eb44498e6f14f621ac45a8d152ead6256c2b94c52752624e21f98918d861972c2bc58b298a4ea4bf887c70a8a615c28288d52ea259a436b8938b0af4ea421f98250cb961562248b32afe3162cc2a98570f9d162ea6293a92fe21b0c2c5588f96221174594588d878e2a122c5d4c527525fc40a7879d311a1f1c2a2980f0a2610fc01380290cca03ac00482710b161aa4b7180cd28123abc35886d52f0a00ec46a88db121224e41fc84b9059a2eb40e8976d1622239454e8a9b14a2279c3b98ee51649162e075858b11a96236a6293a91aaa6234a6293a90a221ef446a88db121224e42189660b11b53149d486d72fe1622e3649852b11319e45bf588787560ce2c34c0eb04ca175c33154c5a98a3db4c3486c92eca19842a79196b0d353143619868b10b620c2bc982f1006096cc11588390020b144035869a98a3db432e9751087d61665918be116155efe7b686c72eca1974330854f087e1c1c09c9750a98b5efc36c94c4ae032cfc8908b28a98b5314c2c98550f8e5efcc348ba912665884b805881996261fe5d6987b96223edc5945877964a3edc586584baffe224abb8d69f11c95c0636a803b0a8a609428286b10aa2053c3ce97710c221a44a5986550cae096cc168ffb100e003cb80883910f2016404a984aaee31b5401d98772ee20094c3d82db04b6200c164987f10ee0144312983300fe02cc0d9823eb0ff61dcc0f80250d62096c4018839059261c4007806f3097612c5d6987dad3e39bac3dc075037e00ec007830530f3096cc39800eaee361dc015807900fa046c03981152ee161de43a873730655dc602d803b001e61dc43b830b2ee161dec0f8c71001e60bc15f8fdb098a067ca8496b114f634541908af6b04b3654289843f004e00a433294091f8a0024c12946cb0eb215c7fd587383ca0672c32cb1115ee0dd418f5819b05e003abdfd4c530b26154c348ba912661f1c9f685050a8a58840a7879d303619a4348860d2966187cbc78621213621d443b857f30ca606401d825b10060b24c38800f012a5efc5d5587183660672c0cc035013a2194c0c57bf807605c416d97bf14f6224cb58836d098d61960df833b06725ccc1fc829107625ac44018a7b14f220e46708cb130ca61be5968ee3176561b601a88653051606e32e857f0c225d44c0d986b806a2192c34d4c530b26154c33c8fb0f8d619646288af1651618e42b825b10056186072800eb0bf1c4c5cc585d85c206640d98195054212d411f585bac122e62c2ac7bd1ede1cbcc2a8d2f0a1e5d94400947310a6051401d55e9910a57a2c2cd4c50f9e1f24c2bc5450e5e3dbc44597eb0db200ecab688030f36096c84e58558e5e3dbc6ca8513087e00a4403904b04ca51b2c29c6630e0e04e4075584390b607b43cd569d920e611432e54c5ad663f44272879d298a5a74b6498430cd216a4b6b91530a1e1ef4bb68ca515362394358909b2fee5d5474e58439aaa610ac28c1bf0669613e49a870b027205ba69dcd3b1f7d61365df8af6b0970db47ee950905be131ac24cfcb1651611e4479650b087144c01391110d8644bcc20c43f2f1d60460e88e66aca32d94b649811044e5942c1fcb050c5a2c22b4ed69d307e545e89796c6a98b053c27287cf0a8a6104a628d550cd21834a598f6d2e761e74b648ba92dae1f24a8b97eb2c3a003c358809f012a610aa8bc3052a2e06e4c044d559aaa57dcc068610b08b1744755580985220ceaa62d6c90f9213943ce8d950a2610fc01380290cba1994c0e904b0d623f14a048e7f001260240e49811300e5314b2b58439fd2595ac20c8fb0f9d60fe6aa95f70c221b74b44583db03a3f5ac1dcb1908a62bfac1cc09d00b160de26284c1075a4a32b24d649135560d620183d6b0671894c18c04d001d60be39b8265100560b639b825f100d60aec0e8610b053036c07298190055571e1b583632b8e003ac13d4090c41609643a8624b04700acc10c073001d607e447978510f6) (q (ReplayFast.packedGroup 6 0x9c49c84b509761994c0e9409018a3e9a21ad725086a162c13788d511b65fdca3595f7301e197475580372e1d51aeb9e9890886b61a47b7858b0f6e5c9413788d511b65fdc484874d28d624e4b348431086610d425a859d0a1651b4c2a89ab00125b9c042952b2d3551ae46d88d5121251ac285975aa8d73dbcb9e850d28d6615401385a30012622ac51ca791962626e7718b28b0d3162cb92826f11aa236cbfb874d30d2142c46a88db197e24e492d98b4b12b448459f57f792121f0c283975ba35a5d22ba9d74b1bf65fdab9ccb27174a2e0459e8ad921da2aeab2ac301111e41e49d9560d86c602cc1b548f191e220ec63acb610c5a2dfa258c8e92ea620ecc42426facaa31d4b92858b029e09bcb7b84b0a1eb188c6cec5d30a6d1baebb68fd114f232c4c4788e6896343d4b64875b2e7a143401386eb096262444998bad17525ce4b06823902e20edc26082df1b395ce6b9e8fd107565ce4ba186b107f261ec54d8ce12eb65b62258d6c90f3a12c45d697390d6261ec54e89511752224cc1dcfe52f7f0dfc5885739ae7a1972258c7cd1116143401480272e7a5b2436186632d125024c4a8e7f0c5200243c3878121e209c41669749067212c419d46eb8b465cf4b648fd10eb61d343ce967b2e121bac5d687b72eda2ea4ab897ff112629e465892259dc660ec47346ebae7a5b247e88ba9175a55c4bb0964915ee1bac5648aff244a2c62ab8d74306da224c53c8cb11dc21ac4331957128355bbe1ba8af6a73331cc9cc5699ad925c72ab8c877060a5bba87ad6c90eb61e743da87c3175a5db45d495712dca5a64bdf90f52e725924c4d57bf8d621b54c3e8eab06da5d0c80256e58a9e151436187070c4205aca048660aae31e74b6487c317522eac49a98ad2ae25ce465986eaaae324d4c5696c90f6a14245d68fd10eb61e7487a86b10daa63147708eab06da2a6cba18ce12f7d43d62a2875b2cc621dc33096e52835197e5f08b1084df595463a97250b161d6c3a6814f111e633432f87cd04de43d41cf8799001e430cab850f58f9a223c49a90f501363e9c8a686c3309f512c384426f8f9a223cb9e850d0b46613c1cf8799001e430c137584f804e1f34447984f21ea026c7d350f594da4c6a32fc74d029e43d404f865f001d43d6c5190f4b09f1b0c927984f0cc56336447879d0f6a598cc02836d3189631ebb68e6eb18b1ac4b648bad2eda61f45d458b7964e3f0457a58b1b0621842c53c053001d628e510888d03ee003c186836ab13732bc97850f7a1ee2cbac4ccb2d164219e458e5885964a113459d565598ea5952b73c1492dcd61b60a08622b03f114c58c5771828218a2b73c1410cc5595601b8eab20953dd630e805898eb162c3a68f750f6a3dbcc5b8c751ede498cc4d803aa4c7214c01d4c758f3a162c3a6875b2e4a31d4bb88f750f6e3dbc0a787b5316e142c2f492632d92595449996e70efe5e0cb3056e7806a60a4c6356559ede17a4c515263ad92498cb9c97612e6a29e465886eb2caa1ac4c5846eb9f5a401c4d58b2115ca2cbc57f8b193162103422986eaa4c74acca6a4f75ae4a5dc463a858b0eb61d340a78f750f9a61a4285925b303e62bcc36893304725b9c3308611022a00ac7ee82e1076e130211cd26304721312c36d8af2dce33bac0fd8af0a6e607c43b92b330da0154312586d862600ec0cc8195305e0afc15098990056615e03c8610b03f629c01d8611310601ccc42802b0ffa0afc1504f758b161d347ba925b8afe496a7bac14f0b161d343ad972518ea5dc43e18f75318a24cc283986d0a8a5b243ce981f0d62615c43b86251b5602540078305305e5c6cb9a9005107261f2c2bc87b0c3a629c01d98830cb60164c65802b30ae01ac08a83c524c5632e12d98c985ba0a82c36c037006a61b443298c79d7a131409f8660b18b1b0cc54981f8b165c94c624f75b03e15fc7ba581fae4a162c28397710f86607cb6498af18ea1d6c3a6966125660cd419d83c700ee01b4015803b04b66292c62c507315e15143ad874d0cc2598c310887700a6629ac61c2653149607eb92893531595dc6c0f9770b18309940ce581f8b161d34bd75771aee25c942c5874d029e61a4285981ea4b315fc92c581f8c2260742bf9303317a1984bc2980506a2607ac5fc44d165162f6c369688b173539c00758ab86020e6419a57718a8a5cee536981eae1324d4361870498eb5c942c5874d0f3a62ac63a97710f6a1edc7b79709316e142c639973ab16f5cf48259854ae133dbcb6498b70a1631cc2f497392e6a29e465898b90cc21ac4b848610b1770a5c22158b99ede044422182911006214cc51803ab16f1434c2a85a331455dc663a97250b161d6c3a6814f316e1f34c34850b18e662e4499981b1f4e1844c5786d5076e01bc08d8537314e110c43b82970c4a02bc263570998e20fe402d811b08860a44401883931765dc4b8458bbb0fa093457e58b9b15262d629b98b4b0d35cf4286946b1002201cc418027001261a401b8864b16f31d4b92858b0a8a5a64c5ac6c32dc931d62c5874d087a31d4c59d2b31eb962c67d68ee11759581e015807d2a7531d621e967b2e4a162c3ad874d2c0e1434959843d2cf662bc63a92932372629ab03c43d2cf65c9449a98ab2d92162c3ad874d0f3a151428487c3315a62bcb728ba925661b54358843d10f6) (ReplayFast.packedGroup 6 0x236c21c91ad0b3a162c46a889b0a221f14b76981d2fee5792778ca9d1536291c67096bd033e3bc419a53bb9a5e60aa543d3bb069a2a1cc445517815e12fa543d5171db602d43e2967f2dee4eec28280b50f8a0d341d78c73150e5e5c30697a529655bde05a87c51db6545cb3f8edb2a2e02d49dd97970cd21834a5996f7126e346c5d598252f9d5bde43b88992dee0a6c19b57cfad522eb4b4f97cf1dc15e5e9dd86112f2e62cac12c6b12cc55e5e9dd80b50c2215144408fb130655e2ec3d98b7153a291cbcb8fbb1f822bc2b47c1f706c5545e9dd914d069a3db4a8b8d2f3039545e1a68f6d2dca3b6c05a87c52a2e62e2a9ad83125dd545e9dd8505016a45340a7807d0056545c1d78c731262472c2608877052a0cd2a8bc0b52776453403a807d069a3db497f854f230a2254c5698b2a7770d3476d80b50a221f149dd967f069a14446ca96e5277602d41a685110f8a63129ddc0b5069a14443dc87c50a26009c897843f1b2a3b6c0a7879d2776545c43a865d0cca60947068fc4aa2f13940148027087e545c9a883af175a5aa42c59535303a0cdaa9ad69f07f238a4b5997532eda230ca92ca8f1512291c5288cb11fce2f849785351875e220c180917326a25952a8bc029004e59ec49b8d1b2d52545c0cf81c9031a201c7578bad2ea65a3cbc58fcb31314eee05a834d0a221ee43e285130052009c21f96d51b2a3b6c0a795252cf64eeca8b8191039154963e283af1262472cbfc8877303a1994a9a80091f894eee6ca843f0a2600a4013967b05d2545c0e4818d03160024403988b30a61aa43629035859a00ea1a6cedb016a1cec3a687c10f7e00741a695250d1e57d446d850b2dda4eec484889b125646b417586113166046c028802b237a003c03f80c90616431c0448af7175a20e45948ee3153a2774588942d282e40d40ec941715950d3605a875b0e9a3b6ca92834d0c1a62f43429682b17b5bdcaf357d19dc62a744ee8d1f16215f3ebe78a9aadef21dc44c8338869b549428580b50f7e1f043d9874d1db6053cb7b98c71aaa5f4492d8611317a19841a698af8d865aa21a6d25b317a1984358805b18e214dc44098af1e621894c1997d90112125c057982f057e0eec41c84bf07f263345ce8adf17662c54bfd81d92d3e23946fe834cb19b31c47d6971b11ca2a744e989ab15922b9457f8371063d631eb7b80b50f82631676d98b9ad6e5d22c5acfc115ed62cec0e95f71d565e0e01b9688adef549405a87b30e9a3b6cbc18e2920965bda714d88324b638a2bc1c0b50e9a5494bc18eab006e5bdabc1c8812f0562b67d8800eaa4b02d43ad874d2a4a3322c37c45d1621549601387bf2e7a365c3a6858b2699545e2c5981d06753b6e05a8edb2a2e1ecc3dc8d2f0a1e61bc2884edb816a247c76d88d511ae16a46ca8c1705361d346645517aa2e549447d98899a5e143cc37c5a9305540765c78adb167e2bdc0d5901d14e961a65ea874082b73afc0ad8cf4b0ab0c041ce970b10f65fde0c88a84aa4b02d4a92887d124e053cbeec6d71205549605a887d0e9a21ec3e0814f04de5494bee866916522eacb928b9915b62cfcbde8a8f13ba3afc5368b10afbb02d443e95170e9a1f0443d95250c222ca45d5805100b60bacbcd8b9915b62cfc0078af707060c2c18f8b11139e2fb475f55259caa5492a8bd517016a1efc43e874d1b2e5cf43ad8cc9004e5e1e2c5887aae4b5bcc5d551efa3de2d82b15cb652c562eaa8f7d889173923f619d8335076a02022c5c665209639fa137c87d124a47ba05ac79d0b161d343ad826f016a1a3c3448d970a8a1ed43e188fd2e8e2ea434496610d121a5460b868f0b5231fc21b893925665c9419a836d075a020402686210daa1b6432a803b31065c4eb7186b1318e581247ec26f016a1a3c47e40b597525e1c2c580b504de1ed46cb86852c4218343db85a90eb61d34bee96612e265494b9957dd8d0a58843db86690f3a62ccbfb57cf99c251aabc3c14f016a5c3e44296c70f023be205ad70f2d9202d2a12d42519e95d6e30f85171bad5c969599732816b02d45d4443599ea35a472840b5ae1e09bc2d486690b161d6c3a6814f0f3a5c946cb87cd0d221834a59868512665d6c17097cd2f0e0fe45d587cd05c21e747d688c5151e2a244ee8951196227944498fa706da131cbe7974f2ffa02d4358987a816b02d431186212fba033421a40b5811202d411f81d1285a2c42be7d5b70f3262e2bc3c23909820edc0b88fdd006e3624be7575baf0e615453d8ce12eb62eaac2ac8931f4e0db4bff809b217e46dc0625787a91a2eb4b4f92b306764e8414896b112a21bac5478a9d100657ccbb0c83930dd5c962d486690eb61e742a285090f865c94bb0978718e66154b318621023a21dc026833501660202bb0d76130d21b0cb305869a1365f06be09658b0ab16a4bc3973310ee598ab92c54f0a8a16a4334879d126a5fdcbc397250c42047402686af010202bc38657f7a00e224c53d8ce12ec25d6e7d688c52f362cbc57291e116315c962a785450b525e1cb318621213621dc90083390d5e0f1c05b870cae1f09bc2c5814f11fa1424b4d4ebf83b23afab4dc8872d8e3be42ea8536aa575e6cc4e8ae4812f025c01d546b965233d459f44359dca2c42137d7250b1609bc46a88db086a51ac2858cbf127151aebfb973d0a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58fe74c963eb14b01fc30854cb97ee02d40a798a52e4e539c18794cab14b419c82598a53079630eb1588c0b14b0c3cc674bf7816a2fdcc528c2d0cba19846038c4d01ce0a6c2bf800f0e6e630ac52cbf7016a053cc6c98a5085610a4015859d30a562965fb814f016a6364c2998a5029e02d4c6c85110b3a196c741843f29ba1844606811b233a21eac52c14f016a636454585110e9a1efcc52973d181a167432d83f713da5374130919d023645725fbc0b5029e3c3c5fb8c2eb1b72194bb187b31a5d635e1f5880697ef053c5fb80b4b18f5b24363962097ef3c3cc298f0f318d2a2e54580b5029e2fdcc6c98db31ae3a0cc2958db829e02d45458bf731b2614c545814f016a2fdcc6398d9a5d6196c30e4e8390f2196c7414f0f861e3c3ac6bd8a50b3a6096c52865b0c3a30341fb826104ce00ac08d800f304a5972c69d6bd318f196c60683f0b14b19941f188068c3b0c3c30e5825829201625fbca8b016a053c616865d0cc2301c2bf8261304a09840738c2d189a0a6c5fb98a4b04b5f8c1f7569383ca0b32816cb95174e5f145d94a8ba05a2a2c48488d52d912a2e05a814f0a226094b4998c7205a2a2c833879d2096634cc6ac6c32c59634e358830f09ca1e145d598cd2dc20fe4c67c3ef04c643cac66ca8f1512291c6588fc330cf5db44724a8b8f920c3c75784e50f3a539c12e83ef07f210a414b841d1752619c43a987103ce6134545586797521f240d987c70aa23abc272879d10f6065c11f836d151540b6b49982530cd2a2eb598bab112640b454548f191e239bab49c0b5318e6094288814f319a5a4cb1688db08521b0ca7356938e9a0c3c3ad98cf0f864cf4a7390672096634c36a9692b1a7079487954e78cba19842ce80e100554cf6b648785061e1e7412e97f707de0744a73841d1752399cb6487852ffe224c5408a7912a2294c658933d2eda239c76d966d31a32c3c2298b3ca67b2e7c57e8ba717664cf4b3658cfad921e143a6830f0eb61e743e68507319e1ac4833866501c200ac12e83ef083a2eb4bb68ba9200e39bac67c30f0cba198475580e1007200acbfb934303fd633605a874d318e0c3c71d58c7ae4202d2c1ed06730a5609605a814f304a3dbc8f2983d061e09a4c62c03b01ce0fdac5ec42911b560f6c12983d016a1cbc0a78c2f316e21dc3bf98531006167421f865b04c200ac308811b07e162de0079899862221eac1ed8250e5e02d40a7983d061e3fb43bf89ecb1171b0c603583db04a02d48f28f6f029e60f4c29859d0cb6622443b83f107ee0a44015811b00760524bca5889981a27b2c29d30b001d60f661780b4b04b02d4afb80e9001e222c39993bcb037174c2eb879ab00b0c3c399969303e600eabfbc25d03395f4e1768b10af9f5db470f56e7881a2cfa9d4c22305994cf65d688e31e330a0c59f4edb9676114c586461d84d20fda288c0b5029e0c0c288861d0b521834a5992e51e323de230ec0b50a221874181861100ea4ea4288861100ea4bfc05a861d267a0c0c0a78edb1a5e143cbb2947311021b5429b96e722ce1892b53cb0b1672114cb5353a9ac82003a99ec3030e9a1d6c285887b11324ba27ffc3030836594a543c50b1ef1187605a8511029e4bfc308807d00ea2a1c30e85051f4d1876181861c950f053c05a85111ffe18445438075267a34bc3e7976520961b1400783030e6606d40f49692a67b184476dc07500fa0c0c76d4fff8c222a1c03a807d06061f1c76dc5050c392a1e03a807d0606142c30ed2e500564cf41f74511816a053c28885a91b2a365c9728e2701d23b6a288c0b5029e2a1c9858d4909ca1e7430e85130a225b54897802700523ffc3e287b92752003c97597cf07f2106cb87ceaf2d665c945c7874114922a44b878baaaf9f0c0c1f7818d11f95c3e6e588cb2e132e0c33c8b62a7534c2c6a4830304de5c2400792eb1d5e1e1435497d30076098c1f783f908362eb417496b72eda2e6416681d10ee62eac5278ce12dc13ffe30e85130052009c8978511016a053c543930b1a920c0c7ff87bd27525c3c499800f20965f3c20d83ef04c60b8c26084c5075a05c2be7c2e92fd61b54be7570f9ffe053cb8757cf86061ccc01d81f304c60b343bf887aaf8b39245ea8dcaaadf00ec0f896929fff187405a8d49225e053c543930b060613943ce87c9001e4bac0da96c70d521974332904b0daa00ec9a6826303ca0b3443a82df1ffe55baa11d37118054ab65b08acf16662d8ca118b0498874ab46218bb0aadf55bcbd2d49516215c2607386c90cc54d36b4981e50075187605a83030e9a4d3430e56e799ee0e74b7398168c3b02d430e874d2fcd5a4eb49803aa75302d40a78a8731214cae181841b22de4caa30ec0b51a921d6c3a6814f150e4c2c181879d1db61f342868e41004e168cb1393a9255a5c24bcb8bad2eda2ea43c2934310f61974332861d0d6246dc1f18e6f06da5424064822d2f895e5e975800ead7b2004c418864a75302d40a78a8726165a6c76dc75b0606141c9728f7907de389c99e8bb4950f0c0c2ce843f25ca1d6c1f78e271ef203a45da825d2e2102d60a784e5016a3b6c1a68a87117a4ea446a88db1212226c495892d2d7a3b2c289850f1aaa1f143dc981b300a2bdc4d596f796462b24592813315fd5af6543834d2752236c8d6859d307a2a1c1a693a9016a) (ReplayFast.packedGroup 6 0x26cb3f8d1b126e0c041d19351004a02045424d3b9fa25ad469d97529de32204272879d0a2a009c2c58ef10f76637cb548fd1175a2eacb2f8d3b9a76619a778d6a9175a00a401388810f3a1f2c0e48ef12cf623f4b8e4ef1ad523f445d68bab2d66507cbc583af1de261eab2ac4d90f3a1d6c3d987c10a025a0cba192f1073a5952978cbad2d523f44ba9987b153a29449788fcb2e465d32ba1c3af18e65d0abc5d6b32f162eb2b0bc6d52c2d4d664419358b19b175c43156df833e5b7ac3ec6c530231b2401d502d8d8640b4c03c6d72d5140b636b902ca3a30c0c43d510196d244045c3502da3a21b0c54584d90cca038435884db17ee08ac0a784e50f3a601c8168881302261f43e287bb319a0c24c6fc3a727d163363c297a52cbd61f635884db110213943ce8bad0f0a3a6443d8303308f5464b1f58118f0a136c3ce87b30f8260f474c8bad060658fc54e8a9b14a23384ba58b8315ee5b9c2d9580789b2412c87951d18dae4742b28d18f001a072c3e584f9224d47463618a8b09b21994070904b0456594487991d12e1b1f149fb51d19102463c26d887b23a2449c27c93f6acaf18ac5c154e9a9d22a3ab28ca8b09b21994070904b0d62136c5fb822b029e40b4879557b8606106c1d7925aaae358fc5d65519ad662a74a74ca47171e4e2e9c58fbb15e940b626d84d709ca1e7428184fb09fe00aca7487bb05b61aa49d483f9205953a612c87cb10fe21ec1f091d10542506e15f82bb22114e2e7dd90b315b1496e1f782b90981463e3ad8501224f5374a8c802a9f8b1b64bec4f4daf3a2ecc5c4891b1689310e472883b24b508ae54584d904561972327d699175908d6949941a84572a2c26c800b046a08ac332904b271508aec63822a84e360447a68b4684732214a74422b8dae2a2c26c8665046a002c7e2810d004e136c5fb8fd120961ac40a784e50f3a08acb598bab047224d4138854f09f61c3c5b286d50076193c3de8bad319a611cb28918f26ce553c577464f9fa2310c5d4862d16422b4c3278b3684e324d43588fd109b6135c006879d0a2a1f1c3e78bad04e21b5401d81ed250620e415f81ed175239bc7d3836d2c3a5c3404d984c84e31b14abd423980163f1408680252526136c26b84e504721f243e796e5126613148629523250508e63ce8271126608e2138c6b10d8a00ec16f84bf06da0e7c1388baca15722348934271acae601a115c00d001613643328fc5004a09c4086802720964a4c26d84d70f3a1d6c27e822b0f6e42ac5d68fd120965c746f89571175142ae332810d004a222cc488933098a4314a91879a84571ac43ce86a90f9a1b5401d85e90456637c5d68ba92eda61f41b697432ffe3e9c0f590aab1bf24d4387422b85be12fc11582cc896312c447258d5ae522eb211ac6d731aa08d2c21c8b117415e6657581ab159d304646d84ff18213c564498a79196222c473788e910763b6a11ad8c70dae08d2478c885308508d654584d909b62fdc33280e1209623c478a8b65046a5e6427c8ba931226042bccc79d09ca638436a803b09b6053c015851504b21ef4621979906065fc697283ee846b0384c7086d50076136c0a7823507c20f8ca6e84f90f9e21ec0f682df0efe0b3211ac0e131c21b5401d814f046a00ac27c87cf05be1b0cbf84235846a0964a8c91d107dd5e6600681cb2d96637a78ac0e131c213ec3e784ff0d622eacb59878509b6135c78a83f929ba230c5d68a8919622394b1f8839111a5e6278ac0e109fe00acc7084fb0f9e1e140a7879d046a2eb45d486b10daa00ec0f6825905b60b341f78839061239bc181984c846b0b84bf886c50076546411a8f1509815fc649997f0b1c31e1435884db00161e743ad85030f6e1404b65802b31c20c0c972833526560db45d68ba91cb258fac70cbad31bf2ea43c286b12cb229e4658963f21e6632620e9518ac7f5e94474551984b26322478ca8b09b2136c5fb866501c2412c358814f09ca1e7447887c709f213ec816802b07f25464181963f07dd54665b28ba91d5e5acc3c29519153a619c5d65519948e25443a0951891e32a2c26c84db17ee1aa43c2866501c2412c358814f0f3a13f428185010f9a1b54015803b05b64ea412c82cd25ca53740f58ba92ffe62444788bacb15f0b0494158499626114c5a058118c5a5d563188b4aa75309649d482a0ac7f09648794bc39786532e1bd837f1595496e59e8d61161d2fde825925b30912a2e0a780b515162fdc48488d5299630b432e94e720465aa4b1f97f92e4e3aac697830f2c82097401c875b31bd58fe05a814f2d6e003c20e8f0ea9971b5c5fb890911aa62ba5fbca8b016a0f2c288814f09ca1e745fb94cb07f26044616865d0cc25c9ca738c4d1d560f8cb208429053600e4c6f9765087e5acc3e286112c7e4a7443a81972c1a590cbaa969d0f0a5b82c6fc74d0f8258fac08d4cb07f22fdc54580b50a22053c35890672616199482583e107c6604479388d5123e225444d96ed001e59040cb86a906c61b5401d82cd059e637cc6ed8dd1741637e5d6976d11ca2a8c4aa8af716225e9459f836f093563764588bacb0231b5cc08583d8e9a21eac08c0b51516532c5fb90670cca0f841fc983d2c820f8c35884e50f3a6044816c785205a5db447298cf95363384b708baab0231e14358879d0e9a1d6c3d998110339)) (q (ReplayFast.packedGroup 6 0x2ea20a7c14f1f7e4cf411585a9069a55ec28a414f869a08ac2d491532d8e4cf41a6843f045616a47df83190d2a053c8a9978e829f4cf41a6843f045616a47df83190cce305cb6a930d22a6053c21493c901ce1f2435485d900760b6c9d44319a67a0d347df814f25ba0c6413793ec86334c0499e822b0b520d3428a92dd0f8a144c006800b2daa4c3421f8fbf0cd2053c272879d27da199c345940901d600dc01a81392d7a07ec38696e31212226c49896d706c25d4cbb69525063155ee4409662a6034cf411585a9069a145496e87c50a265b54986843f22a63efc334814f09ca1e749f686670d16039c01593c90d52176401d9301126255ecb285301ad663abcb5b97e0a5bb0d3411585a922a65b1c11585a9267a0d347df93ed0d1610fc8a9978f045616a499e834d261a10fc7df93ed0d1600ac9e487850cce039cb6a91530cd2053c3ce934317521f24b6486a9194a176453d803b11260b6c9d4842329ba5ffa8c7c8810c5143de7e590f691f72c9c5978b251632370c57f45118c622d5a1a6c511069a13647df822b09ae199c08998268a23144447d8511267a08ac2d4850d09ae5b1a288c75b0e9a4cf47df822b0b52144466484d72a2114463ad874d267a3efc11585a9029e144460b86950d1210a48838939224e4b742a2854f09fa34ec354918f1c7a1f0c27e875b0e9a598c9a1800f10ee4c04bfb52ddae7a14342f693c909ae1aa433385d92c2914467df822b0b52053c288802b01c2047c1f8830f06225c4433347018b02003a288c74d1f7e08ac0a787010a8a153c27e8d3b0d5214448c7c5d90cb24b72288c14f04561d3438084fd1a7614447df85a90cd238f43c287c309fa5b243a6879d2cc64d0c007887717562eb412e976d07de0fe4a6e97fd11891c060a7822b1f7e4cf42d480250d5e5cf428687cd0e9a4f2435492dd01ce1c0400584d7300e19a49a198e28e03135c01285a929ba463c170803b0bb21bfc38084c4b1c71e14b64879d1756637cc718a8f2eda2544ba758e38f0a5b243ce98df151e2a244a88cb12e9e6386bd288e6b1bf2314c23d6e715ed601e3ad8f7925d202040598620affb2a3c544895119625cb4ba7984911cd5fc656781d916095f86bf08b8ea67b4cf47df822b0b525dbc99e822b29663efc0a78503016a4b740748881001e0c3cc1e576fa2a65442b45cf7906060a3cbf8533d845616a499e968b267a053c28485032d354cf611594b31f7e16a40a7933d22a61f1c3e4854f09f602d4bb786a925ba03a432c80e70c3e003c2ec887510ee00ec12e81e530e15dbea598d3b10f21cdcb7f9198a67b08ac34794b31f7e053c3a6875b0a12140c05a85111a764cf4b7f92dc9a774f2432c8d3aae9b2d4431b8b80ae1f2d0c5ce8ba51b862c5296ec6671516466418897109f7f08ac2d492dd2e1e5d0c36b8fbeae871ecc3dc85149f7f08ac2d492dd2e1e3efc0a7974d2ede4c3428a85130f8a5d0abb7d2dd1f7e08ac2d4970f2e9a053c3a6875b0f825d0c664574dad525e9cbbb5743801a242432a86890d161b1437b987d2d6e00acb5e86a92e855c3e7df822b0d1e1a14c034fc58522201a7dfd2dd0456195c32a86b10b52053c272879d11021b0c36b86d50db23efc7e287bf0f8a1ee4986803b2d7a5d34b878c4b182d5c3e334879d0d5e046408f929b2e1e0ae4bc54fc59f7e1b6436a86d70d864b74440822b0cae195435885a9029e1e7428a874d0eb61ecc3e0983d00765af47e28c1718965d36ba68e7b2cc15d36b7192f195b62e6458881d91ccd3f163e087b30f3a1abc08e811f1f8a5a0c73d833d075e4bc27e2c11f02321e145d6879d25360c0c18482b92f16619c54e8a512ede5d2a7dfc22b0cae053ca598fbf09f634ec05a4fbf84561a3ca59860d0d224b7436c86d70d86220432b86550d6216a4334814f09ca1e74bfe91530a1e4c1c7e28625001621ecc41974d0f765b7cc23889b126e62bc49b82dd003a5b7c3c296d71f7e31cc25d80cb2d7f2b6c5d58b8f16522bdc55e81ab071228227dfd6b30d6212fc1508fdd033e026cb5f97fb1d3a2f547df58afa9ba0fcac23c785110222849b5835101460ed4c2396d6ae9b2eb43c286b12e995ff611594b325ba220432b814f307a140c05a8a8b18195c3e5c796b31d5e1d045248a9107960fc418183092e1e590c57b840d1d3e2cf2bd3c92d1b195e2e262889b097d5d36c338ca515355d0e16e8d3f098a07f414882ccae7f089c5b256df858a62ba8a2d14516a547d665f84c523ea1302b5acba91706247459f4c4b8852312a96ed2dd2cab1b0c8885351969e18c45b052dda6a24b7426b822b0d6219a4272879d0a0613ec34786852caa631c3e38ba92d8e5874b9f97a72ffa3e9c22e809b1621597e4478e7aacab08ac34792dd0a0652cc9a884d70cae1ac42d48669029e13943ce91990612631cb6396172f4e09641f994dd2f49507e8c88a8ea6a34b7426d822b0caa620cb0b52dd8456053c05a85a90cae4b749a88513181e60f29a8c657296634ee5458c0d23312a2e187825d07ed08ae545800b09b2136c1158ef11a761972816c0eb2d124a4c01292869de3236c46a866520965bb41f092929a771b5c69d4d55adbe08fa69dd02d0d622a2c26c84db17ee08ac26b800d0016053c272879d2c2e00d46aa86c32d522204b2a8ef10f8a1ee43128bad1a76) (ReplayFast.packedGroup 6 0x20cc2d095158b5a19728a4cba9096e1e14b64875710161e748a4860f175a2eac924d76d0cd21a144608a8f151229444a88cb111262c444738fa72e9a54541a08dd0a2932eac25b829305325ca44058bad16ca107401280290f0a5b243ce976d24925db45b287850cba157c981976f088e317c54d8a59229218c43f0871b169d5dbebc783eea49319a435788c1151e2a244a88cb11126239cac6836d088e4922b94c4b70e964d0c25b880b0f3a5ca2ab8ccb12ae15ca6b6487852e522eacba7caf717be2cfab94ca8f15122544658974f2eda239cc259728aaff0c24abf5747898213140b383c4ae5361245d856d9a9661982b2ec6672ca34c0cb63520591563a3a891c0e10889444eb2e8c2c9a775dbc5f3499387ce15ec33344b7816a12dc4c987290eca4bec69d8c17221a10ac015857926165e5a69dc72905362f3c69d910ca06b10a460b4993975a2ea425b90350f86264cb6c962c9327264c25b868932224ae281ac9930e9e1cb43958879096e02d43ce87cd22265d1cb168c170852441c49c9035001e25dc07484ab233140d6bb69123088e11a4802965914f232c47429034a24721e4b2892b8a2271cb4395887910ea5db434488d51a92236c484892f085610a4b96802b14f2179c65885af22261ac432d97df11d6111c9025113985a4ae24c9c4b7016a1d94889972917462e6c25b80b50eca4964354879d0f9a448cb168c17053606ec4c99106a2472b7492c8a3f15f21a2446a88db125e10ac21482e91682448c01581c72f96179c0c58b130b5e15c4b0a990988fa11ec01d5729896e64244848d912e51642625b80b50eca6424889c1b70382305c46a962d11b610ac0159113001e64463618c2ca22764042ba86f92225642625b80b50eca4964bb686a90f3a1f3451f99090376062c60b88d52c5a236c497842b200e0ba401588930bce29e42d78cb10ae25854223990f9d0a2e82c84c76524b21aa40e3829b11b6441c3448993927228fc0e3829b262e148c4c998ed88da634e235803ab04b60c4b01520587ee4814ae357dfa00e3c54c689034af97076474882ed187a478ab0ac30f07ee0b34b0a56d98d1e09c298bc311262d49666a481c5182d40d6bef8af49327071c14d8295147e0fbc1a6830901ce40d225bc4b70e52264c92c96d92d2a5f2ab6cd2592d7a160432d86550af21874c1298d2932702d425b89930e524becc7697972db215e42bf82690376200c603802b10ca5a5494d58ed862203a4b1b8c2d0cce2f3cb4a85790afe00acc76803aadb302d471a52fb8b02138c4008f758baa5af271ace350afe4bec0074e358e025af225bcbad0f0a5b2405a84b71eea5b645d487850d62619c54d8ce1153a25443a7872d06065db43ce8e6f06da25dc19c92e9005238d430799090f864512c84c72b0e5a60c41b6887525de5ac4c83c06d25715b66b6c8ba89ad735ac47356d98e9e1cb418196d906da4ba4014962525715b66bb6879d112629e465888e7088e58dc95c4f75896e1e14b6499070d62619c54d8ce1175202d43b281c30f9a06f40e2830310f61e14b648e352db203a4b1183331ee95b6618196d92c461994c8492e4adb302d4070865b005616bc2a484e3001d38d618186690cae52ccba096231c6a5b62c83c4b7016a1d940e187cd037a0714b129906b21b52cc30a5625860603a4b128c2cb20f641cc85c6610cba038401599098aea003ac83c3032c4a196400799038a4a138a25bc0b5096e1f0cc8188750e561cb45d491452c0660c43095903896e1f0c05a9902b20b493c5565903975245143078765038252cac80c6610cba03842ba802ab1f73384c7cd8df175563ce334855f0cb912debb687852d921e7498084b710ea21e439692b901d258dc1fb91990d6209b4c3382c1153a25445d48e6f2cb20db41b1563781d230b48cc83f10cce52ccba0811f0b3e1abaa92c72b001d12de3ce84b70d625b243c2934325e112de3ce9301016a12dc0738765147e0d3418783f6a6035db43c296c92a4a2ea225bd8f30f3a02d43e698f9038e0c3c51f83ef07ee0444980802b31fe2ea41fc81c7031628fc3e686a92c6e00ec16684b9096e63eac7fd4b30c1d63ee3c296c917564d0cc7d58fdae821c22c7dc79d2cb229ec67088c50b6619a43848b82b1f328fcbb687850d525b2414a829b037663e45d4503583fa40d2c7cd52507de0c4418498f783fa0b34c7ac03b0a47148c00758f3816a1d92b67c70509761c1ab1bc5e10ae214a4b1b5525888e549447384692d9d0d3651f834d038d63c61d695eeb1db051cc7658efa9665d0413858ed823a0162c75d741180d3caeb4a8f2aae831a1cba058e9860600240748c2d00ea589434698e7838a3de2c72cbc51f4d638e44795732571609e8cc94b2b00f25b44e182d8affb02d4bf0c6850c1d5e3e43b861eaedf15ec00757538af600eab28c0e907e1502e014940aaa4b401cb968a7912a232c4a9256258cce167c97296239c4e0fd4161826caa4b5c64473943b2a4a49841418b9caa4b0a0c5d2533da57221ea986cb9d15be2ebc5a18b152c4a2bea980c29b08894b761bf96229f7f199c074825d04b2003c2978318869b0a6c1f9422b875e2a1205ac14f016a08ac2d487b31f7e5dba18cc03b01ce199a05ac0b5045616a48a9814f1f7e5faa05ac14f0e9a0c6428197e701690c660a787b5228a))) (q (q (ReplayFast.packedGroup 6 0x34d6180839708620cd43ac81c5182e236a64bc4bd0c06325c54e89510f3a57ba64bc4b72dc649242588603097a5db4c42879d2bde1ac45408a53192d180e30187c30dd634d46c8892f04e21a3c78d860e9a6b180c3e184bd096e1bacb4c89392bea09c2301c4b72e3912f65d484b70dd63c6c3ce8603097a1f0c69a8ceb10565f7c8a24d3583861d9443c9825075634d2c12c1c30eca1cb439588792eda23ec54e89512d624e84b89c06d001d532e46d91070d1224e225ec603096e1bac78d879d097a33ac3ac84392996224c6598a1ea9970db4c778fe8897b5db425e88db0862628c58894cb112512f63498c170d121a3c8d681c5220e1d9449c88790e561cb4b998335001e0db425e804f054209cc01c85852e26199a301c4b71e361e7430187c331ed287ebb6865f8cbe2ca247dcee311f5180ebb6879d2cb22ca453c8cb10c0512de37584b7103e1d2c67588290eb2038434a842b220e287c18192e919fa465425596ad127236e4b2f84909b731b243304a1f8dd612dc675869501c2207c3a58f1b0f3a287c3e193431752610c6dc8a9d12a261226dccdb930cd287e37584b719d610ac34a80e1103e1e7450f8ba8af8f296c54f4a1faeda5f1c1848a1f07e2401c223889314f232c4c8757c7a00a5db4b2c8a8114a65f1c43388b115b22c3c7008b96af8f5db46dc8e6e8dd71bac5d64bbd8d8618824f4c667022646ca375cba913d21bac5de87c3111e597cb4bd6032c331cac39696fca2fb070c394917d0ec92ef6be389e90dd65b243ce8bbd2bdf5a5c44955d38126003aa8fc3010eca0ce443a872b0e5a54d25decbbd0e52597a5deca7919625db47288bbc992f597c64b98e2977b547c59f46eb93d22ef4b4f96c90f3a1bac3e195d31652612c4498fe9304a2a6c6708b111e361e745e2889306da1ca41bf94cb15be2b3c3168ad30d86586495995ef22f71d648bd55ef8e521d94af781c5037a15fca3658258f3a224c7f4836d304a3c6c5e2864117c2239c4728ee3160a117c2308e790b6257bc3ac8821236631ccc77c077067957be39492fb0eca5af495981c50af257bac25ca791962612cc12d87b11c62c4417a8adb17e22e62ae9cb2931ea224c8a4cb1106fe2b6a73cc62d0d811bae4f48bbd2d923c6c3ce87cd03861bac5948bab038642dc394876523665f7c410880b2ba6224c73c98ef06da0dec1c091491536338479983f9067a01dcac68ab0aba720844058a7b14f233846588e9d265a19a48a4d87b167e1ac4ae997cc8dd75b2459486eb10161d94396872b10ea5db45888be1153a2544449836d304a5792375cbab2d922ca4bb686eb11260db473c8be1153633847998e9d07f219a419e83350c1e607443b827126063cc273ccb03229239e24f4cbbd2d9227a43e1971cad331b0cc8649e993d25a645de8f1b0e52223cc86887b0d860c2c186800f04e24bec7c991b298733454670934b190e202c61c5619a64e4bec334961893d35a645de96c91e361e74be38c710e525a7cc24986f15ee2eac53d8ce112a2100c9a5880b13d15f1e5de8b28ad332eac5de96c92d3e5a643ce8f1b0f8663dc594990d0d621b0cc3382711536183c67086692f8d6436447909b217e188c9818fa70cba199c345940895435b64a598aa0b1ef2ca4c2498f5aeda612e53c8cb10cbd6126449984b0c6e18c4c24860f0d0a2bbc1ba8b08b0972ba41ba8b02b0932bac1ba8b04afbf01f4c864e798c7a2aa24f4c9e9153a0f44473824b1cf15e3e20182ef07a15dbe1c58395154d180e5f08ac70c062b8aa8fc3972a3d5d1e0aa8c02ad2f0db4a8f55d3976a1982a8fc301111e39ec395872d0e9e54d4af2532b8d0a4bfa8a4cb030c62574a78dc757029d2ef625b874b0eb22ef441091b322924d0c78d530da9ba55fa8a4c0e106064b949008f6107e93c6e25b8bbd2366208c410875722921f0c5d480e12d92202c3ce965914f232c478d932b261a2eb2995d4dd2f1d4c36b64976e9e375b24b2c8a7b19c219a408f974112664c3478d9697088e547cba34f1b9e365962986d32b1d3a2c549868453168545265d480e10f3a4524a6e98ef2f1f19943fb858107ea581698b97e2a2935b2440597ff22925e3c603860f2c095e3e40596c92ffe45244498a7919625dbeaab86b1180d555ea37963ea293224c53d8ce10cd24524995cbb3168a2fcc57e514991263c6e53d8ce11d3a2eaa5dec4b70e964d0c8a484b70eb21d5c3a5879d2aae1f0c78d8bbd17513c6e78d8833004e16842d6930b0c1e4caa78dc41b06060a4c980931708da11ac0ff97f731e92ef618187852d92202cbb788330b4216b45d58bad2eda1974358963f1cde2a6c78d8bbcaedf0c0c3c296c9005254c4211829306da0fbc2238bad112632cc9245557a29212dc3ac87570e961f34aab88330b4216b43079729975219743618270aaaf39041818029004a54c421182931ef20ec498b83ef07ea02040738491007217a4aab86570c1d555e49a95571f4d4926bb688e6a29312dc3ab91492e521e743a587c326864922980c41d05260fba924c6a90f0a5b245d69301249220cc2d085ad0cba1ac497852498052107414c8293262e0fbcc57830f01ce63da8a4c4b70e964d0c8a48ba9096e1d5c40586b10f0a5b243ce924917662bec58a976d06ea39ba924c7852d921e745d691452492183a8a4c4b72292) (ReplayFast.packedGroup 6 0x5b2425b8ba90f8e1f240958bb9171e2e645d5879d11522cfc5c1852115ee0e1c4498a7b150229e44a898fd19c2628c5298cb10506353cc868f4b26e24972290c79d1cc6224c31d976906da2af4588807b002e1482731c71314f6291431d8e07178a2af25dcc12b2221181639b819c825724d4b6484b717521f1c3e4812b0c0a1ac45dc8b99171e17ec37282030f3a19045d588a9167e2bdc1c388931cde29ec5418951108a211c67098a312aa0a0cc8695b297731a14995914d0c1e01f42a791848c0b1a14bfc97e082571b0c5cc84b7171e18145b2879d096e1f1c5dc86e5126a5b245d487c904061904382854921362ef4bff8089112629e46588bed2aae04ac5a18afb1cc62c525dcc6692d922ea4b4f88930c6a2ee4bff98f5249e5ab61c38aa6ad3f29ec670946f31f118165cc84b70c0a2e3a47dc115022e0cda302cb650c0a24d425b8ba90f8e4b3c34597610c6a23ea967c7090e0a15245de92cf0cc157ce43b8efb256504ae0958b3e91f75d0425b87c7126a5ab438996c917521f243ce95f311260db4b4f8a9b157a493c1ab88faaec31514c20569f8f3a19a4670970f249e51ac5a1976916290d5e0df9903256664d497080090e6e60b4863987906ad57ceba08669096e1f1c49a96ad2d3e5b245d487c914f629e45228ce11962381cb87924f2be623eebb688faabe70ec40df9903256664d419a92e12be65d84863570f95562ab467a8ac08c0b12dc5c784b717525b243e487c7126a2d943ce860511260db4b5692e9185f06fc0da9741320230bab56c6870bce1c12302c71314f629147038a7919622a045298ce10f3a5ab4b59976d296e1dc430285171d3a426cb8756adb20665f461687090cc2301cc54800f0272108c0df803b0e6e5ab4787597d86061a2c343974125ca06fc13093172c4d373e6e78db4ad834bfcb60597ba90e053acbcc5171a555fde18797f6b2ef099c98b5975861e0fd2cb9c745196a3862cb8c2ed11621c4c0d583711d22284c527596f85860fc2cb6c5052fc165ae1778998b2d309641f754ef82da53ba9b2d36514f5659ea6e846b0989284e5228d1514262852cb2c0090101658e1d581bf047d603ec07860eb2c337d4c4c4f1191623c42cafcc170caa195ccaec42904c24f2443c83f4b2b7223c1cf9959a7061e64007595787f60e1c24d595596420bbc577594fb29e2392081c10326fd4e0e1859382b29f2a74523994eb2a72b948908ae6b2a329ec522994f9c0e5f82ca6c30908d2652ea6e98e2ab6722a42068db508ae25f401981032b65572603795c8b29319ec40b8e9c85674d6c15988e6b28f058cb4458e5afc26392ca2c423037e0c0c19a594390321014799594196a218f455d593f821e34bc30a593da9665b6432e8579176a1852ab3c00d0e6a559ac9dc1b304be0a82c9cc3b702da1322c9bc7350b022972c9ac00f25664e8603693a0b2672c9467a8b3aa8473d2ca115431862258dca18803aa8870c0ca21802a943746b446c41539436054a724c68f0c1d068e40688a90e263a445278a4519c248fc72498251d3e13ac34081a2b26303a4188963719e20fdcc97c6d904ce00ea7f6c737061e3fb2c96c3112c6d64ae4548a8f0506612e22a984a8bbf07441b1415397ae177c0a986f0b2533ce45ea990cb24f52cc60359038e6a1604c815925a966648e03e8610b24318ec55c591f95ca49464479250b23b3eac007591bb22a2cdac8bd9171641646685f9658b1fb29ec5408a7919c2628c5298cb1321a4dc4c7e59178c762aaac8ac63b155942ee85d8b86b22746b446d59118c5a2cdac87cc730985638e1f883ef01c2638a080c2d702010aa686b8c5f05520acc10a5329a652317a095c89314f232c45408a5326e22a0c4aa8a7b314633844549341321a4ca44b48c011a0a272c5eb82d70256127ac86c819081e3ccac82d09b302f0e5c180888f0a5214948068799302d29ae39a8a6ab1fb22a435c86bb17ae300433e84111189075e0eb884726b563de2cb8740b1eb641458058f3805605acc7e58e384c200aa9a4ca8312aa29ec670841126922312c51cce1148a205ca5b85931d394ca63898a7919622a04529937111c604dcc5187708b5f15e42d742d585aa4ca299fc415267d628e2de86c09c0f1e742728e07029d4e261479388b0974d0492e58438a2e0224310582589e2205c3a05699953a25449a74f2f8b7215aa6e1c83b1162224cb048a7b150229e45298cb11bae49846e185bd08aa04dc01989711352282c0ef8f2f030628528b2ca7b150229e45228ce114a632c498a8e491d3e372c6eb937124c20a142c9810922c94d565228ce126a93cbe2de8f2e8007000c28f55ef827204340b7558d83564c52a98ca5919c23a7cc798c5c9b23027c86d496fab1a25bc5584d35973237445d04c97805254c2375c39107262a9225bc4b71759180e03a8614897b180c69a44b78dd612dc4848d912d5d12de5d48f1b0dd612f440f87290eca067c25b879d192e070c0db81c128da305c2bc966915ee2cfc1c394cb912629ec68a8dbd1651325e78d86eb097a207c3948765096e325cb8e84311a6b071460b910c992f207ca65971d0c070a6c40f8729037a46b42bc946c897b2ea425e84b70dd63c6c30183011a6a325c1cc81c3067262ac21c91ad19d61a4c3b288750e561cb4c0e98310ae24c6c65d94491a39)) (q (ReplayFast.packedGroup 6 0x2352ad9c6610c46014c94954afa7de17ac2e58800a8cb053c88a495f92be2bbaa11c261262d053e0a78ba88b5f305c46682e1098112ee16081930401053e5cc84b70f921f1c09585af09762e843898dc3044e2d9434794c10c22183c03c850509f662cc703800f14860c3c6589261029e00ac223930089770edca118421197e406c349857911aa607425d8f66a04f22d481354239b862e0c1db80172846236c5f58167019601e465054238d1e32826e1c92f02da42422d7cba90b5e12dc75783570f8e14e43e482030f3a370a8e7c1e7047d370ebb68b99167e2bdc5d083871b8516be2d78ba89a070a6c14b823e8b5f340c8e78357025612dc3e3879d17322cfc57b8713070e224c53d8a79148a279c6588e070b5e24e446a8beb02361854b9f51258af2304a2d7c5af119e2fac60a816916521c2435898948b5f2cfc1fc85af18262ca445a844d05de625489283d29a07473c0958d0312722362932c3fb1651340e8e7835702561e743208b3f15ee0e1c4498a7b14f234544f38cb1223e03d49328b29116a11341fd82ef1ca2625468283d31a061ac40668cc316c94996012988aa39f04ac34786892e7d186641389f505b6520c40385d110c90d5e5d4812b096e1f1c3e483570862473c932932911b63b741d5861912ee0cd419e83070b160c1404097110c1d186611b8618a4cb10c493280172846236c76e801707564bfc30c916f066a162c95993ef087e13742aa4619837e06d401585a70b5616842aa86650cba149430c8e0d001d508e1d584310d26305c0df82e132c6599c19a830504020b1c16084c1119a0a828e7c12b06ae12dc3e491cf0f8d497663d8b98a39f497499483ab239e10c419a833d060a508a8e7d329075606d4a118d652dd221dc95995f30a4a1b648e754238862236c4128beb104e3d8403893998e0260727b0c0e11ec2510a994c3ab08621a3c60b8695037e5f2292ec3ab0862005c92e88db17d601dc0b380caa4bb39e42188693182e23340df82e132c6632cb33993b040145961d8807702d23d9a2d7c5e70b5d0d5e09584b70f8e1f241ab89391cf24444347860f0c22236421398b29b8722c46e18e6ea0f30c0485f888f276e41e436a86d91a3939e6a3292ca86af1e7434498910d8619848b2843f06ae39e475751658d864cacbf08545177a426c8b343578d12624421f83572f6d39e636195f30d121984c4899030af246b4c89882717d62ed406f94af06750d5e29c8203249e0d5c73c4f15837e00aa73ccb99167e2c445d0837b1b863c521abc3b10d8657cc3448661312215e48d68357176a5bc2095c12b1759398e52e9926984f03a418895c89773521ca59412b896e04ac5c74131a5fe01ec5e2997b296504ae098812b2d9212dc5d487c70f92309c5dc4df9b2422dfa5dccb8315ee39e4a378b9917561e7400b8e631772224c1ba8b11217e026c6fc813f0daa47ac01d4bb997321c4ca378bab14f629e45228ce1314632c470391771e962394c3388e91a9e40ec41c9903088e2ee45944e638d621ae435d90bf16220dd44498a7b150229e467098a314a632c48bb9422984f398c6134c2f978a30bc27d92b2984f2e0c73c8b990e26459454e8a47184d45963168b651ffe30bc180987a9cc7398c88acb831cf318ec55e4e638d6257ccb9f8c2f978a4bfcaf59652984f381c5e28ca0826312dc5c78b9902622eaa1a0c1e52b3504c6389812b2d9212dc5d487c70f921e744548131184e0d04449994f0d8630ba613c79d0d620d04449996d184d30be342976d0cba15e4613cc2715ee0e341ba9114984f1a14af993992fc230bcb7243418e266542098c8a90e2604acb6484b717521f1c3e4879d16ca04c48b288930c6a0db43618abd02da005c92780cb01922c440448099012a0dd457b95f3184e0d044728a43153a2a6c7038e78984f01dc36195f3012a0264044924f10725db45fc8c27306249740da89dd1cc62a74c3d516591521c4c53d8a79148a32c470388e530ce23a441c844722ca640c1cf8bb930f5459641c9903177261ec60dc88f32b12ee67f69931001d04c65b2871302565b2425b8ba90f8e1f243ce86b11772224c31a836d157a05b400b924f1b0a032c5888089013202541ba8af72be604c41a08a431c0e306c54e8a9b1cf3277452895310ee22e8428b8bf932061554c18925d0bca06d47ed803a98372c44372864118be197c223813708c6106c25f86c105be16c401d43419962293462f834126b504c65b2879d0c6a2af4449836d002e05b4065924f16220dd457b80770d6257cc6c280950132022445487130c8220e4bb68845108e2fe473c8131184e60c492e8177036a276c7318ce113ce628c59499431dca0bd42038c1b1429309ec8185812cc65d84613880897731ac45b288a90e261b9409596c9096e2ea43e387c90f3a190453d8a8114f2459452289e714a632c45f68ba11c0e4dc4994884511c62ee457b86c1026204d4b3b8b29269a2c449a1830908d258dc5fc534d86ea3712994ca7919624ca25dcc839108a238c35886e50c8257ccc8186c1024604d45dc925d157a0e04c828b10a4bb0eac0b680171af236140658b11012a60c45fc81b51cc62ca4b42942d19e20744c604e6398ca15fc9a64bb9826a5ed41d5816d002e35e46c280cb16220254c188d1f06962fe40da8b2903a21486134819c8257) (q (ReplayFast.packedGroup 6 0x5f067e881c30eca53b432e86610ae25a24419829f067553b633497413346325ca768a8ea58304ac47f8907258261e409552c19aaa1f0cc72812b25825f0443d965db21a1a2cb2e57c19aaa37b495c952fa6423a1c31452c18256639449480370072122496080370072122443d8a6d06b654ba960cd550e5a5c0a760c929258137b65d5812b110e04ac6f6885731ca35543949989335e3c6c3ce803b0e5221eccd38823216e0a3c0c781c517f6003c53680e50cc219a4be04ded825663946aa8729331266bc78d994f323237b444499511d822084411892931e537b647f89071bda24a4760594f9e3600d4ca78823334d646609588873231654639487651002200c2bc8581051e6634ba08660b23304acc728d550e52662478d879d11fe241c49499513316202c3459919264e21ec330805731596466c8c972cb35f21542bf99adb3325d0432e4f7190aa3dc2cd3d74128aa1972cc4d8e51aaa3c6ccc387c32e8262a432e86610af217a4cc4802ab23329ec670924716516396c7299a7335a66bc3e68d551e3604ac3ce88870c463a1c95c887b323229eccd88baab23357acaf99918b3633f44670962b33623bec0074e8780a63a1c333859f0cc16396c7299a7335a218401a99af0f9a355478d812b2ff2666e443999ab36323044058765037a5ef2cd7cd550f8609c4c7299a7335a218401a8d5502563c6cbfc868d0d221f0c443947d10f6597673f965ca8fb1cac990858528f966b6c72812b28ff1754a3f59a78256221c6aa99a731ca04ac42b88551e361ca4c81862310f600ec0a0809d001e199c0c787ef0ec966ae1478bfab353221cc8186231c76184c7c992b30076026402a807eb34f355478d87cd327a09c24f4c581264e27a4ab3593db27a661e0e090b6b1cb2eacc729986b34b14a4b6358e58256660cc728270b3472304405876503865ef2ca7c729329d6636c17989f001d45f61d5917cb30f04ac727998d1275639609599591aaa3c6cc72893b120a65ac334946b151e2544cc358e5b1ca663409559a18d2252cc8d990b7051e200acc6c887331a3be2c72c12b31ca5a12cccc57f14b9662e8d99950b2b32224a998906b1cb24ec0958d551e3600dcbfc94b30cd200e43ce888733063be43e69533095a129c0e090b71fa2656440588c1151e2544c729848b2b342dc3b2995905413aa64438ea91205661e3ce88932d620db409897feab7f15fc6ae4d559aaa63e2754c2cb30f231a4a3f803a9aab35545d54dedab8a56fa6aac12b1bda662c5cc8ea92d66221c3ce812b0f921f1c494998711260db4ccc890710c20afc16496c70f3a15346aa5999825624a43ce889306da04acc3c96c70c46668468e854d0a920af4242985d047e5ffc0df97409d5304ac6f6892933161e74754885711de6664cd0c6230076028404c96b0b33320e45408a530f3a5b1c28b99939a5a2e3a754c12b110e04ac6f6892933163aa448358c3827a051c0644ea9888e1f1c3e4812b0f3a598cc8198790c465b1c68e8089007615342a482bd090a61743348ea911265ac41b697ff029e06d411f4ea994f629e46708bed1d525c8ac2ec6610e0e50240b49166ae472314b918b289d5321ac4578b191d522bfa6f6cbab333220b405a8eaf30ba662c3e387c902561e744439993173220e47e896b327e237b454798c29bdb29443b88ded2bd56666cc5985d0256666442b88ef334161b6c368660b34357acaead5d50c4566761d581b506795eb61d597acb327664c095585db0ba20b405a97e13339667e4308906b33b6174cc587c70256666443088ef006a5d44ccdc6910d1a376e31196c7281214946ed5999927604acccc84793269666649d998b333204aacc9d993120d666601d8477326961763e3985d332f330c342999702721c1c2a797e0b32f1a14ba8585d82561f243e3998b30ba24eaccac2e1097d664e49d999188ee663e23c803ab0bb221c31196632d8e640c2a6998d1df2215c01d809d0282003c33396d90e6e1fbcc2e8e3ab31b11dcc3c803ab31704accc187c6b3130434383598794f63384cc2cb29265a2cfa6f6c0171bd9660e443943cb3033afc61e945cb2ff120cc96800eb2fb167c333597b963a5fc47fe8b04b2db2b140ec8af2af1f22bcbc7596b8cc218540a19688b2b31cb413959518e525a54ca7c80325221d92c9dc5ab0c1d398e2bf8e62a60b0bd42019304b26b221c77c506f87fa22bc67089e7265a0f44405906e917322e4cb558278cae609ac90c00b0b095896a059624b21b221cb84c65d2606187a5d2d709174954a64449528b20b022431158fdaea61612c7cd8c1025563d62428900b1835b1c36b88873117501c31158798dae051c71b584189023fb400753df91124f7a923d79b248d5fe633097dfad121852be4c04f0c252fde39a858117ed3a4e0748e93262d5d8601297de86530ca47d556e590ee0cdab4fc87700ee5bc2b42c6d71c9d400e11b80ca9b870254007414f8dae003c04a862282572eb40a7812b17522424c6a89111b861a2455e90471a86400a25bd81d0c29053e25b8b8f029e2ea24fec9fd24c128be3898a2eaca72fac34a9637982a2362517cc7b145e1d020a7c14f17315196308860f06af4474afb414fa8ca0d5c0a78af70e261e7455e838d112629ec5228e072fc2411aaf5d5eb156218b455a55eb8c7618d45ae55c99272) (ReplayFast.packedGroup 6 0x8ac41680b52fc25aa4cd15859b0b22e52cd1cbad331b5db4cc35173897e24da64bc1a3029e0e7418091731e361f04a8f8c9731fd547e3a7874b2a3d45ce0a781a321d2663441680b52fc21e745d596a922e62e3acc6c301073a220c7d898791f561f14bb2800f0c0601d4a5981bf2e15662e0898e7eb313053c43e97b8b30f2e8456d8b112d4a197aca8c5c50b3617a20d1c14f0346653e3df9860a77f0c149df593d8e521d9497d81bd3243395400741a3975643a40d18b8ea1d3053c44090e92d9b1f14bdc50e9829e22043e586231cae57cc93f85290a4a501c43d89271136646439b90e92d996466c188a84b1ef595c5a941a3829e068c98dc7c530c1068e0a7879d04564c6c95d98f72d6e068a98dc22b0f3a5aa498d81a397422eb45b28adb03462c4298dc22b029e1e748b9422b8f96053c440861f0a4a14a4af986232af661e47d8887b24fe4c6c0fe98310ff21ffc1158369059a0ba4c7cc295052e0ceac7bc14f0f3a346c4849173a2e62eb2c79c3af1d2963964938d86a2e745cc5d058a194fa3afac3cc883309161b60c5800eb0c32204bdcd7b90c4561261ce8fb10602615443d92ef0e6a60c28b9c88310760c04a988a4f1536374493081d1088e45cac1fca8f1e65605600580a2afff605458e57c19102344cbdcc61f260649fabcdd43b15f95e365b1883b16d55c563478ed8829f053c48498f8acc720a434988d4acbb2dfc48b8b9caca30dc457c55eb9a2649fe32e927f0ccd571e0e082a0945f4c9cc308660829f053c5d449cd85ea22bc1fe932d08922732407c82b03761d9211ac1c50ec9053e095814f101e28bc3e6965d145e1f340958235029e571c4074c2596662b9c7018aac945f04ac11a814f145e309478d880f2a5e57ac3e18270ab6717442c2547d94f22fb499ecb2917323be659f8b111d7e2b6a6edc1c32919203e0958235029e28bc612812b2f72221c77c933d101e198432e8e3728fa3634ad99650901f04ac99e88871df25ee43498695101e1f3431194090cce51f46c68ddaa8fb221c77c94ed013e0d6cba98c45001d203e72788d1119a1a4c60b88872f723c6c3e181c10eca203c396970328f957ae34797f8984b053c61287c7025657acb2ec6610cba1744ad9c8872b6557ae0a78c250f8e08d409595c78d261a54a3f8ddaab67188ca0480270c3e14942c2480f982e221c7278ef9267a23344074c25829e08d40958c250cc2221c311933d281256cc76e88da984b08d40958c25119a63026c6c0372e29309611a812b184a248c6c64c25846a1a54349814f0f8e04ac61280391bb7221c6ed54ed911212144834c258256309401d933d910e61e477c4c25846a1a5409580371cf2309424499349cf300dc005857b01d6199a612c14f0f9208d4095888911fe234401b80b50d2a305c3e38a6d10f637d439c80eb0336064433382a127de173411d8554829f08d40a787c9103e1ca478d8765097a28fc4038579184a4434330829b022200aa612c235029e1f240958729103e3dc478d8765097a28fc40188570f9a305c14d81bb220e23bc98d414f846a04ac0a78f1b103e1f0cc9e9987182e4a04138414f846a04ac0a78a2f8d12248476c414f846a04ac517812b029e08d46128ed90cc2197447787f90fde21ec46d805730da4a4a612c12b029e215c42a87c7046a305c41380b5184a39e44778fb12637188c98d8d55813a00ea612c12b184a6302644c49b093a0a940928c88984b08d4347812b029e23bc6128c712ffe2ca43ce889314f22fb43118089167e35546e68ae29aab505cc1f4c25846a234409588ef11ee305c41380b50d2a1f1c6aa8c2506160c3498dd903001d355643c87f92f1a4c6a61cc62f1551053e11a812b029e28be49190fa8b27164cc7b47f3870e2cfa0a7c12b046a1f1c0a787f31cf22224960890717d256ba0a7c12b046a1f1c5178a7917da29ec68a8a4518723554bff8c71110e188c77c814f0112111c572934d15fd28be61c879d112657ac85f87f32ffd203ebf984888fe739e444396633206188c77c8fb1281e003c183805310f6198433387f3182e23440df97f2829f1e7444396633206188c77c98790112503c2238039068e2c345848b0b160a2b8c580880f21820fec554824d029e017cc17880b145d355609587c71112355448352c1982e23446f6c1bf3155356659f83fb15ed3556b3199030c46027c1ad9137001d30e634786612ea24c9c32e80db0af22facc1442359756355411a87cd1bda04ac61c88871ab143a6b3d8584987330e46aa98e5046a37b47e88f1b02561e7459490e912523aa2874d52f2e5a29ec67089e72f7a491c334880b0cba19842e880cd27ae4e6c960888921d14b06bcd8c71314143a6874887b0eca0c2c73f8025038d43a643c872b0e5a571a61cc12b110e04ac6aa98e51bda08d43e68fd118723566cc186232be63a1c99e4c398f3a2ca478d8d5910ea2224b2c900514f630e457b4d5991fe241c494972d088e29ec57b82ef19c2279cbde90e91ab108d66aa87c31bda639478d812b0f3a4b04a9794ed10ea21dc4448b1116522eac11a9848a9db04ac6f692c12a5e53b443d8d5531ca1f0cb2e552f806e00d443054ed825635546f687c325824ae4a3f952ea58304ac44392c0846b070c3b28fd129da19742d086612f82648411a5849b09229ec57b83751871))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2e5c68b5118fa2b620adc14f02b6220492599b919be2274451862312120db40448fcb073a4e3439497c12be621ea9c6cbad2eda5f445944fcb9102053c92588a3113a2424cdc8fcb074e5d227e5c8812496188c044815b029e227448488a319be66e430f8fcb0e525f0443d80550626063c3b187610a86208cba0985c9f970db46388bad16525db47e58ee315ee2a74cdb8b10a49722040a799a924960ebc1dc938d113a2424ba45719987a3a429c6c881029e4e32925d9a91102056c0a799d525b6188c30f93f12f7249fc2ae95f30a5227b47554fcb9f962c04b8c8dfd1a3d26f667a924b1379675644099d52f7167760ac89fcb3ab66a41b6888102b6053c44e86230c3e242404485290a4a24dc93f99d50e5221ec175835100aa003c0c7876110161fbc483844717563a3659492471d1a2a3aceace871d56161495c99d4b3b7675c5b559d996a61ea456d59d783122e22ceac5a10ebd674e0e198aab3a31ca473d52e3837a4b8ace7c5a90ebd673641d923915363a12ce5c87d271967265549885889a6212ce3c7d706f22a9ace2c06d066d670eb9e99c1b1064a4440359bf876a2992cdecd8d120d3726395875e82b7056c5d54d8990fa249444e415b82b6053c440861f0a2e372449890592576229c1d183b917322e3c56d87a31b1137265948dc9171d66e6440970d8c46187c49294069b93056cbe08b9902b6220430f86230112145c0a79997124a2d94b868bad167e2c44a628dc9157a66e457b83b5114566e617a836f33713726c42837915ee347c68489df15b6294c3d18dc8a0b324c482c593398c62b6ac72c883073a227a640c6ff19021572c42c3fd05de66d2b86c8a3074e0e74c5c50d98e1a1c1408c8f6d827605ba680c14f113932062ad84d71ed91f5e1b783731559056e5d5815b10fa340449388ff107263943eb836d075e0ee45948b8f17322bdc5888adb0e26318c3d18c811c013cd64938f349a032eac5c1972521b21f5c5b28b290cf222bcb918a9512aa2cfc1fe8d00a1b343648f7cb6521db4ff45c150d98fae0ef4b8647d782b6053c43e88a282b766a475f87d717563afc5c196a91652056cc5c83a7077a661a0adc36d073a0ecc1da815b21d93afe1d783b92cfd1f5e440836d1e9a2e745cf91ef310a64cc3eb8fad19c2134c1da8c7120ee2c320adc6791d7e2d1458b815b15c13afe33c90d919ea2a3c54a89dd12aa26f45548ebf154966ee4cd8282b3730a0ccdbc9dd282d66d61c28063040f081c14159b38f425f12cd8c36f20ed3a3e0448e8eb353053c78059a7809e043c040597b877a228a3ebcf4d164a2e745cf8b7f1676621455c993324961f5a876cb6916d6465c5678ab1166665ec53e90ecb3471e8ccb85997829e3822336c3af114d08ae217811d2dc9068e56d8b2917322e3c57b8b3f0cda3be20a7c22b0346053c750891f1d516626706994f801656cc333422b829e653c11556cd813e4bba87dd1072cc646b2628cf1b11066622115c14f034608ac87d892b0d12377c46a829f18a210ec08b870898a3377c3448c51197d43ee0a788812d9a43eacc3d7772cd72d94bd2966aa1f7053c440822b0346188c93f861f09ba173487d975baeee5d2287dd7a7125a43ec94b4c97a0c2450a2d7cc170d2a1a4c1d397a7197e0b842d784c908e605c2115cb99192e053c3ce822b2eb6661aa7ed7a7125a0ebc6c784311a8253f460b8d6f239b0a74a4391cd0669661e5948bad15b62e84588976d1d22661c52a89091102278c68b8ef8aeb7053c0d1999733365ddcbad599b9256346abadc14f0346665c441822b0f3a2ca45d68b3f17425db47288a9d14a25d6accbc301073a5e9c4968d410b5a4b8414e8c168347068c5cc59898f820e74a8f8e7aa39b0144040421180be47320d1c14f04221efccc481a289530dc41c48aa88347053c10887bf2f82068c0a796830423068c0a784a911023444a88999733466624a038c710f8a55eca1e85251212249c3078613333660c457b94b300b61cdc5d599a91652618c40593af042250445655997829e12a40d199a70f8a665cb3f59a7b0c2053a254c1a3029e12a443e99890f8a188c72b9407124a249c5d5970dae1a2e3acd1c14f10fa6624311809f0142395c2948525280e00ec007889b090a430ab86d72516522b6cb158af7167e06ac1c18a088953053c25487c52f825c32c35cbad16ca2d4cbb6941caec72d942778b52ae1b053cb8684a89b132e3c3899762895312a46c4536b95122322967c8812e1136260d1814f0f9662e4b3f8931259d12a60a784a91b121a1c9b5814f0f96220430f8d130a5214942c2927ea6d71f14be04d89829e4fdc3e299a28953325c2544899858e08023fcc03730d515262d688368953068c0a799a711362264cd898b92cfe0eecba08d89029e068cc5c967f11321f2c00481fd26d621ec30f8d130a52152404e927f007612a43fc87ff05ba0b32bb1cb6515b62e3c5888abd15ee06ac0318c82a6d759fc02a8d129b132fe40d1967f2e8262e40a7887b06265d8c14c829f1a2636249b55763acfe1f2cc1690c70afe5d8c01a80a31a2566c60a799a70cd2068c1d183a9335f5adcb5f59a7834659fcc5c814f1262354acd1d67f0347068cca7814ea6371cb47d750e9860a3e7c43d81971a05068e0a7931b0345325e98d814e834743a40d18c970f3a) (ReplayFast.packedGroup 6 0x4c5ab29d653206968e64688c130af24c2ad1bc88106124d0c1d38fab0e6e003c3cc80e9013e11f46789a359a3a0d9acafc30f0622003c2c0995f17d623348d0595f97ee657c71c4ef39102134c04d93430daa4c843124bcf96ca2e0c5e789371de64ff444089ed06220c3c39490eb003a22740078f1b0b02138c97d9a2d23660464070811d0cce186c0614ef3979e24dc4408ef327f968b63948e29345a19925e7d7970e52207c6098bcf11b56846d0893c89bff37fc4735a3393622312d18d38907dd68be2bf8664b45b03848d95a2b87762992d14c1c32c892b7e5d996f515bd689e23f9382b44b239454d8ce126ce2eaad11c33307e923aebb688eab43703a47499a1b0ccd2b7e5ce8b4317262ecc56f8e75162968869139a1fb08200ead0ed38903920a6c98b4f61884e3d84a11800e9ec3305c6a488251ec1686e2bc92e498ab20dc2a48c54aecf160471492fb31065d9c9f65a19804e00944195a17a5ca00ac0709622af2f1ca4410857931065af471497671f22199c0749796afd31f041d99496a8870c0c97292e9066e071403b802aa4b3220cce84c31860643ec2139663342a685c61888cd0d261a5460b925911fa4ba40749317113633f412c97e90ecd30c62138d4919d620a441580e1288633f48ca826318621242d0bda15084e0c0c1ce8c5125c60cd492c8ceb01c24652d0ac729103e4964d09c765016a1d825e7cc1704c24f245e79a118cb20fcad07d19904d9516ea2d875f0ece0a6c147880f0e564c5c0075a0d91060c241b159bb91060e9c7c350e585da0dbc87299bab4171b742418902afe32b3c1c18b052fe20bb48f15663923e441cb318c129beb37d4168503591aa40d446b584189066822913d841062203a49135a0981ce1874d025a07a3222b5ad02c0350dba680ccbf597b8f8a65ead01c5810631610642b826730821cd4d00c58110112f9e36d92570afe21545f38667281615241f48804b3ff502c2a459fd8a2e154acfdc311050246649f28058a7c7220c184836527c60daacfcc8e911ca111c41c8fecb37722a4176845306de66eacfbd531153567d601a80e70cc2199c2cf8f7f28161abc1fa811d286267d42c2800d04d967d62c08269001d67ce26482bd098567c645788b51765405645a82f5202967be4ed8348b3db070c97199eb8492091415d8200a9fb5dfca3194fcab4b0e94ad259e981be0482872d0e523c56176bbb985cb3cf2e3c6b18adaa7b311dc9ec59e58cca383494959e38c020c7acf0c38515513bce1de8ef2a06f0dbc70c831f034a40dacefc00b001a0c4acdac5a70bd5058e0b18708b34325844b2893f133e017c18f8323070606c2caec40d3369612e487984a92c7210c4b158a391be6682a7ac3cb29e9554e0509552aac7222cab145af8d1216ba7b8c0e51ee161564419854a99b0024a6644b3925612cab66c0092d99547e3a6951eb01f242cc5157d78d1e603ab81c88f2e055476372951cab83052cae048d391a63c9a7cec42f1f39576e413995caadf14ccab754518e6a5f5a97cc3b12bb5469696991a49bc722346f15273861a5142212c42525f1366eafa8d9a9b43213cb42872f24e6349444388ff0dc200ec16188092d2a168468e94590f3528a64978a291b4232fac95c90f325550864599420b09722a4c2554e99b1653a24b1c90d12c56686bbb971c9cd7304c7354f619ec200aac4fc8df2c7d50c60749430a9eb246ca7a55539112554a2d7c92d0b5d3dc67b8989ea99b53340785929a5fe2bda4d9c38913655276444949ca94f222ca534fcd916a3f32b66c30d2d9953be37d94eeaa3f1c9ca8f57cb87065f2ac6dc90f32515b762e898daa4b711ac92d56238606588ab3ac1412db910d64878434a84b243ca12560b8e6659d2aaec88f2ab9575e44595d6ab232224ac855c1806a5702aa4c11d2a915486532960a91a7234ca9054a1805252827cec0251f394dc63cf9370a32b0c0c8ca4187862a061ac59c7293341075e3d181d6ad1700a4b4557318c1a62caab7c7312e6155a6185956e8f1b1e34ab455dd801a5772abac5292ae957fe38d95fe98b722ac62d4cd39166334a6bcc39b1af15626ac480c4a8f70034a3d54a588fe52929d7c2ef275d505e1769416b3ab1a44c2b5079873641e2c20c85730813b063698ec0b2c70b84cb1568f911a5a3abacc2ef2eb1456e8ad9326acef22bcb3b5647860a591aae2c8892b8953fe36994fea34b0a7c8d2560390ea580a6f1c7331bc554e64449538a4cf221c93355fb873e57eaaddc6cd2b754dce4449372a93716b4a4d544f8e5a513aa51c88f29455136442944ca8a3223ca284c9b9116326a97cc30125f14a3e257928ea2e324a48b859c783ee43c287bc3cb21ed66e624a99c69e5f1b0ccdc480f8e5a203a2c6c58d1e5d2efe18a8bbeadd30e5cb745573911e55ca5e6c88d1799670e441950ca8af00e4a2b456b8b1a15aa976c60d25d94afe44292bea52b136494a52d3853e4b4a9e6c3b7279943f640f90fcb32f20fc0ee966cb31b010415757c18e52207c3af99c30ec1056ebe0815b029e665c484892b331a3c041de83b52cc13f362268e511f9a5c7a7abc8cf1eae46b2cdbc5a1106166a62e6855ab31b665c0ad892b23dd364644186231b22187ac2ecbad2ce32ca459f844d2ce15f465d6998d17315f060ad814f271b21f4925c91f1139)) (q (ReplayFast.packedGroup 6 0x5db44758a9d24bb29449fd8b98a42f1dc45cc51bd8c463a4c8b380a30cce198401b9418a233156426d93d4a227592c5c542e9852e0ba2883c30908f64fa2740ce811bad0f6e0c485012eee0f6c5d69653167e2e3cbb68b111732400e73a8ada9e4b2e5c73a8ad8984b30945888c3916762b9c5659971167930e61b78377158930c6440836d076a2eb4612cb11167e114c30f86230a2e02246128a9732da0d2a612d76d13be27745298a9d27f61d2e7428b9687b70624280977711020ef4780879d0f8a3bcc5d683db0606109c7cf96f12c8a003c03b819f037e305ca408d490d62202c4758a9d148e49745c743dbaeee062428083bd1e021f145d68b3f1de622048ea86a907b61d2c00684df10ba187c04486b111d62a744ee8b1108a630e23a5c8792eee2eb459f86a90e7206440cd874b0d621b5436c88eb00764c8454e862513ba02246188c25182e195c46888cd2fe64662612cb3f0cca3c940708173019608ec61296929cd72c4461cca9715ed30c635888eb153a277432d83f7184b2c4457b8447152f0dbc6e2474b8c3e188cb8485370132234401c849107dd0f6ebb683bd1e021f14779888123aa3abc43d830f001e1d2c35886d92c2e23ac54d8a5907b6202c76e88cd152e2e8404291bd0abe22c43f180cb0cca092c11d822d07ce0b321edc3bd1de21a5460b8657010a05cc62582db20060f6a54bd76d11d62a6c52c8ba111621f823a5c30f001e187c311970909ba14bc04c803b0d26305c73588cd0cce0b6c1f393a88a030624bbb88811862140443c872b0e5a003c88c874b01d22d845ae8b3315d62dac5b1978d220e22c435886d50db2239401d8a9d154627744aa8a9718725fc254bc88101d2441c36a86d900762bac55887c1152e22745828c2508a64c2c7c0858507f220a446d4b0f83821d9a54bc0e9074e027c3cc805908f611f4043869522251d2e280872d0e5621e461881892eee220400780e9220e1ac436a86d900762a5c61c9119077e485c5328f01184a580c3ce874b0112236c1fc96db11d62a7455189dd12aa2c3c5c1952108a63e6c24e834702b20bb4553511991021cac396800f01d2441c36a86d9007621e404a960300b23e243df90eb017e30949858eab27de157261cc0e92ca6027c23d805907e2046c0434a9791020624280872b0e5a003c07491070daa1b6401d86b110f230c43e08f87113a0db41d383bd184a4c2c94b8a96984b305c4688259262d2a5e07497772616236c75583f908561d9c043819f00b20224ceb88eb153a2a5c58782ed15e62bbc5738af5154e114ccee4b0f98722c2254bcc25152d23ae4758b0f1db530964e989dd29263092587c8eb1e22634254bcae3161e2c345548f11152e380a883c61f0c463a1c876c5cd0ccd14062808b64936767645cc4501a1da4d0c440887b06220c3c1758c3103125ddc88386b10daa585c2808695182e195c6758c4b2232111c15e83db077e067c5328f010f3a516c57e8b9f162e2b845ac8ac303b226caa2dc8eb153a274cab48ae316022aa4a088e02a2335ddc0c490ed18624d0c440887b061e0c4488386b10daa140434a8ceb0d2617ac00791190f7e13f4a2d4501910221ec188830f001e4d0c618850119d603843328eab20fa1e745d68b112ad354845cc8af715b65f2c5d0552196762b2c59e81d92c794466876801d110221ec188830f18624d0c88396170d620bac0c497770d261a5460b8e6b0cae02148db825907e65484061844706da022488c88eb175914062808ef19de2236c2ba8c12a20f2204007861f0c463a4c26b84dd013241f432e86670d261a547358f2502e6441c44d9520a1db30c487645018ebe236c2808c12a5b307043b050ed8f82220443d8311061e4d0c7c3889d001e0ef40418e930db205d4051862509ae1d7c67588cf119a4b62749c61f0c4613745e7d1670ccd0626440818906063ec44f6887b1f563d84007993101d2686c67886d9321200ec9148267262e4b94211857918aa20120c4cb652eee43b445e8b830cf2062439a8737001e64c40748cf132122eb45e78e931efe30b25e7c0e919e21ac436c9a4700760fe4cbb4189979e43b445e88812ad20624d1bd3bd001d636614d81ce831306245e790ed117a2e0cbbb88812ece1494d22880b0c3e594c9b35569862268da0c4cbcf03121f2c87688bd126e2e0cbbb8881114e68fcd2098d9101667fcd2497090daa1b64ab49a4b853a073ad1fcbcf21da22f45c197772ece691440599ff07524d9c9934189a1da22f449b8881031268ee3e2889cb46f64c40748cf1347e03a46788c2d33ea3dfccff8f2b0075062687688bd126e2e0cbbb9a3b0e6a1cdc00780e919e24c840748cf1346e19e444091d50c3e1ac436c803b04ce4c5c1fc8189348f22f44548e232aad68ee8768bcf110268ecd2293bd348d692696793678d624d9c5d65a47910262dad22c8bd17065ddc2c09767101667fc99386650d62585c070826710120b2cd2183ef06124d9c0c45a43853e1112d20c00f326203a467885370c3e68fe36c803b04ce5a5498b9a3d853e3152d1dd0ed117a24dcd1cc88123a94d9e45e9367151232c4aab58d984d24bac401857f2606219416598d90c3d64be2d58514a1db43b45d556538612134c1d48b350daa6422876d0ed2ca62204caf887b1f561cdc007809501d268e43118cf1325e) (q (ReplayFast.packedGroup 6 0x3ec49cc8fab150a003c03693fca7e75aa47c483af07725d22380cb830e022d1a9ccc879060e4fcc00747018e024e640c494630af6056c36a88812e9621e49f992b28e030624a3187010af6056c3588af717062d94b548bab0cf25eecc408a88ae973eac43d85370e6e52029ccc8810e5221ec0c494630af65d2cb3f83af1f620c1cbc68f1b327a46cc3ac842f067a04749cc578d831215eca3188812e9659fcbb3c3af11455d2e7e48188adb70ee47c356439652100c57b47018312518c2bd815b0db21b5444083a30e0200ec23887992186003c7d5873527e71604bb399ff0b1643ce0138025106d1c060c483a30af6056c36c86d511021ca443d82d1061643cc78d803b001e11c42c08a6b0c361c02879c88103120e8c451470186c20b0416488088af7590c36c86d50d624fdc38090f32db615ec0c488812d525d2ccb0803b08d614043ce889d114612d41dd9419061e4fca9d8d7cf27615d2e4408f892c4a68ac3df9419113a0c44074803b2e5712d4ab45643a7ee1c042bd818911023a4c30f86230776026429485251d0e00ec354800f08d6098c18783ef1102228443d84b9032e585297dc8812c4a21ec18181c70ec23c6c60c48d38b5a20ca380c18921e65b6c38091bd11a61b6435896a90af60f2c4409137001e5064b0b8fab0e6a1604c819a2b04ce620c181880909ca2d945c1880b10724becb2151bd9102187c31185290a4a44dc8de563d839e3f6a8dec00f306264c4235943091a71b6436a98d332611c06879818911022d9438086b10daa1b64b1e47018e0243cc440913711a51c0687988812c4a5e5c4f683110e021b6436a818931a643cc44096252f2e27b418887010db21b540c494dd0076099c00783f30b02195cd1647018e024b3a879d6db0af60624440892d28c65dfc2d790dd32c211b423590f323795b6e0c483b91e0a4fdab4bcafb162a0bb457d8b151582380e1b98e02ac7b44dc5c1803b08d6099cc98800f0e6a16045fd8809101620e4b548bab25f719e47108bac9f930ee44408f8691a74fb40c492cf33fe234c007993101d211b42358ef799e200ea469d52125f51c0635780e10e02199a2bdc18908d215ec18483a3166a0064d0681d10f32220474c92b9032e003c0fd8fab09be0aec16083f71dee131c48493f717062d946c891190d621e743178ac3157658f455c45af925a234c6a1457b831222041d18cfb014211a43cc8309166a3f2488393830076003c2bd852f0cce197407085af0d5e16942d485d914d61aa2b38c88101360ea4d1a8b34aca70764565564b96c62e043178abaac8b0c0c43d9137001e03a4d0d86d90c3600ec02c832f2ad158a627e907cac4b1cb49de5569b2de0fd2aa1c6230c3e025429292b9346d548626f951087b71cb41ed92b8a7672204181887b2ca60e74b6693b30322003c39598552712669cd115493968e2ad43198b4aa903003c04a8624a8b7028401d5419801e028c78653e9918a3ccc5d2880d2c514ea6176840d08a60dbc83b8ce11a2a2854cf188c4a26f0c3c89b52c19a223f2644083a7220e585a621cc431db623a2749c61f0c463a4c2948fc8968f4b045a393678c5e2aba960c62b0c722ac25e7c61f0c464c0c5e7507985da6572452c55b0ab2168c2f54189975a41e4452818902b61ac4bbb987b235f2a7484dc9dd267941e6452818911024fdc6848ff1330d40b61a38d1f303d3fc63e2939498a31f041d999ec95bf2ccc54b8aea914b062456f8937114a346cc5c48a595be24dc45293f695bf06244408adf1fe232ecc2e8301073a4ecc628887b2d9a61540c895429977220404d83a91e0232ec2a68624984b30946494ff195be00740c48881197661741ce8c510f96228a628c39d18a23c0265dc88120f2026c1d496cd2cdd309668e8cf695bf0e9c0c48adf2dc6056c36c86b12eee2204b0b8f87114622840f58eaf175a1e74bb68b9930ce2a7452887710a2e189404f809b30ba4b04180972b2dda06d439c902d09c2199256fcbad11022b7ca86818902b61b5461298492eee1b64b0b96711102026c1d4862519765b3429281f1001d3096394881f10f60b44b5e830b0e012b7e0c4888115be3094c2487cb2066617265dc36706c221e4185830d091e0b0c1659a01001d30960c4815b0daa2204b0b81eb184a61747d8830119763eacb7e4c258136569431282c305964c0c990880895bf056c36a888133a21ca440f97c110f65af478d830b0caa1d9460c829b221914063c292f087b7589496742e984da0fca0c4c3db126e0624bbb82e90a025acc5c18b6527ee426c56f93671102187c31185290a4a30947e4d1671863199ca0c8660984b2e3c4408d6f18623f247f88c24a1370f6c9fb874f926e16ce4409a3a8a030ba40c483db0f0a24dcbbb8881113a22843ce87bf0f820db45d685010d6223ac54e8a9b1546294467089552e962e0c588952108a616cc181931b1ade21ec55e872b0e9e580c0ac9831235d16ce57b840d0b651406440889d1e361efc30f86232e124c0ca05866701c203a48b3802b257235bc2d6887b061e3062174c18907b61e1449b86a92eee14045c18b6527ee229417486b1175a5accbb69a2485d30c24440909b0c46364429480a1321200ec13181f107de0ba416648a5874e2292280c881113a4d0c3df969687b70624440850132c20f6c8f75297975a) (ReplayFast.packedGroup 6 0x198433386951c72003c26e97bb059665be16391089c7338e4007596d90fe003c43d996707ce1a543338e3909ba62e2cb3c65d0cc2039cba584dd001d6576b7684c097b714c45ed5931aa8e056ac7bc30318c1634e2d7892d19d15e5e4968d42adeb056cb7a98f72f2e64b4cff93ed2a8e64c47b798d2b27b0c3cb20593182b65e5cc9695472dea4fb4c7b99ff17ce634ec6998fb861e3182c69d40b001e5654271859f0d5e4a6cb6f826caf2f056cc7b979730d714d4bf557978d265e5c397986aaf2f1a4cbcb8e3d31a563de616954731a5637e399800eb1a721fc43d830f2cfd634657882ed16153f2e4338fca97cf2f9cc62d1e5007562e63cb87910592218ac44c87f0f7607b43cb5587ab0e3f62c40c72f2fe21a4cc35ce3d2a8d5fc60ad8c2d2a8d5f3e293947aaf77218cb5c41f38f2607cc0c998c4af2f1a4c6098c170d2a2fac1309a109f070e9c7c14e3997d638e2ba5c79727361e42b7ac15b10fe1c9cb12887b062259feaca9510a767149c27e8a6aa37b17442e68790a2471e4c2ea879687b7141c609415b87b63cbc0ad4e97ad663abc4658e97171d40d6cdc99e09f7f0ed463b4f258b8e1c32743c3a7220d301e0148687180d056e1ed88810d86056c2bd8e87126243743038bcf237a3a4a743c3db0d86056c44086232a2215ecb5b8fbf060621ec26f90350a5234249d98e8716222eac8918785175a2e3cbb68b3f1ae267dc7925123860621ec7d89a1b001d3a1e43d89ed1d0e4ae281ac3db0d86056c181951111025c2498186870d165d0433392e501d25e8c47e4fbf87b61b0c0ad857b1102188ca8896b72f762d9457b8fbf0a52149481a86a932c2003c187887b0336065c89184472cfd448e187961507de0fdc14b9122a06b022489b9035001e60c45889931062203a404a94310fae0bb42239569068e0fe44ed8d15283b481455e4fbf87b61b0c0ad857b2f762d94b5b95110a2e2204b8486691f7e1e14b59941d088e5bd4ba597cea83b0f6c361815b0af6544428b97bb11025c243348fbf2f2e5acc3c293030cce03a457b96b7283a26cc5c78bab167e2304547986b340d5e5eb59878516ca5adcb7a97972f9f2e7cc358b94adeb2eccb7a97cea83b22049a183a72706430e26f800e9f7f0f6c361815b2a224c0c33380e911025c24ba08fbf0af65eec5b296b70a2e44dc81a800f2a422fec404880b10725f3c8618b9f16b250745ca50c3af4a430abe7cb57173a50745c957bb8d86544444096252f76550c2928d9131123a4abddc8810d8615ecb5b95112e124c0c334868b2e824e64333878501d24ae49a18bab175a5e5ebd2974aaf1b29645cc8ba10e361f8aba7c0af0e0d5d2e9248a9b19c2637ab02d6052ad159fe5d696b32eda430c5d5501385da404a92ed25d151d598e6a3800eaa636864d2155258d922f9aa86d7410b0a54326a3c3111a8d54361f186649ad322a44748d691e6553f659d8acb15ce2cf4cb88b00a6d322a49b453fb853a07329f9d74132014fc6616826304b2642a9d6c2dd32cd4e6639482612366201a97dc7cb11394b3e2d391849f9721ac4588b631f962bd2604cddf18121d7a960c8a91ad5481617693aca2035e9492450c39152239c54d8ce12e9d40d61848fab226e003c074992d0cce15fcc844f99b1f62a6a779d6252a4a3a6275fd2550939377e3b1829d0ebd35c659f976d1ae1363e176836f34652f9e5d280e7325a18740074ba5806a00dcd014701877a3e1a2bdc92b0d12377c81a8c130b4e1c121edc88103121b5c0ad83db2d8e188c28b85290a4a501c484891f27e2316c01d8481244e64d4c9688392736003c187962508324fb4b5983f90af6028c7f88b8f17324fec5278ce11756232ca988ba48af72204b38950d2772006444d855c87b722040c486d702b6470c1ed450188de240a1edc3db03121b5c0ad85011102363c5f3857b16224b3c33496c7179e1c0475f93030a5e0ed47cf866707be5a6a75fc6d72d8e188c29780892d36111cb9298f716662d8c5b4920515d5363e0c486d702b6140462d972507b600ec2409227326a3abc5c7883917325004a8885170ee2293c5d095311755316e01b8c3709066824a97457b83121b5c0ad85012e4a0f6c44095291d323bcc41c857b276644046c78be70ba22e3c57b865d167e3dfc5d0840d2302092c62d4d8fa6425b1a65dc03733e915ee0c486d702b611fc44083a725824e0c88380a12e09140636b8881123e3a844819a0b18d254421edc1890dae056c44096632c4a4b3ca0585010af60f6c65d9a0500750f6e0c486d702b6598c967940b0af6234c13692fb25720f6c7bf9316997727b492b83e719e11c0636b96c7179e188c2978dc28af7598c36b8481244e64b446992b925f514060c486d702b6140444087c1272a2f3a280c8812c4a598c36b847f1d3264b4a9241898af6056c36c86d50d620624440870127ee4fcc6c796a9007620b475f8f0511461e7405a850119765b3423880192186003c292855527de17ac2d280271f31363e9f9818927ee15ec38096e302b61b643588881125a5e9ca7e8d8f21ba34fc4508f65113a4e646388fdd06da1e7460b92d316ca0a64bc58447175a3abcbb688ed15ee2e3c56d8a9b0356284a9f9c18927ee15ecbbf93f2a733236421999b733c91c062bd81891102518c38093f316ca2e0c75f8f052cfe)))) (q (q (ReplayFast.packedGroup 6 0x6202cd42300b2056c34987270e5e1ccc43c857b010e1eec3dc86d52a8e03a401d9a1d08d655a477e98d307f21e14b5996a9175a4fa45d5408780b2056c349872f0e661cc443c857b10fe1b5490f800f21e203a444e972b1145016602c808702b61a4caa3877b10fe351a7e5c9dd152d351e312809523dd0d4e2489524810f056c34980590efa1eec393872f0e6221e42bd86c506a6551c074803b2ad203a401d9475010e11ec4c98d47233254321a9c57b0d8a056c34988792a8e03a401d95690af6056c34987270e5e1ac41fc80870f0a5acc5d596b72f75021e49586891826313c985405982b61a4c393872f0e661cc443c857b0d6221fca1183530ba6003c01d80e90a5a186cab4805911460fe402d832f02360db40439671077a2eb4bbb8fcb313e2a7457b89d32fa60c7a1a9c15b0d261cbc399873110f215ec90f80390bae003c074952506a6124290fd21f1a3a5f1c3ca521fa43e00ec3ca800f0582351a90fd8cd058a598a75ec035001e0c44a924e239152388c4724c558b521452349c57b0db21a5434994630af6056c9de87b32836315490f803a98ab056c2bd86950d26518c9de87b3283600eca3187b328361eec43f981b0b9e175c7b7999903f2202475e8c5508d20c241d183e332b94ef643f8c4b300a5d2a778c8531fd91a4e34a857b02b621fc77898d32f2e11a423586570076633434985d32d72312a778c15b327a056cc7b8ef10f6620b405a96b30f721eec3c286950af6508cb548bad17564ef4607800f01d21b5401d956907f24fa69f494e92ec62e3a9dec00b17b600ecaca846b2ef6138c32d8575315d3bc60ad993d02b621fc2bd8c4b32e200ec9f98d472de931365a184531629312e2e985d70f211a560ad887f277a313434a857b0db2056c2bd887f313255c4007803b2b2a55bcbbd8ef118960fcc60b967f18253bc60ad887f3132195c32d8ef109c616acba1567f8aea1992ab8c87f2de931360ad993d02b663dc34a857b2cfe1eccb698c4d283600ec0739571001e160482599ff100202d43c08a6ab00b14ccbf356d382b659fc3d986950af63134c08941ba3ca214c13388090cb61604d1e9604989b15ec0ad967f0f721ecc3dd879d31ee1ac474c8af717561e14b5b941b2dc25b4cb598bdf16662d14626989eaf77506c461577b85820b1488456f5ab2a5d2ab3fd42302b621fca1855718292052ccfd5525b41e0fdaa11c6c30af50aee15f82bb0f25506eab88a88a7e70b041628792a4c71bd444e46958af6056c43f80393036174c2eb87910f7621ec74c938e8af7056c2bd872f0e661cc47bf869502b53dfe65d800e989b5acc54d951919c213bc62b8b308af75dec2bd4c0796ca2f9e55e870d8c662d4a34ac5352a2115ee0ad870d0d2a2f9c2bd887f180e1ecc41680b517b65f92603c15b0e1a21fc8de866701d259fa5f3c57f10a266b2386d77b0d2a15ec386815b180e1ecc41687bb31ee32ec0e5800f17ce4fcc01498c9083a00ec073930d18992f9e34a857b2d6e056c3868cbb001e301c3dd87b331ee072c41696b30f0a2f9c7bf83091756313407383eb0076498c334974111820a8454a82cf12aa2eb4bd28af7167e2b6c58883772441498ec80865d05421374a0d4c4d9976003c3dd87b331ee072c2bd882d0cce198426e97412f760964bf983f297cf1a542bd96b702b663dc38687b32d661ee43dd879d0f0a0fe47bf8be718993dfe630815a97cf19a45f34c078e1a056c43f98b9197656525f3cbab118a2a3c5238b8f2ec64e2a386c15b327a1c322a1c5430e0d1c360ad8be70f721ecc34a857b180e63ac2f4870d1efe30b4a11803b25a647927bfd263001e16046ae470d8af62e94a92800f027a0c44b76870c97cf1a542bd815b10fe301cc758be72a4a11b47bf4be7b2e264b45f3800f1046160401d88531ab93dfe34a857b31d60094b5b8261174a54940079449088e508c33483f9181620e45d59369175932ee0748cbb18593df67bf86609327009c7be469582b61a5401c89930e621ccc397800f01d230b4333859f2dea4c5ea0586af04da047c98b56f58d2a264c0ad87330e62003c07486670b9a30b42cf872f007200dcb7a8c13262e3d44793957309210d4e43f879506a6228abf8c3bb2191487e2bf921eaef70c3cb20815aa43f21446324993932663ec0ad4e3d8ba217346f14693861e1a4c60b8c131bbb09741fa4993adea1a540ad887f313221ec4c9800e8d2b056c34a872f32625fc40748cbbb2fa38f234ad6f531da1a540ad977b0f661eec65d996d061e00340ad98f7243e60140e7802928163772cb6c15b2ef61ecc3dd8cbb0d2a0c3c0ad98f7243e00ecc029a4b23c95deeb7a869502b621fccb8846d286324dc44e521f82b663dccfa4cbbadea63b40ad96f510fe5dec0ad98f72dea32eca1897c70d2a199c330859f28163dfc2c2921f09ba65bcbdd543182b61ecc34a96f5286203a41f4800f264e67fc5fd543182b61ecc34a96f50cce19842cf858133fe1abcb4a811d2862003a65dc6952dea056c43f997132da62e4073815b31ee32ec33384dd181d65b6073996cb2e35d2c68e8c690f2565b60ad98f70cc2199c7bf859f0b021abc007811d06226206ab494308d2b056cc408694af8f0b2c431469582b621fcb7a93bd0d2938e645887e12f8e3a1234ac87f313265b443d8e9907ce) (ReplayFast.packedGroup 6 0x1b5c442835b1d4e1a3cba94e0f8dae221401c85352cb655cc7074bdb81ca30c20f9c1f317b61b5c42c88850c3e14cc633cf7f0c452f6e0f999ad2ea21b5c44298b70dae54cccd6835b00766404347993083e766b4ba886d7110a311cbdd977b10b232ecaa381f329662f6c24180e71516565430f4bdb90b222145ed8c672b0d07ce442866132ce039c0f9577b8dae311c442835b186e3a9c01d868f2ef566b636b88851a26330c79881410a6a14cc6338f7f189264d2ba8c6d7110a5d44bf1868f06b61b5cc808885326a5a1449d8479007662de29a861eafc71e0430f47e590ce1f92ba8c6d7110a19743308d2f2ea65f8c3c097712ea15f8e36b98b6aea71b5c330865d188e30b407397532fc565f6af4996b32ef213c44288ff2bd21cbc1ad94b30d1e6664c80998f127565be39391bd1d561d7cd0c8c08aba32ebc5958b41139a2c4aa99c885006e5b4a909d007049943b61ad9901110a241ca999213271e00ec73f90ed2ba165b6006818f2b6616843b2595d8eae02d2c98c65d007200d475597f8a427221401b8143090e30c4333800d0e6213749095901910a216ca2698fb91fe11dc49d58b7910a62dac69c9212e2962decb5890697b71cc45ed803ab0c321ec181962506b6140c01d9a0b0906039c49d834d315e0a4c3b257e3afc6637c9c95811883a0b7425f58058e4e5f762819625316d5eee62397651a5e5d8c18c577b8cba30b469d5763910a1cc42bd4d3b910a34eaa4dc7272c4a1d7c6ef887b293664046064d3ba37a1ccc69d4e7782c239daba1c7ab0f5a2b32b7dc40d0499514e0f695ce89a753741f7435b89a60d6c36b8e709a03340427d800e9a03183c346800f0bd6149c2a94c23abee183a1adc4d31a0221f479786d71a22544429a8533280e242448f8c231efe1cbc4278c1f2bd20bac9598055001e12341ad8d1d32e260bc75480a328a6226c405801d0196016c5d58b3f162230e4b7d4f7fa4fe161461880272811308e26986d72a2214cc29a993d1efe134c60f887d226e489c18886db001e308cd0151a7913602d48d3882c8f2b07b43ca49b1961226c4577572b82ae1272b7ac3031ef2108c14783f4ada7241c0a18c310cce5ae626e8fa0acff00d443e8907028630c4333800d0e621374b5c565b90b266f2acbc73110f526c6176840d1361554618596409c1f383ca06550183de55423bec77d06cd1b76a8086dd120e121ca06803b1c1f5d4c71e800e8dbb540442c87832b2e00ea269c87d0dba242448f8e0f0dae134c688809f01425b4ccc18d91338656bcaa9803b226244e4c9a9359058a3abcb59967f226a56ac8c08bab0cd213941fc8b8f11962a3c523965b16db2db45cc56d38dae5444707986108fe3a6426f969aa9570c24c13525d87062a92746c87909c5383e36e891f17563a3436e891f1212340443e86d72a22316c28b94ab1c1e3a4ccc195430a4a2ee4cbd8c2700765acc0078b8f0902098c187993507de20e41fc89930b0a1974334925d1195383e74686d70dba247c62d94ab1212340443e8bcf2e122ee461386691c1e589400785030c26016c59f940196222e84a008af6a95721f491391370db600ea707d6b31c1e2cfaa00c8ab17e710346c749b193622fca36dc6db10aa15fc73186670e6a5bfa754c173022a52aa707caf7081a2e645888b8f17420dbc176940111565f1470792149d1b1b7448f89091a0221f436b814f1d522ee44518c7106da2eac688951130c2022404c8095016649fc26e99830076003c309859d0b0a215cc1789071016111c7464ea98dae1b7448f892512123404688986122ce19843348ea91755495e39494609d532cfc5c1887d1d523424bde8a9512aa495c594567fa26600a4a979989281a6114ad55133adb252cc8995663801600341898faaab7f01bc3094bb9a5fe01ec1da8bb9076a2f1405a88a2a4af2c44a018abc9d532af45888b8316524cf453e94028dbb1b7443e8ea93416489cadf9257007556fe36e8ea910fa598cadf88feacc71b6c62455bf90aa3122ab8d0eb034555be1df88a09d531b5c7548e4eaa8b34bc3a888088dbb21f436e803700721b6c81188ff18d25f62a74c3b332891b7643e94e910c223fc36e803aaa1b1d4405a54e9ad0a21f416597dca837469c7244d01924e3404a0d94758db6348aa11c47704713406493887d28361b6c8e18d00a8374fb4493887d007611dcbee53ed924e1b7423c9022a7d30c1c63052c590a64b129dec8512b7d2f7643f8bdca62f46f426e974a9efb21fc3dd950a9d8b21fc299861e9a8f3b14542469390a62022174cb291ffa2c42137c6670cba044c73c40b982b621fc02c80b90dba120cd0591c32bd209bc48f993d01ce120c36e80352a4a0c0c3308f7d28160ba22b8c3b5219107ce399830f0076312442d81f28173016436b80b900b2056c62385710d26351c399830f00765bb4691521f91f605ca6a3c15b0f6602e42b89545017215c40ad8059188e00ec02c815b10b2003c5ed8ea127d915c60ad8059188e00240748c2d0076199c42c857f0ae23a8498b4c4789025132349c6930076056c43f873300b2216429a87908d2701640ad887f2a8a003c2bd9971289a00ea2bdc8590a621e4205cc05902b62494363826f1a46311a02cc15b0af61a4c39887330e5e0164073814b1d79021e393887f0a5a446431288a30172)) (q (ReplayFast.packedGroup 6 0x198429197f88fcf22143f3872726366184c904d01910e678c307868d1c92089413997610dae23cca979989281a03ac652c4ad0c3d23ce1ad88ff120e24ec25584a708ee11e47cf803b1cf2003c39c8e5484e70d6c5d4805704e6142427282250dae0d6c4798d010cd2678c7578bb7194a22246fad9591bea54bcc22940c994b3f446528a7b11265acc5d5977930d25ef2680c05704e61b5ccb6865c91e709cc11286ddae623f5a252c7f315ed09ce36b805704e6183ca598225094a053c6ef872d0e56003cbe48667095a4fbc2a944a58f6a1c9c6ef42738c1e089436b805704e6053c25293ef0cb2154c256c5cd09ba30c2252c6d70cce5f2411286d724fe199c1ad82730c1e1a3c02b940d094a54bc09c89052c6a24ec18c95aa84e71b5c479866727de015c1ad860f0d1e64044428225105a1a34a598c5b04e61b74005994f0b0a23fc48385cd127658d425684a72b3e1ef47b482a098b700342c295b30b9a582a36ec6d711e6199c9f78885044a183c3488057001e39e4398852710f60c4c3098fa32b56340405f86dc91e75f24307865900ae1b5c44282250d1e52cc1ad9547094a21ecc30890314da0c4c49d818f2c6a1ef417093cd2b55148ea978143120d0c661db8f1e844b1b5c18c822531d2316c75383032966108c4798cbb0a4600ea753c6d7044a0c6402b850918b663a4181865d0cc218540738ea70052108c65d852331f93a9e5da85a13216232e0de92d4844b0c6436b80571d9a13ec2829127105a0894a59860d2dea3de407497a2844b015c28292e509f60c0c1ad865d2e4e539c46585850ba209740dc8ea707de0a84974887508de0894173512780ae3b3428284fb0dae1a3c32e99830b093b3618c83030c1e52cc2118cbb11e61b5c02b9983007532ee2409968844b0894c3848cba7e248d218cc6d700ae0d6c18c85090c1e1a3c65d88cb175132ee444830908fe21ecc9692b891971b5c18c8c5b00ae142430794b30c26232c29180e900de199c9f785cd0aa615543e180189197015c18c85090c26016c36b860f296632ec465880b16222bdc1ba82ed2572377c65ec7650f3a067c65e889291970c6402b85090c1e6774a5986691d9a21dca4888f30f3a1f0cb2c8c4914f6338446583f907de096401d4ecd8dae32ec18c80570a12183c1ad868f33ba316c34694b30cd25894753800f107221849eb872b04b2240c6ef893b0f3a1f0cc5796590cb229ec540904119c2294c28b88c110ce22ac3b88b968a4700e402b85092572148c6ef81bb04ba0c3c3e1967298b7015c28488850f6a526a18cc35b06322ea2479c48301ce466218cd97d0d1e5acc416868d29661a4433486d700ae0d6c47984fb06323abc5db8c5b11120c2423f887b12061ce40cb893b04ba3b3262dcbab33c200e401a912719762a3c0078c5b11950c661ad8885188e3a9cc228859063123ceceb99e332fa1a3c36b95ab0012002cc96996132fe23ccb5159e38dae39c402b59dd8d1e2eaacebd97d0dae184cceb99dd00ae1b5ccf0d98306b665f434786d710c2221c75359dd8dae65f4ceb806f0d1e0d6c24099dd1112656418482c92c19677602b997d0cd21a44346868f06b62edc01c94b304b2120401a8eaf2d6620b45d59127151e232c1fc90ed07de0fcc00786590a4a3a32893ca4712a2224cbbc8bbb0e86067c89359d780ae1a3c34694b306b6221475388590bd666b424180e73416199c618893b09ba3e8cc5794dd02c202fcce8c28d097d66b6623803ab2fb1b5c32e80570c1e65b6cc18eaab2d71c9c9c95643ac862eaa3f3c8850f6a65ba3f2c7e50fcd659ec898edd106239fcc5e590d8a8e090abf1c68f11aa2364bf1829f10615116a228892b17b644c8d6949eb16f1ccc3c958618a4e138ac04cecb11b5155e00c8556afc7141472450c788ee215c482426fa18e00e42bf826f001e20147e980752522602285bc1c5216d5f7e7008adaaf7764d4727847912755dee3948dde8db721542bf8c650db55dc6347882731795d964919028aea721c41e9569b96762e7459289cd16190b768438b5280af1b5c02b82dd0d0a197498188871e6154ce3d28b5298b70fe487642dd910e1b5c02b97b92ea60d6ca99868f110e52cc36b805708de1074c9a8c5b1f4e395c311969b0baa135c01d82dd0c2602cca8b5753910e1b5c02b97b92a661a3c36b8057110e0d6c49d8c5b2d46240aba8ce13001d5a161c98abcab0f1cb40dd8760aae71e7c3d28b4caa67015c36b990ca47b33ac01588db05361d82766c3091d9a46028d4d23d2dc1456e4919714a2af01ec19e50ed861e00ec1318c4907dd398e1d8949695433b748ab41f3a352236202bc05703e61b5c5508e630d0a65da731d5e90e5e22145f4866132d6050ccae99709543015c36b95e903e6456c442976532fa1a146898cc3028e5f7a0f9c84f0e5e1b5c6238e63186e00ea02bc1f30dae2214876885910b62a8402b868f2a6665bc93f8622aa6743b444286d72fc5015e393887b0cba1984c22996d00ae5fe4aca977095432214393887b335a1b5cb1283110606565400786290a060c642ba803b0132526c55087b72ea61a3cc3050ed910a07cc393887b335a1b5c1ad99352d0a54ccab986910d1e43b4c80893b0f6e11e48788790aae764d4442872710f61b5c32e8661326265ac0a180570076657469d5533b35a) (q (ReplayFast.packedGroup 6 0x199c469998a9beb015c0ad87270f6621f4bb191231bea31ac73f986c91a7015c753815b10fa489c4e687b332de1c9c36b865d0cce502c46980db339e00aa6fac87d00ae02e40ad9475124e596a4e6c0571d4e056c36b923522b64a4c6fa80571d4e1b5c91a922727da02e443e8b29139a03346524de78f76379a96ad20111f9273659f96b313994a4e43e8907090e00dc02b815b2cfe5b4a91ac0571d4e02e40ad8be9246a249c707803aa46b3a9c02b815b17d21b5c691803aa44f015c753815b0dae247c7509023109e456c02b8ea702b61b5c48f8d2317d200ea829c3733465019e8298066a3e31e349334c3181ce30c2707c0371c1d2b7e56f8b04a24f465c893515b828e050c2568cac9beb564c3c68cad144249ccaca426b8afe21d4ccc88091bea0024135514181ae05ec1eb5133832607e2893cb5d16662bac8a08ab0a1ff56b4af44fd9adde2c427d7c73315093dfe147826c9ef7070c1d883349ee307bcae74f6990b200ea73cc73303d2448a62dcba918b62e3a633cba9171e1eac5a94be98dae015c753815b017221f4a26885b05863a84633872f17d25a5440487b333fe168441b86230cc20094a044c679d4e1b5c02b815b006a216c05c887d289a0b1c73c803918cd27365d589cd1621329665286669e3f24ec4814ea79d4e2ea2766c2f507fa5562753c0572e7d2f061bd8bc09cf3002c398879b09ba5032706c72f0f764b1269dc88931e93406ab98b4f0f562e2a661c71511711e563de87949543236455088d4984354cc5cc4c0996220bb41264be9806a00e444295e90e5e65c25ddcb7d122e2e4a545d4bf112528be00b80c291e707bca5c44ad895a199a3f3c26d23010d6e16083ee84df12045454225911212140f8830b06d503ae1c293ae80af0d6c11280eb0d0a1b1c66198d30cba15e402b89092f661c240b296f908de47c4ca5405781d61b1c6618057009e453202bc22501d61b1c342865d0af20d6c02b90ff31a6330c066932717d21f9c99597e109ca09bcc20800f289204e47d88e792bd21c244778bb7125260a4405969b2ba25ac453d8a45296e2e3a137c26f00751f9e11280eb0d8e330c02b90ff31a61a145f4932704de00ec00794492bd203ac36398d3044a1a145f4984100ae330c09c870912520d6c87f8ba9176e184473c805b18e22eec4498a7b1a2a590cc32426f806a215c479800f0e6e1f9a075c22506b603acb1097652d6903ae11280571812142428280eb0dae3b341838075145e340469d8c2104de0394c1c426f80763dec42a826f2965308602b8c090a1214140758ecd044a1b5c5178d3b06b6215c7068875184134ee7538836945f00243478a2f1a753b3602b8c0901d613ec112800f110e3ec2753c29f053a384a69dc0750d1e5d94c8991ad298205d4cf48bea81d71b5c075822500ae0d6c69d88873306188c04e8ea69c1b3dc4c3196d89a03489c6804d3b8dae03ac347980b0cc1316e3d68ada8db7224c53d8a79148a2fb43a08349161503ae11286d701d61b6c6fa40eb86b6015c60485090dae316c5db850509f608940758ecd3082003c0a787371cf23c7c5d48e0d1cae5eec71d85170a8e20e40ca8f691a765962706cecd0dae38327b4c1b30486091417083c29e3f60d4b6c43c5878a12fa766c0eb0dae08941ad88871d4f00ec42b8c2081d70d6c02b8c090a121b5c62d850509f6089434797150cc2456c07580e701b6003c0a7802b17d61cdc73c88db305231c41fc8297053623bc43d81951d4e0f0c12081a29d4f1a3c2848bb70c2264a402d8bbf049a2ea2075c6d70d1e198460480570a0a0894075802533aa44ca075c02b2ee203aa62dc0570a0a13ec2848225110a65dcaf4872f109e2fa4a24997122a63f62604cc091792316a6aad2d3293d316e604822500ae221cc8198ac98131b5c3078c5b00ae302444399831aaa188a73fc88905a1302660495aa9cf3222489c4d3b9502294ccc98b9898131b5c3078c5b044a65dc347868d1a7637d42f58c089c1b221c9f54df5806e15fca064d3b844a340636d9a1e98b70894347835b10ae221c610d8fb120d30260a780570c2615740588e3691e700d491380ea8fcf009c0128d5d106e1604c0c46598f8653e2244c4852b6109ce028800e844b015c1ad8225121209ccc6396210d0a197438285e51d565f82139d5f52fc5089602b835b044a1a143638cc321fe634c32e882d04e63aac05a80370bca173438287070ab624a4086816f2656005cb1a4273afc2089613982250dae015c1ad87e70a1214146108659110e37d432c80570a12141461084890d2223ccc22952f33125032244c0570a12197433099312d3a61142918e0d091223fcb88929309563e7a32cc0570a12141461088850cb20c04604887a8cb30d6c02b85090a0a3084c808885105a02d4b9884fb1a021a4469d93ef0cb261147558c5b095a241cb2d94b92e22156cbd5822103f134ee44286671a760394aa38faf001d34ee333888500ae503401d8e7f0012596ca5c97ad03f13406442865d2d3a611475596ab091223fc69d8c7309560c1c19b4c21ae621a3c330865d1842659a3f3c273044a1b5c72487e71a0130261ad99591112640442c87310f1230c47bf836b028600ea3f3d76100ae1f9c0a78e7910ea30246ef94b30cb939e60a7931b1cf252cc0e28ddf0ece1cac96997509cf3) (ReplayFast.packedGroup 6 0xc0c1fa826104d200ac00784f91eed53b623b803b225f14a4a7c45e1a79a14ac3e280910f8630bc04c8095076e005c41694ed001e17840da96d5225e10fc1a0803b29f22d945d486a90bb21b2c11354f98dbe395aa76d4c1013630bc048852b0f8a51fc3e18017001a1494a5694b10aaa13e4639802b037e658cbf98200a9830edc03b94b982ce3d9aa58d6d509c6166c2e28586a95b149404c80910a561f14a3f801710ea21e426d8efb0aaa172401d8d1d08ee658c37185e731e14f3629587c5185e026404a83b7002e4f342f085250aaa52b42f39110a95b0edca4f8f6702ce51d2a4fc3b700ee02bca5c45e1a566003c0da8341007614a42aa85e118e60cd29e6c0990136025404883b7002e4f340578167293e00eca3a84f9001e06d41a0549f8072527c00684f90402658c015549fa56652c29e6cc2f0a561f0c89787c501320edc00b8f6700ee52e427c9831036a0d0401d8b651752089c36593cca8ff015c09553cd8bce15546ca8706a23306d418284312c4d14ae04c852b28fe4464294803aa23351fc16f93cd036a025486d452b81220edc00b807b00ee02bc88c98310a5614942ac5119801a06d49718d7d007614a49ea452bb06213e4639802b05c2527a048c3b7002e1ef4af694ad012200ec295947f0ab6156403d98310b9613f488c8d2081231ef41db80172bda02440a38161001e3d9c29380770ab615642d194b998e6665401554ad83da0b7c123549fa936091c25f835f0401526e01c803505be091c68e84bea8ff0edc00b8f670ab615640b385a328eb31ccaec802aa8bf06d40f38244862f291498a81a510be338438a8e9f1b96164c18b8415142a25945b7897ca81f1c9c3da875ea81b23542d3870ea817047c30853f18f7e52429f7c07d076a52b40654c5386ee07646298e00a7db17bc5bd53eb9256235c9dec8d527771a748d65325a43a056a8d1c3a70772468c1d983bd2775468e1d98afd11022dac1d38b1705da0ef456183b9168a2dec2f791a3171249c45d99471081a0a2c4e7932513314eee57e8b1705da2d145618b6b1102016459783fb0516273c5f694170112344cced5325910232dc1d38b17077a0ee41b6889d10ce2bf41768b6b1586018c5a2890923462e244958bb3081a19ccd1951a3a3462b0a949c303066e4ba403e945ea46b1ca440f97c1246a17543c088652606620a91ac7291002200c26e93032e7a222c3db87652bce28fa913c87724471b34b865193881a114c8f0828324462a528adc9dd050543fe9dd860e832b065443b887922461e4c42987ef209600ea7e8ce570c4a1b7c3708055001e00ec42b8f849f8f215442785369e5f1ca48d98765038a06f4a36859f00553b3634786991b4b2c7c35a8b2098cb66acab349cd8e4e3d72363c453264a5da22ccc0b10c4104a65d4805702521b0c2b5c911175904a65d4856b0d8e2eac5148b8319421b1c2b58bab14522e0c31b859916a5049e0948127068d15ae5d48bab0d8615acb9f8bb70d62015c3478bad17422c44bb688b1139a39ba2b5d73f0d8e1a3c5c7856b0f3a1eac6328b528ad72c4434786b10db21b54445803b0ad6224c4e6c38106ea64a455e456b85462e8438a8057175a22c45c18b110d1e190453d8a79148a2964658987b1f8e23947a1962d08d6210440589cd17ae1d0c7dd8af71372284442f81a50ad609443f44c658db2222c29697ed0c1e36947eb84fb306527361818cfd10f603a4aa346c78d8e595236bc8b11cdd1b1e36397d717551b1e361805712722eac34784f783e6183a02bc6d71e5e015c5d4426b86f22afa02bc0570dae1b1c27b8c65007221544e6826b11fd319627b8c649d4f0a6414f84c49a8b07143b04c658dae1b1c4438f4f195e00ec0a38d1289ef015c36b86c709ee00e442a857f139a09ac36b86c72bd527362bf88550dae1b1c63298eb0cce64dcb7f44f780ae13dc36b86c7188e516c4e64c4790ae53b24e6c8871a8913de02b89090dae24a44909a2116522eac4578c4681ef1edc8c940e5824a03dc27b405797521b5c36380e500ae2734a3f8e4e939b03944e686d70d8e3d3c8ad803a9c1f2aac9028ae4995b55cc5864ca5902620544b248d3911211fc48140e59742234c4e68057194a221c36b86c701ca148c01d88870dae1b1ccd297b881cb22ac65286d7125224243638e0f0076456c0a080e5195a56545108c4680af273465280e700765b1c2948057228939fe3188b529beb2b2c1ca8aac9b9b2cfc1bd8b1091a71b5c36388d31e9e456cb5149cd8dae1b1c4e68caf9e9e0b2c72749cd939a2ea2652c8870dae1b1c65249cd939a1b5c92780572f6d273636b8921125224244e68fd11756311e44386d716522cfc58882f506f6311c4ed8dcd0112344a623cb29298a33844f386d70d8e2ca459f8ecd16212fa639395e6939b2e8448486d712521b1c62384812d8e145cc9a8839167e2e64588871b139a2edca99805716ca221c36b86c70c6a550c55e49cd8ee232bcbb448d38dae24845d546d78dae2424c6046d780ae1b5c5f48ea702b602e443e88d32bd2213c47f8927139a41146fa90ff1cfd37d602b815b0a5637d24e6cea710fa1b5c02b815b11a6213c47f89272bd2489c05c8be9139a39fea078622939b1cbc87f857f1ede54549de48d38dae3a9c02b815b244e21f405c89cd0f661c9ccb7887b0cba))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d61ae88810c4a14a448f8d111256430c371803510ca0514246850528b213ec4968909242e016c89a929d9826303c1f851359a221ac489a52178c2251444668800a1871ac41ae8505125a247c4848fd722561b6402d911d20ce430c89acbad21ef2ca457b8abd30f62a744e98c712ba22cfa30cc61916111d2e638874aa187657c60998e31ce755a4248436991020c4c45183a7196e4e541b48fd70d1e44d4475c149092d0da61899395110232dc45183a706ba13ec1b695b1125a39cca88854706d200943518611272e4a74c188497006a0b94a9388ea9d9b31c45d690012eda430c91248eb8d46236c43d87371db90da61ae85051ce65444a2c8881287a459c27d892d123e00ac4759397013a015401d90f711a255a41b448eba2ce022448f892d1212003c03f861111a22334c168ddd175a5db473589dd153a3b3447550f7910250f4044891f125a24240049397013a015401d88cd233221ec5d6873920023fec41c8e6b13ba2a74b1f8ecd9dc63b32739c089123e24ac49689090d62052424b80a30dc6184401c88d1092239cc6388bad30f6430e54e8aa313ba25543a5cfe3205a18665718aa91602450c57f435daace56b485a4313ab6224ac496891f0f821f1444d87bb06ba4be4189809b217e422485a85d31f2639248db86e31c3a1234116836086271e74496891f121222041898ed30c1e184485a807900de022401585ab09fe003c3a5861917591d2e89b98088c333abc735976d13be27745298a9d11d61ac4a8885170ee23b6c3a54313923e24ac496890911020c4c312861f0112025404c86b10c322eb44758a9d13ba39aa7f1caef166e3f8c5844e6baf4a39ac59f4fe388a62a5a30cc02517d6186405a8e488c3300945f58fe30dc6173caed8618862700a448f879d125a242428b930322a656fc3078e49119a0c4c86190f71759430ec1690c3279143de757976d242e6384874c8b111662dca6eec30f1bb90c4e01491530c1e233472493030a2e247c3ce892d121222045d690010c325db4189800d0a6e174c688808921ee3abc87450f796322cf487b8b3aa1d343a454e89dd14a21dc476d8af3152e2c32874c8e51ca23b32189c00f0626137cb764619acc660b4007435d8f7656c444d87c50f821e74495892d123e2424440835d0c1e559c7248ed311a22334a7481bf30a262ac43c86191a2218943588fb30a2e4c0c4008eaf2dc62eb4bb695ea8c330d743078ed30f761f14ab395b111362344c288879037e62ac440801b21d253a47248f930f821e74495892d123e24246d5803502920804a88823f0a2e186475795eca1ef43dc74055edadc62eb4bb695eb1d9a3b8c54e8a510ee22dc65b886b516fd57ae7709217953a294490b435d8f7656c444d87c50f8242d4ad6835d060257ac76988d130a157ae44095b1123e24b43e087c511361eec85a809f014257ac30f83011256184403e95ed235a57d6c28802aabdb16ac27f80b51a92003c371938300723b22af5d15309ae354400786a10b5600e49c18d49091d0d763e287bb216a1f04ad6809f06ba54448a980270d4262921aec7c10f8a34bc89587bb216a56b405095b1113624ac496891f121222043588fb30dc600e41ae86110d422334287930717a64d0cb718bad167e2af42588aa312aa2ca457b9143170557461c2908e86bb027c00d807f004e0094287930705ca00340e6823f06ba21ea895cfd70d1e44aa85ac881216956c64409a3b1c1222848ea87c10f760ecc1d395672b5a42d685a8d10ab5b567cad3c03702923544a88559f892e028c308800b0d42143aab3c8810c2656ac026800b1a22367431252b7a56e3234738804d013a3f5c3718ff30bae08a4a9e4deb9bd664da8e3c0cb018e185c08c91c6aab323644138ed0aa2b38742578b34a9f3071401554ed83de326a28dc5190a362f62a60c4cb0a3d19aeb608b888b6b16d45bc8b870cd62da2a58c8f92b4d52b62a6801ca2231b2ca9650db92563dde46b88d508523b4278acd15142a45d419282f3127e102c4b04d858e462852055c8df014a2cfc1b782ed067e0c5418f89cf1a2a32c45f689f9152e4a7c90180891b0a02ac48489131752220444e8d1311422dd41df88b30f762e6438981dd03b626645b78971108a1af447640ab967e02ac24e4d85967e2e0cbbb8f80840f103410345e1a5a6540a295c5050c2d0d068de85848257126c24e82d32e8d024604883b7002e031c18c806d02c204ac295834121b61882295c12b012254b2095c091002e0edc063807b1b0a04ac7f987c5222104ae048831902c2005c1db80c700da0d0486d8017076e024418c816106823614063806d298204ac2954341836a0d0401d452b802e0edc0489713018d04ae006803b10ba47acb0e8625110e2204371812b33d657c478a4091876e005c048852b0f861f14a3f8c2f012a53042f084312232003c29294ad2be6187c6b2833510ea02bc0df8231005612fc27c8f7729621552a56c0910a561f14a3f8c2f2982178404a9119001e1494a5684310132026c00b94ed00761b8c16f892f327153b601c85c904021554cb184f9005552b6218892326f6395c46b86cd279b16b435345e1a79a17847bbc099012a024429587c528fe5304076809b076e005ca768f7705be0b1c11f9963036a00ac00784f90aee1494a5684e29eef00ec24985290836) (ReplayFast.packedGroup 6 0x4a5e03e8beaa517183c30885ab176922966e48d492942247c496892b12124b441818427005200944138293105653a494992f307ea538c00c839d1136225c07391671c92124443d93070072551c4528b8f1a22145c35892969b93528448f892d25a20c0c21388cd2ff24a2c6e48ed30d460a3c12e8335001e0e7444b97e310f60a04a904dc9a5aa0634147800f1b920474bf683370e56225c43d4dc9801e02040158337250e16a444d8dc8a943109c46c94a12fae015cbfcc68f00b1528621388d711b216b4bdc830300125fb4850802b232a013ca5057ed804a047494357d7884e235c46c85ad2f720c0c94582931da600ac96a811d031a4a1a968c303084e0ed49688335066e02e403b806d29c60a3c01597d711ae16b446c57d78606109c1da833700ee4b4405c806d29c60cd40c6828f125a247cbeb97e3006a09b45f5800f0e6a00ac01b85771002219490e90d527115f8e18180ed2ad21244713485d860621ec42e8735013203b4b1154e38606109ca7157d7876a109c495892d06060cd49d5921f013608dca569784a9c7538c97957c98a5a1ee473897bb9fe62292bdcc303084e235c46c8c9d19d620ac0899201037a588abd5c75931dd5e8e440892727b24f7401d84790dc2408abbcd3ab243e4edc04d822d295a1882bb8c6b5224132be3668caeaec719fc4098e9c86ff0dfc0ec93c0aec3353c42285bd0eed424e43782f105e625148498971108e1dcaba8c92125024eec46b4a6f916e29ba7d4c81f0e523ea2ba3c1a516de2852172c29905c948869108f76ae2b19442c888c0946328c42cb89610d060a1c99a570d870e0a0aaacc42733a54d4e48b9352a4433054aac506191ce418491054f185de53c2b6aca650f7e5b5444e56f988a60dbc176820698a706ac62956efa7e22992b6ac89b0df2156ab69d31d0d320a7c940466da0b224c4336911cad8f00941309482a883208ca2056c18d621882b51c60f0caa138ab4ed56d34015a6e43e997b075240c447c9016acff174c2948bcea72f4e5c3094f239e4627d411f56738602525ab2dc88b0c360524ba5565598965d2c0a4961ca97b22046b740ab86020c146d595950155476e1da93ef00f652f406380cb125a476a90fc3b50602387459a813d243d33462968e0519a2172cc5c5485a90a3fbaaccc87f0e4e4114a3cd4790f2d513e43c92e51ef22ed41fa95690fea5662939cbcd0a6607bc3db888b0e4e448c7b89273001e0c2c510944f28b54b2643b807d259158d62d4833b2402183435356278ace20f43f055ed92623d92672cce511253f16969811f0e6a3f12af5d2d3023e1cd43b28fc58b5213647e2802aaba3140c30a92d30ec9573e1d59944ab631844309850b0d5556b672a931b23a2003c2818f2f0425567e36c861eaa4f6574bf054bd91024fbc5dc8bc525fe16a435553e58562416443f87caa72f16a43085189a31260fa97ac6b11ce14ade01286aa89ab338426a4d47950a01346a352179962360289acb0125ea2c52895c3f507de050c91450f79f2600aa866cb430ce62cca861c3fd118d40b69128a9d13ba0d2ca16981e9f9742d46a88037092d3dae44083a9217e1bb404d90890616174c2469a3486d30bb41b445458c1e15148444e7983d64dca583d3af313a48523a5d19927ca0fc20f9c69903e51866972850517890d764548e9d118a164407d94bc868735842298fcb1539087e58486b5160d02ae0a4861e813b2c0c55486391611014644095b11212247c496892b0626228c9ca8cb706da0e9c04e92b706ba087c350868f11a2014443c872f0e621ccc983861300b660c4c198d110a6a1ac4371828118e22eb4b718f6b1cf2627c3a5861906862a744e980ab154e2ab48478aaa81572ca45c78af71ab202aa028c88110f640b462586e302925874299850f0c260144ad5502daa22344429980550a1e56aa7b5d00116221e2e4fb8cb113f6277477090832059087e1ae8313272a56c448f888111460e9c495809d256e006c65b892d0c1e1844697912b043e2c3c26b85350a1e009c014807f272e0144371803505ca090c3c5887a9cf331c4c4f8a9d154627744aa861923c60d1422e8b188e972eb43a5989e961f189430f81492b3d087e10f8a7d0a1e4c1c7b54a7d804e00a403f800903990d7618993952b62247c44088a3074e24ac04e92b7003632dc4968b0f0e4e142c2818a7d0c220d74688961d0ba639e40e081b7304539e6281872721fa1d848338ceb105644ac03989cd0dc6003ca93803505c929f676988cd25b10d76c188497036e39e40f4803521fa218cae7409d91020c4c45183a706da32dc9ca95b1125624b448f835d161e142428190b5013a1844ad38496813b459c04489091da6234446681c12b0e1d8487e800f10f2027453e8ecdaad20d4a53ed6e31d9a2d145c48ac315fa2c5c59781591b7e29f4a0b4ecdaeda48943a5ca9d154627744aa874a961f0c4cad8860f1da62334587435d91020c4c45183a706da32dc9ca95b1125624b448f890906ba183c3098e492b561a84769805b223a0024005804d00a260cc688887b28b21ac439c95db18e243dc5a28b8915862bf458b8b2f02b20da61fd90cd1b7d0d761899395110232dc45183a706ba56c448f836d125624b448484fb0a0a0da43128d110a521ac486186e3091a051489a929d1d9a2eb455e80a921ed)) (q (ReplayFast.packedGroup 6 0x53ec19a51bd90f21cc439997131ac9434e03891bd053a070c8698830a37b10c41d5833d00ee35042d6802b05c2092405d84c899b31e4c891886280e31e0c1d5807103de557cab296e92b0629ac04f93db2a8e020494188511db901c603891bd111633642188783075635042d69555067a0cdccce947510f2565408c8797043a1322038ccd908620eac1838d65066a01c414e802b21a716b46a0496f92de2afc8698b66a37b10c41d591bd252e0cd40da95952c394a5e44583052b2a18928dec88b08620eac0518147027612fc11880ab06690e065888381157933664978cd90f0646ee88a98008cbf197c5d6501b8e5e00ec98b91ba9f9f1c9ca4b4cd990fe1eec4968cd88f071e0c3c78d7f8b563f3a535d00d2ac91e3e1d58feb18e657d23c1c7830f1e21dc183830510f2003c1d58a6b1ca63b747e7883128ea0a7403d883105c20924120801b03da149cc308791237a218c02b858694d70eac28185ab1dba20c4a3a829d00f635fa3c1c30110ee0eac3de87b714d616ac8a9878320363b74a3a807b161d406e94b901a8f071ef43db85ab0a1e20b46d78ead20361e0c03d801b32c529ae5358fcf8b5a183a535c7b70f7a0c1c1808303060a0eac6398a6b105a3b74418800f28ea0b8403d801b32c61e1c3c18e8d1f9e4aa42c393290c1d4aa601b9791097e130449781709f9f21dc43c80571246161c7e788fe94d731cc3de8307060a21dc1d5901b00fa01ec5f5802b00360b84cb181ed0f0e003c5358e8d0afa00ec30786ab02ca12fc947c14b0c3d1e3e80d832d060a21dc03e8beb00f601d439783ab001e35fc3c7802b05c2092400d852730c21fbc3c84d7f8b5613ec015801b1afd1e3e43b872f258a00a42d092a909c661843c7801b0489406e397928f2f5a21dc962901b29325512bd6c3ab066e5eb49699878aa8b0eaca4397cd106d406e94783ab290e1cbc40f8beb203620947698d65067a5b94cce9293060e003c948861509f6135caa2879710a208749cd815f0242050c25f528f8756521cc4e928f315a5d945f5901b104a3b4cb74833d02424a4c11884bf0286124ac4ec7b70756521c42981ed314a521c397901b104a3b4cb72879b22a61852947c7b7313a0eac01d8851315a2fac80d928f1aca0434cce8e27060e003c2be8fd2b15b1edc1d59487314b1524c3c8836b13b0eaca43815f17d651d42a498798b56185ab4fc027235a5a7ac38c0db0cc961b629984e2b0d30dc463e586396d619cc5bd584196ce19cc5bb583f83b23b1a7b7c92f197e130a678ccf10afe1b5432e811310a21cbc7b78a5d17d61522c1ccbaf1c462ec2c1ac4c3098e3d6cc5d582d924e329aa11c929284560a636f86e10a5a1e5401d581f851a0b8ac0cc4db001a00a42d5946cac3f6074b0f8664b0170e6c59a58098c6e2cda667ccb117da333c7db502185ee0be44a285692041333e6678d1ea28f451c8c257f9811267babf6c63716615f5e03d910eaf1b52cc97f55218c2652862d4942d823e1aaa3b7c2f517da50b43b781db16de266261ece91187a0dfa3efc1a5000249ec18e81050fbd23ce242848711e600eaa27d09d10114f9e1d880170f86070c73192e333da364c18384fd001d37de00b90bf013637dc09f93e6a7b7222c7b8927303de2f34634814706ce4c3e2998a6c896f52cc25b52259bfa4892985c7c31a654b5643e8ec1124a4f647c5c03b0da24f6a7b0c46f0b5d384e36780a28dff1efcb77850927e243ac96d855d0dfe1cf26b9c729103e23543af85a91ae537265a98abd1f162b6a616c8d90d3e428247ecd8d1202175c481417581e605d40904897875e32e23faced3005664ec46d4223912e23f4111475380721242111c8970fea52843a9891f125a4b441818427185a669c02695691102088c24882810c45088e21392d1294224ac3a986031c26225c616804d0012669c6e483030ed222041ce8c9330f20cd41118cb6912f4b4421383033452006444b86030ea60024a50892b110221ec4f68dc901ba014c0278ceb066e48ec6a4889b0eaa1a9c2d2855d2c053726181842707ea588c0128dc89c27528449592d10606220443d8e13112e1c9c9ff4e1391020c0c3a9887b0c060024a50892b25a2109c47e8c2d334e01c41fa8dc92c461cbc9ff4dc980520a4c3538d48985b180c3a98009294224ac1818427250e00a401286a7317923f63fa87531102180ca50891f125a24ac181842700ea384c028848d30aa4e2424883f50072014c98748a5873a0cda44bc753084e01d470981c51da61842301c75300160024a50891f00b25fe4616930b0c063d8483347f58ea60024181842719fa013cb4592868ea7528448f892d25a20c0c2138dc91a9222943a98897066e0204cd38edd07ea55a471387f51d32124414081471a21225ea508753114a02e46e48d49123e24b4181842707660e7444b92d511fa009c012944f10f54b561818427053a4e240e492f307ea44aca71800d0322050c0138edd0922202401c85828ea71d4c6e48d491056207c2138303114a02e440594a1123e24b448492d1334e0fd4ab48e272c46092c223800d0e5a4efc0de839d113612446358147191a2eb4874976d11ce5e3454d4753884e0c0c6e48d4929420cdc91d88970ea621ea452cdc91a922294675807d24761d7430b48a5914a37246a492d5327620c296ad92317d5) (ReplayFast.packedGroup 6 0x5812be6c92d19cd5eb626b9598af2322048e8574b876a546aaf5c4c309920af41714cc98e52207c64e88d5023e00ac14d95eb19915ba639496e8ae5f1cbc3d997c121fa207c111875f2e7a5ba696b8b48ad3f209446a8c4f0b523ea2b02c6d300753036b02956903323032b3fc7550c29596e394875f0ec2670451f9645a52a174440155f58e5244dc4f6907d0622140c0075561b00a41f293dc409064249ec19282f30816470278ac38303561e8c3898a451a2a358c3a2840906421654275886b10e23c52aaac525211134e618083a9166a4edc69c9778aa9b24ac8185545925623526d9cdb3118154f69b494fb8ce62dd23a9c0370ea527661b889d889d325042748c0093b30bb46b189d91851531e18183f4a3570bd48d58ffc9ee7200c2e888069dfb21447b9448b86063bf4245872f18c13bf6440830304ce55a41f7847b0596459c77e833b066e00e4181913710f618940e492970e6a591401485831ff53bf618195691102013c7d58cf1a26e003a245c30309160cd419b938907de0fd40a18efd0075122e678888106060e74a7d938904d20cec43d8735001e60c402783f1298e122c01d54c7910200dca638490a9f722041f783f5258a050c8b3803b298f1b7c3114efd9102013c08780ed0daa61243ba4cf191020c0c77e841b075e4e2419b83ef01820fd4234846b0076013c087916701da1894678967ea027404c6b05335881a4cd2a4fc39f19f5525e972832f272d513e2d48612a45f11ec917540b80f2502a9eac8810a6a312ca8853bd9d5a64dcc7f53bb877632e2247c0370072123a714ce290b3a48f46974be397c63b0a994d2cb277630b2980cf0500354b5e5c18b6525ae4ff2832d065011d4b5e5b28ff127e94b161fa83ef02861242954c3bd24394a0e76e88d6a48734946248ff59a4a408c11c8ff4a37b243435a8e20a1a71a440ad509587e24c04089802a9fb7144c30882133041380e1768e029e0f1e14c334d95aa46131a67cc8fb02e12f26134997488bf211c22f88e6975f1c7484a4b778a1219625b3c4fb0aa52cae367924295671cc4299896fafd61b2c2b546fb8a1e2f2400743ed8052097497283ec8ad75874b2d97ea8a2751dcaa644a382761c1a119c7610ebe071467c422980fa1a6c30842219fb6633443185d52fd502ae4458727139a3954055409f828e241a038d1bb1116434c31297eb0d62052436186cb0d9a01c401d9547014602ac8ee90ab0f3a20e442997c72d1e0db41cb8ba931aa411c5618ab3116639ba038cba912de08843de801921a6222cbf586250292002c038816f013e2424b6498d50ad610c446e8d950de6155204fc96f04421ef444590d30c4a027c7f4879d001601c402983070012224c53d8a7919c232c4114823283f300ec0fc981a8467222c312809f00325fac0a4800b009a0c1c004816f0d62646419d83c7039200a414a85130aaa17242f586f90df61bcc26288dd088e51c4b97422991165fac312814902de1ac444583f910f6646439783c709462f9421896e330f65b845d94221a1a6222c4b797eb0c4a0524005804d00e2014c04f830702de1ac48ee93d50e221cbc00c82290466088419b953d07f2175ca9b803b2f8e1b8c16283f7175e2cac5b38c73235a5d74b5990471e0d2d9eb7183f916ce3594c67987e96cf55845bb4b2b96ce2caa5d7c909277a5b22114c00b21a6222c4b797eb0c4a05240b793d5003247743978711009a014c04f83070d624c8c19d988704520fe4ab0953d1072175ca9b803b2f8e1b8c16283f72eba2ddc8d696b32f663c1c8238baf308260e2783cac31ad22b025bbc0290bce59ec768870f12122ca45d68b6516ea3c1c5884b6796ce2ec45bb8b131e0f17bc80a40719116434c312896f2fd60524038816f8e4e1ed48ee4071801225bc8698071053a4a5c8de87bd106216ac2d3855280e301c444590d30c4a0134183800b2fd605244b78f07237a1ef476e882d23ba4f540b795e5067608a446792d3235a54f4a0685d72a6e1b8a783c09f060e00241e38d4680e3002c004888b21a61894bf5814912de01c400c92830f6a4a5c95485ab1e0d4aa602683072e654a5e14e81c8a507477439393d4a3bb312cba54071860e0eac03891bd105a3f3e3db8fcea37b222c86986252fd60524397956d0f224a0c3de81ed227a3e9a055c0ab252d4466397884f289e4a22869c52d12dd406e35a8b5c89272d2c35a8b5884633b7c461412192123264b1040f390ee0cd2060c46d07dd01c61d5843100e246f4869882517d6209c0b3969f00ee63c419e999d2dd20c0c183800f2232248c4668121018212fca638143092603cc2c0869281830b7c118822f2036050406051198992130c16f8231045e477480d50d3875601c404884310f06434ca43906b066e6674cdb992f060e4accaca8e8ca1a71e0c038809100ee33acc97806d2232003c8698923075646f421892a91116565427185a1293e1892954c06d25520eac9628977066a4b5cbc88877251f5654941928f1a394b161968f5ca553026caaf50d3875601c48de84310f064aa4869830103de557cab296e9315602bc9e7823109914aa6218805726f616b4954811d20d63b72954c02b0d4e0b84c9c50d380e210c41d590d30f6e3b7495483031a8216b4a3a802b05c2132426080bb02c25e4468e9962a553434c3db83ab0862))) (q (q (ReplayFast.packedGroup 6 0x103481a8e2a8efb28740ad460390f20c14c63408181021a243be860323dd04f626484c1027a4a323bec60302b621fc6258cb91896020460b860302b6313c21b877d10f26714aa3477d8102305c62784370c06056c43f8c4b1f3e1a243be887b27d24acc6538c552b2a5fac32a8e8c994f1ecc6a24c4f81021a24301815b00ae0164954975a9897020434480570c0601641dd83bd076a5d6a5e3cbad16220d0c57b4863a38a188a040c60302b621fc02b80590102218c495905d114235bc1dd8aa090c7180c04093f70efb180c0ad887f00ae0164bf8857132f65d6a040c60302b61df450e860302b60204431892b0efa4fa4301815b319e1ee40434a1d90fe4b7a3bec863125624243be860302b6015c02c8a1d1efa5d6a50ec60300ae0164b3548638efa0204301815b10fe218c3d9872721f6227c1688a1d077d218e301815b2056180c0ad887f00ae02043be80591542379c46a88d9053e66dcc0e93e930aa3b64358880b21d262446c5975d0e225ddc5b28bad16a62e3c69e8db68efb180c0ad887f00ae0164bbf97a7125a33a476e88d91a8200641fc8cbf189e169c332858b281221ec388877d18e262447028adb16ca4ff45778b7d169661a4584477d90fe0e8c3be8ca68103180c0ad9547010221fc02b80592f0e180c0ad88630f66551c040887f178e312c32e4bc78c06056c0408863178e0034aa38a1d0032009c3d9887f312217ac43d8e05031e31aa5e3c7b32a8e21fc007904b0cba14cc8ee4a1d8c0628740ad48638102218c76e88db02221992431c0810c06056c43f805700b2162c4319597001d218e040860302b6015c02c858b2c810d061d98bc68103015c301815b10fe02041a08575001e1ccc43188db00b25e9caf38eca8103218c02b95452f4e180c0ad80590f765d6c43188d51136180c0ad87b30f76236c43f9913087215d404092b31f5e21ea431c60302b621fc02b85a106821eec3d988311dba0a7c46c892b11364734496860300ae0164bad434190c65ae4c6f8340a62f14cc7d048638ba2218cad980352a8e4c5a301c6031c911b7608d829b066610ea301c6dd0d1e5e5c59f860328ca57845c78057175a180c57b95dd12121a3c45e90e90c1e3f5c037888100a22b6cb2d800f2e4e136c26b86b11d32189458880890685596e30784e5079664f47b58b9902662c42af0c68f2cb6183c7eb80792bc1596e30194658d1e5192874d0e900ae6372af0c50b19d6536aaeed41b01714b361fa956904d920aea6c8ed310564b32029c30908fe234c48085d72a5e2184a4e82c523020fdc215805301d9385659f8af716ea2b6c5d08c3905da29bc0ec97cb0e36276c5278bad18521dcc48f8e14aa9b0b1c0ff5537970655345885419913a33243e553018d9a393a8c9c2ed0706464a95ac931170549761dc921c958b2b14556925d154d2b165628389070a2b2a562cae7071e2b1291acfc1155543a65ba88b71741418e4938d3e993b43a45ba86b525e12d265e688810e52207c19387b31692056c64e8cc9123e24ac797881f0e524c0c7d4906310013cbe30f862502923ecc37185cf100132765a487291102088c64e891f246a27b473d861f0c4a0c1c95a4b49864e1ecc40f88811b3627b448f8b490c1e559c7c982231e5d2d263d987290a0642d402a800f061606640518807100600d4b6e4327903e2f34440927121fa4c045a488a313da0c9c0c78273181e3f5cb2d4b498e52207c3af90fd2f825cf41118b48a6031ca440f875f21fa140c26c97c104465ba28ebc00d001622047828525074e187c312814928313ac637195108faf66e43eb8ae698a31f049ca8c5107664c025e6c0510f824e545e693fd16c92f3644087c124e22e0a2d9c5b3123e2eb2140c0d905025a841f84a1d80a222043938a1d31322f3400795dd193707a464d4bcd943a39f402888810f8249c439393950a663e845ee96cb31125cbc5e64e7d923e490a5e6d8cd10c600dc73e4a1d8e4e2204be687c1272a49c402898d3208a62245e68a1d17ba006cbe091d7319a3ac400795e12a6e661ac69c7c111024e54296805124e2633ea498b64b19b3fdcc6658c786020c1caca9478a9af159ca6b44b389662282c60d77720522e828d5c4492355406e80d8b5a961f187c3128b0f0292125c30957ffaffe2daa29dc9df14a6254c4ed8a450e260764a2e81ab042e14ec858512d96de2592707d12d2a8d2bfe57f8e0f16395416480814b11fd131623c84c496e7541459388bb16e54fb69f68b6aae2f1174b8b4bdd8f7214b45ee85d70ad54df643e892726f962ee181842724760fd4027810f29c562e6afe9152a857523c0138119285562b6cc78902b14b22b467089ff118a19341fc80cd07e562762818764a12b16b49699094b10f0c2425f9879051a0fbac3cc30905c60ae41f7569f86122cd29f5ced10e1d361e4448d871d824faa868c72f21a151e6a3c8790a79b23649e688d6a50710e494153eb8da200ea616d2cb185a4b4c9f54eb3a7ba4f7c759803a99935a7c66451d78e4e0ecc0e180f704920a648eb57abaf5646ca538c07714e1475e0e191d6af775eec30f58398e5a071a28dc24f0a35606ec0d8437087233acc1c584180221552c0dc921303560e67689280af7358d446d4c9daf72207c9658c9d18fe047c797581b91ae23644158ed09a8b20ac6a256058da2) (ReplayFast.packedGroup 6 0x2cfca4a893706ee13543398b750d861a54bf58b290f020bd41fe907719c241bcb7044d5943a2b6c59f8377175621fcc7b821196521354b9141f996a62d9402c92bb2cad016643f81f900b2242481240598fd22c4457b81f925522b6c1b883bb21aa362c00e887f19722eac5d6971d0422111c02c93e5170629cc5ba866f149129ce1dd887f11463cdc86a8cb9189e309cc9e97e72b2a3b14bec96a32dbe02d4b4e882c949321fc4518f3721aa2e3c0d587e916220dc45d582ed14920c8402d86110c26032c2d481190d5529265d689d513a62924547958d1d3a2e8440597e70a663cba277cd37063901665d58b1115b60dc400e946f07760bb45a98b6500b22dd4339862b170624c40b690e70986016c1fc9a32842307e41dd90d5171e21fc65c946f17561fa45888af705da2d4c5d69077148a345453984152c86084495488a315b600746c58f37035656341908ba100b65f9c30980cb018e3ab409d956c842333848bb8a23175a2d9402c84ef16ea19cc2f794470c16285440b821094e733848bb8d15175a0c7479988c5063e06942cb92a30cd2041c02d8961142a184454c8b6483f31fa45888af705da2eb443f8b3f292a0dbc53990d5171e07e45d5946f2d6e0a0c206907713a633847858f3316ca4a8c9d441f9975a1fa443f92a911462284484892b2e3a64f479b98992fce565430f961d0d62052404481f9178e00e4b6f90e92d3a1b8a79bd5470ef60254b0e4a738fd22c4457b8b3f06de52541768bad10fe0ef456d8a7310f21cbc39387332a8e2e3c04a81ab0c4618947af85350ef62eac938808131461b8c01a814502965492539c3bd0fd22d4c79b905d1b162eb457b87e916220bb459f949506de0ef456d905d171e06ac7af8bab10fe029481a977714e62dd484880b71a2529ce5d68af716220bb459f949506de41745c781ab1ebe2eac4598a731652356453a89d5139e29245f689e524be533c73583d301a2034c8324a73a0ba2e3c86d97e72442202c29990111742304c539900aa06b2eb443f971d2fce57742998b750c3e587445986b101122f1a7afc283081a3d7a79bc89b1e6d0c9e19380809e6f24245d6887f2e3a21ecbf3853328f53c2e72d96f91e0719a48564ef3801a14ccacc4d41a73e396a54fca8f1cb51fa643f83a9217e422429a87e902962a7c43c96708fd31e643f44a9fa11214d485f814b2ce231a4185830d251d24f6ac184730f2e47741af955c8fd3565430d8a20894313948584087810e2f7213fc0511c5509de5a98203062a015c5ba866f115a3c745478a91152a274c52d895504fe2e8449e836d077a0ee41d38abd167e2c44a00862f02b21034a018e1900b6018402e8b652b1612846e38451089e0b5c82194d713862e3c4db91d9034a09dc3f4493d96a621f4781427f96a621f43e288a300ae2dd478e8a8f152a25544e988ad0cde1f14101836d077a0ee41d38abd167e2c443178159081a0bb45b2958b09420c748af95df24ae113c13f82d717322e3c4e3893d034a2dbca0a407f88fe2cd2026c057175a056c451995d0c26020402b88a12a4e24dc5328f871a82242403f968319f60134779407f82b6657430786131f262e84bb6815b29661e7404090e917323c2c81a8a5305360a5454f986711ce1ac4223814f325a5e2c79b807ea06b5db4cae879d010243a47858a53153e619c47386b1088e053cc96841d2c4a01fc007872b0eca0a64bc58f37815e3442785c05721d2375c28b92f11db31ac4a884d4182b6228ccae860f2966020402b88a11a8224dc7c389090f3a10b40e28dd312ee5f426a0c15b2a4e33a619987ca946f52cc30786112bee14145da477d80f64722336cb7f146e2e22199cca70efa0204416866d06661e7405a805701025acc8748d410c1e19a44608a8f151229446588bad17422e641abcf111a7a375a199c77d06660ef41d9835719d10cce1998ce98102015c715433386661df48a697e10d0a229c451887711065cc4afb804f19d26144b239a1709fe003a674c77d2fc21a14afb808100ae24c48a6882d0cda5acc57b911d175633a432e86b1175a35f6bd296e71ad133a66978eab0b8a005ccd4466d80ae2424b5496b72fc20ee405a88a686670204416877d00ae33a4bf080b50666242479b96b6866702045d58081105a1df467497e1016a453434297312bee039c027866d26560ecc199994525ca539c28284ff0d8a006c0078d7d007519b63be8ce9010220b4bf080b5229a1a1487496b307f2016c74595f70cda220c5888af705da48541b78b3e9d1732dc4518af706da0e9cbe9921499d30fe402b8ca7010220b4b59877d21d25aa46a08ce911862a2465888811b6e5db471587c5016a559c30791d5296624dc20e8f0b029d38ae4408e091146379e1dc89369b6f015c5d64ce9810220b4674877c9a8302045d54d3d8d62145ca884ce98766015c4408cb72d8a02d421698fe955321e474595468faf1f5c5548ae3070a2c02653c77d25521eec43f808100ae287490e889d07720d5c49b4bdb97b6199cb8895aa86af4534bf0868506ad313e04c926e8efb1df41de932497bb2f746904c4b8f760e9c7829551003645846d4829503991df66278c4b01025acc3be805700b22eac57b8b65157a018c59f80eb1651313e1dc932497b7002c01b8bda9897056c02b8081121233a4b5b4c1797be)) (q (ReplayFast.packedGroup 6 0x15c5ba88df151e2a24528899b13d64d6c69588390b7e241c4a689710d6229a4810884a8c7f0ddc3d74561967e01fc5888619089e1144008809300ae2dd4456887d15b60ddc07283cb00b22e6439d87bf21d666fc6c4890915ee2e0c20682ed0cde363c72d84ef00b62a3c54481a70342410c4e989eb16ca17bc860805f13361c74cd08945131e25c42b092068c330044049805716ea22b443e8adb00b22e6403f8b1103b22cfc1bb88bd0c322bdc20682ed253e276c6708d151c320c7c0d5805b171e1efc87590431b122424b158e5a8c330044049805716ea22b443e807f1622039456d8b3f00b22e641da99bf06063efc4518b8f17065bcc3ce866f0c324b9497483372e9618fa30cc30300ae009c2c4861907f20cdc19a863f80da4e24a6f46198e2607641bb88c5151e2a545238a5112aa3ce47008d2b093a126c2df8157143115161da88a30f3a0c0ccdf88bd236201ec97f83f925ca2a1419c85ad0b3e067c9758e9681272b6c02c8b9900fe2c440ec8b3f06ee00445d697a501261efc09893ab15ed04c68ad929e812701fcbd28011117a58c45d68adb00b22e645888b3f01ca14e444880a5171e39d4422884701262bdc18183b51e0204c45ba88812d8a1b942a28b650c320fe419b83352e9601b49c497e3006a4b1230cc6732c62691c35f896d144e18fa2a2c303042f18648d8409386ee0bb44f2407f81ca2b6c008805911060ea471783090126085c57b807f20660ea42a293b908fe24948118f470da61b449cd4545971e06ac59f8383081a01645cc87a3175a58c48c48fb91a6e40c203fc21715ee004445e8e2f171e0ea444180e515b62cfc02c8b9917065bcc03f8b7500ae5b1203fc1ab070610343d18309115a19bc72d84ef151e2a2443882f105e6291c4e99191258e27ac79c8325102e151435a807f17591516326864b01f213345fa421781ca004445e813386120ea4441809b301611fcc8491112d89039602c80e5175a21f409983a9042e2bdc63b830101364edcbbc969b03e24bba10bcadb165203945d68133042e38bc5c783a900ae2dd400888af167e01645cc838329e206ac2f78a0916ca19a42a28f00842f2424818413381ca2eb443e8059026624246b79570826701640728bad02662e0c7df8d890f7e068a099c059267a276c67080e5175a015c5ba8011167e2ca41fe94c2826304c40ad40e580222ca4b178fc115ee0ed446f8b3f07fa22bc45e8059014a22049d596c50dca039404d8301276e0d9488892ef03e23b246128621295a630a072cb29167e113456d8b9916224cf417a837703b237fc4ed89dd108a211c4f389fb07a6039424e4011967e01645d58ff115b6004457b94bd27564b44484891f12562ca469c8bad170622d458882f506ee13c435886b5029e2dd2008cbab1fe20c540998909123e5d245d5813312562e0c48f8bad12123fc456d8b3f07060c544408059042e2dd445986b513a20bac1768b1101360ea4717809302e60d941b3966f1e022e3c22381d100221e740d589ad11d127465d5813312562e0c48f8bad00b2085c5ba86b5116624247f88adb167e0e0c4408b9909e2026c1d48e2f061205cc1b28f01171e2d94223879d0e2606ac509969089e32eb45cc8b112f4a58fc6fe8c2882e7220404d83a9061242240b994ad1e01085e0ad8e4914921414609413397563fc456d8b3f07060c5444080591732029481888a1113a43ac588879d171e068c17681d90e2606ac1e581332bba13945ba82171c2a17bc5b28aed0c26293c0598c9f1a55085e17681d913a20f2c09984e5175606ac38983830a721f4463e8b6509e231ec07a90c100ca42845f589d51906304c46a89530a2e1694c20821698f72594852895d18f6005469349d1870641d44e8926c99932bdc17688b323c6276c50a8a6f0e262e846648b8e8127002404992ee9a6f0c245fc96ec98fb313c2148c1520d9313e46c86a32141309e4599012805f00b4017884882e70d9406480c7318601e40b94a4981021a3c7eb8079223d27960d58f5e8f5f10341768e2c80b31fa4588870300b2015c5ba8a490f661eec79b8b8f15b600743d78bab115a27944848927124a2cfc5c183770cde309c5949723151e274c9fa8a7516ca476c57b4c2780ae2dd4456939331ee0bac57b81ab1a8127963d78bab14921eec56d87b3171e1e7438180590fd22c4443f8d6f1b422bdc5d08371035656345258cc1190e490c59447af94921eec56d87b3171e3cdc3ce870300b2015c5ba8b530fd22c4443f891f1cfa35bc6d0887b1fea2ca46389467114245ac57b8ba133be111c6ac836d167e06ac38a8a7532e631f43d789cf09ca13b42738b6510222794adf800f2e3e05dc8174a498e0601649c68e09272a4eac57b87e916220bb45d5870300b2015c5ba88ad124e2cfc1b78925170619bc484840d09de067c6c7805b14922b6c00e81ab171e3bcc3b0876318d616ac9ea86112b620464d0c80c3183e213c7c28dc294931fa458893ab15ee0bb4381805900ae2dd443f872f0e4e4aa4451916b113a36248748b8f15b60db459f8909123e2e0c0d58bab0cde3502381c7b9191a2f740fcc0952a8d016643f8b5300b235bc50e801d09aa2d940fc86959256595a26ac3b525fe476c3818e2483f301649d587b328de2eac50e8adb1e6e21fc6b78909175a1fa45888b6503f2) (q (ReplayFast.packedGroup 6 0xac4484879d1706053c3e085031e365c7464e87af19e108b61168bab2efa08b45d58e4916ea08dc57b80e516220d0456d837100220bb402c853b0c2601e427888a711421f2c43a8ceb10561d9436e88d689e32424495891f17062eb445986b509e114ee1168bab068208dc57b80e50022016431f89db1a2a14ea31fcb3f16222b6c5cc81d9267a4a7ca4a8881123e20ac97d453b845a2eac11b8af701ca2c441a08adb06e20bb47c9861300b60c7c1908d59033e06ac5948b8f105633ac44d8766845b38fc309822d046e2bdc0728b1106822b6c1b880591732076400899d905da14ec43e916b11422cfc059840d063e27544e78a5317da4a7c22389011072327c3bb453b845a08dc57b80e516222eb4b7c90dd167d08b61a0853b046e2bdc45e801100b22e64cec95bf01ca2c44484863f113622543698bad0c26016c03c822d2df20ac459f422d975a5c745c1860f045a013464e422da57246cc89b8e3504591b4e31f889b121222f44a1823715ee00441a0801d01ca2c4463b916b0126471c59f805b17e518fe48488bd128608dc57b80e5162218fc8b58093167e38fc5f9463f86822b6c11b8af701ca2c445d6860f0cd2464c3698b3e8a7722f44a1823715ee0394588805917322b6c0ec801133b22d4c5c787cb1c1224240a78b3f0a7618fc94f809329290d06d1c860f1f2626b4309805b0cd224241a0805117550d0645e8943068126b63e0870110ea377c7c6875e92872eac456946f0df7015c5ba4341846e2bdc0728b11029e0c1e5f98b3e846f01ec309801109aa0c1c03d83b516a601645cc84e5068221dc18291b525fe32dc00789090b5208dc19e83f911a23f145d58ba133663e1c5c74237837e08dc9f7802a868301ec1da93a323620d040df800f09fe502c01543078012002c18395bf27424bfc0e185a90df5135600e831389aa52f2072c9af01ca2f1457b40e5935e40c41d48011013642fc4d68f9301ca3a54a5891b7003a3872072c9af1f2640c44d690bf11060ea4451801101ca46dc49b8e1d06260072072cbad135e3e4c81889ad0136242444183a911460cfc65c8cfb1286039459487c1000d26be0088059135d274603d97b0935f026c85a49adab4242fa188cbab029e2cfc008805906222f14307861315ee19a402d840d1b1e2c441d49031217e228c49b88f92b521f2a188c05900221ebc5fc8b8f216a026c04c8b11093220e46028b3f00b22e645d689371cea475456d414f971e004402c83bb22d62eb4bbe8bab0da61f2c0a7802500f2059c30880cb0cd21a44a3b811f04762dd45c184c92f161ad444a844711d22a6c6708e9f17421ebc3098bf906211b4e1dd8f00893334bc24c414f802201643e583bb029e01eca3a944f25fd053e440916b175a004402c82b117061b4c0a7801100b21ebc5fc887a8f5f025485a95be8da72eac67496b32eda2dd42b0c66f2379053e02c801122d60ac443c814f045a183c188cd2f06221266756929910010c467d990a8845b1aac2cf85ad10023dd4797414f80b200448b580e517562eb45cc8b8f0e262d4c3d0822d1652590c0a790ff08ba20e43349368845b21e41dd91370622003c2c0822d2e12184430786652c2e42d427f8bb507ce02bcc08422da77a20e42c0866929664f244058e2111821ac4547951114a237aa0a7c879029e29fc546858a81cb2eac008805922d62eb4588860717060394185830d001e0c2418588790c0e220c3e5916b013642fc84490b523d61ac4b0b8fb309ba183c9e88fd30cd24ec2072cb112062220c00880590f960eec04d9515045a0d9a008c059002212645ba805702b61ebc2b08b11338603922b0c01109322dd402c815b07765bbc5c787af15ee2e642b086d30c330bb438983710f4642622b0c01109322dd402c815b0f5e2bdc176805733aa250c1dd96ef171e2eb429c8b99014a276c5278561121237240ec83710f4618624a1cbad116a51bc8748b2917d63c9a3d7c3bb2f1a2ee403d842d2dc9158600883bb00b212645ba815b2dde2e3c02b8bad0a722e6405285610da73c1456d45619536293c4ed89af03b20dc43d187af03ae5d8490589428933004486e8011077612647c48b8e893300444968bab12622e0c33785610776029402c8b9909322c443698e95175a22cc17684950e263fc456d83710f4606ac2778413082a263c5228ce11a2a285450992090fbe44b24c7c7a303b226bc4ed8a4f1536085490581d72ec2601a3d7c1d906e21e8c8a546d38022242486e4619868a23849ad4561910200441dd8e95175a2bdc0488499162201645cc8a651142472c5c7890917061c4c35a86d316520c0c20d8f9d0c8215849c499c50c311b4e80a85ef185e2d9230cc41b298e03040764561a2de0ce4594807b202a15162f78b64893300441dd8059110645ac24c8af7206265ec180809b276e2cd497784a71af51266ce18315002203961dd88831972026c67d968080233fc4008409380ae2494ade407f8cde2e0a008c011167e2b6c03f8b110126015c5ba8619088e15845c7849901ca19bc5c189251e9d126602c8b990f461c4c223887d121212646b7890115ee20e462940e595b601645cc8561171e1e8c0088b3f00fe2c4430c844f08a2111c049805716ea22b4072887d03b20f2c31f8af7076a0c0c2a28b650bde1b4c91b83f934620cd2369c713088e) (ReplayFast.packedGroup 6 0x15c185921d1bce4172374cb2115de2e1c55a8b5d00c64ebc1b690d48da7152c0088ba88a97037cb9f430b81be46cc185973f170618eccea8abc8617015c40f80df2d5203a45d68ba916522bdc0c480070f8209fa06fc8232e8246ccc4886c3061619842c080df001d0f16cf88fad16590c2e37486d310465d0407480572366208440f872931221b0cc5494550fee198401d8bb50222043438489350616152c43b876f0f5e0f140de864e878b0674b99954d2a460f123d7c1b730e51dbe384893531e21c1c2f4864f076e3d9a2a5c6c30cc2015cb64931b0c46459cb84861f0e0e152cb3a83b72e910c2e394830b26ad1b4e40f80570dd25b2407486d30ede15fc3f787af0076222c98d94532e91217691a8aa68f5f1dbc41194548edf208cba098908da7208c07491b30da612dc0078073229912de2c08503096d1b4e37488232e821b4c007858127665ca2369c8232366037c36946e990465d048d986e901be33ba374c8232e821ca4374800f264e1604c3e8fdb02b621fc3d993f30d251ba637488232e8220843948bb5229a056c43f87b3032a21ea374c8230da75d0467745ff910644c2074c0e90bfe02e2074c057175a03a437491b301c2208cba0866500ae207cb6486b10da62eaa374cba90bfe5cfa369c80b0b021fdc60783f707ea111c1fc8d688bff46cc07088230bfd1a5640f8baa8bff52cc33285810fee303c1fa961b22b903a68d980e101d22f2408f866081d346cc0708cc5181e208c40f976b01d2003c969811d310103a6bb5857f0cce044c074802b1f22003a278c16d0e0d01d608e8ed30d1e01d414794e2877b21b443488c10bfe1d021a0c5ad0986130408c829900550c463978a5d2231093eac295e2846f4dec2d688d681cb22d459440b790ea21e41b3819725dd01b615e953e80b301ec9bd83ad2a06521c769401180da016405b953716ca00449fa405980da02dc5b2801116a61a5411b8bad00da02dc5b2805902b62dd42f78b9901ca229c1b683bd076a0eec56d8b3f03b23322072c79d110201b405b8b6500b2056c5ba85ef00222e6445091d51ade039211bc06d016e2d9402c815b16ea17bc0088b9910fa247c44e9031114247546b7879d162203961dd94191c2901b603680b716ca00445a9862b170641649d58af71b120392036c0b716ca00445a9806d2cae053e43e9222812b026c1d4801d2d9a487cb37406d80da02dc5b2801116a6595c49890dc80db2eb43ce8059016e056c5ba8b65175619cc4a185ef00222d4c59f96b701ca2bdc1da814f046e2204588824f012a58fcd23942515360fe459489ff0606310419b974b019a01b4a638bc904c22174007409580b200445a980b716ca056c5ba85ef1756250c339879d167e5adc0a782371622093c5cc8bad1102039457b86b10d7a1afc3118089012a2fe48e88b29086a0c444238970862333d421a876f1511093e5d68b9917425db49248e81339a4da46b58a9b0a3210449538ca4846f039457b8b3f1756346c49b86e90602016405b8b6502b62dd45d6980b0ce65094594847d2ce208b636590be829f039457b84472f4a026c67b40e5967e2eb402c80b702b62dd45b28bab0ce617bc5cc91e1151e27748728b1107520394223844d2d3e2ca2072cbab167e2eb405b8b6500b2056c5ba85ef173219cc8f08a8f13ba43945888a8919625adc4a186e911d102de008805917320394588823715ee08b40a78b3f06de02dc5ba805733aa2eb4bd2824f016a3c6c5c78ce90e26381c5f58a4705062eaa127c0e5162201645cc823715ee053c59f80b716ea034402b97a5175a0dbc1278bab126e04c445381d9077a2b6a127c0b716ea675402b822d002201647eb80810d1e2fac0378bf91c51034602b8bad229a016cb7c8bab1256506a05bc0b7046e2bdc0728b11029e2cfc1b7822d05da004402c8b99216a3c049ca8e0901662b6c48484f10c2207645d589430cd218fc54f40b7829e2cfc11684e5046e2bdc02c879d06822eb443e80d1016e0ef43e091d518ee2e3c48f8bab12861034be28311174102de0688341175a21f43ce8641029e08b411b8af701ca004402c87cb0a16140c3ab875b0e9a02dc5c1824f17421ebc0078e3b1fa206647e38802816f249405b424f95b62cfc58886d11756247c12746d1973207641b7840d0cde4914547863fa16a277428dc08926e9093e5cc871b116e2c4456d81d9167e0dbc1768b530c7e20ac46b89db13be277459483f913ce294c4fd94c508966604b8f83d12cda665c28c85bf01a6093c5ec40d186822eb443e879d0c82053c59f822d01ca2c4411b8af705da01645cc801116a624248ea8adb0f961d5c3ad874d016e5c9431f882b1b36235c4ed89df1652519c5d083f913ce294ca62871b2e3e0f44a2e999701a2034c28d40b7845a142c43e91d5029e03940088059016e51dc3688d510d9a187a368c6d110fa23f4ba28902816f21f4450822d0022016429d80b7216914ee384870f0da217a21a0c14f167e08b411b8af701ca2c44008805911be0d0448497772d6e1a640f9853b0f82443c03c88d517d62a8229dc79d17322b6c3e597cb1b362e821a0cb3f11662c4422988df15ee0dbc1768881216a41dc0448ce1178e3c2c35886b51756187c5c18d510b8e24ac87c414f845a039411b805900220eec8b58bad2efa250c44088a11146))))) (q (q (q (ReplayFast.packedGroup 6 0x1794294855287131b3449d41158d36184408a905e84ef2424b6493df1b0d057e041881f175666ec0af4195870a18fa0afc81f00e604340af85b501061f049ca80df10160654bd19725319e14e41c48af70fae09dc352438981061f049ca880b103e01cc06f810d02be0654bd198cf23ae5c944408b5b16ba3c7454a8955224e08c458e41958f824e5421e83b91f12633a0afc81f1756037c04199bb11021f049ca815f23ae08c4638810d1b12207c66f8f0123460db4039880b032908c660789ec832b51c4b5b8af72eba54ac59f8d6904621ac45478ce10c46274c4ee907701122bfcce48ade82bf020c3e0810d1b12207c66f8f0123460db4cdd96b700e651c49ca888101be2084405872902be1d8c0cf838915ee06544f6438995f62c545b484b72d2e0bb48a74195b3760bac60b8b3e82bf2204286800b09ae54447098624821b020c3e080df00e646cc4108729021a22049ca95673376140c85a815f04fe1a6c3088fcb092e1b3ca88415f9c76474c7e8410d8f82495a041d1b30712065434d873d103e2eac8d9815f0712065406f8823114e020c004869b0c223daca88959d022a171c383408382be1ca441091b300e6020c1c48e99021a207c44186d30c56037c40586b12a565c0454d8ce104610656086881f2366020c0ca8388821b207c41091b30106057c44183890da618ac06f8823021a5c72369c9092d525adc87588fc8713057c041881f0712242469f96b68713207c1c48baa821b0e8c234930d29ba0434c3c84be8713037c57b862b02be220c039880b0e52087c71787bf16ca3f0456d8abd16ea1b4c03183890ce6511c5478a2513a6299430583a309ca2cfc3b1819f26691b4e2f78e99163d197e386863f80222af2315c0831759057e0af885d01be020c315815f0f7e22047c49a2b113a12ac32f415f8c5646cc410815f11fa087e0088c0682bf207c5d58083103e5aa40af807328e2037c40589ab175a087c31f88e9153a2a6c4ee8ce10da62bbc5bf8b0915a60bb482b46d39e3a2dd231fc073236622047c987572bea369210fc5b515b6230457b8a8f1512277465888e9043e0bb41b88c2916e1057e31f87af0022633c3158cdf00221ebc31f84470c56020c0398823236620843ab892529ba057c0b5978b05c60ae4498929b0da5057ea6e89ad2f1604340af83f1315e303c13387f7007614bc74649ad85c60ae401c803507de1b8c6d58d10924b2f9cbff47af8c561ebc4409a2a8f5f18fc223862b0106037c440865f8f7e207c405872914ca227448484b5126226ac32f8f0f13da58a4607465f8f5e2c8231fc85d0c56020c40f807301be46cc410880b11fa5aa431f971b175628d45448cb130f6238c32f463f904246cc31588fd0106037c039881f10161ca431f48fd92621a6c369c16b20bd18fe5d596a915ee2b6c5cc801116222dd45c181d909523c744409899151e18fcad5462b903e020c06f97a517562cfc5d68b9900222bdc56d8b11158a076409844b7989a2eca21ecbab175a004457b8abd1622525459f907916c9020e06f887d010610f4041881f00e612dc36980df10165e8c3df801117562b14b9285b516ca1a9431593668d4b2bbc55a8b3700c626c221ec8a3113a249c186c011077d05d67fb861e810721f47599063103e01cc25b86d30d4a037c8d987291d3221ec89c843d061a003c47e907d0f7e226c04a808302ea00d424380a1202d23f63ab84d711460d44bc246d38da621763df92568da721f403991b310421ca471d8f93216a140c02a800f1fa20664a2c8fc7101112de43e8925096e1b4c374d3df090e3e2a369c6d325aa249443e91b311fa43ac366942a81bf037c374922710b9229e34d8fda90bb037c43e854b0022207c03986e906060c0406f97a310b9225622494f490bb1d643b7cf9b155a2b2c1be8b008eb32eac5c18b29157a2cfca6294f516e91ba606f887d13d91b4e43e8925096e120c2408f8a896f249443e90231202215cb02430b9caa647206fc7292f2246cc41080df00fa0c2c1d78c73067a1d747c9430b81be46cc40f8229032b24dc70487571f25037e440881f00e651c4405830b060212dcb5b81950f82037a34ac67316c906562a581951145152e1d98f86896f207c5d5882118e60ebc18583011102207c03988232366202cbb387bf0f821d64bd5833d022a57ac49884b7168e2e2225bd4712d5216d44608a89196261eca49901a8617220440f807310161ca4bf4819522f6228a0cad471075e0e74b5b80df9756037c0c4d4fb16c9037e460909b151d01b6264806d098501ce8d9805701be01cc0ca830b0312434cc91419580e61ca4b2f807300ae207c06f96a901d20f1441191b31042202c3948695061651fc5d4819510ee12dc4608a8f13ba64948dd8e6331e24cf225bc669324658aa0cac72910f60654959827109fa640a0cac729096e0652185c07301d2208c394830b0b0227a429996172dbe1a4a185c7291116065643d931b256101ce02b80e9103e037cb5496611046152ca59830b01d2208440f87291b5e01cc0ca81b703d206743fb982a80e7208c074854b096e52cc8d9800f00e61842168c88d05a244ea2a5c0df0a961b4cc00880b103e015c07480df0da60c2cb5486e90ede1ebeb5497370f5e2cbc5b58ac315c22bf41c48063275d1ebeb5497c30c5e21723b7c81f01be) (ReplayFast.packedGroup 6 0x3cc43128e090f3a22841088011029e181c1d383590f961c3c33486970d361a64a3896b7196e184c27293072156214ca8c8b712dad32de9b693b530651c3e00888810c1e1844a25870f2bfa29a23c3c881114238241088011029e455465b8607074e3bcc3e5944b0a6a14cc3c3948f007629b430d836b08f634fcc5c860e9a7f19a434c99ae996f22047048211002234fc26b91531f96009c3bd8cb69a7f220470482110022559c7c9877b0a6632de9da827310f52a7e9d78af68423004444082111c12228469f8d1b07661a5c3e583ed0ef614ccaf343ed9102544431286cf05cb125cc0a850f0c25084611480110036220410895110c4a1b2c36786f52b4200ec3088497073a0c046a582e50f9607dcb478ab51eea4422172c1eb2a9e0af411f81bf036a00ac27f96fc842324ac4848881239600440a782e526ba228c65b836d1b160fb47cd8a9f0cd21a5c1088d6f25ca122a6b7c14f26ba24ac58888811212472cb598b8f1d5e2eac5d68d0394ca3cdc54d42119102084254fc60f1f9618421f6c2e515664acc1f686112c825fd21f6cab31102228c1b6935d1256242411491cb0022053c33486850dea1a5ca3b94711a22143c70986132fea1dd424683ed04235d745d68bab04222c42172c0110036226c7b695a10c26183ca3b82e51de62a7c6b787ca953f0c04c288d0303d6079cb8242e5afc21a5ca2c8d11011251dc495814f28e2226c48488812396006c3ba8037006a2a7c7e387cb157a14dca7481bf001a2ca4100823f059e3f4443282e513ea20127e8cb112d663f445d98b4506f252127e8d76d167e0de49128d1e9f8f14cc95996ec9edb00448a984d70d2e168c9598f6d0d962a7cb764f6d845222048e58d111eda1c1a7cdc881029e51c43618f9a9f7f043c7094fb385da22a42298a7717bd3eb639797e69f375c24342815a9f230a4c1f94f8d93ba30a27c5d6b72aae2a744ee8349068e114cb298eda9f0f19dc4b24f258d9a395c792948e90e721cc66085629f0b03b46074f7585965f527b5cb3f15b653c45cc4f5f920223fc24096049e9f47dca828d3b00752b8e6098617017a5032254c4a9154e0df45714f49ac8623227a3c1d923553d063978e989e7b1cc4b7e4f399e6e2a6c52783569e6f29146708741118213949ce4f33910e1b3466594070c3d3cbe4438ff733065752431cdc310c51df61d8877c9e0f115c7a04b678a4a2d9a779c88f0d9e4bf2777d88b1cad3b262d493069d7f115c75f4ec5873646c275ed31111893a5e33488eb8c22183c7e590b511d654421a8c35110f539d61d4839d2acd398e29284fb22b139561cf888f220d275633b8f4891c31e8c17681ab063a27544e78a5317da38044708c289c934b0c01d4e3f85da33cc9024dd5a432375271ac0e717c938b62e985cd0cb90d7e6f1888d2dfa0d7c398879a9c531a5c3084e218fa6192a6c2c2f71b09386637a861083f3222cb0e861f013207e48ee4e15ac0a2412709ce1302821a92709d8a7028203b20b2c1650989281e0dc833a808b01145034e078b52143a702cd4f108a48b26fbd3cf06c537ae3db947e9bcf0dd4176920a995321146544dc985da0dd420a8f3d19c936be229970c9b4b1afc22b88e89b1f103491b4d89925640aa6c3c87f205614b449897bb24ba0062168c72f05a135ee49584b29ae3016c82144d58ae213526b7c30110fe554443d87312fe935aece3836a9a833ec4bfa4d3fa396183c11491850b4629a269cc4d90c1d34de3dc8bdc9a674acc6304d27926240aa678c52d0d865faa677d6fd216933a628499b50bd634cc3b38029307133269f890ea998b59cc6ed92e3193f1cacbfa4c83870a315cac5936308aa300a627d0b50c25178662785e1259531ee1d396c498ef17a401b85c9309d2dcea0f8bde90d306944349174898f05b41d084c696b72d6c5b94aff91122bfa629c68f2cd25722626c5c1055625b2620d2b3067530f69db90bf03d644f260bc8811a1200645fcd02b1c0a1ee429697bb0df254425fac1c11da12f9e36780991a1d2f669a0976312c2612c90788e69773211c5dc4bc7b01e4dc46014bb988aa239a5b8c6b10c365e4c4724b5b80ae5b8a5a3c3a51bed284e179805f064121a6434886d10e2284a57fc9210dd24f7cb028902956b1cc43999830953f1dec9904a8da36608ca542d4770c1d29fe308821300dd29a62f485c71ddd1bde34b94770dea1bdc9d647e9923e3d1a095c38f02551e2e19f878a812b1fa404a413186de04c2532c8a91ae1297646f9a4680a7015c0294a4980ae3f4251ac33f2059289e46f8f06944b0c5490949bd921a26f250cc8b12e2d19ae3358bb086d30dbc1b44523828a148a504c9192df527a6959991884ef09dcb104311909e0c424f2cce928fd117e45a845e93631e9c61e49af870a4cd24d6c71b2c4d249645790c291fb2454bb847af810a3af21f6c30f07d91e6602b94a48da70c2491740f18602602a071d5a314d90376a318080801f0374007408581c6003a035c06b001d01be037800e80ab0154007404f809e003a01ec03d001d002e005808481db002c0764009801203c2352c00901d9028e00480a2890f223c24386e10dbe34743cc92b91cf5121e35284870602223caa98364890f121c68e46a58d4a4efcb8146a58602223cc05809b090a3fdc311462b912614363d38ada896f)) (q (ReplayFast.packedGroup 6 0x5c72706c2d1110644e46774dc591060c247d588831d3244e4bb596ff0da619948dc803b28923a0a6dfc30901362cd497780b704d26424a968c590b9e20226d4c92b244135be44095110c4a1b3cc0a4d3f8806481268cc7b3207d30ce61995690cc219942e7803a9867039c6194a218f7a36a23a3c09b1de642fc8f590ee8a8311d41d0816d098e130c14b82e3218a34ea169cce92f6508161c182d308aa210c83040f58342069c1c183cb117a250c07a86750cee15044b08569136e09440858a9b154629644aa87eb241e115c98c410b9b4a25b49078e6c81eb5be458881ab171e069c0cf8383092a0f2c3e888bd12860c5472d8a8f15122a4c54a898914a2254465889eb12aa36943a380f502aa4634ac5810b040a08341078447019a34d40568893233a1c9c0448ba906d628843d981f70ec2690c7a883f28e8f535c328864b01aa1af480442078c0e0c540a78bad0e8e2eacb5b820716ea0344199971c8e8f220c0088d7a840f19045d08b8f0e2a18fc3038b3f070a33a47dc8dcb151e291c27484e50c26016c9d78207165113a644187470e8206ac3ce950b15b5081e1848b3f0c7e0e142068315029e2eb45ba88bd12860044674805b223a1d2c223847d08f60a0c103803b148e274c17982f10b620c946b7866928ee396c9b482751d322a2454a8d19196225545d0976d1b4a1274421872717ae05545c784e91a7d35be3078b3f0c7e0e1402d840d029e2eb445e831500224474184874b088e0a0c4e98325148e220c67484e51d32346469f9131039934fe5d08883117a250c5c78fb903563eec56d879d1d1534663948b8f03562b6c60cd9c301d5034659f840d062a004405c8c1913a634fcbf08685229a3464068911d15b62c44afb99c33376460a69fcc1913ba015c5d68b3f081a0c5445e89430c7e33a469f8e99162239acbd28c6f2106358269fcb83117a015c49b8bad12862cfc31f801119d221e46df8d6f00b634fcb7c8b109b7f02e418a8011223a184c26d8dbf0e6e5bfa6dfc875113a22843a691a69adf21e405c8611081a19a4a598e5b23322a5422393d29a7f103418a88bd223a1d2c223847d08f63e0401d89f9237233849084d19817218fc1c2831500225f84342914d01a2016c88e8b11064a57dc74c81ab0e522e3a60cc0b900ae2eb459f863f070a0c540088ce9117a27ec5478a9d0506111c22b97a51d320c2460c914d190744743a54c1986122cfc20688bd128623145ef8597175a2e0c0ac867d19064e945cc872721a23ee2053c0a700ae1b4631f8b2905de2cfc053814f170618bc5b2840d062a22f44a1801106da33a45ba87590cde0e9cd1996bf00b6410c85340a796520bbc18a88bd12862cfc31f836d19d22eb42268fc10506081c1d389dd162239ac053878b1b7d073645e86d1039a084cc5846d19102188c36885090a06142c85a960320ba30643088273139930663d9888124c61aac49b802534323fdc47a876128a6071a368c8810c46183c7c986d11146498c35580290b5a169460c87672c063b3c0e346d18f661efcab341cd839a184c7c9936d3061073604486690a065bf40e68b3f0f822bdc3d9850921d2396c54789dd162239ac56d8ba116ea053c3688b82839b140cb7e87d70a16629c02a88bd039a1aac012811f259a1d620e6c5030a1222040a7947724c60734a884d1398d207148ae8613066e140c9594c69867231a419e4ce9917a5adc0a796f299b701a4000998c8b8f14243df855d0ab2171c6744c9f981e65aa452c301114931a643c95d125652d0e5a1880f9da610dc4074b43968633ac03e84390c2a1d742818c4096872d0c3074b718e5a327a5a1c50b3225203e3518ed319d60714407833b15f721e4c4e92b2901f3b4c0e286a319d618344074a9f90560c0c54f8ed30d1e23340e297b90676203e3b2880f193d2a7e1818d4919d620a403e92c91ef259fc43d4a7d805220a49e348379116323404c816f2fd51e1e7ef8ae88e1f1ccc43d43ed910e393c48084811fed0d6654e89512d610d46317863e831306248f041cd803650ccb7e80550fae0d445d69471110202244f681cd15ed0d4644087b30e4e435487882bb077e07b4108c1c104850736bd29249153a2c444ee8dc481d70044108835901d61bd434b869b1a2254444d291510c2503ae1088359125624c44848011003622040a7860f0c22016c88e80eb09ae143c013802914fa264c9da98311a26344485a8cdb28e21ac487881cd0f763df470681ed0fae5acc121925313ea0fcc5948c7106a2627c54e8a9b13a633849238afb211e2d0a1a8cbb3275e2bf20e6c60f01d6135c30880110422143c01393b5306242d44408cdb21e20d640a78273253234bc5d68af712622b144408cdb0c1e135c308805b121207341df88a30ef65f9cb8e41cd9256242444099c706d611ec63482c317562ca44028fb9275d03ae00882110c22183c6978359125624c4440814f2a22189465b86cb0d9e009c012811b0076125c41b850f260e00340e680eb06a2228a075c05b1212006c440889b07da441c0f5823f15ee2af45948f23059e0afc40296b30e1e2ecc0758b448e1f0bbc59f83fb089a0e1418f8d1909350fb688e805b158a1f2c85596df10a65f1c1f98bab2d662a7c5944359802222043c395110c4a1b3c1ac83ed092e38a21acc7872a221b3c365803b1102) (q (ReplayFast.packedGroup 6 0x407c5ba8b8f15ee15147b546b78f2e064ca3c46b387de44ac96282c70f2518bea0d815a8bb764241f745b78cd21cf22b3d3f11992159cd1589368acf3324b778937075e0ee400c85c6817f1efc2848f01017e184a2b2c88124e113a6479956489675fd419b434b90f21ccc39897f51f5d0b4e3088ec90c25054e6908c8d1ce22ad470c408d840e02b441c90e90c7e2eb402b814f10fa2dd45c1938d175619bc0468af702a660b41698b3f1cb62a3c5498a47147618bc5b288a309960e9ca8995291d321ac43888fbd0c72176c5a9855d0b8e1394b5984e9171d054e87480ad040e2eb40468839271a2eac57b805716ea053c5c1866f10fa18fc0088b1105da0dccce582d3167e500420681591cb613bc75e8a8f15262a5422388a313ba28ec4aa8907077e371c35882031f7a4dfc05485b72316270a046c0ad26ba02b41038bad096643a441c8ba1271a2eac169805716ea053c5c1866f10fa18fc3788b29186e023422389070d621b7c0a98a3919c227fc74f8b8f06962d9446085ef1c410d2e181887d114638eca4b884282a70c0c31f814f170612cc59f887d1f7a18bc31c85db11462d945a98b6725b638eca4b97c921da210c39c408d8c7e081c5d6805716ea053c5c190e9015a2e849c68bab0cde12cc1698b3f16221bc4594830306f20564386887105f2054c40988152d661f4c75e83f9082268a44b08adb0faa2e6441e883f03b225b404686b70696192c4e089e082a7056433788c1152a255424e849f081e104415581530d66159c6d941538cde23045498a3b151227ac42686b71b66159431c8c0102a521364b394d713220354328470d8c7e081c5d6805716ea053c5c190e9015a2e849c68bab0cde12cc1698b3f16221bc4594830306f2056443e870d093a0fe442685ef10f62d94451884307664b6cb59874d15b62304be48a8f1f1a2e62426c0ad040e2eb42598b3f0c7e053c5c1815921d22e849c68bab05a62c441bc870d093e0aac24e8411081e015c5ba866f10de1acc35b896d006625845338813109a1c6ca0a486f8c7e081c5d6805716ea053c5c190e9015a2e849c68bab0cde12cc16986f116520c0c43e887b0e22266ca0a8a2d1c41210e5b886130eaa0cea3eac30313991c36874863f1742081c5d6814f170602b49c68bab00ae2dd433784b305a61bc4594830316222cfc1bc89fb13f227746708e9f171e32ac1fc9a2915b630a44e68b988de32c4459f82f5298a0ff4a0189f919c2279c3ea88c689670ebc79a420780c22eac31f80112eda21fc46f80ad24e22e0c317863916ca2d4c13f80192f91078664b88fc80c302b403088df2c76337cb17406180c22d9431f80112eda02b40f08d870e1907860308b650c7e237c0f08af700c622f45d088432eda43a459f843d310a10341c28b2901720c245ba85ef0ce648dcd198a8f10de0bcc4e989af01ea3df456d41e180c22d9431f80112eda305c38641cd99c248da068d58d15b50186056976d10fe018459f8cdd170618fc0088d87214d018645e80112eda21fc46f80ad107212540308af7113a24dc98b8c172566273407540618c7e0e14206890f092a2e8442188df2eda21fc3b480ad1146034410183a716225e94b7c8283026201844e9924103c23ecc4d38ca481a31254056976d10fe228c05380d111be22f444e8937081a0c54487801110720efc10387271cba07d40e6421f8e621cccbfa40ad843e02b4bb687b90f6603ac056976d0c7e1ee437841f39256228434c81f312b22b8c25947f5a14e18fa10fc0ad2eda1ee410f40ad975a053c05687bf0e9902b65d680ad10721fa47508ff708ee2cfc0088b73171e3abc5d680ad10721fa47508ff708ee247c1f68b290dbe220c43e9505029e02043ce90e917aa1f1400c88a1077e4a0c6999503336a469446c87f5053a2e6456d8b11267a07644ef8a531a56145c2aa86251f4658d405180549a671dbc5b28b9915b62dd458885ef1e8d2f560568bad16e6053c3e5805127ed2dce0568bad123e220c43e8b7317aa1ecca5e87b9029e2c3cc674bd58a661dec6994b73815a20e45d68ea11fee4afc48f87bb110621f4008956e948301bc06149899da64b4c14c813c91072eb405688391d42247c368cd3b1fed02b636887b3015a18fc5a9851f16a618fc07586338c662d923a6c63f0de3147c5a946d1aeda02b431f8bad16a6053c28fc6391705132e368839d15ed08363a68612815b1e7441c90e90f721efc3e2976d1d5e2eacb598b8f00222e845d68adb1732006441f883d00ae053c5ba80ad16220764106937d16524c14c798af6841b2e0c337863f0a725c9459f88c102b22a3c5498a4714a228ec3a08d2b09ca145c265851f0aaa28342ed894d0d6e1bc2056c7b92eda2eb40a78b831756015c5ba866f0f8a2b6c3df8ba10c7e2e3cb59879d21d2418cb928b3f11822dcc0ac838f151e2a5457b8a4713122554180839d262a067cb85833500b60fe4520849d041a111c99b80ac8b172f5474e42d1910644e416883091b8a3eac34794b30d1a5bfc5d58261329a0fd4068842315ed0b462c586690d1e52cc70682d1110644e400896fd2e7634442e986d9184a14dcce196be9c1b2eac02b8bad11063eac2c09937060220e4b218e230d6249fc688458b910600447068fab0b02162cb0f960e9c1b0b4402b8bad1106183c70699c33092) (ReplayFast.packedGroup 6 0x20540ca4563920223fc23b9604832b279c84b87d9032908363228b6f02f65d62053c057014d065681783d6815b3454457840305de0e1c6de92a32e8d029e0498ce1115e100c45e83cb2c4223147fc8b8309a22dd2049c09319c2100c457819511923ee405380ad041912a60a78b82832b0bbc2018d15032a083443e80a7121219a43088683114102b6bd18ce8814f08340498ce126963ee4056814f2f46029a0bfc2872ad605fa106c013175906560098bad029e03d2056c0131b6d024e0098ce101262eb402b814f20c6029e59f8b830e422dd2049c0ad00263384457840319d22eb44628093015a06541e580a7114102b60098bad124e3a5470483bb0f7e301c0098bad124e382468a840305de3a541b6831f00b63384457820d122e202c00981952db62eb4493905d1c122e6468a8e9506da321c0cf87bf0f3a1d94bd190b5015a2c4404497ef17324dd40d0c9df14a659b45d04195802621f45d640139102158c33e81950c0e24c444f905d1992345420182ef0fea0c7c02d914d190e279c67088af204a2274673879d09522dd45cc81a7034218fc5888b53175e457c772845d03b2004c81789452f1e30a433a89bb13be23244a9881304320a94104489f8fea19f40ca89311a2a227c45083b932662e3a44fc67d0ac6345420182ef0fea0c7c02d914d032a181c4f38ce1115e21d43088613162219a422e88c92f1e202c7dc824b13851fd633e81950c0e2c441b9863e8953345420182ef09520c7c64389e719c222bc5638aa515ae2b44772845d00ba2ebcbc7827902f640bc49f8675133a232440b81b089530c542548ac706e62a9233ec56311be279c68a8ce1115e100c45e83cb2d524d2c46285970fea1cec8bb8dcb2dc22e0c31f94c30cfa2dd44b4894b05a226fc4c88b111dca11741b9978f190e457c104802d01ad1fd65c18b8f0ac6237c45e85670fe919e633c890d1c65158e2b188df19c222f4b1596a91c6521fe3d98cde8ac72d940ca8d3f02b63454635893105de100c2b1887f113d158e3dd863f0ac62b6a635c40305de0db41dc83bb0746321c18f8db3033e018c55b87b30e4e364c6938c6a832b065459f4c6b98d60034bd64db388060bbc18f8c87062a318c85197989a7f2dd45b288df1a2a3384201923719d218fcb1d8d3f0c0e2c4269dc88111461844341c36d1e510a2e67091e113ce1134b3b80fd18ae165c48788af05de001c50a86e50c8a1a0a0cac2ef1a2a100c0ca8b65051618fa0cacce123c20bbc2018d151e06065418f4917a15e2322268c917298505fe39f817e899f133c2684d338cee3392668c92f20511ab601480250d5932ae60085910b2a481c3054c9786024edc9268b3498cb0c0497b4c2b9cca2302608d4b3304e46648b38d10981713ec9b68612867306fc180833917bb3eacbfa4bd587fa33925b9c60d1a252b8e0738c2a814739c4646814901452a4e180966491072f1430786131f260064bfa802b0a4a220a52ec75f1bbe20ca51dc71905f6266251cc6110c263f142874a35ac6e23524fdc11f023661c42c0979493f3223404d836b03ee3bcc01d4097911a5a3c04b836493d71a140738db88f2f01bc3094571801a1cdc386448b853645e221ac72934263194440805710f6063c1398fd70c2624dc05a889c840f223c1cf91eb06ca585c8068e2d0c510556b7f8665224a30ca099c1330ae2305a099c797031204cc5b28bad167e056cb5b801116ea2eac339942516520554103888109160fe4c248a5c82ab2eac5d6942516522e3c0088e23284e0fe42458ba0826706245b28bad0f2e2cfc0ad96b7039a1ac456d8b8f0c7e2dd45d58b990f46636c389838f0d7e1af433995f3086a162c4b6896102aa5e9447181328b17075c4238455261110d640b858b304905560aa84111d7904ce59f84351652056c1ce8d9102664de49ac84472a7a4b041fc848b2d651e5e95d80f4839b51c405c83c48313020c0c2893101eb27845b240838f7e073407a872917ba020c0ad879681eb27ac0e680111f120efc00c96b7175a43a451a815b15ee2eac5628adb157a5c745b28b75167e2e845cc820500c60c242f78673081a062438d9a33151e0bcc4e980f5135d1e5e394876113f21d7a0e6cbad039a081c87487bf13d64d7400880192d6e1e5c4408a3513f62b6cbd28ba116222e6428b88e703b237ec3bc4a3591021efc3938cd08f2f24dc0c241cd8f7e27ac9ae81cd10fe50c43df89eb26ba073443f872900221dbc00c96b7175a28e41e2852d0f2e4114b6a862103a220e40448a35162128e63949790839b1ca404187bf0ec21d7c0e281bd1472141c01584fd0ea60734972800f1c4d073600889eb0e52020c3df87610ebe07140de8a390032073440185d50b96156a51cc15b252a5af20e6cb2902b65adc84e946926b22eac59f83fd267a2d945ba81cd13b527eeb6a861e93f328fc28384fd0e1927ae5b2856513c30d445c149c3ac8a201a2b2c7bf0ac9270639490fd103e67043af92950a0e13f401c92910e1923ce18097cf2565220e2d2855490df1844307807917d63042432c07b1a25213648490dd2eed210e05990b4907f0ebc49b42e591025444312814905c9186630c8a4e907b3cac43247d580de18423e9c1430d491e4e181830b04d2302c5e4470d9006201c2e885828de31a64aa245459c121efc3dc8b29029e)))) (q (q (ReplayFast.packedGroup 6 0x357e21895eb0992357a6e2d713066d0ae615c981e8a1b14345cc4db98862447c8868f9c9b2724bc6c9412d87a20f6407d812c9b2710c404883ad02da364a6d9c5e70d0e1c1a27cc16d075a0cd419b81c5037a5c4cc78872b09f214942f384e30b3e1c1a6b6d7bf1ad9364e46b84c989920a64af54279a56601ec13c4d878d5a57aa0b1c16d075a1c240b18c990d96179c01d8c7333e5360e49486cd0e1135b60488ada9abb21d419a95431f3e07226a2cab51f5d34fe24b8dab06753486365986a97c714b43de839f29da2f8c6f08f3c99cf0e7c9ed4cdba13e09c2662c6cd110a188c5198dc310b607b4c5b4caf8f7a14b40fc454192521502655c7b92fe2361a652c88708360c0c280925b1fed058e367816298ff1cac73d4c6ba8c214245b8861298831f0c92b481ba112438440d4c33838631fc3b34a118b8607047694a0188ee3a9a317c92b0c5d15b6396872b0f2d13d63da87270a5a34842a985cb0ad513362668a01142213d4406856c963f1af435f889314f63384a239237051219cc2f789ff144622b44b88bd71406284458f8021020a03ec30586510c6213342b68e9f09e92c7e4c685ef13fe288c6554b1d963a2cb491b8b1e96f32ca476f88bb16f12efe3ce875f176d03661348261010a0364530c5770055297e01a80370bb64b1251ed4591ab928ce7fb95d693872bdc6848b52906f14b441b49c18a123e4a4cfc9291e49267640786150a16140c8d68c4093232dc430a49778f86070c19a88791b064aca4b9cb710ec5245e21088771a86425446b48c98f865242453c00f0055227ea9d80790a2521f6149928a9037026ca51978520a242fa3fac3990f8633123ecc8b111d11cfe3e196728e4b01ec9d181bf2a751c8e9bb8a6c8e430c24a694717860210c4b32470b88de45a233ec88906024f0a33cd0bf1c3a04fc754464f8d6a619a301c8770c05191e2998d6e8c03247c0c444bd811232321c5c16d1c490c6e7ad8e12855f0e2c4859102851743f41458d45103e1d7cce089c10b3a5cf476999128517685425e427989f6184a106c02307161c92103d7f50c2105fe959878e825f0eac4bb40d781ae19dc33a896881af23144608411102e25a2049c2e10055017601594771a15012e3af87610a1606dc0e088a7005500b66198581181d008e0118bad0046024c67088af00964aac06b820300ba4cfc01640d781ae338445784030126008c02592ab118a345418a9007000e191c33e405d81ae338445784030126008c02592ab118a19a44f38d1505de080c01680fd22160f4c1b6838d177e0e1c2238aad0dda2cca016cce10126008c02592ab269622bc20188c50b2e083414389e705de252c0bf8991142a04bc230805d005a00048a0412f99c222bc20188c5041a279cbc7967702f6191401640d799c2024c011804b25564d2c4578403118a165c106828713ce0bbc5a0844d2f1e59dc0bd80fd12d2252c4b08a5f1466035c50a8645153200b4101828a81af0a1c39f87d91035012e0498207175100b61068ce126960a1c4578403118a165c4b489bf12ca267c4a5899113ce0bbc0d88dcb055e012c06b802d025e09e2103cce1121622bc201870b041a34541778315030e01745ba82071706193c99f86010636493cc32464f970622f404983cb00460c543278ce1269622bc20188c50b2e08341438d1505de25f4083874730c9081e485818700ba2dd445e80930796008c18a864f19c24d2c4578403118a165c334820d050e202c38580a513ce345417786791e96252c4b2896902fe25fc4df8a150e2e1cec6e596e119b62fdcc328a6d0136081a38bc99f050e06c4000800512e51c2e0118093117a5b245d48abd030e017431a8ce1269622bc20188c50b2e08341438d1505de0e3479f863b12f91a0e38b8a148cfb442c300c8af05de08346708403118a4d2c2cb817f142a0a1c3728d15063e180402e897c8c8f242c0c3405d841a33849a58287115e100c462859700ba3e1a191d8a70c5108362018d151d4a024c5d4838d157a0dd45888dbd167e0bbc1918ce1115e008c45e96c9118a19a402d8611147a58aa02ecce1115e100c46286772696165c4f382ef041a191a011c09319c2100c45e805700ba5ecc01180ac84f30824bc740ad96ea029e91b8b648047345467080a700ba22f404997b304f21fcc4578403118a442c9a58597190e0a1c0118a6112ca1b942fd897d167e19f4056881a8c8f05fc50a427981262ea202ec09300ba2ea20d6c6cd1252431c0d6419592522214427856280bb029c0ca805d035b24a444393dd1d8200ea02ec05d174106560538929195d01760538929117a0c541e5805d06da0e2c1ba838d15b62c4455e847502da131cc1a84c32bf60b84a7f84432c0a00ec70a8121823e172c385405d80ae100c6708b75014e24a452c89e71a2a22bc1778c87063e065446486750cee01744b28d6d035a09e456d8b8f07a20f5c22386450c8e48e43f28b9910722214a298e1480bb015c5ba867316ca19a433e805b05de425c05389290126279c45788bd041a28543918715128a2e3c02e9043157a05b4090853b0b46185a0cac40300ae2dd468a82ef063e016c3e880a7125222bc45e88132d66065450a85ef16ca410c5a98f2502da421a33ecce1115e100c9a588c50cee32942cb89e7115e100c1778195041a28520cac8af0e46) (ReplayFast.packedGroup 6 0x3b3c2e1421185320842061cdc301851e1603d839b1a251dfea7c9666846b01f45b8823500551d8e0e187c30b851bce36e87648c0b2b8447e8ac889c3328c46b86a1197d12b6ca98afc88db05246d544138e6e201a1a6c5ab0eba599a146c88d1ee1069e01c839f201a356a0a6c1a708263b52094c1b5025d00de01a80e7069a00340a68037060654940a58147095a188201bc14d069a00340738037117a1a3c04086612b8204a201bc14d01ce00d401b80e9ac2e12b4a884037829a03a401b805713d63d3407380352c2e12b43308669069a199c27093432b3e222cc268785176e5acca228ba8829b0d345d285810e6a412ca59826127920a7c8ef4037869a0034073846d1c6a181436c803702c22f6a01bc46d1c6a039c36c86610d1a62bcb6c828d0c0a00dc3338eab083a0d34006814d097e2f6c356c0b30c251936a5f8c2a8c0b11b41a680e70b02412ca3994b304c262ba27ccfb911810f065d88b952c122e7a1a6c3c101ce0d34b6c82610cc2015c607919908da297c96984f910ea200cbf387f889f3039c1a68c0f2db23adc8cc434d8782303c0a58149304e0d3482543c1981e00dc618814b304e039c61140e981ce00dc27c83c101d2303c302919907ee21d4a5996d9209605241a685850f5e16840c69a12869b039c1f891990af218744fd802a81d30d340748bfb17ee0984a59434d8a061cac00684f90782039c01a952506060d3432696d8869b377c6f5834c8c9b003401a94b304da412c30a91df0aea304c08d94dd088913e607380351102589427c94b32db2412c0a585590c2a18142ba8581005609b408d91de8c0b589411887ae8ab3140c11895f689f3220407384f90a06303c11896ab233113e6440962501ce12348cc88790606377c3e0834d869a1d9414f8f9087830f0430980e702965b640a3995d2d56140c0748c0f2b0e5e521e0c0e708fa11b40a586612db213e4306855928fe1ed43028deb003a0f04c61460581ce5b64330860d0ab21a449da936d17b608c43bf98b28ab300dc6ef977b0e5630c227cc68d2dea07149748e110c1a2dc46f5876289e309a430244b7902a204c4b0443fa00a2b74b288b12881706f48b743cf924611bc48b43c58ace06221aec40b2e550b8e5168a8f153a19343258fb706b909ee1b7828313ba43920ebd477327600aa0b7d74320722b520b1d877173d02c63988733286501b66e3806d0a5a02b436697ea815b22446e3806d19e238942968be7075a364c6178b111ada0244a3880ad07f231cc20d85e70162343cb6780890cd216a42a98bad0f3a224c6728a79165a2fb468f40b199e2222c29686cb02de2eb4b0e80b110f23512058c88b0ad61e744498a7b14f233846588bed1aee2c72056cdc700da33c46c9947111223894445852d162235b40488e710d622eb4b0e8089015a21e417588f30f3a224c7378a7910722fb478b879a815b01b4296961d075a222c19b8ab510f501b61d68dc71b2605b46178091112202b402b86c328fe5b246d995f318e613c41e28bbd066e0cd4058806d0ab23204c4940ad875a371c6c9816d185e35b404888911c4a02b420d830302c624a4a3881d70cd21ab437a84f11aba52fc3e48bad0a92224c53c8cb104f63cac17184bf088e11b4473803b107212dc21f880084f752fc70c41d79b8e364c1d680ad0836058c494947106062244712816d185e35b404881d70bce38cc595870711261ac43658a7b14f200ec658846b04f612fc5bd8bb327da618c15c98a483af371c6c983ad015a106c0b1892928e20f2c4488e2502da30bc6b68091288652fc5d68b6511262a0453c8a5319620f3c5d594bf15b62dd45cc8b8f03ae2c7a1e7c30308360eb4474844715c667441f7427b8d621b3c3658a2711d200ec1338bfc815b22446e38e251b262c446b68091014a38b463980ad079e224c53c8bed09f213c40b18929175a2ca413d98431a3d058e6c9816d185e02441d68d8702c513e637986f902c513c6af984f8879f31cc0b68091075a1e74a5f92e31bf613f43958ddf2bd62b8c37c95f2815b371c0b68091075a02b43ce94bf1c1a38a2056cd6d162230bc6e38d9316f205b464a8bab1c5a31cc4488e2501220eb444980ad079e1ac427895f30d5a2b8a056c89314f633840568baa9c5b371c6c98b79112238940b68c2f162235b404883ad0bce32545d58e2d0e0e1ac4719889314f20f3c6588ce530f6618a719d4bf0a0e38a21e7ca7b14f227fc658987b15c22dec5978b9f27da618c32682f5079e2fc2716cd6d162230bc6e38d9316f205b42f38c95175600a44488e2501220eb405286690b5238a467283f92bd652d4af984f90f9267f413d4e298f3a52fc97185530a4a37ea712cd9302da30bc04883ad1212058c35696c92bd632542f38c729c431e9c5cc4dc5a566371270ec1610132031270ccbab2d6630aa706d2e309fa37ea6f0ce130c492b8ea8d802a878b015c5888d6d01220eb405288910a2e14b4292947f256637ec971827b15c6378213dc3c504f537eeb898dc3018909eea5f889314f62a0453c8a5319622fb47da827b05ea2f847db845d0092482c2e083d98002406213dcb25164660fc564404993ce0bd45f08fb708ba347c8f3920b0b8240640198049008e26fc50a8ee507b209ec8654de18606106c2928529007611acab48f0904c65bfa6e3cc2f2e7d)) (q (ReplayFast.packedGroup 6 0x1bc65818d81166118ce3e283b91e0118be4408d088ad325dc729850718e515169be892711020e8c469872119f6175c9f04409a6da4a6218dd1470b4631da031cbab00c6004431f8b5319de18ca0f9d5dd08420c6a0eac14f175a2204a8886250d62022472188ec80c700445d5888124e21f1456d8bab185a5e04ccd888124e21f143df892b1b1218bc5c78b99167e2bdc0318b290a8a49ac40586f080c730b4ccd8af72f022cfc6c48b99029e18fc6d48ba1110249c43df8b8f011a3abc49588a106da1e743178dfb16ea2eb41e590db03e6202c5b28d630bde018c5218a4b149a295c4cc8cc11a6a07543f087e305e610241568569137725144dd4da9985a5e04ccd888124e21f144958d890c5e36a46778544985b220493887c5029e2eb46168e2f088e16bcc474e2f9b12053c44092710f8a24ac450836d185a225c6cf8b990f3a2eb45d08adb16222bdc74881d905da3a8a616c14f1b1224ac44088a124e21f143ce8bad077e088c6168b2917322e8477c8adb2e322c42716ccab126e40aa4a7c713129d182685886091e2938a604283f089e3079c2784db9a3b21d125fcc88117f10d6e0cb835b03f5186638986191c0135963a8887a9a8b174c1b38cf18296347266fccf102b50f163df8cdf11025b6c1e24cd18b062012618c2c122652296296814f2a22572cbe488f50f2a00620c5c18b03f520f623f8fec8f03354c70483b90f951df642d8e091fee1e04a88470d8e1a0b4c39a873700dd1c3638684991a8a3012386c14f00ae3e5430780290b3e1524400988310aa3fdc01d80991a2114c60068531110a578a2ccc03509065492182c30526611596c9e88810e4e1eccab044b98222384a257c3f907fa2294594847f1a523efc67b44358606588c19b83ef021e013c24180ec80e701cc21a428f86061ee405c8c612a1a087c309425ba9ee40a4668825b051e23347d392f91b710a3e12d843119a253dc46d8ed3095e0a3c7d383ad22ad12be12d843111b63b4cbb284af10f24acc40188070ff213642e8803b31960cb430944af84b610c466894f72d7501d6218976519a240a4a7b8303005a12bcb168ed304c2543cc5d84ab00ea3592257c3032052207c5f588251fd601f43c784ab24764e24979402d8d1e447c070802d2341096e66894f7018a3e9a120d4590a6e175440040c5a0522424bb28cd116f60314618825b1da61a8434788d1095e0904ba444af84c24f24b63870d28b215f42b2861f2fd621dc41e40c5a0522decbb28cd129ee12e4b1684211da61a843478a7104c21664607806f1b860fbc25784ab0189166627d85250e6a386c30994af0aca16642aa44b98efa2ca212dd02916f62424bb28cd129ee58b4b308241876e30c481494f704b6236c3078611097232fc27f850b0b3a01bc40399c103260664120887b11161f1a12dc3b7186238a4bb28cd1205253dc3518ed30d4229c446882e104b618340378e1b1c5a00ec371969531066654a2c80af0c4138b604c8e7708e6052cb3186211116377a70dc52f1dd9096e17083b70c263874077825b0a06135c26c9089100e6704b31888b0f8e12ec120425b9b861c34bca825b10ee00ec7ea862298631ca439a873700de30c43cb477d879638a46688e2d076e005c3be8beb1c5e29c470d873500de370c0634e2fa23e342c65f4e1b8d4229c4a578e1b0c26031c27d8dc29c3701bc2928e1a9c5b5d94814890919a226aa3bec0790ef938a634799d53056447c2bc8cbe9c4b39c4445852d0db2477270cc39f01c607bcabb4c53aeca3344a7b8729103e43f43af850b0a0632fc629870d221a0a3c7694e0da6ca224a6fec6a30f2e373e3508ed30d1e304ca668ddc94e31a84769868f04be15c23bec3b729710a561d295d306cd050600b83b101224bfc538877c819304e40a080c8848f10341929187063a016c3a2886b09ca373a122c245052a091a652c8d71dba4f32631c3af124e32924c7cc63196a5632470d8a128050dc638981ab05da0dc418e8a2b11c2345440c898e863722041d18cfb08d20c6cabf4dfb975a43a4a388da9200137ae48699489bbf13746ef4095910238bccdd801d0cf202526f4c7291d3129de53b8f0a9bbf14bcb5e4dc79d1a303a6d9c30323f90f3e02b83cf315e0fbc2918f848873047421c83369b2725c44d381de9b0f45f4285878e9af70df46144c4d989a258250cd6a5143120fe86a883f20b935de46f80891f161ac486c41e9a7aa07a40f6913d007650cc6884d6d873a07149734d5d910217fccdd8d5b0e56140c73d95669ab729b4b7e92ee9a8b569c85a4d138b52454c1724c9d993a2eb21dac3b510c933be4408d7a95c700445714565a3be1b8a05fc0510aca171c05f80188bff17fc2818e748bff39d42ff8cee94231f0c39e89c119d62842651c4df16ce08f47d1481383b2204a05bc72b2ba602da64ac029256d32063948a8c98634c1c35086108e1f0c143874c23836a52325fec3011d892f9e1d895d8977b1cbc5de4bdbad6e053cb924313862602aa5dec85110112ec6704805111462e9649683be96f72334c2b8bea96f300e443d938f22452c7e21891ec85771c9c6f482bb2a012c76bf9996895c72ca48a18abc817f02fc2e349fb8e6261824f5cb6d171d245e2999040912301ec1d881c318d1205631195491349204e6c08dfd23c51e6e28485ad0b4a) (q (ReplayFast.packedGroup 6 0x23347454e8d91b63a2e6ab82611da5258e4b186b917ad00be35d802f11c93a0e0d582a88f23222c3c84e7b88de57a24b1ca7b14f23384658896311c939de95f8ff69ceb536408993cc9a47248c95f88851a4662b2736c88b0e5e07bc77e900d266649e453680a12ada56021e7c4212eca248c2378d4311ae3b4c35086a305260f3a72ec923211a248cadc4e539df6370a727c463265d390e20d830306760cdc1d581c886471cdc39a87ff0b9e173419194c68b6b19a430785b49c6b0c041cb888f01e2333425f80a119f138ce1cb830106c538be8c0952904ce3fda6e7c6a31b9d387e08886a49c07175c3fc86e28b3305142cc4dfb84c23b426fac1d124cd36a67dc932c8dd3222437489029b13303c4e64d83912202aa0aad37702a907063e181c099ff01bcbfa83c899e706ac1234cefa6ee081a676c2670e5220ba437c86f00dd337e18485db097312e41fb4cc199fe224a61dc0270a1618549b6911d04e60fc2453cd1f2406022c61d446785da479a09bc7a72bfe1c6c4858e051d224984788813708cd0366133826101b200ec2b99457114d05ae4448f4e812724bc65f8f6f098205ac0494ca980da02aa647d9a72afd158e442892928463b047b485628ad30eac2b44835925e367c6478b1f053a20d2209ce71191a1844367849683af1a5c01481d70c1e16742094c7780f654ec2168be698df33b41034c35803a189a616c7131c0a2f1a60cd13d217d27f63e181c313fa59cc9f34bf788a22f5a17bd605127505e60bc82f7068927266bc806c841f12e41f741259242222457f8f5f00a6240c42d960481ff0fec1778387153a2a6c55189d312a2279c4aa8dbd063e224c1e8971f093a48cc24d820f01fe0a9409289c897df1c7c4a24521861e14825bbc72d16ed06de0db87b728510456013811482ab183c3088505304500b663e868f005a303c0aa4239847258124c2d2b3061525ce33a89848663220445195670c260cc44b94ba5917a018c2e38509101e183a467d0c9174a40aa016c68f005a233c5fb4ae184261844307806f00f2142c396923c95a30c048684ac58e5e4742375c6eb1be928b6568805715c126164568a2d151e5c5217cc97105f226140474a7787221e9c0ec889317de4ce2526c16d1b0529260b6839b083611a4c4349fdb20e57924bbc37b08a61bbc3738d608ddf2a8c4aa86ee921f2dfc31d863715722d1c5a7406180c2018a2e1c8571fed071e0e385c290e70bb48b1465f99d601e43094559982644345fa90fc8a3329e45f68cb114f64f040e98048813b2eb41ab88bd1e9a22a418a809d13562ca4474844704820c24c4f4241990618441208612813b2eb44548357117a3d3459f840d062a021c4408c7b0ab2146404e86b10c3e559c47584d70b52143c3e08e2a813b021c1ab8b3f081a2eb445e8f4d1152156404e8a9b19c23a5c8f0409d86ae2cfc5d688bd1e9a22a46b0809c8ab3056c5588b0520364e9a28cc8bd06ae1d3a0e0c1c10b8512de01d86e30c46125c8b386110c265284ab442418b521aac0898c34821b142c281850900ae2204086872910f60904524435780c22cfa102c2691e1e264c2b8406186ae081403081ff029e2eb44878fc116520c5444080eb287e44dc25b83091de636447d5803b2ce25cec369911d0c22455493144b7921e22a45889411096d0d5e0a78bad121e07fc454831511020d5cce1997b16221f5c25bc2ed08a629da1abc1ff00c203aa102c061029e2eb448781ff11523ee462b8a8919620d5c0a78bad2492114c10243579732053c5d680611f72315c5478a4733cd081660c8b1080c307fc03082050f820434394804a840b053c03099bb11021c042068bad121e22a455e8b112f4a31bc924406183fe197c5cc814f175a243c7e08b29062a15646f4806116ea10344548011157a2b6c5d08ac5040a12dc28c8a5106ad14660a8845713f912de206890f11522a3c54e91e1118610f433b84b686af274c38d8adb0c221cf402d8b5313660c7c6eb8ca90a32424a030c14f175a0184487840d062a19a434d91e11c462a3c54486b114a232c40088ba11a220d5c4d290431365156644086852fc2156410996252dfd197e0a78bad03fe243c45488810cbe19a48f08ce1149a2c4232fcbad162242b4b7c413188a604c221ecda521c625b20ffc08716c9073601f83468267002c6e140878cbe22f44f0814f010e0f142fd81330312670c21e4087810e2ca44f088bd0bf6053c0e6813319be2dd42f781ff126257b48158af705de100c56d8b9900222af45c7871310e507fe4f0814f010e2ca45d6962f12ee3f04043897713c217ec66f8b75117a053c099952b175a58bc0ff923692ef27842fd88bd029e04cc57b4087917a17ec4f0897701722dd4339814f175a021caf68af7167e478420681ff951e274c0ff4a4d85da114ccd841ffb3863fc4a0e8b1083fb07f40ff954d05923fb2043c5fb149a1ee40434a4d917a17ec4f0897701722dd4339814f175a2bdc5268607167e478454789d300222af45c78adb035626ba526c8bd0bf627844bb814f15ee02e45ba85ef039a2c44525c2ed1732004455e8b8f15b606ac3898cf31c0525de0a781339102342409947d38fa60fd2495c91b19e91e3642c885b2b2600ec3c69267261e463a257c057095e2cfa07cc38f15b5035602080f901a91f860468e1f09f1) (ReplayFast.packedGroup 6 0x15c4409137005a014c34294b3326e5f94606872f25a63fec32a8d110c3e370c98180618e9e0efcb62405391020c247528053006e01847d591392dfe1b4c77b406180a602041848ea5110221ec0308173016e0e8c1d4839d03e6320c16941f3816e0e74029817300c20ea41848ea5110221ec23d80e9223a0b4a0b9c061016e0c24752888110f61c9c2ff4061816e0ea41d1839d00a602041848ea5110221ec51b80251816018439690432dfe320c23d80e880c33a940298a37004a02dc1d4839d02e64ed43098061234e07ca030c05301022eac02b80b707463a941ce83a9146e00940b993b5229a3d348748309110221ec308866909f22a4452d861309ca066c0cb993d02ee3ee413a80610e222eb401b83cb304e0fbc30f83f9052e50f472d85172c2a00ec41c82a31c461aec35c8bd7137209443f18b97171a2b643d189f283e702dc440951332120d547f9862282e702dc1ce83a91d4a014c51b80251816544c184888110f600dc39c96ff0f72466423d835500765e548dc860d279502de030805301020c24752888110f6015c05b96ef2192228c51b8029105a5ff4b6284690e4253741ad40b780c20c240298ea5110221ec451950d0c1e02dc0b9877b13c905ce7528053006e5f64a88847b295502de3968727016e3572030c0531102670c1d388a30f821eec4f2405386122204030847f02e60e9c7439a2706ca014ca928e13039f009408887e680a7014c030888108fe0c240b983a706ca3a94d13814f1f56629cc188d292a421842029c06108fe05cc7c18ea5123e31f4029417380c211fc752830902e6073c0f9891f0fd2234c7698c7d0bae16642148cbb007507ce0e7817300c211fc2a2814f0612220464a81f3023e0b9c9ac8cf71c260fdc16081fb21a254920f9c47f0612460469481131c260dac16081fb21a209b20e7c17300c211fc2a2814f1d4a0c244408dcf192a08140e781f305ce34a429181130d490b9e08f844483e7018423f830926b207cc67b42059e1e1cdc1348c7882e7018423f8545061205cc17384b9107a3c3c30e8269180a0444b098cf73486081225ccea500c2220418482e71f5605cc23f8545029e1f5460f89ed30920902173cea506122204173887b097256d4b7e44b980c23a94440830902e611fc2a2814f19ee0d941d4824085cf018423f83091102073c173836b044a3c849f181110a461a92173c06102e611fc2a28ea5061207cc9dc93590752320c30841f3832612e479041cf80c20c243998e3a82e711fc48f87e90efa28d20b8d2a91895018603081731e82018c440830902e221ec39896fd1a225874ae0913e82e701845d58ea500a201845d5806302e2073c0b988810f964cec7548ea511020c2443d82230e72136cab341739d4a2204184887b03e6088cce181cb145e0094173873902e6302a173c429104e09841508b1d05cd073e0308bab1d4a088c05f8061039d05c61848881188a05c20e7c0630e9905c6c9e8ea500c22eac028806100c62eb45ba8b830d6a01845d581f3167e05c40308bab1d462eb45ba88b31d3e073c4408ec51b21148639b8520839f2a6c52c8ea50612373c11188db184a209c39b81cf0a413b16184842b07be384c1b54e9fb3f2619a6c8c17100c22eac1118d910e6e2f24c6c85209b2301845d58ea30446018c5ba8bad11660c24c338b8315362a8c52c8955184a0fe46c883f7088e2bdc7c0863e9b230c244408c7b833621ea612ceaf1d4a0c246e788db1dba3a7a0b8c3091102065c43d413b8b3e3e5204ec13b02e10186440809d07461c840e88cfb184a01845ba8bad116658ec83988a30f3a399c513c3091f5644dcb7e409d9d4a0c240308c25144e22f45d69073170624dc818809d11023eac704973b226e31ec68d87cb0a523644120847d0dc502765ba8bad116622f4bce8fb92a822a6c44088e5013a50ec1ce96c49cb73abc7dc8b7d17022dfc56987a31e7137a697292929adb0f7cbca4a279bd222f40308c251d4a159c45e8bad2f3a2dd45c186b5144e19bc49b903111665e7c54d8ce11ada396c59f4d6d954e18e45744c259ada3092760c9371c1130960308b75184a1f865c1963b175a22cc3f04eb79e3a230c577840d166d1f8633786b50fc1309618490d080c301846128b8f1adb3a943d9935d1efa1592612c60706ae309457b8ea5073a35b4a3b8fdb037a552c9744d6d861200a46b64c2580c22e3a321cd3701d50186321873b1d4a3bcc3038881002203acce1943f003200ec5fc847b00c22bdc9ac8c250582337a469c91f11a53a967528ea69d5322049a191370e6a5bf487a973a946b247c51a80529d4f07fc5d54ea5917a018c07a41f3925a07ca751c8bd00c624240f997769d3f023487480810612236c40587d304961f8c5d047d38fa60fba74cc8811bb1014e440891f00a53a5e44093b526da3762731cb710eb918163028aca945f3b4c0aa486f90de18424cece63181e01bc6e18a2f2f2a04e4754491d9e56201c40192c50ba2176a3d7c38723d11d7630a899d0a161d74c8946ef923a239c37793688bbf1cdc9c343d984061e9c1e485df1ba1073644683092686434439987310f5e5bf4aae836a8087010c0e640499a0a0bd41ec80488dcf113448e86ef0dce4482543cb710eaa2a1a4c8c80f0a16264236fc0f12b5e026c36f952c9d2301ecb784e8b98fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c02584d51102191c5f480ea81633a9418180b108360ebc5548c6082cf2e0c0aac6b52a824132058c223016224dc5c1815516ea0a3c7044155844602c45d580531e9a2eb400790e90d6a627c41f8a9b1f725502058c04b00a63a9426a8019060602c40258ea509aa305a058c3131c76087c102404b943a49743dd8ea52552003c02981551c12059c0258d370146570c7388c8d23ae21e40588ca7156a629c9cb83530c2255a437a942c80973a943dd92a9001e014c00d825101d6191c39381e9009635fc108883284a31eec76041679d4a1eec704890902aa2eac95480530fae003c8748b1100ae2dd40a788a5327a059c7dc8eb7151e274c57b820500b609449a38b3684a319bc1834205a72e184c28784d705c9059e39381550f763a94954800f110224dc64f98050af6346452e8c490b5a54c461d415580a23a92016c46f124e3fd2007c02d00c6021c0078b64824f2ccc575836f15be0d740218f8100d203d64bd808e815f049c2288ebc805b03d4007c155005a014c4409137015e059c102800f054508167c98025004e220439a84fb0a06136426b82e53106189430f99d500f254ec0ba80990bae1b8a0b3c0af110244dc0aa802d02ce00ac9cb820504a20a8e60787fb2fc909464409137015e059c0159397040a05547d5873509fe15dc181860f1b8e386cc41947326da51dc299803b013234442e18e02840b013c7d587350aee635a0b3c0af110244dc016826102ce183c308825110f2303c26c93c882cf220401680af03e610a4130802900a6059c8cc8879181e4f245fd8fc509ba1aac312861f1ade1ab437a88a082cf220401680af03e61074214842304c200a489b83e11f5608147d6816683e709841f783f310f2303c9e48bfb09ba3782057c88102aa00b40298b110fda35fc3f887ef234a21ec8e897e507e607cc0158beb23660a645d580af0cd20a8c6e386130a4a14cc02d911d01d61c3464a8bad109a2bdc32b88a91a220c1c35695168547220427d84d701d6187c32b8c94815f2204307861109f6135c88e80eb0c4a187c05980af0b8645cc45041f3804a4a6c945415580a607cc130815510f2303c1518d7f00563e4c27d850309ae0b9403c86111da61262151c80117a615dc87b4155910200b47f681f304c2014c7d5887b0e5e0a8c3ea815511d50a8e01682b107e207cc130811f005616a430981f3110200b47f682a316ea09847698bab115a0ac41f894770cd20fe47d580531622016c6a0806f0e964df4b1d8af7157a0bb482942b183e622040168fed1f560984007804f0056513c440802d1fda3eac02786108547099c1308037324e52cc01d85cf2372614c1f58faa83e700b47f6888103e6081443c9a01181d08167d596ff07ed07ce0168fed110207cc10282519f56013c1fb4205840a21e46078d39101108160f9802d11024a6c102802b04a20a7c5f591b307de0fcc43c8e13147a1892128cfed1aae200c9728c1329ba21e439a804f0e9507ce30881f3040b16b42cf880483e700b4308929b03e653dca6e83ef040a303a0f9c88103e65f94a4182059d5a184a0f9c02d00565a2c43c872f2a1e18440b3c2050d5500b60298881005a0f9c1f481431f56059cb7f804f001e07cc05b861104a20a8c5f586a10ea63342128c02d07d2059c44083e71f56013c029814303e602dc308800f2dfe09443a9814f0d5615cca4c880484a307cc029802d07d222041f38fab02ce5bfc027800f028602dc5ed8bab10f61cbc1ef8c49175a0944402880b293200ac14e833b040a2bdc8398d7c84a3160c94a859f0c2907ce440802d07ce059c43d8fab2dfe27b400798a7009e53dcc76861105a64e5c88886aa82cf220489b402d910244dc01640618ac22e0a016c061005a014c440816703e63eac39a83e5091a02dc40484d909ba15f43078f930c2654443128cb718921b8c37a80b3236907ce60788812fca07cc3ff83f504a231f460988d1052f16743074251981e2204bf281f30ffe0fd40b38061005a09444c984811fee516472b41f391025f9411882970906120401d81f311f20ac4c188d10856344bc16941f3852e07cc1f642a3923e31f214bc1f311025f94607816700a61d4c12895db1da60a5c01d814728a260845f5911f07ba201214bc2c32ad23054402425182ce014c3a988812fca1cbc6078061005a0814128848d096d0946607805300de1f54bca8c95028e0b9c739420582e62eaa0f9c16700a6123405b4167910207cc0b384a71d6907ce2378bad29ee2eacc76802d16ea22047d587350afa0f944048807107231642e5880b0ac22e0c498977282cf014c588846f175a00b4a7b9471175663b403084471102303c11883f504c207ccbca8089272e00ac0b3953b15ee2af4839963b05da0dcc722416791020eec15888a302ce3e5406585510a1d07cec188d110ba62204c19406191020c0c7d5806108363504b1c406191020c0c7d58053226e474472f8d412f2a051c03080b703e609841ee928683e7531c402949925c902de602922880c31ffca6392e50b3e167430a402d80a6015c01b8061092200b416194c725ca15e4a394061b1da68bc2bf868d2966199ca6e826118b20fd443c9998805b220489b802d175600dc02b8053092248a405b86650b025f943ea872f00c205ce1ab8af680c3220489b802d00ae014c03088ea816f) (ReplayFast.packedGroup 6 0x228c3868205077e0ca46a04053af4601360268bab040626cc046891f03b20cfc0078b291c121f2c72e81a11df1013625481d9001e2ca431f80a506fa238402687a900a501360ec800f165202941be88e1009a2cf4c798af52ace008c85a89db0a35014e0078b2905ea2cc4c79956715d242d401197f8809b02340ec800f16520bd4b368a5513c60d2404490b52ace63cc59f404b91020ee465c4037831a3dfa016c14f20062eb2007c04d00a600dc007890917b6354c111830c801f02c4025800f009a01845d58b83010200b44f58053193a013401b80611756088c029891f01a101860258b8f001e43a4016804b1d5e01840268b6d1f723cdc527808d00a62c445b68eaf2fbe2e62058c061006e0134016800f00963abc87480531622053c0318bad171e3ee45b68d0280c300dc026804b005a003c0298061029e018c5d69631171e021c9564061806e0134029888100222d940438bab04460efc5c188a11212247c05c8b750bde00b4026804b13d6088c01b800f1d5e014c5888bad171e2bdc35a8c2729f900de026804b005a003c01b88bd0102088cbbe8421125a5e5c2d78f2700c63294769848d1dba1e0414980e918161f4c74c40379756021c5b2804b001e0234026802d00a62c44440803719ba472c57b879d17322b6c30c8b8e806f02c4b54804b016201845ba8011006e003c029888101d205547498a370daa585c20e825931da0fba0aac03701d200b4029888111d62f3c60886d531d903a6016805311020c0c6078dab0c4a149426b95668163012c01680531102249c8e1916b0f021b840588c0f1b563c32058d37d1102470c7fb82c522d611bc63183f707de44749cb94dc809b012c016800f01620144074833316ea01341dc8e952d520182026c02d009602c40748b83002202c40288bab19d2012c007833316ea01347dc8f1d15ee2a544aa8a9114b6012c0588051005a03a4007833316ea2eac6748061011a3ee475790e900a62c4444083031a1253a459f820517421f8c55e824b06f205640aa83f9093a111c1fb8523254105561d9800f2c8e10d2030c00f011a2eac7dc90e902ce2eb2026c0b100a22eac016804b01d2003c7dc808d06662dd402683b91d2a01845d6404d8096003c1998b75016201445d5805316220bb418a802d01d23ee48748ce9167e0dbc206804d242a016c3098155002208120aac02d009602c40748051110244bccbd84fb1892303c12040e980a22eac44080eb0a7257b41ab89c281632d94043806325ad012e02580e902aa02c4008804b01722dd4016800f21d2220404681c70bde021c5d58421125a3d842d78f27170639d45d6844708d61ad4b1288ed1ea22a6c1fa82eb27fe29bcb2541c780962d920aac04b023f07fc03140b1823e02c402580b916ea00b400790e900a62c4404689b31d4e088c57b8b9905da2d945d08adb0bde47ea08fc04b01d102c602580b101d32f3475340b19f1200440258053077e088c753404b8022012c28186131f261cac44091d126d9012e4409625009501360168053175a003c8748b11110201347d98b3e809b5e6c0aa8aee8097012c607800f016260c4308804d004a047c966404d816260c49cb802b31ce02c4c189397005601343098dc3181e014c44080e9307a22044518bb1077e3374ad840e9805a220402896db175605ccad8404d8162370cc1890430036184430993970096303c016800f00a6220478d804d182203a443d96f51c12226425582bd0eaa090c1df40b18096303c01688811a221894bca85d32fea608429b8cc92dde14243df80bf2b4202c402b856681631cf464a86ab0f3635fc0e3404b805a012c02798a72086313a025c8812c4900b6016880b00961c9c75288812fba3462025cea5001e00b47dc8bab0422202c46d86a10d46235c79380630162012c029993d04a2184c14787b91136344c00e91c8851f184c4408bb10e060b4c28784d728f10946752993d042200b440588db0d42003c04080b100a622043068251181e37f41478bb084a31cc4299957d0c3d08460168ea5001e22041088fb91756304c35082510c1e4e5cc9e84ff051f60cc3bd97e684a3003c01682111f722eac4058ea518261a8446a890900a6247c5d690e9011a02045ba806301622e0c35a88e5153a274c57b83f916220bb469d4211805a202c0588ea50e4e1ecc68c87610a16122c14d94dd18260b9c308402d805a3a94058804b0ac907a61769036805b003c0f480b10096014c0168b7500ae02047168211126e0342108c0b100963a94c9e81cb001e0204416803700a629cc102911d092e03a4b0e98c90a6652ccb90860e81a30c346a9402d8422003c0f480b1009643a41288e7d005a490c5d58eb7151e291c0688703114903466c58ba115ee03445c74251801e07a412887e117550946058804b00a6094438188ce84a3014c5888bad0422003c04681e90162012c8748d8b04a22e0c35a88e5153a2a8c52389dd12aa2e8431f8b3f292a2bdc5c78adb16a64e2c42f8e6b299e0de41ae84e709da2594045894484a33a940258053110216bcbbe848d08d643c4587421183d2012c7528053110224248159243109a5ddcb5485af161e14d4c7641e98162012c752805303d21c9c07590c919561c0c1df41e980a602c402581e910fe0c3486a41e98c863a92058cea50096135460b8ea50162)) (q (ReplayFast.packedGroup 6 0x1ecc39393d50ad614cc0688b7501be2eac0288bb11ace2b8400e860d1da61a8c466958710c5037e0078b2900c22c441b780b9112a18fa068c0730026015c1938936815f04ac057807300c22c4405c800f1652004431f8adb040a0564028805b17b60da2057c07300c22c4402980b9001e2ca410180110c7e0efc10281591aa6016c484836880e7014c03080af01a202bc030807300ae247c00880e8815f003c594807300ae2dd445d88df00a601846388b11017216cc5d58bdb010e54ac33794c3151e2a544e989dd12aa037c8cb8aeb16660dbc18f80af024d037e05c800f00e6237c2d98bdb00a62eaca95805716ea530c54a8955151e27744e987c500c231c45888b2911023c149ca836d280a321c59f831f033e112494f94171fde016c0e88089059e184cc86862480e7014c009800f16525ddc4d5807300261f1413f4073801e004cbbb8053165226ac7f8815080c301cc03040958da223fa041cdb716e9018603080530026003c5cc80df2eb6003c44080572b1e1e34a888d111d4214d429980a1175600ec53684cb2a7101860868b6500c2670c5a9406180a6020c030800f17562f6c05c80132cfa015c5ba866f16a65afc0098881267619e42a6908880c3014c00999bb012a00642e380608107014c04180bf16a5020e02887691102020c92587cb00a21da4029800f1102247c8188eb315421a8c6058a6d1d2e184c2728053001e4074594415180a6004c007985c8257014c57b40dfb3864aa400d83a700a622043dd82bb02e1020e00780132eb6014e00880b900a602068538abc80a7014c3df862f01020e74c7296ef0c023a9a040c01900a602045d28083123e0612040c76f0026003c04080570eb1020600985670105014e029812b1731014e0298b7500e6037a029c05321d2004c0078b291102015c0408bad2eee34245d596c51f720db41ce8b112eba0bd43c590772e72338441d8dff265a594a06fc12b00a63abc87480b90026003c440864101be2d9468d8d4b12121e740a8891f17565acc33784af118e2a3c5238b8f0e861d040cf84e51ba659ec7ca415180a60234320812b1d5e02e4009800f175a1ad4b808a9d14a21dcc3b881d10a2e324c9ac848f028e3ac206fc8811a122b6c0078b29298a1dbc0078b2916220bd4029812b1852277c5298eaf011a27ac700405380a601cc5b240d7956e253c552407386a202e2029c05310ba01cc029885d11023424095984880e72204008805300e602d695995f30a4a11b4312407380a622047d88cef00263eac6a0861300e6037c64a8d5500ae02d406b40df801e52249434073801e2ca458882f5002222040298d090ede04ac05c85e10d1e247c5ba8bad17322cfc4098ada80a70044095888100a601445a48fb10f96612410288a306525fd2029c053001e004409580131aa6382468d83b30f9601cc0744053802624dc09580df073a014a06fc12b0026054400788811146037c3e581bf036a04ec30986111a5e16a42a4975e82770cb45ee40df80ae003c06f87290eb6670409d860e82a304ac007815102a6374c029415380fa015c00788812cf60cac2208fab25c20a442b897f482a331a419e967b147104ae0088c1700c1043631f8639017103e6bf5846d2c3903a63b78013001e1d6206bc0131d8102e60098b8280c3004c3a6402d801e2ca445a82f50f15004e03188bd17b6047c016806100c6003c594814f175a22bc05c99bb18e25d7458888810e021f5c83b801315ed02e60168061001e2ca403188af029e22040868171243a1eec588975d18e20db444e80eb0a5a054c41c81d480c32204684854b01d500b603080d701d2035c1da800f1652053c5d68b3f089a00b400e8063115e2c443b782f515b602e40468dff0626446a074c88106024d741ce951f10f5035e075802d805a2cfc07c863e805b0184074800f1652018c457814f175a220401690c911462cfc22680d711ce492447488390d62544468895f32af614944f4860f0e6e51dc34b81b904be4b8440140d780c6053c5d680e9005a432459f800f16522b6c5c78b9931b622bc2c587130c7e0ff4226888111461e740308a9d15362a8c4ee8a5119c2279c4aa8ef91b965b849969723093a0b445ba85970cd2054406b8cef025626fc0bb884504a61dc41ea851d205d00b60078b2900c20e7458882f5029e5d7496d80e900c622bc5d688810c7e2b6c5c78b3f07fa2fe43c590771732127416a8ce1005a05449969723108a165c0954155975a003cb8e410d82e6018a074c0630dfe570c0b940b980c622f40a78bad001e2ca444080eb00221ca403082290a2600a45349259151a42dc58887b3216a0bd44758d7711362dca030c00f1652053cc5a8bac809b0cfc0268053829e015c00788812f460184028805311d6325405c82050a92047430686ab2ace167c7d88d410e6a51b205cc7c1021a0cc2029c05111021c04386404d809a014a058cd531c1268e41d980b10f82344cab3405380a63a541dc8ada80a7014c0288ada81631844307884311d5014e0a7805716ea2f6c59f8b831756003c59488bb0cde2eac56d8053001e2ca42248bab067e2204b598c510e02559c57b8e8f2169014e0078b29124a2a544aa94030c7d0136101833f009a014c030c00f11020184394815f021a38ec7c986130eca063cad6966304e5018644087cb2496) (q (ReplayFast.packedGroup 6 0x422489e81eb2b4a0c3416182cb10f229b426e880886272bbc5738393154e401c1678b4720d10c36447809b074a0d9a183d76d01d6444cb0486d7172d0bde5c1863b0c5a580c5b285090e7a15b4334970e85cb22d447442d583023222035cdc300d50b4e3978790801f003c1ec42d1801e33fa167c00f30990aee007843e8563003c62d42a3801e0f0214dc00f31190a3e00796ae84ff003c5df4277801e09da135c00f18cd01c6007807084c7003c3354251801e3c7a120c00f2d69089600796328447003ccac4211801e5eca107c00f2d91081e0079648840b003cb7541ff801e53520fdc00f1369079e007973483ab003cb1041cf801e3d520e3c00f1c21068600783c68327003c1e44191801e24d20c7c00f15b906360078b848313003c5a04185801e24e20b9c00f174505c600783c282cf003c589415f801e24ca0adc00f127505660078b5482ab003c57c4153801e2afa0a8c00f0f99053e0078b9a8257003c3e34127801e2e4208fc00f0f9d043600787c881d7003c5db40e9836a61ca06fd7f5040e381c30940dd83b63c4c76385bf1095036600791bb168e09c206bc8930f3e37e2026c04d25fd034648c8bd48163003ca848b1304d62d02042c00f1f4d020e27d84e280af02c423f83091112015c042803501060dac11282c103ee0fbc1fb8dd9022203b2041c0850106242401c80b108fe0c2402b894319be0b041628263277254a41b696fd2b22026c9a186cd09b602e42da90bb1f7213e43268a8f1cf2254406c4083806a00e423f830900ae020ca4e82c519bd0216184805708fe021406b888918f6034206bd52501ae083a042c0b108fe0c24444805706d602140f781e72a4a148c6ec81cf01d9036644980bf9f2e1e7c4874085801e2224184847f06d602c443d81972a4a07ec3988789009e020c48496b3010a5c1cb1940b188fe0c2444480bf06d602c4790918105820364cb581fa81b302fc184847f11120dac05891810582036469440b1861211fc44480bf06d602c40c982c107c65492058c30908fe0fdc44480bf06d602c424480d983de527c29180851ec600ea058c0bf061211fc1fb888906d6015c06e80b101b200e48b681fa81bb0c24444852323e230da06cc00f11120c2423f836506d64e6ca4e9529096a0e2205fc0bf2dfa1cac9a140d7aa4a09b40128e1281a3584c05840bf86121cb471d40b9801e2ea2058c3ef1c3e0fda057c4e526dd02366078e28810f200c06c880080d701acbca4085801e240417b890681072224718407387262b0a029c6b1175a12c454e8951151501460078613066e0cec26d8191037e370cb7e83c6809b2f142d48e9127464be4972948a80974d0c447830900965e54b7f8085007611ec1b2836b30060b042ed8623001e00ec37186110dee525c1e4404b8612065cc84836a805b016c03c8ceb11b618342b68cbd0ebd004e00789350635004640788d8801f18fc4408013001e472c28f804a801f003c08f800f00260044bbe91ee80233a9c007c04d0022012c29c8013001e2ca407580531756014403189ab0026014c5d59781162200440318bad001e2ca422e804b0a7201344408cb906da31c40288d8b29ee023406e8b75125a03ac0168adb1706630435a88ed171e2a6c38a909915ed018e73b8d2280a701340258539002600440078b2900a65e8c95e8e951b160db456d8b8f00c32bdc4c78ba080a7013445e804b0a720044075800f175a58ecb8e87bb1c5501360088013001e1ecc43f80531212249c0268bac80a74174008404d84fe5c72008c011009a012c31c8abc809b2e0c0268b6500c6053c5d680131262012c29c800f165222046a990250c0e0db4ab38b1118e242d422e8089068e276c0118af6809b021c03189e080972d4c025804d1622418c009404d809a004c440805327763a9a029c04d0096014c03080132f4602343dc8eaf124e220468b87c50f3a003c59482f5029e015c5ba802d17323a9c65283f916ca17bc57b8e3f01ad0186ce5801280a7004c02589270309012e026804b03123f24009404b809a004c0298cab02b62dd458888811d4e012c44b8b650bde00b45258af680a7004cbc08ea6809b004c016888116a6014c0308083009a472c1d78897185e159cb5488a300321e7403980b126b233dc0e880a1302e544476c8e6705a202ba058c3010106004c61780191102345c80684a7287a14a42e496391f4a3e8cb4340af8dc600e42e4818b1f4a599a039c06117322eb40078b291622117417a8881002601341d788a30f3a225c8e58567185e2af4b54808315b62e3c0ec8d7b13be27745298a9d1a5634f4c3f404d8106004c0308bad00e62eac1e28155121a0132041c633002501ce0098061175a003c59488bd01ba014405f892d2f02018c4f58b75009a2c4435a8b991356630450c8ada80c3004c693902b125a38b2029c8810026249c44e879d205633247b298f320c62c44bd1808d17322b6c5c7861915ed0136009804d0746003c1d78b11077212540168b29175a2e0c0318af717322b6c2018371171d01360098881256a2282016c00f165222ec45a808280270044016801323dd00b659f807300c22c4400980af0ed201340168051126e02c2016c00f00c22c4405780730ed201345d680132eee014c05c8c3915ee00b457140af973204ac057807300c2014c009888120ba) (ReplayFast.packedGroup 6 0x518439598310c461ac45088b710a12183c334894304220704bb68f9911c9070650888c916ee410c3e194610e5660c4311804f0a1215b45b888790c1e016c4e081c105ce332c5d642e78422250c5d686fb15ee3fdc2c183a90052264c05892cd18e22c1c5d541c1942208444648b7720861f0ca30872b3062188c5b8804f10f2016c284860f101602e40e0876728ee0b9c0cf8bad06262bdc9668ff7075231c419089d3151e0bda251d13d0a6e17a401d84a30c410e3e14697c724e50ab627885728417223cb47945b06c9060644787c30cf21894b0c8eff2df900c6018871b0b7a16e46eb87790fd60ab40c083fd089a077c1c7820b09351aee89898328d5b159c2b846ab830639a43bc46a7a17e301a352c73130d9146e276851b00551a4e076804e8be7039c29885708be321b42f985f10ae6157c3f582ad030226ea348c51f0e0d1a3e2788d4889bb137486742d194da0b44a9a468da1120b262928796812b248c6368475012a0b24adb4113978a140c9598bc525fe16a42c19201022606f4035468b866e0cec0e181a08c0f42246ce90be87cb0e6c97183e4868f0d1c30346898b3e15ea343c88d03de3362342d619262519e63968eba8ce31cac281875e8cd71c9c3db92d88ccf159cbca46658a12183c4658f93101e220c01485828cc71c9cb6546619ca6188a182d965060919766f8888f18fe0fa232dc0ed0afa5c4a01bd4c72ad200da32cc035006e030232bc42725e633f4cd3833706760e649c444d58a8a135401d4655a01a57e2323c14501dd190e30886398c8218e430746418ae660342ba4639a0ce3aacbc185708bab1ccc398806e890b05540b382cf26890cbe39997e6810721e460785250105088e44683092112026c5e596ca819f27fc4f38671019e5d4a0b5c61910162bdc0b582c704465d4488a80b885832224242954f006a00e418086fb10ae60bc43d87352dfa0fa41b582c125e620142bc80270b3e03bc46d832f2f29088e44484852a9e00d401c880b2d66215c2cc8c47305e1b340ad867d072e48ac39a83e882d7186457b816b2d663fdc11188890baa571431c45d59fee05acb59888925fa3012111c59902b6088c69880a1180905ae7fb88890c7e05ac43085d50c3d05ae7fb90bf1fee222448395af02d650f4042463f9fee2224180913910f61cd4b7e8e368c7344e41e4463395b61ec45a94347ab5e216444483470c65186657b83010c32181c69295ae8c33186447b88f92b5e2224319c5350c5f0d7c314461995ee0c04303c889068e45b4483944d23e200ea300ca7b19c210fa11cc8850472240a2ffc6cd1a4230dccd645ed910e44bc1be91371892304c51788271d19176e30f8231042613742c394768b8f1ba49ef96048b7f1d7c3b287c3147d16d665795c3056259622d9ccaf15e516be2f791bf246d0dde5e0816706ee063a2cec88d0e6607d46fb42c7a76e0b1c078422184421aa219cc39906710bc617887de892314cc248448d8f861232244c69909111126012844889c300a4c5e40878bbe021a1f5c85907d5093ea29824e88ff248c270412588fe049211bc923046d16664438eb28b0f00949cc45838c821aaa2c0c6410dc515fe32086a680131904004457d8c821a92076c64101d915ee32085868af319042c140ef8c8203ba2bac66516e915ce32e8b748ae319845ba4567adfe2dd22b2c68d16e915463488b748a9b196c5ba40db81b62dd2070c0e116e9039e0738b748a971a3c5ba45498aea2dd22a2c6d916e914c63648b748a3f1b145ba451d8d862dd228dc68b16e913c63448b7489db1a1c5ba44e98d0a2dd2273c57f16e9135636a8b74899b16045ba44cb8af22dd225cc91b096912de45e89431e9512d620688bd12862312258c8bd128636d2257c73111160034299947884431ccc110431791560c5a255c8a90ddd09ee229827a8953223c6df446783f629921bac37508cd129e48a897686374bb418d44918e6a377a085c8b10215123e5ad84b0816b09e405a443d916610f2246c79b0e79122e7129080891323344c4448194d217b2236c88d1279112614f91cc888b244c363443f83f651aa068c8af01a110d6407875c87d700e429843e9911e356a14aca6d05290f9e2ca84cc87cb0e6c64b40c18182297a1f1c8b31b490f8648a8f0687bf244c5dc43dd884e2a7a127c28d049d0f6601496f487ab0e1c50443c9a27a5c121e3c4711b4502564438094861f0c3c27843c58e6a386a1e1c7bd09d10f063de8e1885171ca414543bf87321cfa1ddc3090bb50596494816486971c9c1a543b98732517a11bc431046d0d06969834082eb221c0ba42c98592633202cc92300b10ed62ce9818876722dc4d643af875651d21d4c88909110e9e3968658874b11acc0843a38e5e1a4a193c3a5064d0e761d889fc8713373405c437d8d42342a1bcc30f1b9d05ae490816a86e31ccc64d436f91164c5a13bc27704210da6bdb80b881ef1c9c07b435b9776049a1abd65d029d0d464af815482e75d340b94347910a563a199d50702e50cc67cb812686533f940c740e3802e038a193c09b064d0c4e1898387166e0ca4bf6432da94633c4186432b8cc62dd2194c2cf200e0c4c1c3838d168e2ab2071c7bd01c50c9e44781ef1d860d8443c8a6d0a66560462c8628848b199c5ba40e383de038c510824524a63b9a0f5c09b217e)))) (q (q (ReplayFast.packedGroup 6 0xa6a100c2010a57648c88f420184024c74295448f8d6a123a31fcb291cb262522d1c5a309010806100830111b6223c6b2860e860f00348ca80ed006a3d4406042018a562eb405c92ff0c7e183c887807d0036113c46d8d7f253206cc00684d7053a0a645878877111607fc095824303a208041838039006a1ac436894e08c7f443c03e94e48a574bfc042434780f614aa160c301183e0b0431f404b8602223c7d58d412e765bf4294804b2f2a191c311429397fa37b400c8301225e0d1c2f5810d20fe37cc3068a070e71065e8d684271052142c4c886f30c29027e180837d225e38ec41895af0c2233bc1498299013e065c47a82cd1fed05d65e28d2f0a1e135cc3a81748cd73eac6a0833a80a301446464435a25e32ec6248ff72b96667a0e3c8d9110e33bc0e381a11f3d071e4438cef0e1e071a028c21f00a10f76407981b086a398c1ee807d19d6644c46d850b0de5113e36d844f0cd60df404240ef804e0c04611861509fe5bf460d97952f5203ba36dc44f0d424bfa335c69925fe02e42d3d685167d113e05c844f06020db48d68bfd066e0cd403e802b037e1baa2aec65901d91366637802a889f02c497c8376886f10dc5f3443383125fb459b437786ee2f0c0c442db91661ad4737429f8e0619ac2858ed32cd109be3af87650f3a067c706423d808601a20f2c44f17ed071e443837d016a06cc8d681bf0676068e0d1809e836720c421941a38d9a44bc1be85eb1246221c0d9810d038e2d9c0f2827303460a7c46885a683471b8489790ed03450796bfa91ad1f3d06ce1be888703ca13648d681bf016a2d9c2928fa3047a0cd204fc37d124244bc2f588871ce2188c30f8525306209bc0f281b3028246b4c5587752a5e027a137c0b91ce2043444386230c3e1494c1885171d5e03ac1be8921225e17ac491890904de0c54af9807b235a06e47cf801903fe0db41aa855d02d6241c2728839112629ec5408a4514a61d043b88b8a84df221c311861f0a4a60c4012805b0df62bdc18989a50db60264797857d04de2ca20f2c025110e1bb426c8623134a60c400b8f2f016606cc0f282db047d1bb62928c0b002e3e8a36dc2ef0562356412644d991ea3fdc44382db3052136412b82728b4f0df423f94eb0e7a235430888db3226242402d83f918262bdc05c831316520bbc12680eb056213de73895cb10b660a226cc8871fee23e447a9693305209ce1398dd8886700ac76986110236236a1b9d7c72f41093e65f8433049e24443508431021e2a744a8837306da0e8c85f86ed20a242221b9cd0b0c1e142c14bc26b1125093e350892f02da0dcc2d388d4821f2444669854b09ee043c65f842101ca23a435882970ae5085e27d89fa821f244408788e901ca1d64669854b11b61d6c10b911f104a038417b84cd2539085e48887d91741043e669854b11b6244435885730ae2085c2d086db09ba1dbc67580e1021e039430a924909b21d4475598450eae222c12797af16f11dbe2a5875d9d7215ca36dc54b223e4434c9f42178a96236c2b88573042e59e488f42178b42244426e82171ce2492210bc80b10ce21ac07280e10e7a39c4307802b0c3e188430880eb09ca13ec14e887510ee223c0449167314e02ccbfb82171fb2074436d475999a6152c2b8891111d21f6407280e10eb11d6e2238cd309ee152c48886b111d21f64072842131da173c17b8759a23e2e8227bc54b1222237c0c287590d6223a427b80e48eb3235446c829f0ae63b5c2b8475589ce15ca3a7c88b2caa187a3a6d2b329e65fd2259c8790e6e1cd4259474b8996201a3a4c1c315f6361a043c08717c91cfe266873510011cb6011942e8e4331040e0470d90f21cd42b383f48633005c9fc83188ddf24bc37789c51932179c65f42658d86132ca3685750ae6051413247038e4e391a380c2e1083a0984ae346ffb10600ec29885728b73139c2c385b88def479439785df1002139c26684cb31da00eca6e808c8d871cbc42886c28ddf24bcc9c88dd05c23b42374d13d2ba91b1e2a588da81971b1c06546d98e821d2438c82852ead0e8e7ec80b884cb00ec13283a2826705b4416892f0d9220c42d383728197005c18c86d9019600ec099811b29351b8ec7684c08db3026418c46d590b6514a368c5a70bd11b26170829f32711b1e00b87c30bca3d9c7f98f3a8d8b1edc29a81f88d87139c40045bd805603842b845b98a3613be273851f0ae5107e20e841f0a251236265857287e320e4a414133a70204ca1d4c9231e5e0df416f847723e90dce49793ea85ef03842ba42e78c1e2f142968e71003215542d285c90bd50706ae187c316ee284482194610e5660c40e0820f199607520e0ca110f861424307866928c221e48218b7116ee1cac02788c9306614a4c1886230d6207041738bab075223245bb90430f86518439598310c4660cc29485090ada2dc443c860f0cd228444a189c102aa054c5d686fb3322332c7fb858330063f7416f85ad091a059c3b384bf05da0dcc17b43a994221f0ca30904316e214242b68b7711921cacc198bab0c1e19a443c804f0a5260c431186b103820b9c4a189c115ee2af45d6838d0df666446658ff70b06600c7ee82df0b5a12345888767097e0bb417bc19f07f213ba173c94311be5db410788e5153633845d58e232f7a0fe4c7683f0838323245bb90430f86) (ReplayFast.packedGroup 6 0x223c18480792686168c26d93070e0e009c89e93b5134a32dc23d86d31ad61ce203cc6990c1e13ec282910f222e1c8c60988db032e075c03c806f04d206dc0d981c701820a7414c85e50a3e15cc38384dd017a02ec2ad91cf0219065e30784fb0a0a065c88e81b684eb038467542698baa5b2a0e3c8db10fa0eea0b8c6151a5e15d2004c00900a32484799400982e2014400486990c22183c27d806f00f20df401581d717d61cdc12f880710063dcc2bc851d1ce215c43fc96888013014434c861102e2183c27d806f00f2016c1be82690c8600240e342698056303c609825d01820fbc28e87530b0a15ca0ebcc7d1a162deca6d41718172014434c80110c22183c03c81d7223e2fac0b88ecb08760a4411082130e52201c7b985790bd2147438399470ae108866979307100d075e5d680510d32075cbae80110c1e184402d83a304422b84285879d1cb22d6c77092490d62348444585e92e9e188a110cc71074609ac11041d78d320144307861100220e8c0a28bad04d6224c53c8cb103ae22ccc4f86b12202095e2ea97eb09ae5f9a0ebc51d0eb905c634c911f182621bc13481d6828b183c570850b0eae536a028c0b9028a004434c910f0e7a014402d911d038e065cbae8257153a05c45d6425793ba2544b588af7162203ac25e934c82e331c41d181710d6239c4075822195ee2cfc932824c838f004439e860f09f60df41d18bad15ee22cc0db8c712eba2ca40e38a9d13a6356418f41c7b13e4bd492441b79826303c0d9919f11b5065e88e8197023610a49da8a2e832f447c5e48025145d05c60728ee0828b02e434c8145032e443c3078171221a1ca440f82130a16046c0158291100e3dcc2bc41718c1e016c00d801102e20e8c13596b114f629e468a8cb1036e0fe408d936d276a143ca548ecb1f5a04accf58af7144a0c94176981331a106de008860f09ca006c0b888bd223e236c94c800d09ae4fec5878877111604accf58af7175a22ccc4f8fc10d625bdc3108281092d065e00883a30d32065c887805b0c1e142c0db83f90236304c4d28c7116b65d74b01923d0f3a5ac41268a7915fa32c412b41b78d32065c008910f223a088446d975d16b600446388699032e084c887805b003605c41d18ceb304206dc1ac825715fa2d140e38b2e836f54cc31981b71731095e924989f1a42222c358881484431a64307850b04264a746078753139a55a4251419780220e8c34c826b221e016c307819715ee236c1fc8c08838f0fec12641979dba10220a2c01100a31a64887851d223a15c2008c01100a2090434c89090bc20514beb975114364a0c9674145851e0142008c05104821a6448481970021014602891ad0d424bfc0a241af971211345904177b17e2eb20bacd351759051602891ad06fa0b7405c409f91161c3a028c17500a217840bb807b028a1bec04f8ed30d42233430984fb225e3cbc2bc987482ef01442f0809f119a05dc160809f00a205dc2f088cd14e21a8c2a5804b02e905de04f880f1da605d40d78051013e17844668a7102ea5fd439a8145110e02d471d414580a2157404fc52b00a1014e71e8bbc80a305d402983dd013e01ec13c9385028a3b4c0dc861309f638ec0288738828b09e403d834711b61384418409f80a64c741ee8175028a0c0404f8ed30d420a4c9e24145828a014c1ee817502ee3b4c0d7c29b034721dc05a417791b6185428284fb10624acc14d414580a64c741ee86fb02ea14e405c844f062a17ec04f86691da61a843068275038e051475780eb225e221c0d185eb016a10d443d8eef2a062d6c358880b053a07fc19a88930406328c53d97f5148a27fc0bb83310e861d040d789a1140a45fc32585f70bea25220e3d31d060237b49e28019043e0b9a0a2c6fb110a087c38793932fea0c0c0a28216813f014c1ee817511b2236c04f81c6828b15ec2e785d13379014e0ba80b900a601ec5fe8279221e3a449c284372712067c0a2854b1da606e430984e509f608846e18c8d297e191c5d694bf1d5e334cb6196a68443111c979975c828b4bfc029c17500a6443c21b82210a963b4c30984fb25660cec14d81b9111e5bf4bc286232f2a14a40a2858084431844029c05302ea10dc03e837d00560b346f682210c1a006412b82e7821a41fa166c0530442152c3068175086e02e42278bad04ae03acbb682db0c8d095e29682e7043e1ef43a7422180a608060c288d880a701f40ba837d005602e42278699222e183c67784fb03722eb495983350442080445980c10826223c7798ded287e00ec0f88257033a014446d8299059a0d540298622882702e40ba91170d322eb4209975d01d60d6492440c184ba3774060857c84031a64307837d0056147431c82011bba15cc8b391111d5510de0c28010821f043c5d6420184ba377406083bb2bde15f42f2869082eb080476986a1101e10dc41386db02ea1b4236dc201086e15762f08699030910de100880f0d423b4c05c844f0aba1b4403d8bfd086e047c5e293070a1e38ec257830328fa2a2a2aec201101e1a843518ed30a961a6405c844f0da2029403d8bfd086e05bc5e2850f0aba2d6c36d88932eba29e46588cd320f51b6e5c48b3716fa2c245698b210a324d3a2aec3031ef215741ec46d184021a64042429b867606e414d464797022e2459b866d088a2c2214dc33b037e)) (q (ReplayFast.packedGroup 6 0x221c37d81b30af6020c21a406f8012013e8428b82807f2eb405d8079001200442fd806f031205540938b29031a22d4226804f0d6a23a454e8aa313a6255453a9143031e054c5a383a3007d013e03c801100de05540c480bb16520fec22688b5024e152c321861100b61904273804f0d6223a454e89d314ea3934242818f02a61c8c196404f8a96183c27d86110c860df42b880cd2d12013c5da80db1f9a1cdc12f83f080df02ec03c801100120c4c03780cf01a62ce458c8b371356035c54e8951112618ec3cf813e81af2cdc4598ee1168e6452069c011001201e405d806f019e035c45983130bf62e0c0a58a9d15362a8c4e9895113ce2554449863b029e0bbc22683fb1b7a5c7ccab831f07a205ec06982a50fba25e44db893f212e08220a7cb231556440c3cf8ac9195e2c920a5c011001201e405d806f019e2e0c459831311d2239477091212f1220e4447814b091e2c943cf9139112629ec522863b15562d1c3468605282612820a5c88f191a39c4296909f2af202846f18dbb0b025bf400c957481af0c4c5788ae5095a26ac54e895111260d443cf85b2819f22cc18986b10d6a39c4caa8b3716fa2c84577819716fe1e7c389889314f6279c50a86492e3d01be05d80e501ae1ac403c854b0c22004400483130176033c54e89d312a2224c0378b3916322cdc31d879f135604fe5568caf167501be00880090626224c02d80790a96183c27d80bb027e18ec57b8e4b16462aac881879f00de2b241b88b24819f1354358854b0c1e13ec308864311d23b84223888f2e761c8c06791390c36600c168413f96422bbc0cb819c81af01e42a5860f09f6184405d864306fa00440048571019a5a2488e804f176a036c85f873704be0804638975d29060fe441c8b29116a413c77140cfa1a229b4266821681772eb405c807900220024189837d182603d40678a9d12a2224c31d879d0176122c399813f0e5e052a05dc01100120c4c449879d00f22a2c05d80d7156d02ee05d83791339052e2458c8d1ce21cc439988790292370c8b38ecc819f033c07a86b500f20df460988b30012334c47284471072052c74580ba82970df46098011313e0c249a183ef033628bc012813f0e725554605413f9e7a323207ac0091705033e03c80090a9602ee6858c13040101e65d68079002200240db8173031205640aa81271652063405d836d07460e0c1c2818f02a60c9c844809b217e053c28b85d30b0223f43d0871302962a7474d8360817700440aa8b2905de06241fd8009031a17ec01f80852112026c85f85d30b0204fcac4805b063e273c65888fc807f1ad40c48b29089a05541fd88b31dc2059c05d81e1153a2a6c551834313ba033c4aa803f047a112c07a4173801210cc2fd8011001201e40db81c7062605cc0d781cd15d22c6ca8e81e111fa2abc54e832712a2243cab98892839b00440048079036e0c4c0b98637035d071e1898173035e22cc638975d1dc22a7454d8aa313a627744a889e712aa10cc31d8893165218dc0b78ae9169a2c0c10187af07f65c7ccab831f0fba3cb489482d682e70c4c45986b532aa2cdc5be8b2115de065c0b983fb112629ec53c8a8313ce32c44aa83d332ae12740698649255e441481341b780f2152c308860f1a5e19020d7cb37164205cc660419d81fe448203ccbad00f200240ce417396fa1eac5a54125834a2dba03cc0b902e622cc0088009062606bc0db812500f22a744a888930c6e1e74ab98b4f037607e429985352fce16042ea8e0e80f306dc0d78173116623a42238079268642fc84482232c0101e60b988b3035e00240088313036e049431b80788377222cbf586230a660cbc6e1412596fa2d2c3d588931cde29e43368cb111d204942238222836f00240424039807216020d7c01100120c4c0b986b10d6a124c5be87ab112629e46588bed035e3b4c3518379036e191c7f1888b320906de5c083092686223c0db866d0e723a1426f84470c52466405080ec836f223c9a181cd0e6211ec23e96fd2ab506be00481730d6a2df424987ab0d620214308860f217e095c3234173975a00240ce8173017106760c28c7c82e700240ce88b102e5067600880090626152c3ae86b10f0e0214308860f00b608041fc8c1309fe01bc197860718862a744e98951063e224c1768cac832f06bc59b4125966e3584584410da23a4db494e40bb831212140b39217139d01e63788b4a8013004434c800900f24c7409296d32502248457f8ecb005620c408d81171aea3b2c29d407980121a64887888f1de6183c03c9089045a026c26b803b14da01bc0f8960d058602ec88b889f2c0606ec0ce40bb8012223c03c809b0d32183c84484d714da3bcc116803b221e01bc0f8836706da583423d90bf065a004405d81e7032e2eb205dcd51023e1754cb84079a21e1a6430780091de6223c008944b00f2445c10985a314da1c1c4f6913d0d9602ec29b86ba8177223c39381f7071e064c1b383630c360dca03cd10f00123bcca2580110d32183c4478079021a50fc39184fb0076071c35880b9111e2eb405d8197134a5bf401281b701d618fa0e3c5430c3d06de29683710e6658f46f14197991a188c07586b10c7d04360088009221e3bcca2580790d32183c44785a30e0e1ac405c826b00222eb431f80bb967e0e4cb564079a21e447434c860f1de6) (q (ReplayFast.packedGroup 6 0x1941f1925500de127431184cd1ab23ec4b7e40658e26224c53c8cb111ce211c541895514f629145b288bd24362f5c2f78a17204e28ec50a8af705d60bf44a084eb296e1d1498f819f103a16248d6935f06d100f65948b1105d20bd4905810e803f0024016828f000e02ec45980651126007c53c85b10d7a32c473788e91a9e20e422397a51732427c078803d061203360c9820a80cb03ac02a82b0803f007c0038b65001202ec2f788b3171e00b429c828f112639bc53d8a8114f21ac435f8a4514a632c44738447292a5e9422a803d12e22bdc4d38a0b1ce22e643898d2d26b62854a608e0b00c9007e5c7800716ca0024016828f10720404449801f14f62a0453c8a4512a632c406680d717320da40f58adb09520e6c57b81ab0c11035e0168009107204045c787d10ed2035c0788db115ee2b6c0d590d682031e7407580cf8a5a0b4a00fcb112f4a2e3c0038b6500120a3c3728893150229e45418a5319622fb44aa80cd019e2e64423803312da272c4ca81270c6a04fc0ae801f020104fe24f93610939049e53b8bf103b202244358d2b313e145cb6040cf80121f441478769019e035c6d888b306ea2bda087d4bb142901960c181de801300b40038009017201945d640f18a5a043a032c28f01e22e3c0328b6501d60ac465797b480cb019459f410f8f2a043689e8e7080cb2bdc59480650fe65322078c28f171e03c407582b101eb32bc1b440f1967e2d945d08b2900ca39442228a9d1622254431a934f01c72af461e8ada80cb5db40718a9d12a24d3c449806515b5038ebb68b2925ea6252032cb3f06da0e241c980e3157900265d6802d051e001c00480f101ea02e459f8b6515ee1fcc05c80eb112629e46588a8114a629ecbb68eaf17422e3c5cc806502ea22c42228e8510d20f7c1018e0508ae364a07ac007005a0024078828f044a5db407580b9167e2e845c78af7173211143f9960916220744184830d06d103c614780550562089405c8b3f16ca2bdcb96900714f6019668a8a4505622e845c78adb1162204438a81ab10d2284c3a291c100ca49ea02ac52d1ce20dc43de86cf227a2accb0e8795181e629cb7e82c524520fda004c427060600b405c8b3f174200244058d490d1e3ddc07886f500aa03acbb684451622223c9a1861f09be1ce2004cb8f17421c5459f80b9005a0a3c003800901d61aa4bb68b99088a2c4401e844708f611f471c8e81227a00ec2af85170bca176201ec30300790026016800901e335247bb86f51ce100265d088b1171e2cfc05c802d051e001c76e80f501e20024b4c8ada81eb3b74445852d084e0c0c01b829d0cb200accdb83690b5601bc352857d290100262138303000e48ec19a800901660e6c68786b1313d03c6213830324760cd41d880088183109c1818ed109e2355406083072e26002206dc303084e35246fd891c81af222c56240d390721cfa067c51d019d01a6447806f099a01a2067c4f10e5e034cb6380ce81a7214c428803b01ce0cac26587ef29b5033e27882ad09961334609802b0d5a03845e4408d8e52207c2dc84f1011a1bfc2658c12819b0f8c05dc51d09e201bc2b884cb01c2304c88f408d89e2236a03cc7270f6e0a3493982cb0d0d00b601680b880df1474156405591b63b4434f80c0807b03c432b402d800e4512008c2750d1d0026cb299a72329001e0048241000d0026003800912123cca004c28f000f02e459f801115ee0024189803d000e01bc28495c3005a207c39490bd04fe067ca65402d807a01bc003801115ee0704ae18b2917322b6c17783fb0f4e35c451240078022001c0048313007a01bc01695c3103e1ca4284827f217a067c57b8893105600fc4778a7b1a2a27b41758d71064100b601e800700de20ac00880090626015476986a30d42234457b8887208644bc21a8c4905d600b408640558e7a00f2022c5090cbd00fe39496c71da61ca440f88db07f2304c285861500b609ba003c011001200f401f8ae7168a015458c8007008a2844598406994da27b202ac009007a06144154045807e0024c04403f8022002401e8bad030a00fc6cd882b03825c7201fc01100120c4c01e873b0bf62eb40c28d9b10562d6c594844d007e0bbc1fd81871706043c54e8a9b1546274c4f389551b7a0c7c919863b2e3e0f441ae817b036201044d0898100d100fe00880090f0d00f605c8b8f167e00f40088009062600fc37d80eb112629ec5c180551176617c022405580f22ca2022caf707f6275c17786fb0bf6345450a87af1b7a0c7c2fb85f5034a2dbc4a3897f008a01544e383fb150625549bf404582ae011202ac0eb112500f65c7803f2ac62cfc07a80bb002201e401f88852cc600f460f80cd00aa1bec2fa85f700120c4c57b85fb011a323414b403d8176004403c803f110a598c397800906262bdc37d85fb1c76033401e8055191a09ac5c18b3f112629ec6388b29011a22ec34140cd983e1cbc42786fb0332582ca418809004e17342bc40bb8022002403c803f2ac62e3c1898af70df602ec2fb85f5170618dc31d85fb167e2d4c55e808d0b6902ee57b8b830c6e18ec0418b53157a29e42da408d94f63454541895516522c44c4b8d5906ba3e040f440839652330c5d04079817200fc443806f06fa44bc6098c4900f231f42f6913711ea301472b8525011901e61be8c13225e) (ReplayFast.packedGroup 6 0x61e102813281ff1ca440f800326160a7c12d407580b6000c03a8b8302b203fc2188bfd194103fe001807502b2016c10280ff24a25c7207fc00300ea056402d80c5970618dc40d8b52812f0b1c0c593b680a7014c806809680a71cbc9c48f7300a64a5a03ac05b000605645c18075015a421203ac05b17063284062805b00ea0e8c5888b2908ba2e0c0ac8003049e03fa03ac159000601d40568fff228901d603a805b17062c44001842102b20e8c65080ff95ee2e8402d8b83171e08140c382b1044a03fc40586c6830f2e8402d8b83171e081400183b7030e152c46d81890b5618dc4188b5305c20a7400b8249047e1ef40e8976d30b506262a5860e830f2e3c5c180ff01d632bc13540ff8d6a0bb438a88b1014a224c36b8a7b14f2210484b8a1519622fb42fb8f4301fe0694576407582b2016c00180c5015a01d413840c582b2016c5c18003018a32820c2c4d502ed060e397888b10f603e49594181843e3d720b3c54b02cd05de3aa857101ce00ea067c7bd019d05d6266849109c505ce2b9857126065f6a0b3c0030842236c88f82f7099a139c3fb8c0f31da47fa07cc53301f1056602d911482ab068c3c74133a0e261ea060c7bd0e5e122a02dcbad000628a402d40938266000a02dc05b000624bc0aa8093018205b41d0862701360074888900d098e1774adb40c182aa0da2049c1590d4e05644478003073e24bc06087050d3a024ca1e900c82b3223c001839f125e44f423883c723d6306c04988790c364042060c003073e17942f380c082a75dbc56d40c1a01a024a02dc12700b6055408b80c1171e2c445d08b9915b62d94cd18af68183045c0aa805b0182054a099c3ad1abd045e0aa800316ca0da431881330dde2d4a02dc12702b2016c08b83a311160ac45c78b1117422b6c5b28af711621c540d5863105da2d4c29680650bde255a08bc003125e01c41d6816d1abd016e0ac8699221e183c02d84e5022e0e8c1588b8f16222e8456d8af70e2a06ac3a28cb51a9905660aa815796ca0da43188caf16a5055634c8003125e256446a8d7f197d054e594814f96222e845cc89b115b5052e5888af717320bb4807414780de09aa060c003125e03046a141279b3e000a060c69f0006367c49780c1198d045e34c8b1f000503fe4a0898317ae023c43940e5975e2fbc50a40e3aa5e30da028cd8d2b9a00342bc4007a2ce60c41ec9622800702e400380510005036e2be869281af1ca49a14037806e0b1c26a40698e2a20440d48742806f223c9db809b03a265e43144003800602e2016c8b30c9d0046c888b328007000c003c0072e7d002611689f8800702e4004828f0006004401680370e52597cba44037805a000c1479749005a00440018009060227341478bad167e2ca456d8b992eda39441c88cb30c5500b60088003001200b400387c3006e02ec40f872900d243f40c08127338214942948ecb0af102ee03c80ba8187147485f40bb851e2eb459f8b6502ee036a008c003051e02ecba480bb000600b400480110e52207c00387c30cf2049c87e8d730ebe3b2c46886dd09fa48f408b97b7002e030a05dc02d0012000c00880bb051e0a2c3ce87c306ee51f444940bb8e52207c81e87b50a5a222c27a885121fa2acc03285070af26702008c0032eba0024016828f000e004406b80bb175a2d9406dcaf72eda2d6c4738a9b167e2e845948b990e3603fc2f7902681af5d741478bad16b65db48d788e6817700b40048007011b0e741b440118f6a14b4393896e800700240168003103e1ca405d80db01ae1fe40089343016d0046071808d103e00448868ed10d3e543c43b81f280231ca4609842b0a0e29f42be861c801f0a3cbd28b1115b64b745cc4003801203940a380030022401a001c1470012039418489cd00062eb4bb68309111e0a3c5d08adb17321e9c3158a8114f2294c6588dd71d0a145c2239089001d000e0a38009005a03940808309139a14e41478bad062a223c19f83cb000e22ccbb68ba116ca2b6c5cc85ef0f4e18ac7378a7b15021ac435e86bf14de294c35595ff1bae00cc4a682ff141a000a0a3c0e5000e0da4087c309294611ec60c4101911e14749a196190c450396016800901ca043c1d1810106ed043e0878bac824f236c5fa8760821f0394bb6810f07960a3c0038b3f17422d94bd28b1117322bdc458871b11ce0bb454e8a9b154637fc4e9899b14b2255491985ef09e214742f840e5805a00243da84f51566141c6078c1301c9043e0168009084e0c0c0728101175a2cfcbb68ba116222b6c5cc87a7088904061818427000e1f0c1ce81c30d16669c67e94c72ad21d4c68389f5097600ec12181470c42151c1d391950ecd03963da852d0e4e222c02a86b70d6500de3e18ddb0386674c08d8f5719d630ca008c30906da109caac8337066a1bac03b8037037a19646e280ed0021038e394881f0f863bac2ac40d78e52207cb6388031da216fc1ed910c81770024394881f01b600b43da940f21fa141c27e8c130ab2303c51f891c8013002405c40658a3a187a00fc52d2509002659f800907120e1c1c8839301c62bda004cb8f167e2eb4016800900de0a3c449801f14f203940bb8cb11a0a0192037c79d01d614b4397896e80cb2ca4072800716ca1f44372889314f629e45418cb117da255489086b11ce22e64389803d111e))))) (q (q (q (ReplayFast.packedGroup 6 0x47946008bd7111a07bc18485b128b60daa037c18d15ee29ec670800500de2e0c78e8fb901824212037c05914f633848bb89d514f22fb4658802314b20354594826b24fa2c441ba8de700de03c45d0883929ae317206ac05900061b9453d8ce122ee275453c8bed1962008c00585fb062e2ca45d0927d0e5e2c441ba8de71a42035446086690cea30045eb86bd1cde20e407884990c1d035602c888b1016205c8f28c01007644f45eb861f0c461af429999f9286500160028b8e812718f455b4005975a2bdc0058093031a0ac400240cd87c6042c907845518bd00163b485fb15b601646158677112629ec522867519c245dc4b28a0312d2272c4d4896118022f7c53c8bed19622a044a989ff1a2a06ac6f28005055221b48ec8de71a9a2f5c02086bd241a39ba049caf7001617ec049818d0562016440b88190ed2224c53d8a79150625446708d1513fe008c658895513aa25a460089611396265c4c58107081a0a0c25a83e31b5e111c22a866f17ae16c435e8e6f0b7603545638ac926fe0c240ae80a50199035602c81ab1bde0c7406a88710ca5041e02c8819102e224c53d8ce113aa25945018969139626a453c8bed19622a044a98d15148a2b2c0028375022d024e57b8769001617ec24a82b11126041c5408a7912a632c45f6818d01262b6c08bc0591032224c53d8ce113aa205c4b489cb05b2259450189a91802203453c8bed19622a044a98d15148a06ac00282151daa379c0e988bf17ae2dbc35e9420820f016419f849515ee1da400585fb112629ec5408a79148a338468a8953196206344ea8819102e25a44b289a91396280c56d800583560aa416c821503c6001417887191fc213cc3a240f5820e0424192409582121d0c2c9828512f9002e00580b88107016475f400b96ca089c5b28b8f0006002c108808301d6025437d8af70fe6224c53d8ce1031a363c59f4095800603ac1088af70fe6224c53d8a8114f225445298cb1031a000c02c8ce1042245dc59f8bad1732603c3898e053255020e0058af7031a020c15880f504d5020e00187f30422224c53d8ce10006084459f91451b1e016a005cb8f0006025437d85ef12522bdc093808306da0e8c845838d0b8e015c23a8eaf2d66002c339811902da131cafd84c305c2581470a844302422182005c00301060e8c04a8af7211622241b68475270624a41c68ac1022e05b477a80172ba6130c66b811b0015020e0018059024e03ac04a86fb0bde24a457b818d0ce62e64389819701062c44176899915121b3444381ad0a025acc7a440838006016457b827700ae5acc041964326d5065e02c86fb0bde18d455e889314f656ec0a541278ac602565c7809515ee049c1d1908b071a1d1c55e4127800603ac107889314f60634011863516522af49288b11032e2e7c3898126832f01644498a7b19c24cfc8bb8a7917da32c45408a531bce2e640c9c0591859063e0118b28812b451457b818f012a2e3a0c7c3a321160e3444683c103de1ccc39882951579025657b818d175a055c04a8ada831b000c5d5418b80b2211c15941898fe60e8c3a3908a82b3016420a8ce5020e093208cc0591576046455541458bfa5be2093c059112629ec5228ce1004621a4c129177267e2cbc4b08a99142a0bb41798b172382043c8cd87448233100c45c936a822f000c288409580b2242c3d681ab055e29ec5228ce11a2a21a48bb933f2412284c4b091c11b71024e02c83751d062b1a03ac573099a1ab2031c4cd0d49016e28e8e7080b3000c4a14045808a47ba01fc88f23de42fc844809b0742351464540038172000c02c805b086200fc648937b1da20a640b28a29106a1c5c49193290ac645a444386cd260236649eb85cb286a34fc314405980b2000c01f805b046e4dec49186fb00c615fc08c809323dd018e02d8003007e32449bd8ed3053210c449188871dde3fdc3708477306d0166001803f00b608dc648937b12461bec1d5805900c615fc01586c90891018e001803f00b64dec4918c9107560d0423b8479007611bc218822b0872047443c906b333a3b747ea8c0511fd01660018c9126f60164244405b807e000c02d8a291cba5cfa02dc03f0006016c93a8075000600fc031805b012a47bc0018889124611d4480952f18da02542eb8861057e11fc76e8655197e4b4c2d58617276a4db41394075800600fc02d89230b31016e01f8af700b6422c1588003124601d42b1812716222b6c5d08b9905da03fe0ec91692602111c41c8c3e80eb00fc57b805b2116018c03a8b8f16222b6c5c18ba10c5a2d9444382ed1732000c49186fb08fe0f3c4058b29145627646b1840107fe111c22c845b079a290c48094d714ae20e43f2405b80ea045c5c18ca1170600fc31b805b16a501d601f8003124601d2031c03f00c6000a03ac88727ba4f64724405b80065d9423f8edd1246221c1be8eef10623fdc1d48fdd140100fe5d6805b00ea00fc5a1973e808b02b4138403f807e016cb9f403f807e152c03a804502b2190c2a58144808b152c00180ff221a32fc28584cb1f5100fe02d973f02b2016c102800315ee0624b8e925100b6081403a8b83211600fc0ac86b51166062cae180450a124bc42b6827e8317016c027418980b62e0c03a80ff038242120b3d00d041500fe00180ff18a62d0c3ce8af72e3a059c01f883905b5) (ReplayFast.packedGroup 6 0xc128423780b22fca116c00332dd08ae0019a18844f000c1ab422580b24d22108c0030421088e02c989e84370164c33420f800658aa104c003041d081e00196b28403000c10341f980b239ba0fbc0032ff507ce02c94d083ab000c0ea41f180b2481a0f4c0592681079e02c92ae83c7016491f41e180b2482a0efc0590b1d077602c8bde83af016468241cd80b241da0e5c0591331071e02c8a148383016447241b780b2239a0c8c003032106ce02c8650836301641e941af80b223a20afc00302bd06ae0018b1482b7000c0ad41a980062b020d2c00316d1068e0018b9c833b000c5c3419b80062eca0ccc00316ad065e00186ae832b01641eb418b80b20f420bbc003088105760018b9282b3000c416414b80b223020a3c059118504fe0018b2c80c301845c7413580062e4c5be835b1e39040e274857280c300145cc80031756000c3cf800500c207544498a7b026a2bdc37d800b0bf604fc5c180590fa22bdc37d879f112629ec67089d50e262914093802314f22fb45408a530cde048cbde88c512ca25a41fc89bf028e040c588887116de06940ed8f13068a25ac15b8254828f0c247178839180a37d49ad413f99c23ee478e8317170104d60028b9900b2000c00280eb00c25aa44498a7b14f232c45408a5315ee2e0c5d687131c0a04d459f83e1175601646709177096e2f1a09ac00300c2001457b8bab00b2000c5d680eb2d52224c53c8cb11502294c53d8bed19c22e0c0119177096e2ca40c98de71622494488a41259e8a0774151412380b2205c33d8c2a81ab18dc00a406180060164002800b01aa1bec57b8b990f3e0184108889314f629146708d15031a27540c79177167e2f7c40b89650f32091c092810280c3001406a8af717321e7c494818d00c2221c3668ccb22e2395c28080890a2e063c4ed8a4f1a5634b40e8883926e624145888447269901860c680d5125200145cc879f110e1b340d685011652018456d410380b2052a06ac003000a002c06a8203031a083c57b8b99175a00cc59f8003173217ec372820f01d6224c53d831700462ca453c8bed19622a045298ba1020613a428e81850ae6099c23584cd0996303c269410380b2000c075820f00462ca4670917713aa064c09186bf1bce3a7c5888e55079100ce02c879f112629e46588a8114a6062c53d980f0e262914670812715062554019925508ae4d245ff813e806701643cf87131c0a062c0c980330822272c0818ce4824f016440c88c3050a1d0a090c0590f3e321453c8cb11502294c53d890b0232101c699411980b2338448599430f3e1c4c702980f178e40ec934406f911e0c241e3806e81ab000c1078bad00b2063457b8005151629ec6709177297e29e46588a8114a63454372800b0bf62e640c5980f15b606ac08c8b3f23c2042c06a4119801600140c68af7151629ec5228b9915b606ac85884e514f22fb46588a8114a60464274860e823301640058adb148a06ac85884e50e2637944058023165233848bb94bf13aa064c0918de70d7e2c4474f81cb07926324542410b80b2321453c8cb1121610f44b084111a65041e001819504210016001800503aa041c002818d0ac607ea083c003041e00160028b8e81e31cbc442928911e207447fb8e88800b03c408c810700b204640c6800515ee1bec4498a7b19c2008c5948b830cde3c7425c810b09f104660c6800500160464135811b8d9a39c208cc6e515ee17ec4498a7b00460c5c5d08b29109e17fa078c2b101e206340028af70df6224c53d8a4519c2008c56d8b29170656343378f1d174212e4085c80b167e47947fb8e7a81e30ac402c86e5031a001457b800b0bf6224c53d8a4519c2345418b80f117be2e840ca8b3e81e33ee40ca8adb19e62cfa037d13d0c3d00be690852d0ad500165d6806f000a2e0c0789084800b000c02c8bab15ee00bc59f840d00160014274810b04d6224c53d8ce10046230cb708b29101617cc08bc6c33189042e002805a81eb32c402c84531ac2239c6828135203101be5c78003005e2bdc00582b117562b6c59f8893035629ec5228ce11a2a091a017cb8f005e001457b806f031a2e0c07a810b020e224a085c0590ed229ec53c8ce1004632c45f691771bd612dc74e8b29180219a493e8b111e860dd44b194d11742111c0c2885304ce47ca07ac0591706202c7dc8819102e0304736826b1622224c1768a7b14f205640118cb117da25845948f4306ea1bdc4b688390d7239ba037c00b0bf61b94274818d1116016c28e8d2100ca09ac299889314f6008c18b8b29174263b43568ef1030900be5c7800300b212540028af70ed2002c2fd806f05622eacba48adb1706224c0d58a7b150229e45228ce112a632c4ac6917701ea12dc1548ba112c225a44b28a631396280c017821b12da1ae447288390dee202c859853f1dd103d602c8deb24122b4a037c00300b2002c00284e90dca2bdc2fd82b117565d2456d8893035629ec5228ce11a2a0c5c8bb9209174201bc4058e9d01ab03d44be406f8dee4794ab6853102ed00165c78bad00de224c0c6800501aa041e13580f1995e445206ac8930f3a002c135814701e22acc1b88e71191a2e8441c98310d6242bca13406f831a001457b8a7b14f225446708023196201bc02c917713aa2ca459f840d18ae0a0c1f196e11016205c22384552f4a)) (q (ReplayFast.packedGroup 6 0x534096811d18420454449851314f600a4670848101ad0536008888f000a1fcc030819104221c8461081151126144c53d8a79005233846588481029a035e8c2866909622cfa008c0b917062eb40028313031a062406b8211002106260c480d7800a035c0078af6831300141898af700c21c8400280d7175a0c4c1088c21112625440a9c0052f4a3c6206bc15323de054c5d6818904020014189821100c2047461080d7165207e483882b2823b223c002873d208604749b693b505a10626002831302a60184390808481af001418980612eda035c5944153831200141898bad025a063457b8adb1c4200141898211112629ec6708152825b018409681a7031904b685f90890ba6026c30396031aa2003409641a780c20014108873d0a1219a42b694610f3a611c1234153800a2e0c0a98b3e831300141898bad04222d1c610889314f232c40a64153a4622d920a6c005042242fc84486b10ba65c04184832c825b054483e40ff883a3d4a062c51d0a3612342de4005800a02e2023c88b0f6e03fc11682be800b00140628563008d03565948b53004629ec449863d0f3a18cc55e8ab319890016002818c81971184151403584a604b2002c00506da0e8c177804711160314673874703de3484779900d041600ec60d938310f20b7c29994a70c3e52a40d386fd09810016023800501aa08240a68b11175a054c0238005018a032cba4803502db20dc8a2403582da222cae18d21113e107c00e98ed0dd2009412c803507e615f407698a71481032e0628b1115ee011c002888b076e32bc362914502da227c06586e9074a2ca20a9caf7008e0314372805b058a2d4c59490870a3a06ea0a6c047000a339c104974924a2035655e863516ca570c6e040c5831a011c0628153010a0e8c0a68004818b011c0a980d5018a2bdc1d18005110a1bec0ea827114661b543198329041a2ca464f89170a06084c7c9859f0535054e02395630189035602380d5074620dc00240d5a13e011a062c0c5040203541d1908b323e054a06ac047000a0354042814dab8647ba07fc88b0462133448b40d5808e001441b804e818b011c06283a3064e2f8c04240c5808e001406280852b860a62065c2ed004611740e64047831a0354023820915ee032c55e838d00c218f45a983690e7a410c665869b1349032e0238b990412242406a95bb035a1c2c1d18b1118e22e840658adb0f4e03fa065c04701aa082448495bb0746018452686cd286a169444380cb0e421202089c8392eda33b4394882f0226098428d41138be613bc01d410189d21cf408084e90585011e57b8b9901aa1254089908b0c562b6c1788061150229e41e58a531962011c55e83690c7a2d4c39e904309d21a5c34d947726da26946659111175a15e409b85871741011e57b811305e20354023870b1759011e0528b9915ee044c845862b14f22fb46588a8114a6254c53d89ff1a2a0bc41e58adb0f4e018406a8495026e2e849288b1103fa0bb40ec814d17e2095c727827726ea09244b3897117ae601c4c3895d1802086410a80150a7a067c29c945d0eee14848a2808f10da238c160804703bd044e57b80d502260e340c48abc8227035403082c902da032c0898721133e2eb2089c0d500c20b243a383b702da2bdc5cc80cb0e42227c6108113005200941708c851652537425f8a79088e32c4b4691b30e01032e16483b702da45143e180cb06310b2655e83690c7a0b9a15dc8892722015a06ad115031a2e0c24a80c505e62bdc05280d5057601840ea8b9916222b6c178862b05da076453c8bed06920224443862d0c6e2d945a986250a12589416440d583aa2eb45c18af705762e645888adb0c561e9c17681d917e22a0453c814d08ca118c4a98a53196209244b8980712ba035410c42f3a4a203140ea8af705e32e645948adb0f4e0832177d08b15ed03165c180c507460184316863716ca0b9e3908b52831f224c0c78a7a85cb1494294900d32b50b8e67090df23f2064a16cc66f16b90b5e0d2862d03390b4e2928f58859b11f493b42cb90160a02163c10b17ae16542c8898d03e2182a089c02314f632143d28112855b06945678b630f4e0ab464242c580462a6c4ed82ef08ba1cb40f08f4504e90b0e28e8172858313a428e8a7f02e50afe48b8d88853309c441b91ee84f704dc5524145828a09ea008c62d0022036457581a516c21034582845302620a64255876d048d0ade81d926085670c2444793432c4a1cacb0c82d10ccd0abe2a8802a855b2a0453c8a53196204da154c5510aca00aa089c11316050396c76911122ce0fd2037c06f08d20394297995a854b11a470b42a38d7e0b9211ec88727ba0fb462485c304790a7e41c81b68227008c4ed872d0eda4f02072c309111e527c1e3945a80b30164072403d80b200f2018c0590061000e0018112853b01642d7429b8006160a02bc00300ad004e001801280930164024429980b2129a14bc0591b090a5602c8518826f016409b4293800643ca148c05905c50a3602c864c8517016427c428580b228ea140c059185509fe02c84ce825b0164096427980b2479a13bc0591bcd09d602c921a84e70164702426f80b24e92134c0590b15096e02c83de84af01646e4425580061262128c05917b1093e02c8bae84930164bb0424780b23392121c003219908fe0019134847b) (q (ReplayFast.packedGroup 6 0x2cfa005c51d1de65a242b840018016008c0008b29175a52fc1028a8b14f629e45f68cb11502294c0238b8b15aa0dfc585404799c20814ca1804716fe2c340b1812321be47e417a8096808f3384ca182e315a60dfc5844023840a068c09f819b02ba06740d581f70f3e224c53d8a7919622fb40db91f90c760122000c203040a00040118047000a34040a08f970f3e2e7c1fe8b7f15721b9c4de4047800a0ff400584952eba081444980d114f629e454182250cd233846588955265a126c24e931f0b2e30040f382628003002c5948047000203ac102889314f232c402f8b9516fa2c2c22e8cd280bf08144498a7b14f22fb46588a8114a6338402f8405080e01845cf8b1717121c4c17a812326a604940e3896512d22dbc53380dc80c308140908b7f0d6a058a023c0050016081459d8b39168a646c580879f25fe0bd4334808f080e091a000c005001600046808155006b15946854001800a010c1d58203001608144498a7b150229e45298001006a21d443b878f0052159426580310aea4a2cc41400199c208147dc8eaf05160cc40048ce1040a051c2028407196229142fd80610e821d0c2c982eb04fe5d5c4b081cb000225d201ac00507562eb43e88205112629ec53c8bed1962279c670804717162df4585845f04de47e417a93c11a3e11745eb81db04fa26344dc8034808f00143e88205112629e45f68cb114f633842fd9943008e0fe420384b310f60bac0478b7f02c62c3409191f9012f1ae413c8c02811f224c53d8ce1328629e45f68cb11502294c171819303c22c22023c205112629ec670994314f22fb46588a8114a6279c12381470b2e011c86f82e312d2058c5868a670d720bd413c884917c1011e584897d01fa3b92021c00500f64bfc2a88565075d002e005818c8063159426a848c8017010c00594bf040a01e4c8b888f00620212021c00b00f208145458a7b14f232c45408a53111e646c023804280f3001404b89d0808f0014a5f8ce1060208141cb80371f723abc1458061028e2e2c5ca8b7d171a101c20282730cf60ada01bc005060200da021c00506022c645928b2f159204dc5938037a2723eacbfa970680170814101800b1a02224c53d8ce1006e1254011932d00863ee201bc00500163404102889314f629e46588a8114a633841cc8301006e2ca402f83f931560cdc0238fb91d5e018409a4047800a06d4447813a806f0014102804700f2646c59d8037167101e60028ce10732223c18082050f1e0f1c2c4856509aa12347dc8eaf00c2051c5c58b95171a101c2028273056d01860028ce1148a08149aa8b97174e2e0409382e2808f00141cc888f06022c64591878f078e4d542b284d5091a2c9a005c005040608140a0800b3236011c011405f840a224c1238a7b150229e4337867714a632c45bf8b8902322df2023c0050282223c05f8030808700141cc888f06023eac43d91391a8212ccb7e83392f2a04440bb4031800a0ff4449824714f619a467086110c1e4cb427d8d411f71008e5928b2f00662c8a005c00502820e644478301040a1e3c7f582e500161414bc2861f0c1e02842c085c91fba19a42aa855301d6057c11d8dad048d002e002888f06020f1c17284d50c3d002618a800581722bdc0c68009000a1fcc030800b02da5eda004c0470046010c00287f300c200240058bad0062327c1f58503122e1a2430740478086002c00287f300c2570c5d680050fe6002c10880d5009d010e46f8009022a103400287f300c21cec005876904225e94588828305da5be409889d313ba49041538a97008627dc05480f4804700143f980610016570c08a840d0422011c4e6863305d6303c123824d0a0619a43ed40098012002c5b28635157a427c8a240098012002cab18bac801300143f980610016570c0048633064e0b22004c00511be06443f980610016570c02f8115081a0844449824714f62544334866f00460a0c5c18b29088e184418480090636183a02fc05f0df6002c00287f300c21c9c5d69343000a002c10881572e39017e37d80050fe6018400595c300be18cc9ed927300f20d3c868405f801600143f980610cc608440c7400b8172002c0c6400fa25e1ba2005cb99022a02ec0058af7081a003c00282cf0df608445b28b111b1e19cc31a82ed151e091c11b829d13ba017c38e871f0ed625041a293751306114404740bb831a001400782cf00c22e6405d8c210f4e1c8456d40bb95ee003c58882ed022a103400282cf0422091c78183d48063221c01886cd0bb500c6002801182b608f2007c0b9031a002c57b8115081a003c00287f30df608445cc8b651b1e19cc31a8a8f048e2af44a88c210c562d1c36690be801f0634005800515ee1fcc03082bb04222ca417880230e4229ec008400b81722eb4007800b000a063457b8b99167e2d940a28b10801f002c00282cf031a2bdc0308211001e054c390895100233084449400b975a063400284a515ee035c008800504222e6401883690c56002c002810f03d602ea018c005167e103406b8b651732002c39d833f00221b941088a7b150229e4541895119c2345452c802314a632c44aa828303d2363c25881dd1652096c0418447018619fc1848abd022626bc51881c1050e268c4db896d00624a9206bc18d01ae2bda08ac005167d035e00287f300c200440c88211111e) (ReplayFast.packedGroup 6 0x32c138800503aa032c610889314f6338404b8151075a02ec00086fb170600149718f1d09a2202c1fc86711b89032e00280cb000102ee04b81d500021bec5458a7b19c2035406b8271000a000404b81d5151629ec67086fb01aa035c1d680ba81af0014065c0a900d9025e0ea80010df6025c610889314f6338406580d580fe10fa065c00501962244b9f40cb800a075404b8c21112629ec67083b1000209c405dc00500f64bfc5e28e1d0cd216a41459307180a095204bc00503aa000437d809102820e740758b29112629ec670843f0ce6025a054c6df0009028617a8bf0812f2ccc5ae866f125502361208fb911260a0453d866f19c22cdc6d48b2081172dfc113866f050100f68248fe680170024591812713e100060c68bad17320014005828f00021cec59f8b29007a30847c787a7011a2b6a02cd1111a3900f6226803c8017002c0c640498e52025a005c00b175900fe0028229190200fc0238150807f142c01487291042017400cc00504661d940e1815080170014000800b0f3a3084006801913920da200cc00b0f3a0004610973f001b31ac002400b9652242c6428a7b14f232c45f6800b001a032c00c987b0d7a2c4417a845d17c209e468f80492d1a2d944b8808b0fa217bc02c8db0803300140008b29190a29e4658800b001a00fc485839700be4efc00c968d012e19742238684803300141cb805f277e301c002872900be0e5c44783bf1de600641f4981709fa0b4c30f8555078a15dca7786f9201a643a02fc0051af21d1c61a403f9216057c01f844700be1174c3d86b51611017e0028301111e0e5c054877f005238cc6458ccd01424c8c67c81c31b2900fe6698b82801b002c6428a7919622ca44858001007e1b940418b11000a0e5c06193bf001a10bcce9865c801b00140618397277e017c44783010a3a1dfc276800d2d1a111c1b296fd28121524195400da3660032054c005072e0c04012842f11f6674caf5404994f22fb46588a7b08ba01245f0400d800a00a439484cb310651b426a800d1196365c2b9403f800a002c0228005060200fa005c005190a2ca44858001001602ec114851300521dfc02380051216321453c80a902a232040a74047800a142439e8047208502a665880a9143d02ee53c8cb112160004099800506020e5c7f5877f017602fc0a892e30cb902fe002873d0b5a199205dc0051bb62dc4b2f400b9216000403280610176147400584e902e502ee000890b00c2019404240a9800a0eac0e18c6900fa46cc3a44097acbe0012032c005075a2192030c0050a121cf48218035008f08d433482ca807b32140688a7b14f22a0c01e8ce1196225549969261263e165c952403d889a0892011c447201a06bc3588754800300040238023051e00f40d280050c6218d40cc80ad035100f6011828f008e00044858b6b000a18c431a8b59015a2b0a011cb8f008e008c01e975d000201845cf8b6b165e2d1458b87130f3e0ff417a829d112629ec53c8a83044a291467089e703c62fb44aa81271b96062c0d882d51ff901860238023007a5d740008b2900c2019459d4061808e008c01e8b292eba00043cf8c8514f62a0453c8ce114a632c45f6994326e2025c17180bb010601845804023808e00040d1813f0336057401181a503561c4c3cf86e505ea224c53d8a79038e17bc041403d808e000405486e5007a2e2c5ca8b2316162d7c05f8a7b14f232c45f68097010502fe00288930c6a34040568ab68107117417a8cb117da020c7db403d975a011c000803d000a2d849a88635015a2ae2041c27903ae020a01ec0a90dca011c00087130f3e321453d8a8114f2294c6588bed26e209cc5948121017661bc01e40bb960a5ffc17a81e104e902a6002804700020112041c1e10d81011e023818c80cb2d84075806187fa224c0688a7b14f22a0c112867f19c232c44aa9943224239440418c4d0935011e5c78b99175a011c0008b290242030c1b4405f800a223c779981700c9011e00082d700025b44000964d008e52fc1028a8b14f629e45408a5300022ca463a820519c2650c65882e31705011e00080d901d60004b2680012da200045948c75000a08144498a7b19c2650c53c8cb11502294c4478301078e048417184d516ba187c1729754800306341048bad00c2011ca5f889314f629e45f68cb10002017c59480cb012e2b5c5868163052a0bd45f093c11a3e1af413c8db103a6022c5eb90971281017e0028a79196229ec52294bf09d21474308860f09ca2ca402f8103091a34bc2b8960719de57ccb4481b904be1cdc85c4061975a000400580611651002e274800b0c21011e0c68209008d023e00281bf036a51dc26c404781d62eb44498a7b14f22fb4658808f1652011c5cc8097819604848718b0b30b20bd422e93c10092093c453408f80022ca4023808f051e03ac0048203112629ec53c8a4519c2279c0308b9f172a1c4c0938b4507fa33d433486770cea183c27287452eae0bec142817b0c8a0652047c00507323bcc4478301078e1e3c89e803b0d2e03bc30f85e30a5e5b3c3a64061973204845c74047800213a43088b2900160824075889314f629e45418a45196225545d684e90c1e1394372805f008e0ff489080831ca2113424d85c105561b0202fcfb91d5e3f9c3a0964f17c1011e00284e90a3a040c24684cd02fe)))) (q (q (ReplayFast.packedGroup 6 0xa040218695041200dc021802304d6224c53d8ce114f2043c5228495001600143728209175a32c4000851d01062c44180839700be014c08f859d1a8e00141cb830111160d9c666862908e6671a029c0052aca111c14f806c8087014c01b8209004609ac4498a7b148a29e46588fb9050219a401283f90002010c0318081030e2eb2029c005006e3ee4104802304d60a0433492ff0bf600945d08053171d0206002830115261e3c0da8c6e80db222cac1862e8087010c00286690046000404f92ff0c22037c07c8180808700145fe804280a7224c53d8a450e2a020404a4043800a05bc549819f32824c540498b4c80173ee4145814702122c9c59187150b26002a01bc0230002010c135808d112629ec67089e7006e0024427843f0e5e022430c806c806f008c021803700020234135889314f6338406a843f0cd219cc5b28013800a4bfc30880130c1d010e002802300021cbc029811f0c0638ec00280010046014c08f860300860014445872f072e16742368ccd04165bf4428836e80a7000404680528087008c1358001008602361048107039d014e00280011cda222c011826b0e5e224c53c8bed00a638ec04f898505d614cc0788b1080a70004736805280c70014114808f1a420eac44592ff0c1e006c2d18b2b007607b4acd4053804609ac021c89314f22fb465887d100021da45d680431651014633982d8806f008c37d826b0412224c53d8ce1006e014401180010e5e014c002811f11160232029c6fb0412008c1358893006e29e465880010d86014c002888b0df60824397809f175a2614069989a80a7001439795652abe5a54a2d404380a62c4201bc0050df60824011826b112629ec67080010e5e222c021880b029619a4031800511161e0c01b92ff0305010e00280011116008c3978043023e0236301887a80870014000888b00461cbc02195e70df605d41da851480870014068888b0e5e010c07a887b01f205fa031d92f00c6579a029c2f508ba09e40f081f2804700140008023106e02aa028c80b0111008e02880530df6008c000811b09ee0ac40464097912629ec670808983f66612028c05300460144000406d90162ca445f8803298a2c4412582f503150146427872f0df614b4ab18da1019e007c188815b18621b3440195e90b420142029cbad00da3ee401180532eba07ec0008e71191a1ac404482231ad22a7411f89dd1a3e2ca2036c0010e5e008c029975d03f614b47388c8d0e9e05243ce956d1126007c53c81d117da0ba2029c1030001008e00280010046014cae180dd1951014e00280230002014c03680710002008c04b811b039d025e00280010046014c03680970562224c53d8ce1000a221405a80a319de307c0654097804613dc0004053800a02a4038800507860e5c1a59774804700140008023195200140008023213e02aa011c0050002008c0368071000a008c05080010f0603f2011c001014205643978023101608241e082b1050219cc05f8b648047001405080010182008c029809680b70c140024053800a05642b487b50e4e08ac1a6877f1b4e14b484f85568047001406080a10002008c3da85691046208447998f100e1008e00280c10002025c050829300021cbc405820907820ac4449828114f629e43348ce11962051c1fc8053000a1cbc1e08397111a082402d8bad02be008c264809d1999014e00283970602014c19a40c1800a028400095c302b22b4403681828143001400080a1018201c2087c20f0515030606082090002570c7dc8103000a570c44580b50302184430986690b520a043c782b082070014180888d2af221ea077c2b10501030600280a1000201c407780012b86030407ec2b10412224c53c8001175a2ca44458ccf1621030600280010f7a030407e8877256608a402e8527042e3e84047842d05c21ff415040fd800a34343c740c18182000207ac72f0052159413240ef800a000405080bf00e10346002839706021b0c0b340bf80021cbc1e0888d2b8600da050c005015a427c000409780da01c2000c18d00020342006c005187a05441f24001812e5edc00280bf073a00340fd800101522e64594989715b6028458840dd800a0e5c243867c801b0034068c0972289032e334828a801b003400080cb012e0da2065c00500da02442a04097801a000404b81fb01a230844498a7917da032c00280bf0f0a0b74068c005017e025c5cc8b29167e3e3c2db80d0817f000404b81fb01d6224c53c8bed001a02fc065cb29167e375458840bf812e07ec075889314f63384000800903f62ca459f816b2659025e000800d12523cca012c89319c646a2006c18d1706025c8f7802503aa000437d866f001a30843008892801b000437d866f017e00940ea8601001902fe01281d500021bec0758e6501a9009601280970109009604b91ef004a2e0a05dc1d50e4202fc023402583aa009400680bb14f50036449879d001902ee00280010df607546708f1d10161d8c3324025812e47bc042800103aa03ac4498a7b1706338405d86fb03aa19bc268828b07f2001437d8887016a19ac43d8fb1096633bc09d83ab0c2607242828025053502ee0ea8b8300121bec0b58f1c812f063400080bb012e09c400280030df5025e06580bb012e075400080d718ea18ac53d8ce117061bec337843e81af001403d90428197) (ReplayFast.packedGroup 6 0x1bec00080030046025c405820700f21cbc8f280e7030a151404c8c8d18aa09140ba84cb019e065c5e4806a8007009c0018064804f000400d82110046019c0138bc30562224c53d8ce100f6222c30881630195019603d800100ca01b4068c5650aa20374048802a80cb019c013800100ca008c08f80d081af0414154817081a301ec3088613095e159428740678046019c66d40799016045c10340678046000409b809502560534068832703ea0722011d73f0046006c108800102ba01ec06b800300f218443098bc3136605442a88669030e0a04405811c80475cfc00d815b0422000404b807b004601e4308861300ce2f0c2d4880b040e2e0c5888a8b019e037411e8a7927122eb4658891d167e3604003c7370e190016003800483030604002400980121b62025c04b000906563358004810f021c002418f8966001204fc09f0009062e34580048007000c002416b801205aa074c0e90009037e06f800483130c2c0024187950e00120c1c323000905fe637800482f70e7400241779a8200120b9ce43000905be719800482cf38d40024163958a00120b0cfcf000904a6094800482bb22440024159b20e00120abc21f000905563bf800482a736cc002414f98ca00120a6c7850009052e3fa8004828b510c00241418e4a0012097c12f000904fe549800482772dc4002413797fa001209ac793000904ce8e8800482633354002412dafea0012095c9d100090496b89800482472aa4002412184520012079c0f300090476119800480e301c400240ab8156001208dc78f00090466ae78004822b4b2400241139bd20012088c0092ead043e6ed8004821763e400241079aaa0012082c3d9000903f68b2800481f700244f840f9adca001207bd355000903d64f4800481e35a2c00240dd9ef2001206cc1ff00090356aaf800481a7559400240d1a76e0012067d2e50009031e212800481834ba400240bf9fd6001205ace41000902b6713800481530e5c002407d80fa001203dc07b000902965f2800481430cd4002409d8676001204dc3370009025e1818004812b108c002409388360012048c1c5000902360dc8004811306f40024083837e0012040c1c3000901fe1d5800480ef0e64002407387620012033c00500f6006c0008303004618445e186690519008631880208083001403d8bc5113e142cc7340218012224c53c8cb114f627fc6708a2312a2006c0528001079617bc3399447246e0a2401083e303d201cc0eb8251254a25cc2ca85910c1607c4020806680e7224c53d8ce103d229e465883e3288e48dc14485ef0ce6288c4ff80010796115476d90e3058d00860048a7b19c2511c91b82890bde19cc5118a79196227fc4a8800107962c0459d80730522393c87180210d7e2f5c4f7841680c7001427492fe802b001400d8bc3014a52fc545806314f62a0453c8951051a254c5298cb117da3ee43e8801516722b545c58b0b286e0f8c72790e308a6478c17c9338802b006c5e18247051227fc51180a5102e01cc1f1841120aa064c4ad8edb15ae07cc00a82b5036d01ce004828900020f2c5998b3b160227c42f78e4f21c60a4408280fb0d7e182c0d983e717ad01b697f800480b300141cd8303276e223c59a809b059a0162031d4bf0ce6090c33a8acf16be018c5b098db04d2042a034cb9519c229147dc8ba71f860ef438a8069052e078c8e04065800a01ec97f86130aa2159427d802b1ef206e42b383d880bf14742b94027800a006c00083030045007600281b5061d006e00280010606106c1d6801b2886102c7bd8337004e5c4c00e86fb19aa11bc0768db302c20ae425f404594f232c45408a5300020f2c5ac8acd169e04dc5a8401b8002006c00e8005075a106c37d8cd508de36cc9c482b9067a12fc03b81610cb500760028001003a3ffc5b280050002006c52480ad1cfd0076002801b00023ffc0af8045000a0eb420d846909820ae4152401b800a00047ff806c8003000400d801d00bd018e0318b3280bf2cfc1c88ada803b000400d85a7003600041c48005187a007400d80d8803b001418080230037000400d801d009d014e56783951561007600d80012292017cb9f801b00020074027cabd072a2b6a00ec00106da006c027801d00a60e2c0024053800a006c000836d009e007403d80c7013660ea027cc2f0009006e00d815700a6001400d8a6b1a42013a00dc00500ca006c000838100db2d940488e7e80cb006c029c04f00020e0463b800480370014032801b03860c04027800106da223c61e83c72646014a032c0050036674c639842f0e42006200dc04f00be2af4823800506021e3c027869700020db47f5802900ba04ac02f801b077231ba00cc0051bb62dc42858d7f0031013e88a80050122013a031c391159d014e89e8622809b01cc5a2404395720e4c59d4023809a0012005c00507563f3a000c18d008607ec0119145000a002c011800100a62a3c4a888931b0618ca029c05300860222029c0050002002c0218023101603dc319889314f6338421f866900a60012021c02300864512029d2ff0155010e0058065000a002c0558000806f001485b8235055e1852005c023006e3ee4005826b03f6025a005c02304d6002c37d80371f7200042b181d500fe0a02005c0371f72008c1358209112629ec6708089006e3ee4104802304d6)) (q (ReplayFast.packedGroup 6 0x1600080031116008c04f81330206323401a8731019e0012013c1810c21003e00780008047222c04b81330302027c398856701ad00460008007001f025c60e4007801e001c008802303f600040018097012604c423799a702a64e2404e40238022084400780070022000437d8097012604c423781532712027403e81d50572059406d4011800e1bec00780030002025c0088fb91d5e015c7f4802515160a341fc8a7b0ce629145b2802301b2067c3a18b8e8047003c0088001000e015c37d8fb900063fa4146866f0e162e0a008c017001e001c00180270dd600445c78001012e38ec38880228023009c0008003012e38ec008816b0e6a1cdc66581a101e9009e0008097012611bc78780ff0392221c0ca4007801e00041e580071f723abc1048b8f006600941468a8b021229ec5408a79148a338452c8a531962049c3a0859301f625845078bad2eda086c013858d18ba2e82019c003009d009e01980cd172d007e00180010796014c5b582ad16c1001e0018abd208e003c00f800700062af400080970c7618f45c18b53024201740138029012a09840d092c507de063c0899694803f003c00080210002024c0018abd012e18ec31e8b8316a6048402e80ff04c20392003c003157a411c003819100062af4000863b170613a428e86110e1217cca25400784120004007809701260074010801f006206144058551005603fc13098ed000e3dca019c3e30325009e0008003012e223c89c804b1f56037a010c093054a4e2409f401f800200740018185070219a4140401d88d6099c0a9400f801e005e5b2801580065ed2007c0170406000400e801f001e0844001800100ae02c404b8e3b0e22221c37d96b1050229ec53c86690cde19d433b8a4519c229645f6803d028e0054366861101c61dd200acb3701162df45c0840f0e860ecc00a400f910e000404b8e3b0006003c39a80b1042205dc8578280803f221c04b8e3b0df6024c03f8129017e04c40c787390a4603b200ec001012e0074147820500fe04bc05f808e803b005c00180211d5e00742d3889314f232c45c780271622119c5d6401d802e000c00080970252046c00e8381003d0076097888f08d2007410e816e80432e3c00080170006003c1c082810cd2224c53d8ce1028e00cc0848a450bf6080c010867500110086670814707f219a40008203012e0614010956904ce1c44895880901d2153403a4033812e04a40bf811a804f01dc44780030002025c011804d0666010c07b8a4f15363744730926080470a04449866914f602bc307402199c2051c0848a450e86049c2c98111129617e40be81c680134124004401f850219a40bf401d812611a40378166802f005c4858fb9003a2eb200bcfb9002e00760008003012e05ac71d88870e6a1cdc0bb801b002254ec66591670209006e08c8172802f3ee45cc8b8f175a000c55e82030002025c007838100662cfc31d807f025e02fc0478b82801f025c03b801d2686223c5138735031e0d940bb8d6c8007000c0c6400d910a025c397884f0bbe0622001c001012e003c4e6800f000630840bd850c80070004001800f001a0084020801b0422007c5e18281112619a453d8ce1028e0fe434a80970df6147400b805f0ae2064438485a101c2051401580bd01220272010c0010006003c020816d003e14340008003001e01048a280010006003c01088870d9a550a010c0010036000c007880b001a005c020801f17862d940008003001e0034020873b003608440108bac803f0004001800f008205ec8a24017812e1bec28e8191002e13b428d80cf028a024458e80dd258a02cc0ac825d0c421d9426b8124802f147404b805f0ae217cc384870501c2166c2e280cf028a00ac01d80bd0122096408582a0801b0164006400f803e008c0138017001e1a54035400f803e003c6579144802f003c00f80030002202c10391e5021a4512007c023003e006c1088027001e1a54075838905010056600811103ca05e2007c0eb004e008c00f800300360844000809716ca19cc8a28539002e2f0c12383f9002a2eb444386cd0832003a00ac01b0422005200bc01f228a081c405800300020144366888700e6005c33085df10aa301462480c90c3901465d68023003e2d94339802716220004103880b01d6000c00d8211167e114cbb4837b14f2091c65883f9044606dc35888390bbe4514039820701fa198443a80f901e64f44092808314c1009e00f8003000201648a240238006000428e81bb0002006c0018023018608440758b11004e2f4414040278006030c37d8b11003e2d94075801b032214740008211012e19a4340805f0be61c24382816932a2166c2e280cf005600ec12c83ef2c220af459f976914f629e4658802700a2119c0348a2c80a301d40468520804f01cc041943880471bec04b880b040e03141308095000e247200fc0030036000404b807b0282018c30886132a7619a434b8095020e037409b938900d6081c08280f10442050c05b84fb1006201443a81830af1000e011801f000620dc138401f8006009c0288067004601b401380670046006c0ad82110002202c1038b83047a1cbc5d68065195e2f0c15882db1072200c618801e80cb000c8a240278002008c04b89cd0006019c011802700ca01b61388caf00d7006c1088bc301dd0196001820e804f) (q (ReplayFast.packedGroup 5 0x4ec30a818b0cd20042006c0090002025c00387291c75002e00b8003000e000405a800908de054c15c800b00ae3fa437d870b0039002e23781310126025c3948f0f0312002c0438c0511de04e4262400b8e52025c0498f0f031246cc84a811480130634104800b0012001c00185a70006000405a800d1fd1002e004836d000e000c0008097002600540b08fe90dd6003c005401580120db400380030002005437580b10102052c08780c100fa006200ac0090bf6001c0018001016a3fa4234801e8027001c009836d000e000c00086eb0102030428585650c1d004e000836d0006025c04980b501363fa409d93428013001c00180ab0011002e04b800b012622340548469018e053c09f801319f65a3c044953f306209b425f83f3027203b2004cbad002a008c4498a791962001c000968d2f4a125405a8009208e001c0008023002a224c53c8cb12d1a5e9405a8447004a00b45c184950012008401480470c7a0112012c0010006024c05a8153014a0ae407080250202669c02d80f10ace146c015854900bd00960af905a802b2eb400b8015112629e46588023004a088c35a80070e520004bd28b8318be008441c9440804b005c0038001016a0054001803f003b02ec04240158046005400e8b65000e1ca40018001012e00941338027019e062c795807d2365009e39488210e950076000801d16ca009600081850cd20a0440580070006018401880d125da00da011cbad1126001c0248a7919622e6410d86b1000e012444788931502294c30f85171bae2e8200fc049111e000c0008097092a024c05a80a9018e05bc050801f002605542899523011205fc0af813c80430484289401380520244060401187f2091a006c0010126000c647814e801329e46588a8114a6000c00083cb15862ae413d8aba800f0634001800700e200040048007001a24240fd81d508de08e2006c001012e001c004800d1f72015c00180110162008a008c0010012001c04b809308de054c008938903020272008c093012e01fc0919392801b221437d80970e5e0034427818905263fb409a84830af900261048007000601c400480111f72001c0018001012e004c0108fe900470a0433480268027002401180111f72001c00181910dd60a04334866f17061844009860f024246140ab854f005d0026101802300223ee40038003000200cc01a80b12d620a040128a7b0cd219dc33a8a4500122e3a01ac097012601fc094811b0246026c09684ff0a66138c2cf817e8067001c445802300223ee4000809700ee03540699107059a111c01d85351a420d7c5d688390ac2317c5be8b8101ee2a6a011c011000e) (ReplayFast.packedGroup 3 0x2e40048003015600041588006800300240008097000a65ac003826b000a13dc00440058012000c0558009000601c4005800704d60034002800f0012000c000809701463234738916702920d4c02a8038801f001c1358103001100160028008801b001c13580090f3a000404b8093023204a403f812f023602fc00d812300ba04b40af8527042e57c42b7822f0dc5002e0078009800e14340048003059100260758007831a000400486fb000e000c04b800b0022003402b82112d6229ec67080a707f2062ccd380ad0906312424b91ef2222301a008c0010012003402b800b0422000c05880010012001c04b8e3b030e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h105 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2747 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z950 u67 67),Z3633,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1487,Z2124⟩,⟨⟨(R Z469 u66 66),(R u121 (R u107 Z3028 107) 121),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1071 6),Z3862,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1575,Z2348⟩,⟨⟨(R u6 Z647 6),(R Z3259 u125 125),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u121 Z1246 121),Z4064,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1725,Z2476⟩,⟨⟨(R u1 Z804 1),Z3418,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1385,Z4142,Z1385,Z1385⟩,Z1895,Z2626⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2785,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z3703,Z980,Z980⟩,Z1511,(R (R u107 (R Z2218 u105 105) 107) u108 108)⟩,⟨⟨(R u107 Z519 107),(R (R Z3101 u108 108) u122 122),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1105,Z3885,Z1105,Z1105⟩,Z1613,Z2372⟩,⟨⟨Z682,Z3293,Z682,Z682⟩,⟨(R Z1293 u58 58),Z4082,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R (R Z1770 u3 3) u43 43),(R u57 Z2505 57)⟩,⟨⟨Z847,Z3495,Z847,Z847⟩,⟨Z1407,(R (R Z4158 u56 56) u120 120),Z1407,Z1407⟩,(R u70 Z1941 70),Z2650⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2820,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z999,Z3774,Z999,Z999⟩,Z1531,Z2276⟩,⟨⟨Z574,(R Z3179 u58 58),Z574,Z574⟩,⟨(R u71 Z1148 71),Z4030,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1635,(R Z2404 u43 43)⟩,⟨⟨(R u71 Z723 71),Z3319,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1327,Z4099,Z1327,Z1327⟩,(R u44 Z1819 44),(R Z2562 u58 58)⟩,⟨⟨Z884,Z3534,Z884,Z884⟩,Z1423,(R u7 Z1978 7),Z2688⟩⟩,⟨⟨⟨Z433,(R Z2855 u120 120),Z433,Z433⟩,⟨Z1039,Z3817,Z1039,Z1039⟩,Z1550,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z616,Z3220,Z616,Z616⟩,⟨Z1200,Z4047,Z1200,Z1200⟩,(R u65 Z1685 65),(R u107 Z2427 107)⟩,⟨⟨Z771,Z3372,Z771,Z771⟩,⟨Z1369,Z4117,Z1369,Z1369⟩,Z1854,(R Z2589 u122 122)⟩,⟨⟨(R Z921 u3 3),Z3578,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1460,Z2038,Z2721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2752 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z955,Z3644,Z955,Z955⟩,Z1492,(R u44 Z2132 44)⟩,⟨⟨Z474,(R u121 Z3038 121),Z474,Z474⟩,⟨(R u6 Z1077 6),Z3873,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1581,Z2358⟩,⟨⟨(R u6 Z653 6),Z3264,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u121 Z1255 121),Z4069,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1733,(R Z2484 u108 108)⟩,⟨⟨Z814,Z3434,Z814,Z814⟩,⟨Z1389,Z4146,Z1389,Z1389⟩,Z1905,Z2633⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2796,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,Z3733,Z985,Z985⟩,Z1516,(R u107 (R Z2222 u105 105) 107)⟩,⟨⟨(R u44 Z531 44),(R u57 Z3106 57),(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u7 Z1118 7),Z4017,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1619,Z2378⟩,⟨⟨(R u7 Z694 7),Z3300,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1298,(R (R Z4086 u56 56) u120 120),Z1298,Z1298⟩,(R u107 Z1777 107),(R u121 Z2519 121)⟩,⟨⟨Z858,Z3505,Z858,Z858⟩,⟨Z1411,(R (R Z4162 u56 56) u120 120),Z1411,Z1411⟩,(R u70 Z1949 70),Z2657⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z2829 u56 56),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1003,Z3780,Z1003,Z1003⟩,Z1535,Z2289⟩,⟨⟨(R Z578 u108 108),(R Z3183 u58 58),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u71 Z1155 71),Z4034,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1639,Z2412⟩,⟨⟨(R u71 Z730 71),Z3325,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1346 u59 59),Z4104,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1831,(R Z2567 u58 58)⟩,⟨⟨(R Z894 u66 66),Z3548,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1427,(R u71 Z1993 71),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u57 Z2924 57),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1048,Z3825,Z1048,Z1048⟩,Z1561,Z2329⟩,⟨⟨Z625,(R Z3234 u59 59),Z625,Z625⟩,⟨(R (R Z1215 u72 72) u120 120),Z4051,(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,Z1699,(R u44 Z2440 44)⟩,⟨⟨Z778,Z3378,Z778,Z778⟩,⟨Z1373,Z4121,Z1373,Z1373⟩,Z1869,Z2594⟩,⟨⟨Z928,Z3593,Z928,Z928⟩,Z1468,(R (R Z2060 u72 72) u120 120),Z2725⟩⟩⟩,⟨⟨⟨⟨Z141,Z2760,Z141,Z141⟩,⟨Z966,Z3663,Z966,Z966⟩,Z1497,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨Z501,Z3052,Z501,Z501⟩,⟨(R u70 Z1091 70),Z3877,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1585,Z2362⟩,⟨⟨(R u70 Z667 70),Z3270,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u121 Z1261 121),(R (R Z4073 u56 56) u120 120),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1743 u66 66),Z2488⟩,⟨⟨(R u65 Z828 65),Z3446,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1393,Z4150,Z1393,Z1393⟩,(R u6 Z1915 6),Z2641⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z2802 u120 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z990,Z3742,Z990,Z990⟩,Z1520,(R u44 Z2237 44)⟩,⟨⟨Z555,(R u57 Z3116 57),Z555,Z555⟩,⟨(R u7 Z1126 7),Z4021,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1624,Z2382⟩,⟨⟨(R u7 Z701 7),Z3309,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1309,Z4090,Z1309,Z1309⟩,Z1784,(R u121 Z2528 121)⟩,⟨⟨(R Z868 u2 2),Z3510,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1415,Z4166,Z1415,Z1415⟩,Z1958,Z2667⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2844,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1025 u5 5),Z3787,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1540,Z2301⟩,⟨⟨Z596,Z3200,Z596,Z596⟩,⟨Z1164,Z4039,Z1164,Z1164⟩,(R u1 Z1650 1),Z2416⟩,⟨⟨Z745,Z3333,Z745,Z745⟩,⟨Z1351,Z4108,Z1351,Z1351⟩,Z1841,Z2573⟩,⟨⟨Z898,Z3564,Z898,Z898⟩,Z1450,(R u71 Z2000 71),Z2700⟩⟩,⟨⟨⟨Z453,(R u57 Z2928 57),Z453,Z453⟩,⟨(R Z1055 u69 69),Z3837,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1565,Z2333⟩,⟨⟨(R Z631 u69 69),Z3243,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u57 Z1225 57),Z4056,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1710,Z2459⟩,⟨⟨(R Z787 u72 72),Z3385,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1377,Z4134,Z1377,Z1377⟩,Z1880,(R Z2615 u59 59)⟩,⟨⟨Z935,Z3602,Z935,Z935⟩,(R Z1477 u125 125),(R u57 Z2072 57),Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2771,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z976,Z3689,Z976,Z976⟩,Z1505,(R u107 Z2213 107)⟩,⟨⟨(R u107 Z507 107),Z3087,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u70 Z1099 70),Z3881,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1596,Z2367⟩,⟨⟨(R u70 Z674 70),Z3277,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1275,Z4077,Z1275,Z1275⟩,Z1749,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z835 65),Z3479,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1403,(R (R Z4154 u56 56) u120 120),Z1403,Z1403⟩,Z1926,Z2645⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2806,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3759,Z995,Z995⟩,Z1526,(R u44 Z2241 44)⟩,⟨⟨Z561,(R u57 Z3123 57),Z561,Z561⟩,⟨(R u71 Z1139 71),Z4026,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1628,Z2390⟩,⟨⟨(R u71 Z714 71),(R Z3315 u120 120),(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1319 u122 122),Z4095,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1799,Z2537⟩,⟨⟨Z876,Z3519,Z876,Z876⟩,Z1419,(R u7 Z1973 7),Z2681⟩⟩,⟨⟨⟨(R Z417 u105 105),Z2849,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1032,Z3803,Z1032,Z1032⟩,Z1545,Z2311⟩,⟨⟨Z609,(R (R Z3207 u122 122) u125 125),Z609,Z609⟩,⟨(R (R Z1187 u8 8) u56 56),Z4043,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,(R u65 Z1673 65),(R u107 Z2421 107)⟩,⟨⟨Z758,Z3351,Z758,Z758⟩,⟨Z1356,Z4112,Z1356,Z1356⟩,(R Z1849 u108 108),Z2580⟩,⟨⟨Z907,Z3572,Z907,Z907⟩,Z1454,Z2005,Z2707⟩⟩,⟨⟨⟨Z460,(R u121 Z2943 121),Z460,Z460⟩,⟨(R u6 Z1063 6),Z3858,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1570,Z2341⟩,⟨⟨(R u6 Z638 6),Z3247,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u57 Z1232 57),Z4060,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1720,Z2469⟩,⟨⟨(R u1 Z795 1),Z3412,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1381,Z4138,Z1381,Z1381⟩,Z1886,(R Z2620 u59 59)⟩,⟨⟨(R Z945 u67 67),Z3615,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1481,(R Z2086 u43 43),Z2738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2748 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z3635,Z951,Z951⟩,Z1488,Z2126⟩,⟨⟨(R Z471 u66 66),(R u121 Z3029 121),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u6 Z1073 6),Z3864,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1576,Z2351⟩,⟨⟨(R u6 Z648 6),(R Z3260 u125 125),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u121 Z1249 121),Z4065,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1727,Z2477⟩,⟨⟨(R u1 Z806 1),Z3424,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1386,(R (R Z4143 u56 56) u120 120),Z1386,Z1386⟩,(R Z1900 u69 69),Z2627⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2786,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z981,Z3708,Z981,Z981⟩,Z1512,(R (R u107 (R Z2219 u105 105) 107) u108 108)⟩,⟨⟨(R Z521 u67 67),(R (R Z3102 u108 108) u122 122),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1110,Z3886,Z1110,Z1110⟩,Z1614,Z2374⟩,⟨⟨Z686,Z3294,Z686,Z686⟩,⟨(R Z1294 u58 58),Z4083,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1773,(R u57 Z2506 57)⟩,⟨⟨Z849,Z3498,Z849,Z849⟩,⟨Z1408,Z4159,Z1408,Z1408⟩,(R u70 Z1944 70),Z2651⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2821,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1000,Z3775,Z1000,Z1000⟩,Z1532,Z2280⟩,⟨⟨(R Z575 u108 108),(R Z3180 u58 58),(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u71 Z1150 71),Z4031,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1636,(R u107 Z2409 107)⟩,⟨⟨(R u71 Z726 71),Z3320,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1339,Z4100,Z1339,Z1339⟩,Z1826,(R Z2563 u58 58)⟩,⟨⟨Z886,Z3545,Z886,Z886⟩,Z1424,Z1979,Z2689⟩⟩,⟨⟨⟨Z437,(R Z2856 u120 120),Z437,Z437⟩,⟨Z1041,Z3818,Z1041,Z1041⟩,Z1552,(R Z2326 u125 125)⟩,⟨⟨Z618,Z3231,Z618,Z618⟩,⟨(R (R Z1212 u72 72) u120 120),Z4048,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,(R Z1687 u105 105),Z2432⟩,⟨⟨Z772,Z3373,Z772,Z772⟩,⟨Z1370,Z4118,Z1370,Z1370⟩,Z1858,(R Z2591 u122 122)⟩,⟨⟨(R Z924 u3 3),Z3579,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1462,Z2039,Z2722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z3645,Z958,Z958⟩,Z1493,(R Z2142 u58 58)⟩,⟨⟨Z477,(R u121 (R u107 Z3039 107) 121),Z477,Z477⟩,⟨Z1079,Z3874,Z1079,Z1079⟩,Z1582,Z2359⟩,⟨⟨Z656,Z3265,Z656,Z656⟩,⟨(R u121 Z1257 121),Z4070,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1736,Z2485⟩,⟨⟨(R u65 Z821 65),Z3441,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1390,Z4147,Z1390,Z1390⟩,(R u6 Z1909 6),Z2636⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2797,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z986,Z3735,Z986,Z986⟩,Z1517,(R u44 Z2234 44)⟩,⟨⟨(R u44 Z534 44),(R u57 Z3110 57),(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u7 Z1120 7),Z4018,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1620,Z2379⟩,⟨⟨(R u7 Z695 7),Z3302,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1301,Z4087,Z1301,Z1301⟩,Z1778,(R u121 Z2522 121)⟩,⟨⟨Z860,Z3506,Z860,Z860⟩,⟨Z1412,(R (R Z4163 u56 56) u120 120),Z1412,Z1412⟩,(R u70 Z1950 70),Z2661⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z2830 u56 56),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1004,Z3783,Z1004,Z1004⟩,Z1537,Z2297⟩,⟨⟨(R Z579 u108 108),(R Z3184 u58 58),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u71 Z1156 71),Z4035,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u1 Z1644 1),(R u107 Z2413 107)⟩,⟨⟨(R u71 Z732 71),Z3327,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1347 u59 59),Z4105,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1832,Z2568⟩,⟨⟨(R Z895 u66 66),Z3550,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1428,(R u71 Z1994 71),(R Z2696 u120 120)⟩⟩,⟨⟨⟨Z448,(R u57 Z2925 57),Z448,Z448⟩,⟨(R Z1051 u69 69),Z3830,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1562,Z2330⟩,⟨⟨(R Z627 u69 69),(R Z3236 u59 59),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1216,Z4052,Z1216,Z1216⟩,Z1701,(R u44 Z2442 44)⟩,⟨⟨Z781,Z3380,Z781,Z781⟩,⟨Z1374,Z4122,Z1374,Z1374⟩,(R Z1874 u5 5),Z2598⟩,⟨⟨Z929,Z3596,Z929,Z929⟩,Z1471,(R (R Z2061 u72 72) u120 120),Z2726⟩⟩⟩,⟨⟨⟨⟨Z161,Z2761,Z161,Z161⟩,⟨Z972,Z3670,Z972,Z972⟩,Z1499,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨Z503,(R (R Z3074 u58 58) u59 59),Z503,Z503⟩,⟨(R u70 Z1093 70),Z3878,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1586,Z2363⟩,⟨⟨(R u70 Z668 70),Z3271,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1263,Z4074,Z1263,Z1263⟩,(R Z1744 u66 66),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z830 65),Z3456,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1394,Z4151,Z1394,Z1394⟩,(R u6 Z1923 6),Z2642⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2803 u120 120),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z991,Z3746,Z991,Z991⟩,Z1522,(R u44 Z2238 44)⟩,⟨⟨Z556,(R u57 Z3117 57),Z556,Z556⟩,⟨(R u7 Z1127 7),Z4023,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1625,Z2384⟩,⟨⟨(R u7 Z703 7),(R Z3311 u120 120),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1312,Z4091,Z1312,Z1312⟩,(R u107 Z1786 107),(R u121 Z2529 121)⟩,⟨⟨Z872,Z3512,Z872,Z872⟩,⟨Z1416,Z4167,Z1416,Z1416⟩,(R u7 Z1962 7),Z2675⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2845,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1027 u5 5),Z3789,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1541,Z2302⟩,⟨⟨Z599,Z3204,Z599,Z599⟩,⟨Z1168,Z4040,Z1168,Z1168⟩,(R u1 Z1655 1),Z2418⟩,⟨⟨Z749,Z3335,Z749,Z749⟩,⟨Z1353,(R (R Z4109 u56 56) u120 120),Z1353,Z1353⟩,(R Z1846 u108 108),Z2574⟩,⟨⟨Z900,Z3566,Z900,Z900⟩,Z1451,(R u71 Z2002 71),Z2703⟩⟩,⟨⟨⟨Z454,(R (R (R u57 Z2929 57) u58 58) u59 59),Z454,Z454⟩,⟨(R Z1056 u69 69),Z3839,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1566,Z2335⟩,⟨⟨(R Z632 u69 69),Z3244,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u57 Z1226 57),Z4057,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1715 u2 2),Z2463⟩,⟨⟨(R Z789 u72 72),Z3386,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1378,Z4135,Z1378,Z1378⟩,Z1881,(R Z2616 u59 59)⟩,⟨⟨Z937,Z3610,Z937,Z937⟩,(R Z1478 u125 125),(R u57 Z2074 57),Z2732⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z2776 u56 56),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z977,Z3690,Z977,Z977⟩,Z1508,(R u107 Z2214 107)⟩,⟨⟨(R u107 Z510 107),Z3096,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u70 Z1100 70),Z3882,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1609,Z2368⟩,⟨⟨(R u70 Z676 70),Z3280,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1283,Z4078,Z1283,Z1283⟩,Z1752,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z837 65),Z3483,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1404,Z4155,Z1404,Z1404⟩,(R u70 Z1935 70),Z2646⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2817,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z996,Z3762,Z996,Z996⟩,Z1528,(R u44 Z2242 44)⟩,⟨⟨Z564,(R u57 Z3124 57),Z564,Z564⟩,⟨(R u71 Z1142 71),Z4027,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1629,Z2392⟩,⟨⟨(R u71 Z717 71),(R Z3316 u120 120),(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1320 u122 122),Z4096,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1803,Z2541⟩,⟨⟨Z878,Z3521,Z878,Z878⟩,Z1420,(R u7 Z1974 7),Z2682⟩⟩,⟨⟨⟨Z421,Z2850,Z421,Z421⟩,⟨Z1034,Z3806,Z1034,Z1034⟩,Z1546,Z2317⟩,⟨⟨Z610,(R (R Z3209 u122 122) u125 125),Z610,Z610⟩,⟨Z1190,(R (R Z4044 u56 56) u120 120),Z1190,Z1190⟩,(R u65 Z1676 65),Z2422⟩,⟨⟨(R Z760 u8 8),Z3352,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1360,Z4114,Z1360,Z1360⟩,(R Z1850 u108 108),Z2583⟩,⟨⟨Z913,Z3574,Z913,Z913⟩,Z1455,Z2011,Z2712⟩⟩,⟨⟨⟨Z463,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z463,Z463⟩,⟨(R u6 Z1065 6),Z3859,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1571,Z2343⟩,⟨⟨(R u6 Z641 6),Z3256,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u57 Z1234 57),Z4061,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1721,Z2470⟩,⟨⟨(R u1 Z798 1),Z3413,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1382,Z4139,Z1382,Z1382⟩,Z1889,Z2623⟩,⟨⟨(R Z947 u67 67),Z3616,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1482,Z2117,Z2739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2750 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z3639,Z952,Z952⟩,Z1490,(R u44 Z2128 44)⟩,⟨⟨(R Z472 u66 66),(R u121 Z3036 121),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u6 Z1074 6),Z3866,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1578,Z2356⟩,⟨⟨(R u6 Z650 6),(R Z3261 u125 125),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u121 Z1251 121),Z4066,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1730,(R Z2482 u108 108)⟩,⟨⟨(R u1 Z808 1),Z3425,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1387,Z4144,Z1387,Z1387⟩,(R Z1901 u69 69),Z2629⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2787,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z3710,Z982,Z982⟩,Z1513,(R (R u107 (R Z2220 u105 105) 107) u108 108)⟩,⟨⟨Z527,(R Z3103 u108 108),Z527,Z527⟩,⟨(R u7 Z1113 7),Z4015,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1616,Z2376⟩,⟨⟨(R u7 Z688 7),Z3296,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1295 u58 58),Z4084,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u107 Z1774 107),Z2511⟩,⟨⟨Z854,Z3500,Z854,Z854⟩,⟨Z1409,Z4160,Z1409,Z1409⟩,(R u70 Z1946 70),Z2655⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2823,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1001,Z3776,Z1001,Z1001⟩,Z1533,Z2283⟩,⟨⟨(R Z576 u108 108),(R Z3181 u58 58),(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u71 Z1152 71),Z4032,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1637,Z2410⟩,⟨⟨(R u71 Z727 71),Z3321,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1344 u59 59),Z4101,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1828,(R Z2565 u58 58)⟩,⟨⟨Z889,Z3546,Z889,Z889⟩,Z1425,(R u71 Z1988 71),Z2693⟩⟩,⟨⟨⟨Z440,(R Z2857 u120 120),Z440,Z440⟩,⟨Z1043,Z3823,Z1043,Z1043⟩,Z1553,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z619,(R Z3232 u59 59),Z619,Z619⟩,⟨(R (R Z1213 u72 72) u120 120),Z4049,(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,Z1693,Z2435⟩,⟨⟨Z775,Z3375,Z775,Z775⟩,⟨Z1371,(R (R Z4119 u56 56) u120 120),Z1371,Z1371⟩,Z1860,(R Z2592 u122 122)⟩,⟨⟨Z925,Z3589,Z925,Z925⟩,Z1465,Z2042,Z2723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z963,Z3651,Z963,Z963⟩,Z1494,Z2161⟩,⟨⟨Z480,(R u121 Z3040 121),Z480,Z480⟩,⟨(R u70 Z1086 70),Z3875,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1583,Z2360⟩,⟨⟨(R u70 Z661 70),Z3267,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u121 Z1258 121),Z4071,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1741 u66 66),(R Z2486 u108 108)⟩,⟨⟨(R u65 Z824 65),Z3443,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1391,Z4148,Z1391,Z1391⟩,(R u6 Z1912 6),Z2638⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2800 u120 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z987,Z3737,Z987,Z987⟩,Z1518,(R u44 Z2235 44)⟩,⟨⟨Z548,(R u57 Z3111 57),Z548,Z548⟩,⟨(R u7 Z1122 7),Z4019,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1622,Z2380⟩,⟨⟨(R u7 Z697 7),Z3303,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1303,Z4088,Z1303,Z1303⟩,(R u107 Z1780 107),(R u121 Z2523 121)⟩,⟨⟨Z863,Z3508,Z863,Z863⟩,⟨Z1413,(R (R Z4164 u56 56) u120 120),Z1413,Z1413⟩,(R u70 Z1951 70),Z2662⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z2831 u56 56),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1013,Z3784,Z1013,Z1013⟩,Z1538,Z2299⟩,⟨⟨Z580,Z3198,Z580,Z580⟩,⟨Z1158,Z4036,Z1158,Z1158⟩,(R u1 Z1647 1),(R u107 Z2414 107)⟩,⟨⟨Z735,Z3328,Z735,Z735⟩,⟨(R Z1348 u59 59),Z4106,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1835,Z2570⟩,⟨⟨(R Z896 u66 66),Z3560,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1430,(R u71 Z1997 71),(R Z2698 u120 120)⟩⟩,⟨⟨⟨Z450,(R u57 Z2926 57),Z450,Z450⟩,⟨(R Z1053 u69 69),Z3833,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1563,Z2331⟩,⟨⟨(R Z628 u69 69),(R Z3237 u59 59),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1220 57),Z4054,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1705,(R u44 Z2446 44)⟩,⟨⟨Z784,Z3382,Z784,Z784⟩,⟨Z1375,Z4132,Z1375,Z1375⟩,(R Z1875 u5 5),Z2601⟩,⟨⟨Z931,Z3598,Z931,Z931⟩,Z1475,(R (R Z2063 u72 72) u120 120),Z2727⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2762,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z973,Z3675,Z973,Z973⟩,Z1500,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u107 Z504 107),Z3083,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u70 Z1095 70),Z3879,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1587,Z2365⟩,⟨⟨(R u70 Z670 70),Z3274,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1269,Z4075,Z1269,Z1269⟩,(R Z1745 u66 66),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z832 65),Z3469,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1395,Z4152,Z1395,Z1395⟩,(R u6 Z1924 6),Z2643⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2804,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z3756,Z992,Z992⟩,Z1523,(R u44 Z2239 44)⟩,⟨⟨Z558,(R u57 Z3118 57),Z558,Z558⟩,⟨(R u7 Z1129 7),Z4024,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1626,Z2385⟩,⟨⟨(R u7 Z704 7),(R Z3312 u120 120),(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1317 u122 122),Z4093,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u107 Z1789 107),(R u121 Z2531 121)⟩,⟨⟨Z873,Z3515,Z873,Z873⟩,Z1417,(R u7 Z1967 7),Z2676⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2846,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1028 u5 5),Z3792,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1543,Z2304⟩,⟨⟨(R Z601 u5 5),(R (R Z3205 u122 122) u125 125),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1174,Z4041,Z1174,Z1174⟩,(R u1 Z1659 1),(R u107 Z2419 107)⟩,⟨⟨Z751,Z3339,Z751,Z751⟩,⟨Z1354,Z4110,Z1354,Z1354⟩,(R Z1847 u108 108),Z2577⟩,⟨⟨Z902,Z3568,Z902,Z902⟩,Z1452,(R u71 Z2003 71),Z2704⟩⟩,⟨⟨⟨Z457,(R u121 Z2936 121),Z457,Z457⟩,⟨Z1057,Z3841,Z1057,Z1057⟩,Z1567,Z2337⟩,⟨⟨Z633,Z3245,Z633,Z633⟩,⟨(R u57 Z1229 57),Z4058,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1716 u2 2),Z2464⟩,⟨⟨(R Z790 u72 72),Z3388,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1379,(R (R Z4136 u56 56) u120 120),Z1379,Z1379⟩,Z1883,(R Z2618 u59 59)⟩,⟨⟨Z939,Z3613,Z939,Z939⟩,(R Z1479 u125 125),(R u57 Z2081 57),Z2733⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z2777 u56 56),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z978,Z3697,Z978,Z978⟩,Z1509,(R u107 Z2215 107)⟩,⟨⟨(R u107 Z513 107),(R (R Z3099 u108 108) u122 122),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u70 Z1102 70),Z3883,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1610,Z2369⟩,⟨⟨(R u70 Z677 70),Z3283,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1291 u58 58),Z4079,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1758,(R u57 Z2502 57)⟩,⟨⟨Z840,Z3488,Z840,Z840⟩,⟨Z1405,Z4156,Z1405,Z1405⟩,(R u70 Z1938 70),Z2647⟩⟩,⟨⟨⟨Z368,Z2818,Z368,Z368⟩,⟨Z997,Z3763,Z997,Z997⟩,Z1529,(R u44 Z2243 44)⟩,⟨⟨Z565,Z3158,Z565,Z565⟩,⟨(R u71 Z1144 71),(R (R Z4028 u56 56) u120 120),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1631,Z2396⟩,⟨⟨(R u71 Z720 71),Z3317,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1321 u122 122),Z4097,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u44 Z1808 44),Z2542⟩,⟨⟨Z880,Z3522,Z880,Z880⟩,Z1421,(R u7 Z1976 7),Z2683⟩⟩,⟨⟨⟨Z424,(R Z2853 u120 120),Z424,Z424⟩,⟨Z1035,Z3811,Z1035,Z1035⟩,Z1547,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z612,(R Z3210 u122 122),Z612,Z612⟩,⟨Z1191,Z4045,Z1191,Z1191⟩,(R u65 Z1679 65),Z2424⟩,⟨⟨(R Z761 u8 8),Z3353,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1362,Z4115,Z1362,Z1362⟩,(R Z1851 u108 108),Z2586⟩,⟨⟨Z916,Z3575,Z916,Z916⟩,Z1456,Z2013,Z2713⟩⟩,⟨⟨⟨Z466,(R u121 Z3026 121),Z466,Z466⟩,⟨(R u6 Z1067 6),Z3860,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1572,Z2345⟩,⟨⟨(R u6 Z642 6),Z3257,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u57 Z1235 57),Z4062,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1722,Z2471⟩,⟨⟨(R u1 Z800 1),Z3415,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1383,Z4140,Z1383,Z1383⟩,Z1890,Z2624⟩,⟨⟨(R Z948 u67 67),Z3619,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1485,(R u44 Z2121 44),Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2751 u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z953,Z3641,Z953,Z953⟩,Z1491,(R u44 Z2130 44)⟩,⟨⟨(R Z473 u66 66),(R u121 (R u107 Z3037 107) 121),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u6 Z1076 6),Z3868,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1579,Z2357⟩,⟨⟨(R u6 Z651 6),(R Z3263 u125 125),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u121 Z1252 121),Z4068,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1731,(R Z2483 u108 108)⟩,⟨⟨(R u1 Z811 1),Z3427,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1388,Z4145,Z1388,Z1388⟩,(R Z1902 u69 69),Z2630⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2788,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z3725,Z984,Z984⟩,Z1514,(R (R u107 Z2221 107) u108 108)⟩,⟨⟨Z528,(R (R Z3104 u108 108) u122 122),Z528,Z528⟩,⟨(R u7 Z1116 7),Z4016,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1617,Z2377⟩,⟨⟨(R u7 Z691 7),Z3297,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1297,Z4085,Z1297,Z1297⟩,Z1775,(R u121 Z2516 121)⟩,⟨⟨Z856,Z3501,Z856,Z856⟩,⟨Z1410,Z4161,Z1410,Z1410⟩,(R u70 Z1947 70),Z2656⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2824,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1002,Z3778,Z1002,Z1002⟩,Z1534,Z2285⟩,⟨⟨(R Z577 u108 108),Z3182,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u71 Z1153 71),Z4033,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1638,Z2411⟩,⟨⟨(R u71 Z729 71),Z3323,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1345 u59 59),Z4102,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1829,(R Z2566 u58 58)⟩,⟨⟨(R Z892 u66 66),Z3547,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1426,(R u71 Z1991 71),(R Z2694 u120 120)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u57 Z2923 57),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1045,Z3824,Z1045,Z1045⟩,Z1555,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z622,(R Z3233 u59 59),Z622,Z622⟩,⟨(R (R Z1214 u72 72) u120 120),Z4050,(R (R Z1214 u72 72) u120 120),(R (R Z1214 u72 72) u120 120)⟩,Z1696,(R u44 Z2436 44)⟩,⟨⟨Z777,Z3376,Z777,Z777⟩,⟨Z1372,Z4120,Z1372,Z1372⟩,Z1866,(R Z2593 u122 122)⟩,⟨⟨Z926,Z3591,Z926,Z926⟩,Z1466,Z2048,Z2724⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2759,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z964,Z3661,Z964,Z964⟩,Z1496,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u121 (R u107 Z3041 107) 121),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u70 Z1089 70),Z3876,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1584,Z2361⟩,⟨⟨(R u70 Z664 70),Z3268,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u121 Z1260 121),Z4072,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1742 u66 66),(R Z2487 u108 108)⟩,⟨⟨(R u65 Z826 65),Z3445,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1392,(R (R Z4149 u56 56) u120 120),Z1392,Z1392⟩,(R u6 Z1914 6),Z2639⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2801 u120 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z989,Z3739,Z989,Z989⟩,Z1519,(R u44 Z2236 44)⟩,⟨⟨Z554,(R u57 Z3112 57),Z554,Z554⟩,⟨(R u7 Z1124 7),Z4020,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1623,Z2381⟩,⟨⟨(R u7 Z700 7),Z3306,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1307,Z4089,Z1307,Z1307⟩,(R u107 Z1783 107),(R u121 Z2525 121)⟩,⟨⟨(R Z866 u2 2),Z3509,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1414,Z4165,Z1414,Z1414⟩,Z1952,Z2663⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2843,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1022,Z3786,Z1022,Z1022⟩,Z1539,Z2300⟩,⟨⟨Z590,Z3199,Z590,Z590⟩,⟨Z1163,Z4037,Z1163,Z1163⟩,(R u1 Z1649 1),(R u107 Z2415 107)⟩,⟨⟨Z739,Z3331,Z739,Z739⟩,⟨Z1349,Z4107,Z1349,Z1349⟩,Z1837,Z2571⟩,⟨⟨(R Z897 u66 66),Z3563,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1431,(R u71 Z1999 71),(R Z2699 u120 120)⟩⟩,⟨⟨⟨Z451,(R u57 Z2927 57),Z451,Z451⟩,⟨(R Z1054 u69 69),Z3835,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1564,Z2332⟩,⟨⟨(R Z630 u69 69),Z3242,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u57 Z1223 57),Z4055,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1707,(R u44 Z2448 44)⟩,⟨⟨(R Z786 u72 72),Z3384,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1376,Z4133,Z1376,Z1376⟩,Z1879,Z2607⟩,⟨⟨Z933,Z3599,Z933,Z933⟩,(R Z1476 u125 125),(R u57 Z2070 57),Z2729⟩⟩⟩,⟨⟨⟨⟨Z187,Z2770,Z187,Z187⟩,⟨Z975,Z3686,Z975,Z975⟩,Z1502,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨Z506,Z3085,Z506,Z506⟩,⟨(R u70 Z1097 70),Z3880,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1589,Z2366⟩,⟨⟨(R u70 Z673 70),Z3276,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1274,Z4076,Z1274,Z1274⟩,Z1746,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z834 65),Z3470,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1402,Z4153,Z1402,Z1402⟩,(R u6 Z1925 6),Z2644⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z2805 u120 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z993,Z3757,Z993,Z993⟩,Z1525,(R u44 Z2240 44)⟩,⟨⟨Z559,(R u57 Z3122 57),Z559,Z559⟩,⟨(R u7 Z1130 7),Z4025,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1627,Z2386⟩,⟨⟨(R u7 Z706 7),(R Z3314 u120 120),(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1318 u122 122),Z4094,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1795 u67 67),(R u121 Z2532 121)⟩,⟨⟨Z875,Z3517,Z875,Z875⟩,Z1418,(R u7 Z1968 7),Z2677⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2847,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1031,Z3801,Z1031,Z1031⟩,Z1544,Z2306⟩,⟨⟨(R Z602 u5 5),(R (R Z3206 u122 122) u125 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1186 u8 8) u56 56),Z4042,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,(R u65 Z1670 65),(R u107 Z2420 107)⟩,⟨⟨Z755,Z3341,Z755,Z755⟩,⟨Z1355,Z4111,Z1355,Z1355⟩,Z1848,Z2579⟩,⟨⟨Z905,Z3570,Z905,Z905⟩,Z1453,(R u71 Z2004 71),Z2706⟩⟩,⟨⟨⟨Z459,(R u121 Z2938 121),Z459,Z459⟩,⟨(R u6 Z1060 6),Z3854,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1569,Z2339⟩,⟨⟨(R u6 Z635 6),Z3246,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u57 Z1231 57),(R (R Z4059 u56 56) u120 120),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1717 u2 2),Z2465⟩,⟨⟨Z792,Z3390,Z792,Z792⟩,⟨Z1380,Z4137,Z1380,Z1380⟩,Z1884,(R Z2619 u59 59)⟩,⟨⟨Z942,Z3614,Z942,Z942⟩,(R Z1480 u125 125),(R u57 Z2083 57),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2784,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z3701,Z979,Z979⟩,Z1510,(R (R u107 (R Z2217 u105 105) 107) u108 108)⟩,⟨⟨(R u107 Z516 107),(R Z3100 u122 122),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u70 Z1103 70),Z3884,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1612,Z2371⟩,⟨⟨(R u70 Z679 70),Z3291,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1292 u58 58),Z4081,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R Z1768 u3 3) u43 43),(R u57 Z2503 57)⟩,⟨⟨Z845,Z3491,Z845,Z845⟩,⟨Z1406,Z4157,Z1406,Z1406⟩,(R u70 Z1940 70),Z2649⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2819,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z998,Z3773,Z998,Z998⟩,Z1530,(R u44 (R Z2248 u43 43) 44)⟩,⟨⟨Z567,Z3178,Z567,Z567⟩,⟨(R u71 Z1146 71),Z4029,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1634,Z2398⟩,⟨⟨(R u71 Z721 71),Z3318,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1322,(R (R Z4098 u56 56) u120 120),Z1322,Z1322⟩,(R u44 Z1814 44),Z2548⟩,⟨⟨Z882,Z3524,Z882,Z882⟩,Z1422,(R u7 Z1977 7),Z2687⟩⟩,⟨⟨⟨Z431,(R Z2854 u120 120),Z431,Z431⟩,⟨Z1037,Z3816,Z1037,Z1037⟩,Z1549,(R Z2324 u105 105)⟩,⟨⟨Z613,Z3211,Z613,Z613⟩,⟨Z1194,Z4046,Z1194,Z1194⟩,(R u65 Z1682 65),(R u107 Z2425 107)⟩,⟨⟨Z768,Z3357,Z768,Z768⟩,⟨Z1365,Z4116,Z1365,Z1365⟩,Z1852,(R Z2588 u122 122)⟩,⟨⟨(R Z919 u3 3),Z3577,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1457,(R (R Z2034 u8 8) u56 56),Z2719⟩⟩,⟨⟨⟨(R Z468 u66 66),(R u121 Z3027 121),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1069 6),Z3861,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1573,Z2346⟩,⟨⟨(R u6 Z644 6),(R Z3258 u125 125),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1237,Z4063,Z1237,Z1237⟩,Z1724,Z2475⟩,⟨⟨(R u1 Z802 1),Z3417,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1384,Z4141,Z1384,Z1384⟩,Z1892,Z2625⟩,⟨⟨(R Z949 u67 67),Z3620,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1486,Z2122,Z2745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
