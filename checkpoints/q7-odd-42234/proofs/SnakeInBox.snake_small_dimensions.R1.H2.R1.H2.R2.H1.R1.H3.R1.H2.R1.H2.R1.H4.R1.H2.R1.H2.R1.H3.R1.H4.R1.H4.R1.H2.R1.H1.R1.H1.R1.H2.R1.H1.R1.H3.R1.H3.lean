import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (lf 1342097980676988962) (lf 99135754527523827993837576) (lf 68727060930661)) (node (node (lf 1695879) (lf 10201653272) (lf 1695879) (lf 1695879)) (lf 3959840787) (lf 14027432137) (lf 7986798679)) (node (node (lf 118209782161559) (lf 10201022488) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297241) (lf 14564384921) (lf 3326223)) (node (node (lf 8191210140627843104918) (lf 117660629778496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 869299194305052832) (lf 13134568226422340206628) (lf 3408193))) (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 13758980291) (lf 69826572574823)) (node (node (lf 1812111379) (lf 737287) (lf 1812111379) (lf 1812111379)) (lf 103366442524836) (lf 46734814781461) (lf 8389501021)) (node (node (lf 84628054252200188107210760) (lf 13422362664) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1548349) (lf 12765561280206010400794) (lf 3244315)) (node (node (lf 6644129827) (lf 13422805064) (lf 6644129827) (lf 6644129827)) (lf 55531042021443) (lf 108203214782563847118798918) (lf 3178833))) (node (node (node (lf 1237127) (lf 12080685108) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 14832771277) (lf 7584211025)) (node (node (lf 46732801187861) (lf 327697) (lf 46732801187861) (lf 46732801187861)) (lf 101717107859607) (lf 52232641470487) (lf 8389599297)) (node (node (lf 87421711769747) (lf 12080332852) (lf 87421711769747) (lf 87421711769747)) (lf 105565801316508) (lf 52232909938767) (lf 3506473)) (node (node (lf 125905692565667) (lf 15301640282) (lf 125905692565667) (lf 125905692565667)) (lf 8412670172895966150788) (lf 66527500755045) (lf 3359067))) (node (node (node (lf 1679505) (lf 15301910628) (lf 1679505) (lf 1679505)) (lf 62126769446953) (lf 14027448523) (lf 1085498367650955440)) (node (node (lf 7822230220957885309060) (lf 1187930) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524279136281) (lf 48934106603593) (lf 3482023)) (node (node (lf 14832607389) (lf 136351656640566) (lf 14832607389) (lf 14832607389)) (lf 105565935485086) (lf 999920078052524192) (lf 3522869)) (node (node (lf 127005338427555) (lf 16107143280) (lf 127005338427555) (lf 127005338427555)) (lf 118211393167559) (lf 66527500509225) (lf 3424615)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (lf 11745452195) (lf 128106595147973) (lf 68726792429645)) (node (node (lf 927837191354318982) (lf 12080701492) (lf 927837191354318982) (lf 927837191354318982)) (lf 29140480991253) (lf 5839167571) (lf 8121147497)) (node (node (lf 118209782210711) (lf 117657945423896) (lf 118209782210711) (lf 118209782210711)) (lf 136902151184537) (lf 14564368585) (lf 3277077)) (node (node (lf 10805829785) (lf 131954281152576) (lf 10805829785) (lf 10805829785)) (lf 5033730115) (lf 130307766132901) (lf 3260743))) (node (node (node (lf 303109) (lf 57349) (lf 303109) (lf 303109)) (lf 15906349229) (lf 5436448843) (lf 69826438291503)) (node (node (lf 5570256915) (lf 15435874311) (lf 5570256915) (lf 5570256915)) (lf 846777897163456660) (lf 12544200349672429731860) (lf 1711436585126035516)) (node (node (lf 6789122479188201341064) (lf 15301640232) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064504349) (lf 68725718605909) (lf 3244321)) (node (node (lf 93469629776035) (lf 126458065109076) (lf 93469629776035) (lf 93469629776035)) (lf 55531042086981) (lf 108203214782563297027211302) (lf 3375445))) (node (node (node (lf 79791760533807327459983364) (lf 1089594) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040468655) (lf 15906611405) (lf 7583965233)) (node (node (lf 99516071190675) (lf 12214255633) (lf 99516071190675) (lf 99516071190675)) (lf 101167352037526) (lf 103367511405016791359471638) (lf 3187075)) (node (node (lf 4093878299) (lf 136351522422836) (lf 4093878299) (lf 4093878299)) (lf 69823350956091) (lf 69825364451359) (lf 3244331)) (node (node (lf 1026915284114751620) (lf 1015898) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 56629748359235) (lf 62129454243913) (lf 3277149))) (node (node (node (lf 918828892453732484) (lf 16107217008) (lf 918828892453732484) (lf 918828892453732484)) (lf 132504104607917) (lf 13893198023) (lf 974899)) (node (node (lf 30238650343447) (lf 15436226662) (lf 30238650343447) (lf 30238650343447)) (lf 31339638497305) (lf 48934106505241) (lf 3178761)) (node (node (lf 6375612447) (lf 13422362682) (lf 6375612447) (lf 6375612447)) (lf 35738356162593) (lf 120960776274080) (lf 3473719)) (node (node (lf 1035923583015338118) (lf 1032316) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 127007486173379) (lf 136905372803303) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (lf 3020251173) (lf 7969930299079227113608) (lf 16175177957)) (node (node (lf 401425) (lf 12885426183) (lf 401425) (lf 401425)) (lf 11363464596172608782372) (lf 6107619411) (lf 13872496543862660726840)) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (lf 1116998273120764056) (lf 136903762026649) (lf 3277079)) (node (node (lf 12953329821) (lf 116561655005256) (lf 12953329821) (lf 12953329821)) (lf 6644392003) (lf 129757943210148) (lf 3457353))) (node (node (node (lf 1351813) (lf 1187845) (lf 1351813) (lf 1351813)) (lf 3288719399) (lf 7315529805) (lf 16175194319)) (node (node (lf 1220629) (lf 16643981319) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 119311307415701) (lf 14093884494345342271550)) (node (node (lf 7969822190145161576584) (lf 1015848) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723839311925) (lf 68725718556749) (lf 3162407)) (node (node (lf 55528894275619) (lf 14228111444) (lf 55528894275619) (lf 55528894275619)) (lf 125907840311491) (lf 131407143297191) (lf 3490133))) (node (node (node (lf 237585) (lf 13422862408) (lf 237585) (lf 237585)) (lf 12819226791) (lf 5436465223) (lf 132507192074417)) (node (node (lf 99516339658901) (lf 12886089792) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558581) (lf 119311441649815) (lf 3252619)) (node (node (lf 4093878293) (lf 105565330604086) (lf 4093878293) (lf 4093878293)) (lf 69823216705591) (lf 14967038159) (lf 3211569)) (node (node (lf 30239321546787) (lf 136354743648356) (lf 30239321546787) (lf 30239321546787)) (lf 56630687883331) (lf 57731273269289) (lf 3375461))) (node (node (node (lf 385055) (lf 1089660) (lf 385055) (lf 385055)) (lf 3691421747) (lf 16040845519) (lf 1666396739890462770)) (node (node (lf 47832447049751) (lf 16644186232) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023593) (lf 66526426865689) (lf 3244301)) (node (node (lf 10805829783) (lf 15301640250) (lf 10805829783) (lf 10805829783)) (lf 96716463925156082222497824) (lf 6913024067) (lf 3359035)) (node (lf 89462576903014139050622984) (lf 8486430125394151096454) (lf 132506789388489) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 8560262142083443753096) (lf 15906676909)) (node (node (lf 1450129) (lf 14227767303) (lf 1450129) (lf 1450129)) (lf 11363464596172608667668) (lf 6107586579) (lf 16711876792)) (node (node (lf 48929945346057) (lf 12080021544) (lf 48929945346057) (lf 48929945346057)) (lf 32439015923739) (lf 136903761928345) (lf 3490073)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (lf 111063963566275) (lf 1892455) (lf 3195211))) (node (node (node (lf 188423) (lf 10201636888) (lf 188423) (lf 188423)) (lf 4228243499) (lf 14027432139) (lf 16040911055)) (node (node (lf 46732801122323) (lf 1032199) (lf 46732801122323) (lf 46732801122323)) (lf 93696104703966975552176150) (lf 118761551593620) (lf 8523817073)) (node (node (lf 50031738740763) (lf 105565196386356) (lf 50031738740763) (lf 50031738740763)) (lf 95509714830349899919622172) (lf 14832804045) (lf 3375401)) (node (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (lf 125908377215173) (lf 127558852591782) (lf 3424599))) (node (node (node (lf 368645) (lf 14362386518) (lf 368645) (lf 368645)) (lf 1450033) (lf 6375989319) (lf 1085498367919587536)) (node (node (lf 6641530511650192507012) (lf 14228267092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953558569) (lf 118761685827734) (lf 3326211)) (node (node (lf 12684894365) (lf 12214550582) (lf 12684894365) (lf 12684894365)) (lf 96114251527134608856825886) (lf 14967087313) (lf 3391797)) (node (node (lf 56628540153895) (lf 136354877866086) (lf 56628540153895) (lf 56628540153895)) (lf 98531217821735768159698950) (lf 66527500738601) (lf 3506533))) (node (node (node (lf 1302673) (lf 1187847) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 12396716465226540220432) (lf 8121147447)) (node (node (lf 100615582834835) (lf 1187966) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974297) (lf 136903762043093) (lf 3162383)) (node (node (lf 14966579355) (lf 1015866) (lf 14966579355) (lf 14966579355)) (lf 106115557171361) (lf 59930162520101) (lf 3195197)) (node (lf 89464347826477860678582280) (lf 48933166964745) (lf 1117020816129425608) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3539315) (lf 286725) (lf 286725)) (lf 96218878664867) (lf 99135754527527676485877768) (lf 62129722662989)) (node (node (lf 1433759) (lf 327687) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 16174948557) (lf 7986798647)) (node (node (lf 100615985488019) (lf 105563317338136) (lf 100615985488019) (lf 100615985488019)) (lf 106115288703129) (lf 136903762043081) (lf 3490067)) (node (node (lf 1318945) (lf 12885639232) (lf 1318945) (lf 1318945)) (lf 869299194036617376) (lf 13134550210374361710628) (lf 3547567))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 13893198019) (lf 62129856897103)) (node (node (lf 3422724115) (lf 1106010) (lf 3422724115) (lf 3422724115)) (lf 103366442524820) (lf 48933972254741) (lf 8389500989)) (node (node (lf 84628054252200188107194376) (lf 14227767336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738222026805) (lf 12765570287405265141786) (lf 3277083)) (node (node (lf 11208532131) (lf 117661971955796) (lf 11208532131) (lf 11208532131)) (lf 46734412161093) (lf 108203214782563847118798886) (lf 3211601))) (node (node (node (lf 1368199) (lf 12214255621) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 15906513101) (lf 7584210993)) (node (node (lf 83417800140907063963435012) (lf 1187880) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015642742935) (lf 47834326425623) (lf 8389533761)) (node (node (lf 10604478619) (lf 125356405981236) (lf 10604478619) (lf 10604478619)) (lf 103915929829532) (lf 69825364451415) (lf 3522857)) (node (node (lf 125906229436579) (lf 15435874394) (lf 125906229436579) (lf 125906229436579)) (lf 8412670172896167501956) (lf 57731273498697) (lf 3391835))) (node (node (node (lf 1417373) (lf 15435874309) (lf 1417373) (lf 1417373)) (lf 91882494649641645491191824) (lf 14027448519) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 15301640209) (lf 1237015) (lf 1237015)) (lf 35737953542185) (lf 66526426882133) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 12214829110) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015575691422) (lf 122060556402848) (lf 3359031)) (node (node (lf 127005875298467) (lf 16107159664) (lf 127005875298467) (lf 127005875298467)) (lf 127007486189767) (lf 132506789404901) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (lf 95669055742114) (lf 128107132035269) (lf 68726792429613)) (node (node (lf 1187857) (lf 12214255623) (lf 1187857) (lf 1187857)) (lf 31339638464533) (lf 6107603027) (lf 8121147481)) (node (node (lf 6715326495144419672198) (lf 10201284632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 864792845495992472) (lf 16711885013) (lf 3162391)) (node (node (lf 12953329823) (lf 136352327729216) (lf 12953329823) (lf 12953329823)) (lf 5570601027) (lf 128108474179749) (lf 3342663))) (node (node (node (lf 565253) (lf 1105925) (lf 565253) (lf 565253)) (lf 8707709976289488486564) (lf 7315497035) (lf 13503521126143398363182)) (node (node (lf 82814444134824463330082835) (lf 15436144742) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499191) (lf 12544182333624451366932) (lf 8523735135)) (node (node (lf 7969714099905612644488) (lf 15435874344) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860085) (lf 51133398294557) (lf 3178789)) (node (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (lf 112713432342723) (lf 131407277777095) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 12885426181) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745452199) (lf 8707854109071898132676) (lf 111225344864161882050265136)) (node (node (lf 117108257235091) (lf 12215001142) (lf 117108257235091) (lf 117108257235091)) (lf 855785096552431766) (lf 103367511432038939215052822) (lf 3195139)) (node (node (lf 2214830101) (lf 12080611380) (lf 2214830101) (lf 2214830101)) (lf 69823350956087) (lf 69825364418639) (lf 3260715)) (node (node (lf 1026919682161262724) (lf 1032282) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 47834058006599) (lf 62129454243881) (lf 3277151))) (node (node (node (lf 253969) (lf 16643981317) (lf 253969) (lf 253969)) (lf 864788446912544912) (lf 14966972619) (lf 811091)) (node (node (lf 47830836387863) (lf 16107044881) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119913) (lf 66526426882073) (lf 3211529)) (node (node (lf 2080595991) (lf 14227767354) (lf 2080595991) (lf 2080595991)) (lf 4362592289) (lf 6913040483) (lf 3506487)) (node (lf 8486322024707295297670) (lf 127008023044291) (lf 132506789404873) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 7315234859) (lf 8560226109437932765320) (lf 16175177933)) (node (node (lf 663569) (lf 12886007872) (lf 663569) (lf 663569)) (lf 11363464596172608782356) (lf 5839151171) (lf 136904835801273)) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (lf 34638710399003) (lf 16711885001) (lf 3375385)) (node (node (lf 12953329817) (lf 117661166649416) (lf 12953329817) (lf 12953329817)) (lf 13356277955) (lf 127558718357668) (lf 3490121))) (node (node (node (lf 1613957) (lf 1089553) (lf 1613957) (lf 1613957)) (lf 4228259887) (lf 6241755205) (lf 16175194287)) (node (node (lf 29138736029715) (lf 16644104312) (lf 29138736029715) (lf 29138736029715)) (lf 65424633159703) (lf 121510330671253) (lf 8523849849)) (node (node (lf 7969822190145161560200) (lf 1032232) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570810925) (lf 68725718556701) (lf 3211559)) (node (node (lf 29140078370853) (lf 14362034262) (lf 29140078370853) (lf 29140078370853)) (lf 125908377182403) (lf 130857454854342) (lf 3539285))) (node (node (node (lf 368657) (lf 14227767301) (lf 368657) (lf 368657)) (lf 16040452263) (lf 7449747535) (lf 132507057856721)) (node (node (lf 117108525703317) (lf 13422362641) (lf 117108525703317) (lf 117108525703317)) (lf 31339772813353) (lf 122609976533143) (lf 3260675)) (node (node (lf 6241361941) (lf 109963377180726) (lf 6241361941) (lf 6241361941)) (lf 69823216705583) (lf 14967038111) (lf 3244337)) (node (node (lf 56627600613411) (lf 15301836900) (lf 56627600613411) (lf 56627600613411)) (lf 56630687948871) (lf 62129454227529) (lf 3391845))) (node (node (node (lf 647199) (lf 1032197) (lf 647199) (lf 647199)) (lf 3959857203) (lf 8781650092566125297862) (lf 8523817079)) (node (node (lf 84022336846697872777953286) (lf 1015825) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279021593) (lf 66526426767385) (lf 3260685)) (node (node (lf 12819112095) (lf 15435874362) (lf 12819112095) (lf 12819112095)) (lf 106115691421873) (lf 6913024035) (lf 3391803)) (node (lf 89464347826477860678582308) (lf 8486466157489704943750) (lf 136904835899593) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 1663051) (lf 132507057823949)) (node (node (lf 1712273) (lf 14228185172) (lf 1712273) (lf 1712273)) (lf 103916265447589) (lf 1744981) (lf 136904768684216)) (node (node (lf 48932092846103) (lf 12214255656) (lf 48932092846103) (lf 48932092846103)) (lf 11584834534455804051498) (lf 9150562459341049888920) (lf 3522841)) (node (node (lf 2885984291) (lf 131954818023496) (lf 2885984291) (lf 2885984291)) (lf 1613893) (lf 57731273482279) (lf 3244363))) (node (node (node (lf 319495) (lf 327685) (lf 319495) (lf 319495)) (lf 7449468971) (lf 13758980293) (lf 16040911023)) (node (node (lf 29139004497941) (lf 1106046) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730989123407757334) (lf 120960574849172) (lf 8523817025)) (node (node (lf 50031738707987) (lf 109963242962996) (lf 50031738707987) (lf 50031738707987)) (lf 106115557138605) (lf 14832803997) (lf 3408169)) (node (node (lf 88253503491431971867082756) (lf 136353804124246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125908377247941) (lf 130857387475110) (lf 3473751))) (node (node (node (lf 368669) (lf 737285) (lf 368669) (lf 368669)) (lf 35737416622121) (lf 7449731143) (lf 1085498367919587504)) (node (node (lf 7822122132367603810436) (lf 14362001425) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953558553) (lf 999917878962077846) (lf 3350935)) (node (node (lf 14832378013) (lf 125356540198966) (lf 14832378013) (lf 14832378013)) (lf 96114251527134608588390430) (lf 14966988961) (lf 3424565)) (node (node (lf 56628540137507) (lf 15436054630) (lf 56628540137507) (lf 56628540137507)) (lf 113812943986883) (lf 57731139051561) (lf 3539301))) (node (node (node (lf 1695889) (lf 1105937) (lf 1695889) (lf 1695889)) (lf 3691405347) (lf 132505178595533) (lf 8523800679)) (node (node (lf 118207768879251) (lf 10200875032) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297269) (lf 119311441764505) (lf 3211535)) (node (node (lf 12819095703) (lf 1032250) (lf 12819095703) (lf 12819095703)) (lf 106115288670369) (lf 57731139018789) (lf 3244351)) (node (lf 89464347826477860678565896) (lf 48933166948361) (lf 1117024664621449416) (lf 3391859))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (lf 11745468587) (lf 99135754527527676485861384) (lf 62129722662957)) (node (node (lf 1695903) (lf 1105960) (lf 1695903) (lf 1695903)) (lf 31339638579237) (lf 16174948553) (lf 7986667575)) (node (node (lf 118208171532435) (lf 109961363914776) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184565) (lf 119311441666201) (lf 3178773)) (node (node (lf 35736342732825) (lf 125357211287616) (lf 35736342732825) (lf 35736342732825)) (lf 869298094524989600) (lf 13134568224772871192612) (lf 3211591))) (node (node (node (lf 73733) (lf 3441023) (lf 73733) (lf 73733)) (lf 12684992677) (lf 113263389532354) (lf 62129856897071)) (node (node (lf 1812127763) (lf 15301640199) (lf 1812127763) (lf 1812127763)) (lf 101167217803412) (lf 51132995510293) (lf 8389369917)) (node (node (lf 84122774184073) (lf 14362001448) (lf 84122774184073) (lf 84122774184073)) (lf 68723839311931) (lf 1810525) (lf 3178785)) (node (node (lf 11476967587) (lf 14227816532) (lf 11476967587) (lf 11476967587)) (lf 55530505183301) (lf 108203214755541699262988326) (lf 3244369))) (node (node (node (lf 1630343) (lf 12214902838) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 14832738501) (lf 7584194641)) (node (node (lf 83418980732527781374738436) (lf 12080021521) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 104465954168998) (lf 103367511432038939215151174) (lf 8121098305)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 52232909938719) (lf 3162411)) (node (node (lf 125906229502117) (lf 16107044954) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 57731273498665) (lf 3440987))) (node (node (node (lf 1679517) (lf 15436128358) (lf 1679517) (lf 1679517)) (lf 106114751783085) (lf 14966989007) (lf 974947)) (node (node (lf 30238247673875) (lf 15302008932) (lf 30238247673875) (lf 30238247673875)) (lf 35737953542169) (lf 48934106603545) (lf 3547567)) (node (node (lf 1302559) (lf 12214845494) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 122060556337312) (lf 3408183)) (node (node (lf 127005875364007) (lf 16644014200) (lf 127005875364007) (lf 127005875364007)) (lf 127008023060679) (lf 136904835916005) (lf 3506535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 128107668906181) (lf 13429734148748914294828)) (node (node (lf 139273) (lf 12214919222) (lf 139273) (lf 139273)) (lf 33538661720085) (lf 5704933443) (lf 8121147449)) (node (node (lf 7895918115861830975622) (lf 125354526933016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1116994424628740248) (lf 14564368537) (lf 3211543)) (node (node (lf 106113677893785) (lf 12885917760) (lf 106113677893785) (lf 106113677893785)) (lf 6644342851) (lf 130307497435301) (lf 3375433))) (node (node (node (lf 1122437) (lf 1089543) (lf 1122437) (lf 1122437)) (lf 1433647) (lf 5436448837) (lf 13503584177088541343790)) (node (node (lf 10134659219) (lf 16107044871) (lf 10134659219) (lf 10134659219)) (lf 31339772698647) (lf 12544200348022960848916) (lf 8523735103)) (node (node (lf 7969822190145161576596) (lf 16107044904) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860077) (lf 68725718605901) (lf 3227941)) (node (node (lf 29139809902627) (lf 136353669906516) (lf 29139809902627) (lf 29139809902627)) (lf 117111478853827) (lf 131407277777063) (lf 3424597))) (node (node (node (lf 684626317392527492) (lf 12885991488) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819226795) (lf 1695823) (lf 132507192107217)) (node (node (lf 99516339626131) (lf 475153) (lf 99516339626131) (lf 99516339626131)) (lf 104465886920854) (lf 103367511432038389123694614) (lf 3219847)) (node (node (lf 4093911069) (lf 12080627764) (lf 4093911069) (lf 4093911069)) (lf 34638576148527) (lf 69825364418591) (lf 3309867)) (node (node (lf 1026919682631049348) (lf 126459138850916) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 56630151028807) (lf 66527500755017) (lf 3318163))) (node (node (node (lf 385041) (lf 16644087928) (lf 385041) (lf 385041)) (lf 1080961229026328720) (lf 14966972615) (lf 811059)) (node (node (lf 47832447000599) (lf 16107315312) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119897) (lf 66526426865737) (lf 3178765)) (node (node (lf 4228112407) (lf 14362001466) (lf 4228112407) (lf 4228112407)) (lf 35738221944865) (lf 6778806339) (lf 3522871)) (node (lf 31338833174565) (lf 127008023109831) (lf 136904835915977) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 8560262138234951729288) (lf 16175177901)) (node (node (lf 1187977) (lf 13422362631) (lf 1187977) (lf 1187977)) (lf 11363446580124630417428) (lf 5839151123) (lf 16712007896)) (node (node (lf 31338296188951) (lf 10201563160) (lf 31338296188951) (lf 31338296188951)) (lf 33539064487963) (lf 14564270233) (lf 3408153)) (node (node (lf 7084274890716363292816) (lf 13422510152) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 13624713411) (lf 129757741613220) (lf 3539273))) (node (node (node (lf 1105927) (lf 1187973) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 7315497029) (lf 132507192058063)) (node (node (lf 46730922074131) (lf 1015815) (lf 46730922074131) (lf 46730922074131)) (lf 93696104730989123407855654) (lf 120960776315076) (lf 8523849841)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 12839352759550854397980) (lf 3227943)) (node (node (lf 55528357437477) (lf 125358687682646) (lf 55528357437477) (lf 55528357437477)) (lf 117111747322053) (lf 130857454854310) (lf 3359063))) (node (node (node (lf 630801) (lf 14228168788) (lf 630801) (lf 630801)) (lf 16040583343) (lf 5302214727) (lf 132507057856689)) (node (node (lf 117110136316053) (lf 13422960712) (lf 117110136316053) (lf 117110136316053)) (lf 31339772813337) (lf 122060287959238) (lf 3285391)) (node (node (lf 6241624093) (lf 116560447045686) (lf 6241624093) (lf 6241624093)) (lf 69823216705567) (lf 122609909481630) (lf 3309873)) (node (node (lf 30239724216359) (lf 15301853284) (lf 30239724216359) (lf 30239724216359)) (lf 98530627489893313900199942) (lf 62129454227497) (lf 3424613))) (node (node (node (lf 647215) (lf 1089662) (lf 647215) (lf 647215)) (lf 3557187619) (lf 1712209) (lf 8121147495)) (node (node (lf 84023517438318590189256710) (lf 1187964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94300641436780481776779288) (lf 14564384981) (lf 3293453)) (node (node (lf 14966595743) (lf 16107044922) (lf 14966595743) (lf 14966595743)) (lf 106115691389089) (lf 1876069) (lf 3440955)) (node (lf 89464347790445215167578120) (lf 1646665) (lf 136905372803273) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 1486230763086635074) (lf 132507057823917)) (node (node (lf 1204243) (lf 14362001415) (lf 1204243) (lf 1204243)) (lf 101716973625493) (lf 48933972369477) (lf 136904768684216)) (node (node (lf 84628054252200188107210772) (lf 475176) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 3162395)) (node (node (lf 2886000675) (lf 136352864600136) (lf 2886000675) (lf 2886000675)) (lf 46734143692867) (lf 65427989127207) (lf 3342667))) (node (node (node (lf 581639) (lf 1089576) (lf 581639) (lf 581639)) (lf 4228243495) (lf 14832738507) (lf 1974385)) (node (node (lf 46731190542357) (lf 10200743953) (lf 46731190542357) (lf 46731190542357)) (lf 93696104730988573316399126) (lf 1761367) (lf 8523751489)) (node (node (lf 10404224882845128286226) (lf 116560312827956) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115557138589) (lf 121510263619740) (lf 3424553)) (node (node (lf 88255274378863047984037892) (lf 14362312790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7822338331541218279556) (lf 1908841) (lf 3490135))) (node (node (node (lf 9887797121271134814212) (lf 1089626) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62125695688745) (lf 7449862223) (lf 8892402629997261095088)) (node (node (lf 7822230218758660702340) (lf 14362484822) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 31339772715033) (lf 122060220711062) (lf 3416479)) (node (node (lf 12684861589) (lf 126456051843126) (lf 12684861589) (lf 12684861589)) (lf 106115691372719) (lf 14832771233) (lf 3473717)) (node (node (lf 88859811120685952352403462) (lf 15436071014) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 118210990497987) (lf 66528037642281) (lf 3359079))) (node (node (node (lf 1302663) (lf 1187975) (lf 1302663) (lf 1302663)) (lf 3691405331) (lf 132505178595529) (lf 8523800663)) (node (node (lf 100615985504407) (lf 98966247473176) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719513) (lf 14564384969) (lf 3244303)) (node (node (lf 14966579351) (lf 109964048269376) (lf 14966579351) (lf 14966579351)) (lf 869299194305118384) (lf 59930162274341) (lf 3277119)) (node (lf 1400875) (lf 99135754527527676485877828) (lf 130857723052202) (lf 3424627))))) (node (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (lf 11611234467) (lf 114912455614661) (lf 68727060930605)) (node (node (lf 1695919) (lf 12080021511) (lf 1695919) (lf 1695919)) (lf 31339638579221) (lf 8855378520966094717072) (lf 2039929)) (node (node (lf 118209782145171) (lf 116558433779736) (lf 118209782145171) (lf 118209782145171)) (lf 136901614280857) (lf 136903762043033) (lf 3227925)) (node (node (lf 10625612834976808796176) (lf 126456722931776) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1597507) (lf 13134568226422339960868) (lf 3227975))) (node (node (node (lf 172037) (lf 3473791) (lf 172037) (lf 172037)) (lf 15906218149) (lf 1679437) (lf 69826438291535)) (node (node (lf 3422740499) (lf 15301927012) (lf 3422740499) (lf 3422740499)) (lf 103366241058964) (lf 12544200349672429731908) (lf 68726792364093)) (node (node (lf 101715094462613) (lf 737320) (lf 101715094462613) (lf 101715094462613)) (lf 33539064504365) (lf 51133398294605) (lf 3211553)) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (lf 55531042054213) (lf 108203214782563847118569510) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 475141) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 15906480325) (lf 7584194609)) (node (node (lf 86321931657363) (lf 12080783412) (lf 86321931657363) (lf 86321931657363)) (lf 104465954168982) (lf 103367511432038939215151126) (lf 3162371)) (node (node (lf 1946378261) (lf 131953475846196) (lf 1946378261) (lf 1946378261)) (lf 35738356244535) (lf 69825364451407) (lf 3195179)) (node (node (lf 810742502000967812) (lf 16643981402) (lf 810742502000967812) (lf 810742502000967812)) (lf 47833655337027) (lf 66528037642343) (lf 3490139))) (node (node (node (lf 1679533) (lf 16107044869) (lf 1679533) (lf 1679533)) (lf 132504104607919) (lf 16040730831) (lf 974931)) (node (node (lf 47830433718291) (lf 15435874321) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023605) (lf 66526426882121) (lf 3383707)) (node (node (lf 2214846487) (lf 12885426234) (lf 2214846487) (lf 2214846487)) (lf 35738356260913) (lf 122060287901856) (lf 3424567)) (node (node (lf 819750800901554310) (lf 16644030584) (lf 819750800901554310) (lf 819750800901554310)) (lf 118211393151171) (lf 128108608659657) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 3288703019) (lf 8560262142083443769540) (lf 13429788193594314162220)) (node (node (lf 270353) (lf 1105978) (lf 270353) (lf 270353)) (lf 93089501971846011145191444) (lf 5704933395) (lf 8120901689)) (node (node (lf 7896026205551422750854) (lf 126454038577176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1116998273120780440) (lf 136903762026697) (lf 3227927)) (node (node (lf 10805813401) (lf 12885934144) (lf 10805813401) (lf 10805813401)) (lf 5033746499) (lf 129757943210180) (lf 3408201))) (node (node (node (lf 1220741) (lf 139269) (lf 1220741) (lf 1220741)) (lf 3288719403) (lf 6241787981) (lf 16175194343)) (node (node (lf 84672462880915) (lf 16107233392) (lf 84672462880915) (lf 84672462880915)) (lf 30239992635415) (lf 12544200349672429617172) (lf 8523604031)) (node (node (lf 7969822186296669536392) (lf 16643981352) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860061) (lf 68725718605853) (lf 3309861)) (node (node (lf 55528088969251) (lf 14228095060) (lf 55528088969251) (lf 55528088969251)) (lf 125907571876035) (lf 128108608413863) (lf 3473749))) (node (node (node (lf 900799099506311300) (lf 13422362629) (lf 900799099506311300) (lf 900799099506311300)) (lf 16040452267) (lf 5436465227) (lf 132507192074449)) (node (node (lf 117110136283283) (lf 12885426193) (lf 117110136283283) (lf 117110136283283)) (lf 1515577) (lf 122610110881991) (lf 3227907)) (node (node (lf 6241394717) (lf 12214288438) (lf 6241394717) (lf 6241394717)) (lf 34638576148511) (lf 12913288357382309134366) (lf 3178801)) (node (node (lf 1368103) (lf 131956697071716) (lf 1368103) (lf 1368103)) (lf 56630687899719) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 647185) (lf 1015813) (lf 647185) (lf 647185)) (lf 1080969475564880016) (lf 16040714439) (lf 679987)) (node (node (lf 47832446984211) (lf 16643981329) (lf 47832446984211) (lf 47832446984211)) (lf 35737953443865) (lf 48933972287513) (lf 3195149)) (node (node (lf 6375596055) (lf 737338) (lf 6375596055) (lf 6375596055)) (lf 4362477601) (lf 6778806307) (lf 3211577)) (node (lf 31338833174537) (lf 7896134315035445444742) (lf 136905372803301) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 8560262142083443769480) (lf 15906676941)) (node (node (lf 1319057) (lf 13422878792) (lf 1319057) (lf 1319057)) (lf 11363464594523139899412) (lf 6107586627) (lf 16712007864)) (node (node (lf 48930482233367) (lf 10201579544) (lf 48930482233367) (lf 48930482233367)) (lf 33539064422427) (lf 16711884953) (lf 3473689)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (lf 13624729795) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 73735) (lf 10200743941) (lf 73735) (lf 73735)) (lf 3154468903) (lf 7315628109) (lf 132507192058031)) (node (node (lf 29139004465171) (lf 1106044) (lf 29139004465171) (lf 29139004465171)) (lf 93696104730989123407855638) (lf 120960776315028) (lf 8523849793)) (node (node (lf 50031738724379) (lf 12080070708) (lf 50031738724379) (lf 50031738724379)) (lf 95507501207548606221221916) (lf 12839492372788570325020) (lf 3260711)) (node (node (lf 55528894308389) (lf 126458199326806) (lf 55528894308389) (lf 55528894308389)) (lf 125907840344261) (lf 1071984270166769830) (lf 3408215))) (node (node (node (lf 237573) (lf 14362001413) (lf 237573) (lf 237573)) (lf 8781505959783715651750) (lf 6375989323) (lf 132507057660081)) (node (node (lf 117110136348821) (lf 14227767313) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136309) (lf 122060287959190) (lf 3293443)) (node (node (lf 10805813397) (lf 117659958689846) (lf 10805813397) (lf 10805813397)) (lf 69823216672799) (lf 14967087321) (lf 3375413)) (node (node (lf 56628003282983) (lf 131956831289446) (lf 56628003282983) (lf 56628003282983)) (lf 98531217785703672605851654) (lf 66527500738633) (lf 3457381))) (node (node (node (lf 9961593105864873607174) (lf 139271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 62127843434569) (lf 8121147479)) (node (node (lf 84023517546408279781031942) (lf 1032209) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115288719541) (lf 119311441764553) (lf 3326221)) (node (node (lf 12819095707) (lf 16643981370) (lf 12819095707) (lf 12819095707)) (lf 106115557171377) (lf 59930162520133) (lf 3178813)) (node (lf 89464347826474012186542088) (lf 40136939708425) (lf 1080992019110461640) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 113813212455107) (lf 1957999)) (node (node (lf 1543675923) (lf 14362402902) (lf 1543675923) (lf 1543675923)) (lf 103915996881045) (lf 48933972369429) (lf 136904768684216)) (node (node (lf 84628054252196339615170568) (lf 12885426216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 3195163)) (node (node (lf 3422871587) (lf 13422788680) (lf 3422871587) (lf 3422871587)) (lf 55530236715075) (lf 57731273252903) (lf 3359055))) (node (node (node (lf 1122439) (lf 12080021509) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 14027432133) (lf 7584211053)) (node (node (lf 46732801155093) (lf 10201735192) (lf 46732801155093) (lf 46732801155093)) (lf 105015777091735) (lf 48934106488855) (lf 8389599345)) (node (node (lf 10404368998033204142098) (lf 117659824472116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565801316524) (lf 1826911) (lf 3457321)) (node (node (lf 99517413499043) (lf 14362329174) (lf 99517413499043) (lf 99517413499043)) (lf 8412634141899923931268) (lf 62129454243941) (lf 3539287))) (node (node (node (lf 1286289) (lf 15301640197) (lf 1286289) (lf 1286289)) (lf 35737416605737) (lf 100949364644900102929465414) (lf 1085498367919390896)) (node (node (lf 7822230220957683957892) (lf 737297) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136297) (lf 1777753) (lf 3449251)) (node (node (lf 14832345237) (lf 131953610063926) (lf 14832345237) (lf 14832345237)) (lf 106115691372703) (lf 122060556402896) (lf 3506485)) (node (node (lf 100617059360931) (lf 136355548954736) (lf 100617059360931) (lf 100617059360931)) (lf 127007083520195) (lf 62129453998121) (lf 3408231))) (node (node (node (lf 1433735) (lf 10200743943) (lf 1433735) (lf 1433735)) (lf 3959840803) (lf 16174948559) (lf 8523800631)) (node (node (lf 118208171548823) (lf 100065759117336) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184567) (lf 16711885015) (lf 3260687)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (lf 869299194305118368) (lf 13134568226422340206660) (lf 3350935)) (node (lf 10994520702001000833058) (lf 99135754491495030974873608) (lf 1941613) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ac0718001105229dc07b870b0d921c9453a4a7b85ee0b1a53ac057105e29d253cc6751076173c18b4a77907619e402b882f000229dc3738763056a09e409e871d0d921c9453a43178052009418b81f680eb01d439f4a77805600a401380250e721ea40fb85cf0bc2218c42783e5148a214c255848b10b529d63bd818694e713d426b4a71852a1d863728760800b001441d4a6f895629b637187b094d7160c532c4ab14b31f5c3fb87ae949f1ec4524c7cf0ebd290e3c78a4190361eaa3c4ca0f0eb91dee35d88728e6f208440f470f879a168236ac56b0b0507fe3c880758fee2032002c11501c607fc00285bd00ea03b442186d510d6073c4238a39107e1dec13987570dce1dc451f884b06461c3c18d47358a161a52387c34505991b562de81cf0bba173c433859d10c51b464178003105201dc0ee86fd100a1cd203ac0050b7a07fc0e7811502d6038c02b882f000220a442b828f10d61e2442180f714721c343878711107e1b3436886d50e3e1bf439b813d04e6295c3ab86e70ee201d403b823d06360c8c4258a3f85fe1a5a03ac1cf051e21ac2de8003105201d40ee8a318ba2299c4274789839e0a3c43585bd03b2218c3a5884f0bbe219c2cec62f0b690a3e2e78a5910c500160ff81cf022e04540b580e30052009400280ed10860a3c435859d03f61cec36e8759108e1dee51c8a57107d1bee13982948b3b073c4218a3f046228e441f80570052009c0018001105216743348681052a07743ab87330dce1b343b8871f027a167c18d459d839e210c51f8231147220fc02b882f000220a42ce80770df61b3438f813d04e6167c527831b0e631b9c3b8459d908e11342ce884b06da0da451c883f04e6293c4108a308b3b20c441582ff05960d7c1ae8088851f001408b81150052009433b859d046200140768117022a05ac4178829149205ac147836f0cee1cc437388070d211cc60b58057105e00043da8a51027e0d6e51e871c851f08c4001882903ba2904398400583fe073c08b811502d6038c02b8029004a000c0008829051e210c07b870b0e1a1c3c38886c90d9a1b4436a871f0ef61cdc3c4813d000a21ac51c883f04e6295c3ab87590dce1b743b8873b03f608c42cf8a4303ba0c6c33d836906b5295e1398a4d8052009c14a4a4b85fe1a62521c1cf147220fc139859f149e1b9c5188a3f868a0da416582ff1095167e12c81830b3d28c612c81830ee20c6c2cfc32106da212c17f8384800b215c0158029004e009400280031052167c333867510c6077403a823107b207ec39d87410dba1b8c3d5879309561004429884f0f0f0f94522459f80520094518859d83f60c5e18b873e856710042608740851f215c0ff81cf022e04540b582af05660ac40ec81d510c6295c147886b0e96213c12c818300ae20bc0158029004e009400280011052167c03b86fb0dfa1b34368871f0f0e04f41ec84010f1a1e3c37386dd0ee21d642ce831a8b3f28bc3c6878f0dce1b743b887590b3e0c6c423459f84b2060c01480270b3b0c841b6884b070a166e1828295107d0c662f28694851f038c0b58115022e073c0ea82b303b2295c4318857051e213c18c882f10522922260c6e30f250c661598117022a28bc3c883178dc22034348428f805600a40138a4d07ca202452286dd10a61eac3e984ab0cd6160c51f41ff839e045c08a816b01c600a4013823703fe0c6418b8a43149607644218a650b7a166c2e885cf0b3e1674427886b147220fc14787570dce1ed43fc8a6710ae29ac260867094d71314244885314d3143c34a4a678a061a52532c84302d607fc18b8319022e04540718029004e00940fd873b0e7e1b743708759101a0a3c41f8a3910d6298e33a869094c30f4c262845d0b41292e521816b046e016400188291496218c0e78117022a03b4159885714ae16f452c8a5b10d5297e4258a5d860a1a5a52dc4ff0d2929662de85e1109e0f942dc4a5790ae218c417802b00520094002882903f61cfc3a086e10dc620343c98a4d109e28bc200807707b21bf452ac8050f0d29363a58a4c94a7213c1e7840094a31a04248854107a61312527c029004e1d5c403828f107e28e4526c69110d5292e0ee87330d9a1d1c1004a4382d6290a524c07714821be2523c48b0955291627b84d8948708dc02c800304021d14520c6c9146128fe42f85e70b71284e5098758947b1b243928186945f00ac0128a2e9477122c4294a3985f60b2251bc26110ce28d627f8a338bd21a52518c72500ae20bc1b78186945f100422884048e970f942f685b883ff016402b8003000204f40ff87230fe21d2a516c27306560a42515c27105a6076414a85a50eae28a641087dc944f0e9c2c14a258ad61602511c5170d31288627c84d6943f164c2c884470c3a01a250ec5930b22111c1de4a1988de286250dc2550c6a022250cc2550111285e3ee88210e7128563e98a1390362022508c7690fc71fdc3f14a0f8dc21f5a506c0ed056d282e0ec82b4940b28143da4a098dba1d641494a078dba1eac2544a058dce1ea2501c4df140316f434a49fb801a06e44fd49ff8df61bbe02e86cd0ddd1b1e363800c93fb00344fdc05d0d8e204c37649f9900e27de410876293eb1e5c40987a093e70f9426a49f1801a01dc36588150df527be37d80768dbf1b7c40e49ed878a16924f5c10109b1) (q (ReplayFast.packedGroup 6 0xa4013836d04c20a64433875d0bd217bc370886310be1f5c36a425b9086096c159ca4b1095096e012802702461c5c37087910e7e210c01580290d2a0c4c2de884f107628bc20081f703f6096c1e786d0822f215c3c08116826b0b3c34c411790ae13fc42b811501c600a40138a831096166c525883f108609c4439867f022e0ac409a88530ef60a5209aca4b108600ac014802505c2136434a884f078a16f441d82b303ed045e2cd883f1496210c138867f1532045c09a88530ef71d7c37187b1103d1d0e1c983f08e7b09c414a431785f61a6a08ac317022a2a3c43547198c3601a2372c81103ee046e3728742822b215c08d84df1506212c2cd883f1496210c138811505621c6439d86dd0eb204d208ac4df01c6046c2cd883f14be09c408a8a9881ef202c39e4023942e1692002ca65144d000600280e3000203b44218317004603dc43546d5805600a436a45dd8772163a07bc0f70ef6212c013802502461c5438b86dd0dc21d6439f883b0bba20fc52b88468bbb0bdc418882b0052009453d82c906ba0d7c0e7808903ee07c42de85cf0bba0964431886708fe286c33046df890a1982011c02310e50c5636f87ac8047038c002800101da210c18b8315059e04441b8884b1052038c51c8a3d14fe0d7434b802310c617a443386b510dd008e41580230b3207a400d81a305420a9419e850b01b529161e78a2b8ad61692414c83f05d220ea38fc82b00560094011859903d2006c0d182a1054a0cf406d850f14a50dc6177883a862b009401381230e2e1b8439f86fb107e0dc438a86dd0eb200a4423831505291bee014802514720bec0e78a908d9b28e40e78a88862f03b442184df09d613a408d886b109e0c4e0158029004a1a6434a82ff0b7a17d42f685f31076212c433886310be09842b581fb0b060a3e3e9873a80032a3c00040f785e620ea02bc3e50b65000e37d883e8003015c0b5800110520a3c15580f70e1a1b3438f813d10ae0014071886b00060d141898a3d107e0c5c3c083718052009c012812305320ab438a4317851e21ac00184df0d320bfc18b884a800721ac02b816b000220a414782ab01ee1c34366871f027a215c002800306e21e061678a7c8eef09440444371804e009409187150dba1d6452b883f00b313fc53f400390d6015c0b5800110520a3c15580f70e1a1b3438f813d0e8e001426f811b1496137c43580590006212c53f883f14ae09cc19187570eb21b9c36e87710f020c6c1b8822f04010a3e42b88431506212c147887306a2211a19cc77706711c660148025150e296a2cdc3050d310b860148027148a1a5434c83c507ca16f42f9830510c620ec42f883f0ad628aa156c81b0eb10a3e00280e3004e009452f82e1055a0abc08a81230e2a1c6436e86e30eb2203c2cd828f10d5216e2e68690851f073c348828f1075207e523885a8b3713fc09ac029004e166c34c411590e604d443584f109e6214c4278a4507ca045209ac4df039e045c42984ef026a213a08bc02b0052009c510853f0d321a5418285bd022e20fc41d886703b2218c2f2885f052a1d5c3ae86e70dc2207c3eb86b10c7e161a54dc30515010b860028a9b153a0b3c1708a7d10d52a7e3c787d390361f4a54ec027004a048c38986e70ec60ad413c88469537046c43984df153228c6518886a953300a401286990d2a0c142de883f107609c40fb82b5152f27dc39c4a958f9e1c623a5c5f50d291c761da84b4826b1d2c08a41178bd2045643181d9107500160b58115022e001409a80ed15061c72549c029004a2a465438696951b18042df8a248e3b210c02b882f0002061c39286c90e3a04f4547886b10de00a45468a89145a20fa547c86f0d6621ca546c029004a1d643af86dd0dc61cec3d88a8b10a6142c34a8a878b7a2a1a545c02b004e29d2544c02b0052009c01282fb0d321a5c28585bd10a6122425587ab0dba1cec543c1f710752a161dd8068950721cc35b886e94eb12242554a3d85f60b1a500c75d03ee1c2e370873e86b719c43ab88210ff104d6500834501c604d418b884b06b6210c17f82c686b705ac02b882f000221cc1a8835b02790c5e439816b00ae00044148349069604f407b871f102a1c3209aca0110ae001408b811502d6015c4178001105229d4431836b026a03dc51e870a826b21ac1a28183026a038c418882b0cf220ec18b85bd0bba1784433884f07ca16cc31b86350112154c0c04a7987d6137253ac86b000a045c08a8a7894631acc437481990362062500c85714ea21ac0028117022a05ac0718057000220a4518884301ee1c34366871f027a280441d4a8189f21a62500c029004e009427f8a7f107e09cc14a87590dba1cec50081f694ff0bec34c4a478056009c5234a7d89fe1a62518ca3114bf19fc4394a3789f21a52518ca7d107e20ec518886314be0ad4336866f146e212c1828a7f0b7a1a5a53fc02b0052009c01281f70e761b743d587d30956160c429885f09f2179434d4a37805600a40128a3703e213fc3a086e30f2613641e283e5109e1a542de840094bf00a401287630dce1ce40f881f7146e16f452f4a31946200ac0148027004a07dc39c873b0dce1b743b187dd0f560ad4336866f0b4a12ac1e2885309f21362518c5bd146129f6014802704e20a5415a89f70ead29de36e87de94eb215c0028117022a) (ReplayFast.packedGroup 6 0xf5e01e83d8809300f41eb4025804a012223cc09308f1012e012804a8187009c0614743808a1d0a423c033108d0fce02283f287df01141f743f1808a0fc2027c03f009d121e04d848681b300bc06c40dd805e037206dc02f01b5037e01780de84db0264136426b813209aa137c09904dd065604b8194809b00fc0264a19808a2862085c04102150436020810c83cf010c0f3410f8082043a1dec0330779038601780e0839b00c40e641eb808607aa0f4c04303d10f0601983c0877f00cc1df43c380660f0a0e4c0310391072e01881ca838f00c40e34b2787da16ea592c5650abe064c28d4b2388e211943304b218cb6119c3314b1f839e0f142dc475b90161d6a58ec6110cb52c6e24889a29633184c30a80688df31be403b4b17848208fc15a4b1581760cd41494b1382a60a4a37ac05d0f9a1bd2588c543161f12442624b0d84e21a1407682d505722acc2654b0b8ad6269a365c6cb0019189605882928c4717fc2c8435981da241a170c6230c4a01dc17083588887110c2084b09875e163a580cb010b412c1e35a89ae960b108c1cc4b0389222692580c66b09910ede1db858e8e33187438c4aff84f20d4418e4afd95fa19fc34289be95fb255c33e896495f7253c342896c95f3277433e89b695ef078c1664af581da13a42644af3854a0a840ae80da95e30d7c07e82c6943b287401985928f2f15ac3cb4aef85b209e41a382b48ff71fec3384a439486100254fca9f08011dde021877695db00bc01984b895d7140c3a54ae989f212da573c1b715c61d8a572c17b09b90a3e14781f68df3204c37c4ae38f120a42558c6711562131256dc3c515b52b8603b80f30dfe1fc43884adf84e60a4256ec4a714b2160a56dc0e309912b463408ad095b32b3c2624ad786562b5640e86a895a709c450647ad90161eb23eac80b0fa927ce27b89f28edb1e0c3b64ac38c5e2b0a568c4c50b422b3e3f187ba80bf017c0118a498136025c2b347b18e02129a030c7b114920a4a02fc05f00c221f4478850b0a792b2e4fb87a8955f09cc14942b18562169a37ec6fd00ed2ab61e784c891a3178c2c7487d955a23e241ac61f0cbd01ee24887b480f3142c34c4023804601ec03c855480472abc47c88f5159621f446586b30d6a1adc47888ed11a2142c34a85e90bea166c34c85bd0bde230c47488d5118e0b3c18488e503b215ac0db88bf106a011c26c81f7078a008a566c61f0bfe197a55ac0d5026521f647c88f5156a2abc27c869911f221f447a4acb91ea23e455786730cfe23c446584f90d3221f617f86b711a120d603c887d00c220d4085801d015a0efc25c4ac984e20a42562c0b115892b1e080877c958b0e6c25c4763836e289236ec6dd0ec52b0e04d80990cc12b062538a290f512afe05f8294957b07642d14a7783b219c42d18a770ff51d9e40587668fc3209440587e0957706dc1488789144d2ae614a84a30b052ade08082fd0261285e27880bf142e1a4255ac6b311e12ace3de87cf0ed52ac63db881b0ff528163408489079e0e9c2628a05094d2abe030805f0a792ab635988f48da31b4455147b58d0a1ed2555c26103f12aa63668806954f178434847b581da131a373c7a90d0a03b437387b5098d2a9624484a6954712242544a15942a1602550c1e30b752a760f185b8953315542b24315862a1aa2549c2fb05412a4617b8384951f0e942bf4a8983b21692543c48d091e27f2541c5e90d2d29d60908a5f8ec620843894733801a1ccc365c8150d9527fe4ff807694af02ec1494a53817e29d2376c6ed00b9291e29f85649463122405f84a8945f175c364c3a70afd1b1e36486c694370f3c2624a17901e29b42544857817e0a4a3cbc3a70afe2964253434190261e5a19fc34100c60cfa429c56b0c5e276238fc3ed0e3d211e22283bc907713fc4da482b8a2613fc4c947b98f7220ac49085d5132d20ae2ef85d3125120a631b8660903f26842ed89d48f731ee44e747f785d21f7602381228faf09c4139894e8f73266c2ed892c8f571eac4cc85db12551eae2e185c512411e4e0b8817b07011e4628a85668f030f8c2d9477d89f613623bdc5510abd1de631785b28ee3198c12486588eb31fdc3c8473f8aa20f8426d471f8c6a16ca380ca4110111bee18386968dc70b3c34b46e18dce1f742d246dd90421f4236dc80b0f711b560ec81f68da3281426246cd90421ed22cfc3070d310dc613081fa86db0c1c189c5070d310b8637f87f10ef90ace40a877884b70f3c2d041178c221642000c873000228c208ac0770db61c02000c001105221bc071811701da210c00082cf022a0dc442586990222142c4298a3d10e61a5c2de835d14722a2c3d586dd0f1e0b82001c32b063900060128027022a038c08b80ed10860004075825b0566212c423800302460c4c41f82ff108e09cc34b85bd0052009c01282950eae1d6437386dd0ee21cec54981cf10760b2c0fd83450b3e0c72189c11701da210c071811501d6096c159884b05fe1a5c2de8025022200a453d8a3906ba073c439886f107607dc3a086e30f260b8638f88630bd21ad443340038052009c38a87170dba1b843ac873f0df6000a159c029004e142c42986cd107e2a2c3d886e30ebe0c4a12dc84304b60acc53f883f0052009c01286950b7a20ec17081fb0e761b743ac831385320cc443742e18b7a))) (q (ReplayFast.packedGroup 6 0x154c2a88b869837283c3794c19806e00ec4528a49836e07da011ca49012e026c0118568982f064c2808ab6982b00f401c84c898271ba40124c1183f607dc1188262981f148c28e813b026e149c4fe4bbf84e60ca45df4c0d8752180c5bf4c0b8a4e129a604c2eb05c6262a603c0bf095530162d0866b098908d611a823f03f1300e0ec8a88980315cc0e985a297ff0e5421d83be97fb179c2ee4bf397e60ff25fdc48b094d2fde1e38bf6846708cc0fc4bf98342080242bc2e910ad2fde24984c497eb1fac3064bf38d9a1e325f8c60b0dd92fbe24484c490cb14644324b5985d2295c5ac86ee97db0ee42f88beb8c22163a5f4c04708012f9e0f285ba97cb077c1624b1384e60ca45894be3835a0a5252bc2730652295a5f0c35506a627ba5efc60b10592d2e13c8b4a918f231c00a8019002e1fea5eec41d0f3a017443b800c97b715ac2e2858297b308e410045358a6a1b643e44bd7802e1f325eac01710012f4e0cd821104012f4604f8495098d181e3058607134e26ac5e7c5ef147d2f3613486629797224444c8b3b10fd2f26080812e978f1d7c54a811e978b06b44fe4bc3892a02942634bc1876612d25dfc0c1052d123e24780b909512ef63f186f2977715ac55d4bb988b613125dbc0bd0245015e2f58056976b15bc2b686ca9767069c1054bb18a322e525d7c489137d0d1e4c7834712c92eb60308aa297571bdc3e885809753141c59f4ba782022e9628283e509b12e8e0f183ed170d2e861d385db094e19ac5134b9f846a08fc0f94b9d871a1f0a5cdc4a7073616525ccc3a70b0d2e5e2818b38972b17cc34a4b9386120c4a5c8c9030a0e2d0a5c7c51916712e3624484c68dff122437f4b8b84e60ca40608292971305d41c04b87803200540214b858c222e025c1c04708092e062f1859096ff06dc2c34b7d85d62d661398b5896f70a54250c66b0942160a5bcc78905292dde246848f0d8d2dd62ed8a2696e704040964b71817e23ea3f6c4990d9d183e307805d0fd92dbe47388a913fd2db60db8ac496d717844cb4ac58fa60ab42c18ac505292da627d8b678202135a5b2c4970f852d8e0eb81d313e12d8623a865e96bf13ec25a4b5d8b26163c11381c696b704041634b59864e06cc1484b578932125c09c89f096ab0e6c0d5859296a7079c5a8c01f034628725a7c3cf15a12d362f785908d3f0c2434f4b4b86a20ada5a4c46f07dd2d1e2f285b2968b0d541a989fe96871a6417f830112052d062888b3f86021a6259ec13b13f92cee2888720967317b434a40498f82147c024851c91c3238400c8015002e1dfa59bc2730f851c86184869880931314263804902d61f0c09e82750d9e1c8259ac9b10cfa268a599c3010d2d2cc63cd841c809315ac2b780488f171154024841d0bb60e942158586809300f422a8049001a1e2a597c3a9094d2cb6367879a965712a43d687c49653124426342e796520bc417389189653247c175893895cf2b9c16f82eb12692b9e48c82d712352176191885c951309e415a4a0581ae0cf415148bb81da132a45bc2f3008e07ea459c9d5115f176449948ab849e094c0d448a78bd616ca451c045008213621f9c46d07e5227e1a4835112a1226e4ea893313ba25942b586831511225e018802f05490ed61da8410812b0eb4208404f812a013a449c95b110224d2447c90b01da2562446c4b902be12d2444c107058d21ee00d887a910b011402185ba89871f0c2d284c3057120ce0d28832910306dc516487b819e21c615282a3044a0722432c5ed0d35217613982e3036e0a42419c21f038d20b60da8a2490431714573481b89c22812010c8690041205642c881a9027215440a480b909a204a402c8451015200e4388804900321b440147ff90ea20023fec8510ffd1fee42087fc8ff320e43fd47f190ca1fe23e7c8610fe11f3641e87ce8f8f21243e6477f90ba1f1a044c8330efd00fe016803e806b20b401a404f805a013a026c02d009900960468024809702340254025806e0092025c0370095006600c8088802f005c0444015802a0222010c8af0041206e44f8020902b226c010481391260082405c88d0041201645b8020900722cc0104801917600823ffc89700411ff644480208ff7220401047f9915600823f8c8a700411f3e44280208f9b223c01047c7914600823bfc87b004101fe03f802080fb01f40104045808a0082021c043004100fe01f8020806b00d4010408181020082020c041004101763bf805c801b1dfc00646d78f9a1b5a03bc7f100ed1b663f886d88da71fc436946cf900a1b3a396c8050e591c1e40287068f3320543cc4747902a1d1a3a2c8130e891bfe40586fe8f87206c3fd47c190361f0a3b9c81b0ee51bde41086f688bf208422f478390421f0238dc7830e3502ae3e780aa8f7b1f3c3e3479f8f9e1ef2338c8030ce11c0e40086708dff1ff433846f78ff219c2379c7ff0ce1117e3cf845e81571c0c05540778dfe01da02ec6f700b91bc6378805c8db31bcc02e400d8db2003236bc6d700191b4e369800c8d9f1b3c00642e18c420b82580c68116012aee2ed8aba8f2f170c3cb4a618d02298250bc2ed142d2bd63428af48ec70bf457843d98b8a1d8a07ac03901e9098e0488262830f023c0c340c5804e03120ddc029037506f601481bc81e700e407941dd807607721eac03d07a9) (q (ReplayFast.packedGroup 6 0x3c58c4851801e2bca426c00f143d01a6007806885c30b4c170484988761092422c21f041521063e188090d2120b61d483a113f511662648459098d1fee512882d0ff520f60eb8b9f0b4520e62638a47023920060da87fb835e27f23e6c489095606dc3e683a1052a0a643368277195e1604367821b0de11f360d88275052900ce2898a4a806317d464a402f8a262ce2016c7010955004e28b8b3e802302fc669400f8022003c0098803005a2004426402d801e00440098803005a00cc0188861005e21d435986b510da21a462182ff1082215444b87cd0ff212243fd82e9017e334c3fe82d78a262bb2016c0130022003c40a8011001e004c017802d00420b5c43684ff1496211442642d78026004400786bf100500b641e8013001e004416b8013001e0044016802f1072202c60b87f9006613fc42482ff194e1a743fd82e910a120e60098011001e200c400c6b710e900ce01780130022003c26f8033107221644008c4d102a2f2417e8cc0989b004c008800f10b22004271881310061b04626880a90b300cc41c84df167e00ba019c4df005e004c008800f0066215427284ef09e220543fe886d10922114525880a908b004c008800f196a0082019c4df005e004c008800f100600cc43688451886216434a884d09d21b0c3fe85f510d100ce0078011002600ca626c02f002600440078c43100213ac41c82fd189933560238b8308a21002326c64d0ac9334e2ed83a714ca2822668c5c5079e0e9c5f44ccb808e332a666c33501760a62626c50d1899327e2488ccc90a300c44308011001e004c44b87fb10a200bc42087f9188621541d380bf19a21f643ed8a6d0ec212ac3378c9e99a3004c007801110821fe444b87fb005e310c42a80bf006221842de883d141306dc504866d144d333e1cf856d0b0533362a184c699970f242004cc981c60d141634cc789121322018c0130022003c01882d7900200ce16b88028063004c008800f0062008440186b510e900c601980310bde164a128c25103d1331612981e88ac3062c2b04199833e06641484cc38bc6164a660c84d0d82200a228c45108f132fe1ce89fc996b1b0c4014c97808e1d943b4876b14821d6454a879f154a2e0c0908c971719291e0c18a46993b17bc34a4c85891614a4254402f90ea004c008800f005e2134610c6b710052f160d98bc48a97152c1e584c4946305c40874061817e13940308a30909317d442446e78916139451885430dcd297e08f8a5f0571210628b884095db17d434e4a09836e176c61043578cfe0d5c07482b6909300cc016848509fa10622bdc7030ce21f0c5368761101212ac14a857b0d2100be0078011002600bc401484589f22bb2420c309189900be4248845005e210416b8cb510d90b5e3598874805f21d40098011001e00bc3598800805f0b5c195887506a209e433f80130022003c01784ff0a16145c42c88550ff203b405f8a08805f21d40098011001e327416b82790d2a0cac019802f002600440078c850972204a626c02f005a313216bc02f005a0b3c16a82d7107221b465ec517189932ee3b682b8996f122c65b4cb98612288a65bc0bf18ad32d60178031060a0a92659c24904d932c62718aa2995f05540a88aa2995b0d2c15a4cab8c5e015a654ca410f8615dc2534ca789fe166a652c5b3194716e431b81e6906b15ac0ec868315121d943b487d30e161d643f1857f03f210142d185ff04b211d441a4ca18ada15bc3634c41836e3102610c3a7144e0a543358c2095c72b8c5bf4c9f852a06dc41e4bc9805e00b45e44c9d8d6a008264dc56d0ade27f2616cc2d023d32661e780470b7a02fc27284890eba1d5c3af87590d9a29b454a8403143612a43fb8c9788ea14fc29281830ac932562898694978f2f1c14a4c858bde32144304c938b6632462dc863b03cd323e3428a0c991b0e9c645c1b715b932262d280eb16c5321e3008020990b004c008800f0bd217d43f887cd17762142641c0c119030ea41d089fc98ff18ec5f34a1b8d02286a63ec4f5096d31ee30c861700d131e60ec8571057203bc3674c778d021324567cacf0b490da60ec80ed0d020f3c2e8804715ea1eec3df870b0e361db40fc812106d20aea63ac3d107a627c2639c76d0ce1301e24484e5180d31c6308865898df122427280bf00c212aa636c485082d31ae242856898d313945184a09856e28243b24c67897226c2170c2710b7e15ac1ec882103b21f441988a2913ee168c15c82b502da0b82632c6c3131d318e3ea875b18c3160462fc66d052105d60ba819498bb306c2bf49fb836227ea62dc56f04ea1f0a62cc2fb0589315e195852918ab0a4c52784a8847b0adc11e82b898a7124c1e384c898a302cc13b8292950b12dc25c81611509313e00b8019008131360c98132989705741a14c4982c20d0a3bdc47f0ef5311e26c846d0e85311627984e91375310e2858a4a98830a543c48bda91a30eec4684c3f8126023420288d2987b150c4da4c3b890615a261cc19305fa04ca61bc48b0a3d30d6134865e986726f460b89149863138c5c64c2f817e047a616c71b0f7d2fd637a8bf496e7064c5b94c2b827604dc0624b7385fa2dca614c4ab184f29b43814c2595d212e429c840988120e4c1df414f829e061a611c5630ad211942434c21949e12aa60fc727030d2e562898b94983b) (ReplayFast.packedGroup 6 0x38c499891700ae178c4d08871008e02c41e1811f08c21c5c38581f903ee09640d58c1d0cbd35360848a7b170d09ae3308659044609aa396c72d0de1352e1f583ed002a011240ac019002a005c40a4d4983ca21b426e4399883e11cc21f839888a3100422884049a8f013420b4d4580d20eec25a485190a2036c03181c880eb01d40f94d438b6a07943c04d4188c60fba69fc50d1a2e12da69ec1c3054934ee027813099a30be433a86730cee26fc4ee8b5b19a204040f281e31a72010c0648ba7015e013c0bb812906c206340a14d398ce619d44ee8677137e04041f5850109b134de244867d1561191e32386a89a6b0344151473f8a2a33440808b5b0ec61cfc3bb4d338a521482698c33d067601a2697c4f909a905d62b481750abd34b6287874a9a570c1403c4d298a7621525a4c5b5169216e2693c04d0821082610480169a4b1dd418d4d23879e150c4ca4d21890a13f426c841701f6013268fcd1d1252173c4e64d1d8b82176449547ed93a61764498402380461fb260ec023183931360118c4c801f008c00748858046221243ac02310e921b6011886c802f008c00b40158046005200cc02300311c66011871890ab008c42a484d8046213250cc023143101a601180689a3715ac2e0857e89f713ec25c4aad82b22c62258c4e71559077633a867903b90f0e056810d008213541cc84b10786019406d4bd5804600645ea4d198d0628a44fb84690cda0ae265bc5630ace11042434bd7804600645eb483d80460b242dc8cb70b690d9e056810a851f0a3c5ed433985a6076434185c50ad606dc2c187d10fb628a44fb811b0ec21b242d282b5057220f40f98291052a116c0b6821506ce054437c833897e72fcc2644d17804614e429d80689a2b006c51c82fb015a21c2689c023002e005400c87c69a2309341054d0f970e2792234c1d90ba216921cbc469072e1092686c1070599342e00e810c832b055c0ca4d098bc616d2683c1930acd34163a286ec8e031c043484d038bfe11d432c404d8046013215ec35104f20af210ec21d04d53406011855b0322215432f4a43808e290a67fc6b5128d33f627f84d499f707942da482386a21f0c41186b099f30e9c270867d091215ac1e785c319ee1edc3ef8a1b0d56168267bc7d3148215fc35084a699eb24dc13c893499e725c40db891c9127224c48d48978046005444b4cf181fe135a677c023002e006400a8802882b105420b843f078132de0bd8a1898af094c4344c0f8212135a434c02310d10b8630082e085b313a416c4ad38916315a504c2d515a5012624880488f17122c607438f871e1e2a416c5db14112006014880086d300a441642d985b20da263ac03d18e9315e1398c5696c700ec5b14caf84e632da5b7c86316dd32b633e8cae993f19fc6564ad38d0a2b4a2a5c67d0a95234630d88d0981b175460648b78bc222da45dc68511752f7e2e28bde986319f464f4bf98cee30c25d9c21317f121161258bb2834b069442248598736103a3f8c023002e005400c87f09017008c00b80150032202a3c0c7810046005400c801710b11dde011877690d3005c4344ced8e361eca675c5f3147d33a613c82b899cf0d445444ce58036070c4284ce386622b261688ac899c302cc14a4cd983460942668c10105f20b22630c01b01b128060238a01157d2c064288cd700360942561c5ef14b92a5e05f82d50525291e1a58a4691f3085c10a81f291eb32ec3f348f185a606dc5bf878915bd23b60d281c891d31f4c1568c6091cb006c0d1885091b3007c1e048d585f61a5a461c271057122fe15c8a9703ed21f62878b388d9315ac2d1409b8c0a1bb204cc2b313dd022e24885431435017e1e78b008047017c46c88f50046142c045405f91ea017c47c86b30046145c47840978a620e8c253405f91ea017c045ccd911e1017e011887d091222fc27288f50136026404b805f0a26159446a853f11f21ad4476808b0cc617fc56188e9143618443db88e50fa615ac2e186c890f31c6c08f48318bca1a5a045c5bd10fa19f445f84e510f2022c41885130bde17a446a88e5118623a466883cf180a1e3266fc5e90ef1337605f8298995f03ac2a684c6977311745dc48dd8bbe0dc602382ef06e121f646e887d195e23c266dc1ab03ed336635988f899af0a94056885085c31a0c1704cc185a6208265ac7d30f6d32be27f8022941b1f0c3b28a0c97c709d45f14c89826604c4056810e98f70bdc151425185920944163484782be211c627c01d01b5307615282a102ba3072626c2a5054216442c9815d088e30761148068980b28a43668c05098a132c313866b092612546444c0594521b346024b4f89d22d3a601c4f909691fb6224816100d1125e24b87ec9793122c276884097471f543ad8c5f0b052a3e24285090abd232e3048a8e900b232c00b8015003220125c3cb3f131a1aec4f44b3f8d661b044c74b1981aa0a8a579c02b0052161a41bc837117a1bd2542c57918bd1fe645f8017003200543fc4a4784e20b4415a4a1f82ba03624fdc8a30d0a0ad415b81d901da243a451c9b712da1a0c601400f801e307244bc00f189d22160078c7a90eb003c542486d801e2e8a434c00f170d01fe007807e80fb003c03e4041801e0102040c00f0101010e007804290c3003c4514045801e011242cc00f11091c66007871890ab)))) (q (q (ReplayFast.packedGroup 6 0xf0c4f489e50d722782451c95711462492632cd31054d287e50f8cb318c9357e4d084e1137d357666b82c89ab709cc191831c9ab327a433d89da99e733cc49b4d5785ee21c26a9c4d709aa225c08383e7008935461c983ee9a9f00540104d39815e34e44f34d35815e276433d89e687870f0c69a89e69a7319f44dd437586ea15a269ac6b513bd34864f489e10d7a2632687cc6712ca1a0c4ee4cd1837e08aa1e1c6b30785330e057867f12c132ce35a8a1e98cf19ec33f895c983b2e9c06b81bf00d1000e139800291e30cac47840df825e04c40ab80de94e702bc53989ba976f26ac24489b8974f34c417b82a0970f25b4244896a94e702bc34089d893e727cc53989be96c30c0c58c4b3d8cf2343a19cc27106712be647b88b9126627544ee894d05c2259253cc9d7079e266a539c67b15f1287e4f186b7131127ce3408af8916f22dc3428683136d22de4ab868112b922ae21f83bc857b19fc15e487993b614a44e1485b879e12241fe84c10e051ffe032806706851e4602781328f0f06dc17181f68bbb17c42ee4733869a0d3c4f74717815e0bb442d46c58aa615442fdc0170bf51a3621f84450ad11a2e1ae83828d1318c431988968cf32cfc4c586b713cd19de55284a7091626ca33ac0691a6234d2339c4850f2113de14086f689a3035427d44cf826e2cf2057c679015e19cc4b243998972223406c429d817e259c569898c83bb0fac022418381ba010208ec4f109da2412070c3ed06be0d746a940dd87d616ea057c6730cea277433b89bf053a02bc08e81dd13c61b144c780dd0036060c070806302ae05741cc826d07020d7c455439983ca0d7468640dd81ba037c0808ba70a02064c032815f09ae0dbe2b48551090d077608e80af0d1a1a2c339867513ba19dc4df829d170e07740c180dc83bb02c4333801b003a060c070806500c607741f285eb1a4107761de89a11362253449981c719a6330c4ea411d970e19cc33a89dd0cee26fc08e8183974e05e60278c1682ef121c2b4411d8ce6245c14e8677137e19d44ee80af023a2684499804709ea02c4346868b0d122534334866502ee060c2f189d5036e0a540bc83990eba038c39d878f141e136445b8581078a16ac12c85ff16c2100a0c1c4f50e3e16740f281e310d2003c60741778ce6307208ec3e50f0e27cc08481070aa2225c50f80d903ca0d742dc85bb00c6055c1c085eb196502be33989330d1a1a2c344829d0ce6253433a89dd0cee26fc05780e3020204240838917009a05dc0e782c3058207940f1886910da1ffc08e89d5030626c405f836f03b90f0e35f89e286df199c1cd83af095626843d9804710f10776339829d0cea27745ae85e31839060e1d984f50971047633281b7023a1f4c2c1839b1609047638a873b03ee07cc0238259134207744d880bf023a060c1b78383131d07764f984f708ca02520bbc6730cee26fc0578101122e041c33a89dd0212038c346868b0d1222e414e894d10e6199c0bb89e30b6216ec2da8057078a0fb41f584d10bc6268444b87ff13aa011c1168197036e00444d8817901660e6439d878f03ee10040ee839f0e650e6633483118cca2b120bcc669178d05de3398716815f19cc33a89dd0cee26fc14e8687015e05dc0bc8311059207940f1800f14f21ffa0bcc6730cea277433b89bf02f2078c57b835f06ba005c1f684cf09b905e633980af0cea277433b89bf0ffe0fac26e8bb70cee19cc4df835f06ba154400c41778ce619d44ee8b8705fa0b2469c8d508287091c32f40af8ce619d44ee8677137e02bc0bb8ba7009e140426b812b02f2063c0a14177803619cc33a89dd0cee26fc14e8399078634340bb835d115700546a585511a9d0f0e339829d0cee26fc33a89dd122e0074346868b0d1225343348667039e0f0c26e83e50b5e268453989b1017e280466981ab143a27521e1c1e50036003a1ccc68706220b1c164817703ca003c6a4429d8cea19cc33b89bf13ba0e6414e83c307da22ac6aa8b869157134c5db43c38ce619d433b89bf073222ac0be83c30aa2225a1e1c9dd03ca0f0a455c6730cea277433b89bf053a22ac1cc8bb7859a079400748ab873205fc45587770ce619dc2a889be915719cc1cc829d115619d42dd89dc915705fc23882550bf7005400c87fe899f355c2dd429d8ce619d44ee81e3073219dc4df8cd1122e1a1c4998bb71ab2268427980470bf60f141f684cf09a60b34164817f002e09340d481ab03860a744ea88ab0fb21304200839b074e319a455c6650b06289c1cd8c668bf7078c54e85bb08e2355c57b817d112e16c445581c30bf535663398677137e19d44ee81e307320f942dd8d5715ee05f46a64d5788e205fc12a8016976f16f42f08a9d07ca26820c2c185176d353e08384dc873319cc33b89bf0cea27746a783989aab0d7c3bb82f706ba225c1644d4f93d22e1c35f835f06ba278c6a783ed1aa7005c6a54d4f9a9e13726a8c1e30ffd353e16185b10b750f0e6a685ba873319cc33a89dd0cee26fc1e183989a9b18ec31c8896878735341e184dd183a16c631a8637112d0f0e1f685b1059a0b1444b82f70c6e263c36289e2873319cc6688677137e19d44ee8399058a0bdc5c34399922e35346a481e5112e21b40f181070ffe0e6416081cf12660bcc1e18c1d93c61c5e35f89e88787135426f85b30b7a) (q (ReplayFast.packedGroup 6 0xb22722c5f514b9390e13e86ce8da3122436843b78c360eda720c063038a2132158c68107a20ac271fc39b1c7b17bc5f54e3b8a662a8a71cc385048e0dfa6c3cd8712c52c1e58389b09913145c6444e378e0a030a71ac2670c2218cc32d4e3392f225ec35b89669c631ad44e747718bea12143b886630b22005c11081c69c5f259c716c6b712f138ae4df86b5137138a64c086b71379389e2fd86b710151dc62fa84850ee13896184851915d9388600a80191c41388e35e897a8ffb005400c80170ff9388600b88128927124c1e88ab09c3f0e6c2c74ddb90ae24ba6d2c5150312158a6b2c0c109511fee2e287fa98f315cc63c405f8b9a017a699c0af1ac9325e33d8da4954f02bc5534a8b891634ca3e6ca8b0f9930162728c9695e71a0460247fb95e61fea63cc68518f115ee057857a8987173c261405f8d0a017a5e4c0af179137463428dda94030ba4500428f8b8a0a3a508c68314211c0605787009b6f02446db4d6589c6359268cc1d91a31332e2e88cca95df00645774dcf8cfa374255ec683157912c634084b09b4b17146e74bbd89de2ef2553c4ed154d096e340825a8e2f13cc38b473f85f21cfa234c68308d1285e0578a169afb13846d24d7784e635f2531c5c114c52dce2808b72969719fc5a54be385d62f8a436c1e510d91a46057869090931a1c6bb48478966211a1cac3951091008e11480229c3b028418f4d679ace257234dc5070d350d661ac89a28b97172c2e885c91259172e4cd85cb124131360e18c4c90b30f1442c4e1b888a163a6d7c6b51355216e27084890d0215ac42d469f8a2e1a7a681c88112592ef6174801090b72ef442d4225844a01a242dc4890ad61bcc50783a70b8636bc42d857f0c3e340a70cc56b074e309a70bc5d1125110163ac8404984f309c2534e15874e2b72709cd9d13b5384616982e911fd037e44b801501bd383e4f0862113d138363008cc09a9f005c6a74e0b9b1221c2704c3a71341381e4ba86c312cd380e7018a1e9c0b37fc4bd4e038a26166a6f4c0151bd138060d580b1054937fe35a897490f70354183851110f5376e57a80ed05ba376c3df4dfd8d6e25fa6fdc79f0e0537e627084e9120d20d61d38834800b0e9c15182a1016206ac0024835808e0d4416e88349bef00740854d799af225aa66cccd9147137d6110822507011c062718701196137ce16989489be303b416e82b8965b123c59646ff94e61bfc4dd4def838a1652643c9430ad62512191c9890646251a0b9c17302f604c2577c015002e321c3e74a1195de28442344cc184f20cac66044c3900e27dc40687e3101202bc16f81d904f2130a6f6c2eb110137ae4d784e31379239e4738dd911a537a600b80190f9d379e2d282af0ded37960c885649bc703ec0204de18ad628941b4857e9bbf19bc55f41eb8496069c0f54ddd81c604c2583cb0713552dde4dc86b5137913de5bb84f70d8d2b262c1878915912e260bf8b889a03099c3198d009bb71db415d4b7b8fa60ab45bd87c281b7006c06d4dd98126023446d83cf08050a2614484aa950f12bc25380c1150d375e0c983849bab057c0344dd382be0aa26e8c62707a616826aac1e9059533461038cd097af00545eb43e1835e07ea0efc2f707c20f746aa888903bd373e0eb86290d9123b601e803b0b49087e10f88ec9b9b0ea4304857e9b97064c3394dc9890a13f42af4dc7894a0a6208ec11d120e13cc4c8442d9aaa0b1a07cc0f900810ac62b885a080bf139c1e782b100bd05be08a87a7085905a60b781689b8b0cac139831a9b870bac17988fc8467075c119416982d20482216c401080610b423c4dc185d2047a6dfc99f079e26f223dc47b0cbd36f6181867497ab00545ea44b1891212c26ddc0170032005440a84e70ff936e62808d069b6f1be43a782629b6b30d40344db388fe30d244fc89f068d36c605789d90d0625826d7c56b04b536b66d5899309de24226d5c4e109ca24126d4c997134e13bc4864da7927a06dc4914da58912286a6d1c1b7125d368623284710cbd29c63ed827105a629c26cfc46d08e216ea6cec9d70d6a27726bacd751261366e0f282c49b3326fc68789dd126626844a68965122e076402382d301da13a452f4d978a2e166a478c60111e136365208aa495df07645774325864a363449b4d9581fa225a6c9c2c5024e0b326bbcd77188a13ac4c94d9188da0fc20ffc1ff17050d1e1a3897a975f2ebc4d84d8f81a634fa6b3c9b70f6a243a5eccbd9137626b4272891297b3359c4d184eb120d0c7e18f8bd90639363619889668e5b254c50d895c83771cb40dd4d8b84f225826c4c0ad0081294e4de89af1296294c48a4d878d6a257a6c2c48918b9360e4b3834b129d36060c58c6a9aff1acc4bd4d7d86560c7a6bdc4d9015a218267ac7d719e9077e16382c50082077c44b4d7986a225526bbc90909ce24126b9c6371ae528c64bc835112c521ee099887b146204ba1a4c979069226326bac1b7129535ce133865e9ae317bc2fa83be9adf0934123822a9adb26f44a58963141224526b5c933129a215c48b4d21935e12244de4a1f943e348257cc08515f135a64b680ed1201359e27884e3121135963808aa4864b0cac1928938828709540a14af9810e0d8a206caf913c5102e206840b0abd330e0578cc313cd358e27384e31321357e6af89b09ac3) (ReplayFast.packedGroup 6 0xd440228043167620543fc8a0901da1dac3cf8c310efd037e2f78116808b005c00c80150f8e011466f8017003200544098089100a17ec1a88bd705a609c4141867f0fe2076447082b509161d9459b856b1bd217bc3088771038d022600c8017002a022417f8e468113225c43483610599010e27c8860807f17bc52d40358816010c01a87f9168200fc04485fa807f00d43fc8015002e006426f840b10c200fc64440899016005400b8019184100d601a8d4f002a005c00c84df0816218440a8045007e13a43be87fc806b006400b80151006010c20580350ffa005400b801909be218440a84e90ff22cec13040358c7a037c205804309be006400b801514d22ce43e78bd70fe233bc57782610816137c00c8017002a022401a859b05fe231c4028cc105c10986361880a81bf102c26f86988087102c26f80170032005401f88130b8e205427287f90086288c06f4043802e005400c803f008a137c20588130b8e205427087fd0efa008427287f900860b3c1848301060e202c40288c717ae09c41308c6d0be617b43e787f1036e07642b581f30e761f4c1568ab8994b128c14a4c6d8816005c00c80151026171c40a803f008a137c27087fd172a10523bec5f518d9171e00a801709be0064430440b802e005400c840b00422f5435c85fa831f034c0c7812a876b12041da440b97aa137c00b8019002a102c40984e30ef9102e2e38bd509be005c00c8015008a00fc2058a0310c236ea501c4850821102e26f80170032005420587f909d61df643088148817102c26f80170032005401f8897096633bc09581930d82202a205c77d1b761554205477d802e006400a8045112e1df22e3cbd5002e006400a8045112e171c3fe8dbb09da13cc409877d0ff1171e26f801700320054022803f18d9010e26f801700320054022803f0b7a010c3f88a0317aa17342e38ca4808716f400c8015002e010a652cd4f18da1ff2648c3050d392e960b0853c9607134c0be8e588b6332445a34057974a015c07f85b0951702c406a84a91361002600480a1151630dc22b841c90a317a446a426b90e202b442842498bd2296c46a826b003e32941e286950a16144c37d8a5d0c5e16d40e7889f068e2c0c1248e28960726844b289bf1266374448b43ef8c5e196a135c5e914ba296c34a851319be0fbc6a0808704d5227e5818e8d13450d1e1a3889f1b05328e35885431c51223e44789b298af32142558b1d933e0e9c4e9426b8c6a09aa082c10503862e12581ce8d1605041608285e911aa2c741c98e3c90532634294897e8493395441486b7120625f44b3891f12fe227c1244829933e245449889af069209262448dd0820b17a408288d50d2a2c742898d4107de09240f3846e849309244144b1d99463a12082c5e900861c7c6a58105002a315c1248b1c9a9717a402185b50b7218dc6a58105820a36462a984ff09ad326e5468743010a0d9a40fc81f06cd2a3627c8c471441207e042817d0e8634ba36ac4b9073202b400e8a211b22136207bc91705aa09c415582830aea1d6c07b87d512660c340db8291052a02cc0a886d513c617540db88f7117221cc54689dd13d22ce4199860113422dfc2c083a519351b563a589a1103e28cc02386d513b9180e2888e6c8137180c04d4ea38bd21a7a750c96513ba343c74fc1d911853a760e280689d370f241e689f09d3309c43e887db13ee046c3b088c303ee044c14a4a8d836e2a344f44e97892e1bf274ac3a70fa629045cc8e019c0212aa749c9b1175e12aa748c6b513893a3e1ed84109d1b122c24489b296ef2ddc4df4ce185da09dc670446788ce11c42b34aad81ae0c1c2888aad0265060e24589ca81f703ec0c14e5389ae03fc7294e8b8d9a16e41e28af49d13073c2db4e879302138c4bf4e09936238244ea4e839d0626b2703ce0712f1353e00c8d4e9d0b178c2d94e53802a394a0d3c1a703cd331e01e8039198e2272741c99d074e2742740c5e51cb139fe01c8ae09cfb0df41c18d31045205641a14e719ce226642eb89cc9cf71ddc50c84090b7539e640486909cef070c2ca4e7593c2251c19589749ce70134209424384860692522c99f137a29144e944938ae2124a738c5c10b9a265a737c5d70bb22482736c0cb097139ae732866f05b139a64c38903130225f448f8e6512a129a62f98a689ccf39941e7866b15e939961e7868103b20b7407688f508d10ef61f78e58838f28745ae81c700ce0ef2428c85110e1398e5d78e5a9cc317fc5c0434b931a0d2c4b14e5f88da11c42d94249849209142da424f8496093c2da4e5d939e24444968bbd133536ae6d58aa4943339643bb8a190b69010e02180450b71394e00c80171ca5396e4d889a1129a24cc48b8bbd13a939662dc8c570b651e0631c878088df16d423785b894470c1c51146898d1221542fe4e178f56265c70b89cc9caf26f44d789d3133e252c498891509122ef272ac9630d6e2542710c01f16b9344e35a897899130c240c98c88952f09c454b4cff9b0e259241ace211a261ff440285fb17ae1fe43f888351bd127fe4a68cff1295217e42f88a511c627fa729c04500821372724c2d5157d2d6e08083011c922d6a727c9db13a615ac7274e518212225a727c5c3144d393651c87771479172e2e589d71256177c4cc4e4b808e02fc52f4e498eee0b22723c0410086))) (q (q (ReplayFast.packedGroup 6 0x42405789df13c619f44dc86690cf6275c6c185e5139e24b433f895f1aa2038403f801503ca31644a381b7033a2b1c48882e90cca16f427c83990736160c3ed87610522366c17f8989066227820cec1dd09a62bda03fc4f902fe1ddc00a8255049a16ec03f83eb09a639340d48b5b1af20e62070c0af13be19ec4eb85e5139e24b42de867d137213e433f895f1aa2266c334866511d622b4433810709b216bc68a8d0d0592251c1a280e1059e0c040db8ac51312244439d804703f61e1c4ba825f064621743ae8757141e1cc44e28583199e356c18d83a50339360e4f1867d137202bc51b89de9af30efc03381cc9aa335444f14a4f949e31a26a8c0af13be19ec33e89d7172e26e26a7c63d143d35364b5890112d224745de89709a8b24544d78d45133d32de042818b0aa632da1bccd4b122e26844a6837912f5352e35a87ff938a266c488894712ea0de62778cae82ef1ffc1bc8ba502ed281e0c2852b140e1c526a2c94b12622ef44e942bf857e1a6214ec97f120624e414e898295972b2c505436f86de158a69dc98f0cfa2602677c2730e052b3e1e78acf1435337e4938543126533764df8e65122d33061a88812997f273465f899895e32bc400a4cbf928a24ac5de890e991313fc5254c739386122c4d44c6d924e122c4914c3d92ae12444ac4c2d937e12444e54c219af226c2609c6330cbd2f5e3b487e30e161d943e9856b03b211a40db878707ee2f6a5eac9351236255447f8bbd12a52e3e5c78958973724644a0893f126a24dc47e849111552e3e4e08995124e250448587c713491df63be893e96cb0d446474011926e25ac4b8891d002225a25a4c90312722ef44bf4b398eb606dc56f8c63164f24742ed8968963f0f14744410392f609cc4a64041820601020c1c18313612c0e4db854313852bbe61e89c095db094c122865a95cb24b449886b512652b662f883b69573064c6358d3a951324cc35989308d17099c34549f98dee1f443d48a27051612aa470c1930a2a15a20cfc5730f86067c2d248ab81da0b743da8ab3169506760ce84ce85f3034417c82a2819b033403e4407880e22aa2d8cb5d0d2e0c2c5c785b1038e0fa46a848c7839e16e244bc3930b6121a60ab824786fe0e14123826c90c311b4424c17d0029090e32c865b08fe0e5412185fc8b7311bc2dc8b491aa23882319c6310c6600523ebc933097a126c6af89a10d2e297451f869f059e25344b287d715fa245c02380bf01da366408f8a5f0e26073c74548359a1e27544ee89650dba24ca40ac6b713051b76169827107b21b74505481384f231cc544464d8046193231cc639164d202e1988cdc900b144418380d5025d18ee1388e488bcf13946168b8c8ac32bb450f455b85f60944041817b03d23162223c48b09de32142538097017a02d465f4443872e17f221cc57116c90c3e00a81e1041218ec12b42a78aa6158214dc3eb09aa154426c8b0309a9088642489bb122613a44ce41e79a2e3512056c0d70a7612da00ecbd9100a137c26c84d502fa154400e801518fe042a00ec11d17b2137c40284d9020e007405684430036079c26c8107009a13540be801d015a006c2238e0b054e0c3c10f81c900ce08841e0841108ca156c00a8425070209542fe41e7809a135426c817d088e382c187829b18ca0cec6a685bb03ce211404385fd08720e54208444397b2137c40284d9023a13540be8443088f179c405444388862f6426f880509b2041c00d830f04d5110e00d8bd909be201426c84d502fa0474026880b0bce204c40a8447088520560568c649027089c0e4480b9cbe3962402cbd907ca047608e8913135a13bc4ce480393c227144d58315990a14a418a407f83ba16ec3bb817f15c901f603e807e81031c940c3407f810201fc00a47fd9a2e15a23fcc613090619623f8c9f90d211f3e4d88933122e253472d82e91bbd1f1e05f84ef036e0b4c1388abf0f1220b234dc3090d351dfe28b8a328eeb26b429489c68c6f18dc31a8014801f003c26e46e58a8627221c8c3e3114d084e372869083431dd43e2881d063a0c6c28e86a903420e442158213099d1df648489251326268c5de89b48ee3274c2ea893080f713ac03d474792da09e44ab46c99cbe2c0a2fdc0ed191e2acc61845c7807200ec461888a89871d1c365813b063d102e2ef870b0eb22aac58f84008043111c25a401985f60a8a00bc04702dd005600c8017002a200c01085fa86c302bc16f81d919cd05b6336827504ee1b3c5b186fd0c52168a044c2df015e201c4fb81d915120d341a782790d9a29442618c790df9017e40389f7015e076416f880d0fc6173c2d1866d05720ad40b685710b4e3004366870b00be03b40778c750d8e304c119403594822e6a016c717017e00b2010c0210d662f52010c019002e005401a8021011217ea170c73b0fbe07cc32186c885b31e7c26340ab84e6124409d80e701663144055875e84c31a0456c85a681131ad440140459cd619ac16c40438bde1cd201ac0170032005401a8e27100500d600c8017002a2f5c0448805006a01144638305150609842de85f50bde1ff43e782e1102a0db4021883485c31fc42de81d90bf619fc01a8019002e00541e78a2b0fca1e7c045877e84c3011452e88c6822f0764169827101da399c55988c2808b022440285fb006a005c00c80150f8e) (ReplayFast.packedGroup 6 0x11601985ef12e624744a78a3714d225b44b4810f1202011452e8966862717142b587d31196333c18945b189d20f3c24886810f1e1edc2648a5101d605ba189c7d3055a2f7c6668c5113f900ce019897312f61a4c189896d0b62253c717850b123a2cec48086c9126e32442fa896909d2185a364c96d1202033c01889688c2f25cc4b885b1129e0c4c4b6897b0ad625a41e784690fca1e7c045896e8b6300cc6218e32862725ec01984f90626292c7174313806613e44b8869312e625ec33d856b129e38bc5758b930b36385c36a891d120224dc679839b03b216c42c140338626253c4b789731c660bfc019897b12d625c44b4861714fa25b2189c31312e625bc480897b12d638b44b38693055619ec24589710ad61b2449b8cf50dee1d5c679863a8d93329c182896d05ae185c4b4431392f625ac4b98e2f12de25c4184897b0d9225a430b831312d91b2671286939c0a25e230bc543103614a44bc46058362121c62d413d83260bf41c140738ba618140da8b988013122c28f851d001204f4039841c890f19ac3378b7a88c7121c231855109a916262b5858883bb009c0ee416d8cd205b2301c6831bcd16fe05e8a0685c316fc17045b185ba3a62237c4bd08dd16263408ace805b13c401645618bb62f5a249c6810925141e13c8b6489a71a0c36e44658ac22cf20a0c2e51015045e3418a0a819f1a0c08b407d819e01f2085c14100f9041e083807c818f031c03e40cb819601f2064c0c900f9027604e807c8037006c085410d803604321b8c9e1126226341b8899e86df20a44c141578a7631f40ab836e871306741c4439985be24c21c4c6111ac10de64e2824793921ad44e5419d8c22185c4428159143e29a42694159833a05641c48619110a18442ff8a1f1c2628fc525801303220bfc2f984df09fe091c19083790d6a251c48889ab017e200a1bcc94b126226bc48a899f137a25e405f82e919322aba16cc0e1122106760ac83890c22067416c89b11266272c4a689e90026245c174837885b31844285826d9496287a0cec61119d6287a0accb9502b105de44f89c912c626bc6b68915137a1dac07684e50a860b620acc1590732343c1c48619110a185c30885ff0b9606442698e1302ee27a44a589631262383c13882d303b2282c3b487670fc620942d386b1078a348c29f8cfd137905de0bb86b501c2251c496891112be26ac4e2899b1c2202fc2778271159632120bbc8b910e623dc4a689cb126625940c189b1134214a413882d314161d9452088190f861aa42b983210666091c2238309122d05662c48b950a0e0d141cc83890c2230840ac802308ca06720acc6110712141c2c4839902b2296c1a28b95110a0644610889f0c32185c2d8826d07060b3c0bb87d7137d16c60438083090e2a620acc589172a141c1cc83890c32221430b8611068a30840ac8191048e1196167817713d20de44e541779a9628c20accba502b216c41c1869302ee15a423285628b6309b40438083090e15a42b284ff0aa916265ca804f068a0e64442818d06120dfc0ae8cbc8a0f29a41cc88850c2e1844269c53b0a160644611434b869627a2268c983091625fa097c0b101c604ba237c8b71ace1cb42638a1b01da24120e1c1c303510e663088a1e8713184450f86171a620c1430c88850c2229742c4886905510c8e43c89a8862f27a44bc8963137a24c44558914819b313406682a2855f1e0400a425b95521a420cec44906fe0df40ad822300d103c616f80af101a201c02f87e313ee1b3468c846901e219ac3368c7917722c5c37e41718cda13841e7868109161edc3ef8d7d14a2132412d85a50a8a029c157823f15c1038650f830913c601fc0708171138a26ac4f08529033a266c4eb8b9313720f3c2a184e10da202c40278cbc844b144434a417193c2278c35b8b3b1311043e06a8307009e2ab4087836d10f60eec58c82250549043e40283070a222ad40b8860309a2043a161c2710ad60b4c2e28b6c8583076416985c514910afe18485190d31067628c819c83bb147c28e8147071227f2070c01313c6257c07081dd13720c2459d883113562edc4e788651336138428b859b128e24b402782d3197a02c4669425f94b22dfa12ac271036e2eaa126c5e516660c642f28bb10a221bec2d88b510b710776283819d8e42278c070c9890d6e278203fc0af13be278c33d867d0cfe275c4dc895f00fe0366180850716ce27ac06c88890339036628389eb07da2d9c0bf8b5a80ff278c33f895f0cfa26e433d89d7015e277c06c80e100fe17940ee81091b21077650c846f1cbe0b0c6a440e193c619fc4af867d137202bc02c89de81b3278c33e89b9015e277c27f80d913c619fc4af867d137219ec4eb80af13be29fc03f84d509b2179436440d993c619fc4af867b13ae02bc4ef80d901c20c5c2d78c5881c303644f180e100ff35444a3807f1356199c72e40e18cf6275c057831913bd03664f1867d137202bc27f89de80ff278c33f895f0cfa26e433d89d7015e277c27c8d830bca038403f8b691a5e16bc0ee8c5907321024032844501b212da0eec9e30cfa26e405789df00fe19fc4af8a2109f20afa03fc9e30cf6275c05789df0cfa26e427c867f12be01fc6cf83ed09b20b0434c407f93c6360c07080af13be19ec4eb85e50cfa26e427c867f12be354403f819d09b2)) (q (ReplayFast.packedGroup 6 0x14a4324894d19ca156c1288d0b01c6362426480190f6e1eec19088190eb21aa432284028c930ba423bccaf006510365d789bf04ae26844d88265122e13bc05589d51266177c1ba89dd0bca1f5a1bac9bf12ca03b41e781d915ea31dc3df866d0eda2232132c5170e42353a055c9e90aea095c4d089330bbe18f43008a1f0156329c13280f7126625340db8575134226c43e7878917310996499863d143e02ac653894d036e13fc30082571342177c0278b3b0612292c4d88cbd12ca2e640588a70815718f450f86010aea095c4d089330bbe013c055851716760c247048d5f197a02c42cd8e9304be2532055c9bf04ae268448b84e90c7a287c49985df0c0215d447b8873117200cc206894d1cc6040c0db832b05d21b0c516896515fa09943ab89cb185a0954076839f13ee1b34055856f098e08f43678374881b15d431e8257134224cc20689dd0bee15ac46a896504f23372206c63d143e0c144df82571342245c2748933008e177c30085751a56282c4d88baf081a202c74a887104d61cec3c780b11472272c5c18c85039e14a432487ad03ea20740d586a906422a4a206c9bf09d2011c2ef88f710e622e44b28afd04f20b740768c5d0eee301415b856d0ade1b2c39983cb08ee2fca0bac53902e9095e12b894d192a17d47014257992a17d412b8c950bea144c525896513c62e544ea802f13ba24cc4f48e0d13d20a0c5ca840c941b09c437b4a0b9a56166c2898e08940f03ac07389f093af2fbc6c687b691e3164c0d18b5c911b26fc4b28afd1be122263d486cd1861221652e8cb290eb0f1446548478fa62904700858290072acc64746c39886358232ece0f13b5190e1958a968c7f0e842c145af8bc20bcc34845ab89d2022a231c4f90bca17cc36a421385e613cc0238212871b0a940e288750545001e06280071c390dee1e3838d18a6044c20043758a82151437e433f850634ec33f8951123e036433385e9172e28dc4eb424f879e13a445d421d849e087432e4245876616520e0c1c1067e2214122425793d2263c36189e281ef27f427f80f719fa13642a98257077e0d9c444425781ee33f42a98551002a28dc63f85f6832b27f427f8c0318fa06542b4868d08c503de51b81a901ee322450f41a989fe309207bc4ff0d320b3c51b85bd035227f405880f70736211c2048c9b00ca019c346843f07da16ac2d789f502ea14fc2a9837506f6005412b81fd19ea00cc57282650c861ad44e9894b12c628c46ba867f052a1d743ab8a0f0e6e2dfc31f86b08c8733d44e7895f128e39d41a881b717463492132c9e913aa25944a688f113c503de05884ff0d320b3c51b85bd035227f436a84b5111a0fb42d583eb0b5e149429c8d1718c20c2c2128d89196e288400a853f04ca00cc10285fd04ae17fc1a28ae50c8627a44ea8965129a03dc56b464399ea200c4e9894b13c224544cf89631aea011c33f82950eba1d5c385873703f6190c35848038d6a273c4a38e7516722b520d4c9fd09fe28dc4018a7f0a7217dc1df840907d616bc25c81a900f90efe27f8cfd09b2154c1b38df7077e12e24fecb93143d19c6338876110ad27d60348d170abe10fc25a49eb8f4611e24ebcb4912f923d60ec88f5157926e60c580148d0b1a1450649898ad60e9c5378cee92eb25144e189a9195e243a1dece1111fa0b7449a41e18b7225d4043808303c20ef4740839316b925d65a985b8888f14a42234973921602fc4d2496f93ea11e24b6c4910a8a03ac263496b8aa6303a11fc5a5047e16824b3c4ef0d06309c253827b04fa1ebc36387591995253e27c830105f61b5249bcc351a2d2106057849109ce210246ec5c504e206dc148875d0eae1f8c4fb8abd0d5a045a465c67d1621231e29486d0911314e4574447b84d2345a1b9cd3106e611ea43dc51518d521e61ae835f002921a6698837f06fa06441348068907b13d41f684d4905311141df4781907a0b12387c6270e1d1b2665884a7091e320a192c5e514b501e617f869c806725e470280118f02144c28b80790066092427f8937170e35340198249126e1b24480807912d613fc4b68c690f5a20743d9876112f200444b3832502821aa40d58e60802313fc4b68033049217a403c896b00222f3c57d407980f2259c0198e230c2e25d203cc03300f2179439a46178a1628ca03cc0791052240401989710c2e25d42f48d2d0d2e28fc51b8969164e247467982cf129e33d457d80471ad222fc432c1cf0b3920a659d8e3280f300cc03c83050492381a405c2fb03c6202a0d4cd17037e081c0d4480b858a28e4086c17b021920162858a7e9007142c2cd8c03015a05d421f84628d9325ec4bc80330d9225ac2858a331bfd1e06519803288170bbc023870b08162d5446e477781ce02d4396c4ab19da047a008ca3f126e240405f896909c2122425e849b129e33d4076893705aa25a4019891d00221b7602388c714bd1b264bc852912dd011608b866d157900ce0198b951c6625a4022896b12de122c01989730c2e25d42f78bcf12f2253c294868314b61a7c4b68d6909c20f3c26487b7148238fc6d5426f8356037a022c04518861b22122c207045606a4122826e8d9325ec019850b193a25d435e89668d27041c5464045808a1a4a30bcd1312f501164a7891d006625cc2f78d2d0d2a28dc02289690a2225b449b80cf1201) (ReplayFast.packedGroup 6 0xab4654868f1509085617888ef10320aec19586a90bfe0ab42c8858f03560e6c56f868f04290bc646f848b10320aec19586a900de01b4035805500a2014c13988f70d6e1ad446788eb05e22dbc33d87c30ad6238c30685ef179e1fac52d869f119220dc37388da85e323dc35a88eb0d6e233c156832b04e617a434f88bd10ae230215dc52911bd0a3617488c0842b2904253848b11bd07a61dc8509097105861c58b9c828710d421986a8824b011c5c18451086210bc35441138b0e16041d28c5f1942066410a86ec81d3099c0c98dd70706008c0a1409980ce018c29e408981d2026400889e913ba279c4998d35139623dc43988b91a2e26c40c18113174a111459f8d61032625ec13c81250ad6275456c85951342013c14f8aa709da04cc0448501137d049649981d90022279c2e787c30eca1f7c40482b90b4a1a4407184bf09be26fc092812c8227345c0c189b101d227744e58113137e140415181258a4a057c0648069088a11040b089a107ba104409284d882c300444f38933154e13b44048a411515044e00889e71266173c47b88731172138c348808912f503a616789330022279c175894d05be0bcc178898f01d234c421e81610132259448b81930022358434581e90416044c1af88790c660dca089c2cb01fa1a22074c9330022279c175894d05e6245c178898f059e02640c980e902be01a4222843d1ac2156c1bf8d11054207242c786510bf903a6499801101d2279a04cc01113ce24cc011844900d2057c04c80e985d60c4c4a6409981d21124034815b02be051401185ff002227a44ee89e71266173c69a8525167e358429d89b10306026412c865704ce044c15d896503b20a3426f84e30ace1b144df428d967e1a44404880d1482206438584a90d5207cc0d5828d129a0c0c15442bb8022279c59f8b73137e138c348897b10122064354832b05f22532089c01113ce24cc2e78917009a13c450b8691129a2024406880714821c2c3f189f7094e12a41cd811318f62592089c1d903f2011c08989a10572104c33689ec81d31124034815b028a11dc1c38d170133008c00889e713d214944ee89330b9e17fc2ad8b3f07020d143608d3511ee22e44d881830b62245c2788a170d222534404880d100e2a4452088190e161f8c4fb896509521aa408b81d911f219b413c82bb0b46169419b80e9022608d422d80988b6317fc6eb830305fa253430888348ab700444f38933059e0bc41c2898e88ef004432a8d60881b29d446143f78b9e17844d08bfd13b90e3638089be870f00446b043758022279a1b3c7630c650cc6008893305d6279a189c2cf05450b0e4b282df126509962b7825784fe1bda11fcd9b1b2a0b1a0ccc14d02a2048a0cac5f314cd05d611886090c161bc437a875504c60cc462881990d9d035606a838c824f049c546414189f228cc54d86d481570b0c3ef40119266095c4d0801913c602ac30b850b13ba17440a08a7f12ca043c48b8265153632744c780ad13aa15ac0ba83bf078a28440084175890605d20a0c257134224cc00c89e30156185c4ee85d113d2253439a85ef13aa06dc0a089bf079e08fc48b801312ca065444d898f0fbe0ab4671423f93c6185c4ee89bf079e27cc39a85ef13aa15ac0db89e90ba223dc43988b9008e09941748c43131e0cc44e5826d052209d418987df047d09b61e7875d055a1f8c11fc23f0b6106162e88a9f17b50506499894d0032278c05587350bde27540db89e90c2e277428582570d320b3c0a086d507362f6c3ed8761110200420a0c0ab0032278c30b89dd0e6a17bc4ea856b126606dc12b89a10ba2142c4f48b3b0026263c4b2833105862b2439d87df05820fdc44d40ab8032278c0558a33028225340c1801913c627740558257126632744ea8e091cb606dc2b58bdb0fa2004c4b28d0f141905064d8801913c627a44e58529030627740558257134224cc47b8873117229fc4b2814106da329c64e8135122e263c4ea8e09008e13bc2b587970b7e259c3048bf0828300644f180ab14fe26c44f489cb0a52060c12b89a1126627742e889bf1abe09941e789170df617bc7048ac1113502ae4d8801913c627a412b89a11266137c27f8517175e245c05589dd0ba209944e585290282253446a82fb0bde2c044ea8e09035615ac56e41418c9227a2055c93304ae268428b8917008e13fc5d789bf09be26c400c89e313d223dc43988b90bd209244a68e63017e0ba42dc80ab11e21ecc3d6839b0e361d8440e87770e5a03b44b28a3f03c6263c0e38331030a05041c381ab178a2e0429881578bfe1aa2055c9bf129a16e4603839b11e1006631e80190a1609b412b80ab13aa0064285831913ba055c4df863d1266287c0cac965032a2682132c965137e13a41ba866b038319bc73241958a162cec2cd8917019e25320abc0ab13aa0064285831913ba18f44f48257134224cc2ef89fd0d32245c167804702ae25946878d4f03b2329c65b894d0daa09c454680e306ce00cc15c8c7d06561d943b4852510321c2c32381f882af142c34c83191496253c53f896b07660eec349819502ae070468b4019803213fc4e58699059e095c4d089b104ca245c27789e91a9e329c23b894c803318f450f8baf137e095c4d089b104ca245c2778933008e02ac4ea89e90bbe103451f82ff0bca27744f983cf1396))))) (q (q (q (ReplayFast.packedGroup 6 0x27440d988b1005206ac40c8bc5045e14d45fa86a8845f10e45c289d8833706a4359892e824b1acc0cd81a9122624bc0d4838b138e16f410a82ad10320cac13981b705d2274458a8c510be2178c1dc899d13b2050c29680470d5210c42158125079a151c313845f0f1a0ffa092c1a907160ab4139832b036e274440c89c7042a0ba458a8c51077214b435485ff035616541ca81b3005222c40d685e31a6a276421c86cf0e921dcc18f81390d8e1e8436585f1133a011c0a185bd067e2f845b1823b1b8a08b4117862903fa00540fc85fd03161ce43a0864f0e6e130435881250a7e137c2b3419b83522064195844d056a1acc0cd86a9138e08460d488b1071600a410a8773065609cc297852d07860c746bb821116890f0e296852f03520e2c10a8273027624bc1dcc8b1005206dc5e289d10bc634d421c89d8833711fc15a86b30352244c45885bd089a02141c58029042a0ab419582730bfe1a844e3819b027204ec09b83b90c12274431985f10bc6197c61a892f133a34d44ec825905d2215c0238439052626b45b180b11a2e07e463e873913760884366808a83370e2c01482150f821dcc1958273063a35dc357835506a6066c74b851e87730e2c10c81a900520cfc10a8da317e90ad635981a9055a0cac1398913056a376c4d642b583520e2c139847f035624bc0db89d1077211c42a889c70cb226ec2488e5f05690ee623f83b91642165c13483bb1a2e3794034438b83520ab41958adf085e0e2c48982e9125d0ee630e87191a2e37921c5c38b035209cc19582ad15be0a5c05883c3085e279c4588679004e0b3c3e088191482064c497844105a625845b9868b01fa34e44dd8015089a0ee44d684890f86055c2f885e3138e1dd44ce89d90a86147435484e10ae215cc2158b2d0839055e23f88190866055c59285250d5217fc318865882af11fc238877502ad10ce23f8dcb11c211c4292815782ae19621dcc47f0a1a30e4683804f08da0ee42f8840e871706a419582ad15be10bc1c5896105a624ba1c5c27303520cac1568adf052e02c41e1842f13a222c433c8027059e2064520892f05d2244c0c98b730d1634e422080fd002a11fc21985250d5217fc3198c351a2e0e2a220c129025a1454027438b938e26b444f838a8867064c470856909be14344d68e83113e1dd425343dd83260f746eb442f85d62a221eec47f16421984591864c878706a41e1433f835218f46b042b593b229cc3e186110ad62742137c50119e108ee458886b13e108de0d482ad138e249c6f689c08353004413782371886142c15a831918ce29a4156832b04e608ec5168a4d03521dcc59d86950b7a0cfc35a83791c2606b416c88ad12be266c21c8c5106a2076402386cf1b8a045c3a487690e1607e41178bd2856b08ec0d482ad0d6a340c4e7423b846e09bc62181a919fe0b5435a82d8846f287c0d4c26f0d6e06a411b8043130908de13786b70352142c156891f11020ba41698b4312a106a61378617042a1dcc156832b04e60a0c6218c6716760c8c51681ab067e220402189c1046e22944498aff06a206a46e242378872037c4e641a9855a310c59d8323052602840a381ad016206ac526861718ce20645e286cf084e14b43a486a90bfe2f4c11b823b056a1d9c41286b1169a310c59d8aef14b62bac0d483be867f0ab4195827306460a4c5168a4d18ce08543b98819123623ec441892b124e2bfc1a880b308723714108819b099e1b1c296872b0d5218240de432385060ef448d82d511f50c4e4c18bcf12b10b5e483843305d2248a137c6b710320cac13782d709a20dbc4c1897f0d52287c1ee86b71096224419f838a85af09bc156832b04e60c8c2178313059e0bfc51681ab08660b5c2f28593005e287400f889688670cac1398293145a0a0c4408b711b4d0c4e1378323065609cc41882d70d6a2a0c40c832b13560c4c43388ad00fe14a41c586a885af269c16b8e30885f1a7c2f486b501c10c8e15683230d3e17a41bc4323934a0cac139843284df1adc156832b04e60c8c13789a51382260c21784339216215c493442f8d3e17bc748426f86461adc156842f12fe269c6d785ef179e255434f890705aa09ba217c6b7055a290429486b507ba287c16c864318d2257c6448e2a87bb0cac245852904e60f744c282d7855a2904217895b05fe0b5c4cb8929009e215c4868517172630e44da80b109c23212217ca97121a0c24712804f125232f4169862487bb206419586a90bfe0ab452085ef0b1e16441cd81ab094e2b7c26f82cf0d390e1e33d807f1a1e27345e7898686471adc40c832b070e218c4d488a913860c8c63989870d520e2c4f98c891a1d0e2e304860b042a1dcc156832b04e62cdc62d856d0af2133c18f8bbf1a090e1e35b832b04e619ec2b587c309a20c4c4d28c6d055a1f4c0db85c509420a5a189c89f055a0cac13982830916369c4918adf052e0b4c17480b112aa2dcc4834215842a233c146c6b711ed09be1378a2c842b085446b82bb11de0ab417c828d145a06ac46081b701be238a17cc8eb05e31ad447b428d96760a3445e42bb8d6623da10ac819065609cc15d86a905e223bc05786bf11be122c3e182f911c6085447180af09161f0c475887700de01b40358055105e01440298a410be2178c4698b6f09da10e42b9848f0c1a1b3c3f442f9815e) (q (ReplayFast.packedGroup 6 0x22840d988b1007a00ec2de86810032229451587e50f3e00e424884cd03fb150c0084019836622c42f788ad0b7a1a0401d8039007a006431085a70fca1e7c45084910a8613320e6c4bd09c2331a0e5c1cb114a16f42cc803b006e220c2fb878718320ba444882bf10fd072e452856b0b7a00ec01b85f5112a220c3c38c1905d206dc5138bca836722d435988b8828f09ec721409380a2131436887b70a4e1f4c52082ad0f9902466b1899309da268a047c48f01de2222046c6e5137901be2988b2e80db14e461d406b8a522a92028c0511181015629f8dca80a323dc028814711dd0146479805105f1014e05f84ef0fed014614688cf00d601b4029806f00a201540498b6f011e06cc4628091011a234c2e881cb187e239c1cd8b93028222f446b80bf11be1fdc6768c84839706cc46281cd0f1d0236035806d00a601bc028805501262dbc046808f0bea38945758a3f117a384446d88b7119203b40ec840c8123137c3a5806b00da014c037805100aa024c5b784df149623240ec8683118a09c41698091011a234c2e881f90e7228a44fb82b901c6072c46d84d90d2a0f142f78a2b10bd072e464806b00da014c037805100aa024c5b780cf09c222f459d88d683670a3446781b309be166a0d9c28d119e3914561806b00da014c037805100aa024c5b7885f0ad617140e588c903b20a3446788d3194e06ca0e5c28d119e01ac036805300de014402a809316de28fc52585bd0bea137c46988f7194e236c6ec83cf0f1a1b3446588de8367236c6ec8681079e1b843c641a3875a12d20c1c5d90d21024e0c1809311e6068c4678a1f0d82092447741a394ba06ca049c8f305f2024c0d18b8511c5068e46288f30346073c0e5873b039b085446641cb836e024404681f103ea0b8c17582e90bb6233c47788bd1c4a234a0d1c1830b39024e462818300de01b4035805500a2014c41981fd10be072c0e681a300ce089c04988eb0c5e110c2db409391e6060c04880930c02175435f88ef0b6a187c32587f5035223320f4c61103d22faa0fec833030607f40ff8beb11d507fe17888f283fb23cc0c1858d05f207a631785fd08760e5c3bc418391e6060c0d9c2bb11dd060e2f482f882c31ad400841578b36287a0a3c6b311e5050e4e488cb137904960e28590820330040e98a2b08b60f5205bc18b0aba304a04bc0691a2e1c72014c7190c3a363a003c32b04e620641568773042a06a419f838b035600a404b89e71172278c0578933066237b40d6829313aa02c40808007028a2c4c52b8b8b028e02dc38c86a9122e26c418e8d7707ee064c28681e9047226840278b81139604ac61c89dd01c6259421c8ea103b20d3c36787691d361d243f18bb30b49001e08082ad065609cc04b8331052602c40d489e7126637b44ea838b035a2df4057833f13c622e401481ab042a1f043b98819148204940a186f50de21d3438384970f862fd435485250a5226c40f489a118fa17844df84e70d22203440387590d9a0c7c003837b099d050e198829301620a0c0a1852d0d5217fc218842b02ae26c40c18d6b0a3a129c29f84ed1b9626820abc331126607a41fb89a1009e16545c083b3027e245c0c9850d025630e40718ea10eda204434884e7137e12dc6f180ff1a7e14ec103863304d21a2432f8461072904fe27981ff0b5d049604b89ca820306a433c40a18a1231aa04bc1a90cf206a4359892f03520cfc35989df116204941c58029035608543e08773055a2064520832b04e606dc0d989d10202055c16782fd052625840588aff06a2051c0508dc5042226740fe84df0a1a14044d689bb0912025c36c86f5178a1c8c3a6816117a60ad40388529027d07f619588190f8208540d4833f071606ac01481250d6606dc0d982ad04e6055c167829301621dcc17e896115fe051c1a88dc50422013c4ce81fd0142277c4e88101035a064c0888a4102561844117849b138e1dd43548bf50856109c24580970a3a138429f89bb01fe18cc22184d4845f22c40628705138e08bc36342b5835a06cc4ef88b10052290415a84e1150d08464e8819313be12146e585150be210cc63581e90a7e149435485ff0cc6099c00a8553138e227c28e842b17e9055e0d4838b0356049419f86b313be06dc4e88101032608543b982ad10322904195827302ae258457f82d3052602c40a380a10882038c5a5876b0f3e08442428dcb0a2a17c42198c6b01d22122108c44101c622c4014899d009e04cc26f850d0a0226b44dd848918a6025c5e2415783520e2c0d58125067e1acc4ef81b713a204040d681b3032622c401482150f821dcc40c832b04e60a0c34583b91376055c2f885e3138e013c4ec84910a860f3421c84c3089a2f8410880030d52147421584ce82af0cac40c812503520cfc35989df071606dc4e881930d160ee414183c3009e0f3423f83dd02ae09a428687fc879b064c3458879002a04f41bf80fd04d2312c09443c3832614542198c6b10f204f41bf826918910ee660b804f1b9617c4219819b8aa60052080cd39198634d40808b730a020bf42f18ab902be2132092c1a91ac20e2c0d5833f03520854156832b04e604943598913033606dc174885713a20a4c4d680b1077234e469a8c7d170214ec38c43b9922620640d581b713a20ab442b82e918a22c5415a86230d5214b44e342b5836e) (ReplayFast.packedGroup 6 0x14464040178032014400b41bb80a206ea215c0511cfd1036028860e8817006427b440180a200646f043ff803236da0b7c051003205ba1fbc05100321cca1eec01900a2133a1eac01919410ce6028801906710f3600c84968787014400c8af287730064028880086d300640288368875b014400c87fa872f0064028878a872b014463a438d80a22d621c5c01917690dee00c805117c10db600c86d6801b0064006433f80321b4a192c0190d950c8e00c805116ad0c7600c86ce8623006436342f9803201444f742f18032014437e42eb80a2006437c41158032014408a40778032014403b42e580a21b62168c0510de90176028805c857f014437842bb80a21bba136c0510dd9012600c804882eb014400c8543079e15ac48d81b710860c8c47f804709d209b40c2858915622bcc66683a5073e09dc3e887390ff605d40fd42b5879e1384368428d9cde2dac494427b8bfa10f4221424d8a2a39ca086c2c9021a0b12121cd1718f908e651c8c590026043210fc2d9125a271427482078922150c45541ff9b1625da044c08903371a1c0cd4195832614140ca8c6a83371414181819b032a35820e5c8d9039106ce4e28529135502263438d6103661204470843d089214e4292851503261a342b38067039607341818ad9011216f410385fd043e0a9405882150d660e344d84089860607fc292851503261964207862f10c20fcc68f812d003e02c404486b3042b26f438089ae840f18cc328817f070506ce6988303040e12140d942078d0e35820ffc515032612140748c6a839b2a2416f81cb92c61acc4b241b38a2a064c6358d0706fe065457c817f0aa9066e0c983030ac6081c4708551090200546988e38832b121468380e9020b15440cd403d832621ea01dcb890acd006600c81b280731d8c01bc6371a85006601b8895003200bc4544037839622e40ca889d006e13a401c4037839622e401b803990fe041459d81fe806f22e40ca889d006e150c4504037832a227445c867d007200f426587bb0e16085444381cb020a00ec01b8d2b1122220c17781cc842b00f40ca889d117219f401c84cb0f761c2c0e58105007600dc586888b188622441728883039b177c55541cb820a00644548617115904160ca889d006e00f444c84e1020a22941d388b90cfa07343dd87590802176c4414105820a21fc00c88a90bca072c34f88908397041443f8195003222a41b2824c820b00644548105059e20c408288a50396221c1748882839722641d38105059e065444e84e1091200644548037007a0852082c195113a22642708489003222a401b8039007a041444881cb114a0e9c39680bf110e0c1410aca83115a174c200878f0f1a1b3460a8665108d072e44c8195113a006445485e5042a29744434105832a227444c84e10912006445481cb114a179410a8887020a22b4441840b0f76305433e88b8842b122401b8039017e047c39687150e260e6c15686cd0b2630540d58669157d072e0ca889d11321384244803700720e9c39680bf110e220c44c83a7032a22742708019115200ec01b803d0bb610043ca811b155609244564195803222a401d8037007a06544528b97112a072c43f82151122220c2ed82ef0472226427783a708021e5408d8aab146a22b211cc01911522e5c0ca822f89f228cc07b4215910613fc00c88a9172e22540ca88a50bb6072c43f859b110e0ba460c873b0fa6085444582ff15022264113c4ef017e20b210ac195003222a45cb8895114a176c0e5887f05d2306439c89f70e7606dc01d803904e21f1c15c83111131072e00c88a9172e22540ca88a5007600dc01c80d906da222c44382711106072c16985db183206dc448873b117e2cec3e98665144e22620e5c36d110e006445480d911160b441388b97112a0654452803b006e00e444185db036e22fc33f8010832b006419288a88033006433d88b88033072c10a8019113a06cc0e58195112a174444141cb803222740d9803b007a072c2b588a5044e169c45c8621007e22b20e5c1b30032227401d803711da1f7c3f387d30236089c452822f1106072c60c878705d2224434d887e845f06cc44388ed044e22943ef87d30fce006444e8599110608bc44582fb14fe08e45408503035622645138894845f006444e81b306da21fc3b6803b00720b7412142278fce1db408d8019113a06cc2cc803b006e00e41138887110608bc0fb81ab0472222c121c2b904f200ca11cc36d05f62a04580422f803222740d9836d10fe220c1778ca71121089e3f3876d0fca2a541138899045e222c2e382d3110508be0d98019113a065444a803700722ea443f8883017e13bc6e042278eda046c0d98019113a00ec01b8a37150217bc16788ad1106171c55582ff112106ce0d988b0842312142f88c70840f154c6d240199172006410388b083fb05245ee4019807a00ec45084910d0200e42a184cd0f761f8c00c85a9042222d200cc1fd0032166430f8621115a037c10ac8a50b8a220a06fc19d1c7a090c06f4211807a00ec45084910d0200e42a184cd0f7e1db400c866d0ad6229435a86b7115a22445e7888b0dc60ae20fec8a1092200643408599007600dc01c803d036622c40fe84cd0f761d643f18a2b0b4e229430f819d0b1e0e6c45c8621115a196423a848507fe2252103c6b3116907fe35e88908033))) (q (q (ReplayFast.packedGroup 6 0x276c2b580cf091630a2017c99f0026274c00d89af0b3624c43e3894a8037006c696802e8037004c4cf810f003603dc01780ab06f2047c4b18931022609e44bc411f89f205042ae8694822703dc4b180ab13b6076400d891505ba267c08783790026274c2b589e9131a327c29c8769077e1f8c1e28468821f03dc4b1801313a602ac4ed856b1ab2006c48a89bd1262070423b40f78026274c05589db0ad63564017863d003624544f4886f100a00c44a58d75133e1eac498804701ee26f46df84e9030a0e7c1d280cf011a12441e18ab1169e1e3413a82770c4e100c19289ea81ef00bc498801313a602ac0188c43131a20146ba894b0a16006c4ed86d507362f6c3ed876110ba25e2055c617005f006c48a801313a627a443789e1143e142c6218d2b0e6a1a644b1894b0b7a0b3c33f8271126235d405589bd01da037c017899f008e13a45e380b30176033c2488c310f6e1eec3df87d3055a1f0c385871b07aa07ec04d811281bf27a433f89db0cba15ac47a40ab943e142c49887350b7a34ac4a58c4312c6004c4e980f7005e276c32e803f8ad602ac55e401b96822cec00d82250a2200fc087830708c900fe4c6893112c6276c0ec89e90cfe004c4e9894b143e291c2fa8561133d006e59d82250bd2287a009c01301be004c50f8b95133e006c4de89af09c200fc2f28013131a09243bf894b122a047c49885b911e20e6c52987b30e360dac029411f807e1dfc1248b95133e006c4de89af09c2179400989e90cfa033c0bb85b903c623c40e3839b0726294c5a387a90c3e1cdc651403f802600fc06fc043143d00fe4f4801306922e5400d89db1b7e26f433e899f135e138406781430db6287c41285ef01bd004e01f89db00362e5408f85ef002626bc6218b3b1a5608ec4b14013807e047c2f7865d172a267c4ed89310ba2006c6df89e9011a26f433e8d7d0f761b6c3f188250d62169c1a281cf03b2258c17f801318b20b2c48a894b008e02fc17480e30bcd047e498803f13b6006c5ca8a5d0d3e28fc2388962807f27a400d89bd0cfa2e544cf85e50b1a258c498873514ba1a7c4d7894b0b720ef448a8df904e2073c0768e4a803700fc27f831909fe055c5ca89fd122a267c498804713b6356400d89af09de13fc4a582e9017e0564071811f0e2627dc50f8a4b1d3e258a0accb95003626bc27f89fd122a267c27780cf091624c4023894b05d202fc125865d1ab227a426b84d90a7e0f140ac88270d62287c5258a3082b324c45ca899f13c2276c2e4865d1ab227f400d870b0fc6169c0ec815912c6165464481ab06e109762778a430955092e1cd872d01c6311c26b401b93c22e544cf89e910de13e450f89310bbe329c39a8c4313fa252c23185e512c60ef448a8cb707662a346ac89db0cba033c0ec8271008e038c00d88bf118602740d687690ece1c2c3f1882503f2169c12e84471462152435841a78496069a25fc61b1c3511f60348d3102be0a8a20bc3a714ca2e621f3c0b9018212fa02fc5cf00be1a421f1c1b10521091e1f38b04846f0f8c23e8416819f091c067422785d2089a067c9c9138a00cc00880cf0d6e260c2d6894104e608dc3b285890a1604d42d545898b5a272400886b7130627142c984ff0b62270c2f480790b1116c62c985b1132a269401989c90b5a2504195827300221adc4c18927019e27045dd82e91726242a2d8c0311389164e4d289c51366227c2c985ad1282272400886b71306271449380cf13822ef467c890b1d46270a2d6c9c900221adc4c189c5019e27046538d2b049200c44d989a5138633e44ca45ab806600444938c430c2e25644e185a986a2045a2d2c2fb049220145118b008b4715ac2cbc2d311b90fbe2f483ee8b2700c44ca4589819e2e5c2f4869b171d0de6601858915d10c4e35b8010819f27240088815048e27140188687138e00442c980cf13861794418831914ba28fc167830909be165a067c9c71972033c5618378819f25044ca89c7124e0d9448585a31366033c18983788b47271c52d85ef06f1165e4a0895904e2242c2f28927005e1cd452d899512e6223c36e45938cf619fc4e189590b1b0bfc41842eb8bc607a20a5c2dd022d048642285fd0b5a3312040c11f02420bac0a580808b13207c546437186e224522bcc10704a115762228409077d14d629a841c8ab701f425b45358f320be2227c455089e100a282ce9d174d13de06b8def00d1133e38f863719f60052265c4f5137913260ff8db10ded1316573892f1be62582261c8070d9a20343f186030991130649f84911281125e58589a88477125c2e5823a808b28a44fb8044897f0c4413640df9946187c06f44778ba211da0ddc3a7144e15fc10c81ba89430bac136424f924a337c48c88fb12422824559824e892f11c44984481927e250447e85ab127511de1e781d901da13a416e8af518ee1efc3368cba88e326f44cf8915019e252a11dc01106f2384c0a381d9002238ac35a854309220b644cd8a7909d237443568260828f24b435a8930803300640a340938032024a028c0510475044e02880190225118600c8051140d117e02880190d91113600c896682e30064028817083bb006402881dc81e3006402880f08137014404d44478032014474d41a1803201440d0443b80320144223405f8032014402f416d80a200640b644338032) (ReplayFast.packedGroup 6 0x13fc1cd81ab0cee1ea43d986cd0ec200cc4ba8a2d090101fe24d80790032004435b85e510620c6416784df0a2e01fc007829c80ff004412488848033004435a80790936036451180190b36329c52e84df0b7a02ac1248911133601fc4e781471c562edc1d380cf0366150c33b89d70f521ebc1e383cb0f061d6428e8b83085225bc20e40ab8032329c2cd8305144601e4008849b13e6033c74685290156265c48689cd125220ec5778477056a256c0588d5711ca0432055c0cf0a5200646538e8d14ba01e42fb85bd0b36137c1828a23002202ac42789051332248441580df0fa21f6406d8a6d00dd037e2b5852917be373406d87a918ae129c05880b5017a10cc0cb887081b7150c2b58a290d9a1e0c1e18c971b9e32b428e83d10a6902ae0678529194e3a344f9859b09be0c14511807900220e9c33b87a90f5e1b3450780db19f202ac49240db819e00444db8b03186211bc0718cd90b4902ae1d3859b09be329c0088cf91c322f6c0d585a50e8d006651180110d6e1ad403c849b196625f44258985123e240c0558249074e176c023898709a20dbc33d856b15ba1e5c6138cf7035618243c785a508a2332c4a880190f49036600886b70d6a01e406d80d91c2e033c24580df0222145c0878cb912fa261448f898719f215ac0db867b1302289c3e886f704e22e4472a410f8e4224e206fc49b002201e435a80db01b2033c294848b1c2e1adc65f80df107e24ec49c8943190e23f448c8cf9074e13bc023877d0f2e33dc64486090f1e2f54228844d0f41037e00880790d6a036c06c849b019e122c65f867b01be36a448686491251037e067848b0ad6037c482892105d206dc087835b157d037e2b580cf09160e9c06f88fb036e2f6c3e886f7021f09cc01940df819e122c05f84ef131200ca06dc94701c224444cd89cf028e397405f84ef036e0ba43378b791059036654180110d6a01e406c830905fe036c4a389111336273c4af87c7028d036e06c82ff061201e4008849b0c5e17a42d983c5019e122c52d80330efa36b42a188cb0f6e06a45cd40d980221adc03c849b196624e44be8985123e17a42ce81b70bb6073c06c83011692240c3378a0081b31dfc18540c3813e0ada055c90309de25f204ec15f0ad1026e0c480fd0261024e00a847f0aa236e2046c2950eae1d7c37b8a6d0aee12b2007c5e514b628fc0074079972a00c401980111c0601e4067848b172e27fc139832b0d6a051c6ce807f01c224444e7856b0ce101e67018033002227fc35a8e2b028e0b6417484e5195e033a039c1b70c75016609b80c3005f0cfc384401b863a2cc2009c9470ffe0ba4496400f8bca1cd40f04005800a00c400d89af001e0014067848b0a06278400989d3143e2e5c6538d5913b624c46ba894b00e615ac0ec813504e21f0c170400f943e26f44f080050026274c4988e030ee2252c0078915005e144c02c80739496258a02cc2e901da09c406f402f80360014701894b135e003c48a80bf1262004c4e980cf137a34844f0877109ca27a4046867d05d2024c1e2804d143e17b42898079082a007c649400f800a14643908a1e800b003c5118004801f00bc4a580050026274c0278d75001e2ea44de899f003626bc270802f000a0c040678013163a27a428b80590d3a17a4727400f8026274c4cf89310bb6013c01780050602006c4d780cf09162c744f4886f13c2145c00780d9137a138402c8c0d0b06333c039856f07ce334c25582e30f52263436681931bba30c202cc48b0fa202ac3ec400f800a004c01785f71665001600d89af019e122c0098d45133e006c4d7891509de033c245802f00262c744e9886f05f6016442889e10f7224c4023800f03560014644898d06e20bbc2df873b0fa629044238b99199e12ac2b7809b016a0c42002c00f035600bc02c8931002621443dc859905f6267c00d89af122a13bc067848b163a274c4f4886f137a02344058871039202c414f820d00c600cc255825d000a313c3d487af078e15bc04e8783141e0c741cb879b071d003e01780591262004c42887b90036267c06789e105f626bc48a84ef09162c744f48a93054a357466b80b102ba036c0f28a3d095609741a287a90f5e0f1439b8759001e2e0c4de808d0cfa19043584059819e27a44cf801b135e245427789db005e004c4e985c305f62c74245856b108e1edc0458059137902ae3668a6d186204bc255402f805e145c01784df13d2006c27f8d21011a0c5a017c9310156258c009801b135e2c744cf89d30bb6043c017898d143e17a42ce81cf0026274c0db82d304e227a464f87650ed21f4c3858b7f03e617fc12c83ee805f1c84017410f821e00ba055c02f12c6004c00d89af163a274c4f489db019e122c49880ab021f167c4a540ab83b215ac33f82d319820ce2017c9630026006c4d78b1d133e274c48a84ef005e26341a582db021e276c2b585c3019e122c055827d1262011c0ec828f022616fc1dc8527094e1e5c3d784310809044e66583c90f1a28a423440ab8026006c4d78b1d133e13bc08980cf0916274c4ed85c30ad60b6c4f4867f10de02ac3e18e190dee02f43b285270fa2327c0a581db0375044e4f4867f003626bc05f82710155043e4b18915005e043c4a58249143d043e4b18915133e006c4d7801313a603de3e389308157006c4d7801313a6)) (q (ReplayFast.packedGroup 6 0x199c24342cb85fa2bc2124c2491135025e2848096826b0bcc09a4027804e0f9a162c68308ed04fe2f0813e849b093420740018002118215bc67b0e1d084e2f08212805700ac21942378bd608da15ac67f19cd0a7627985ae85370bdc216428f8c6a0e4213ec5090769063e286818e824b1864092426f8aa609ba12ec8af06e90946743819c849f37ac0c2424b8fda0612124c8b306e908ee1c9840684732a240d44005800a19e2117c0050989089600284c883ff00140ff4051800a0142110c00504410076002801c823b001408e421f800a3a0a10ec0050dfd07ce0028b2483d3001466141e5800a35820f0c0051a6907260028d38838f00145ec41c1800a2cf20ddc005181106ce00288528353001449741a3800a21aa0cec0051315065e002830c831300144b04185800a27920bbc0051339058600289ba82b3001428d4147800a26b2093c005129104560028912821f00144ec40db800a274206cc0050bf1029e5948491014e2f0c38187bd0a3d02ae03e855b105212e2021c33f0e2100ce27383cf021d00c618e8752803318b408a87f28027215432c401189e2129c25480bd0865003e00289bb188a1ed2002c019001e34ac00c800f00660014653859b1b2e00440098b351346137c48389230062036c610827906b20b7415b876b0f3e00fe61880ce80630014009800f0032004418281590062003c0028013003200446cb8a5d060a030c13585ef1b5d00c600780191b2e329c18288e50471003e00780ab0085003e01f803107ea006400780ab000a004c00c803f0bd21a7c48380311246011c49e82e90066001c39d89a71b4e176c43281f6815702ac30b803e8157006405580310066001462180111c56036c35a821e815702ac01883f5045e00fa055c019007e00c41fa800e807f00fc06c8019002202ac4d48c4318ce049a055c01109fe006406c803107ea19ec09381471356327465c8e170155051e0b08004815703644838033000a24f4003873b065609cc008867b0032033c01883651356327424b89a712460b5c6d3804705d2168c3ab81f71042036c37b81d30c0e02ac0bb4127800a004427f801900620fd40198a81167628dc6218127059e1b5406d8cf50a7215741d98a8d06a235c407182b70d6a1d940038946807f0364067803107ea00640198011007e24fc49e8945098232e42a18c4311fa036c27483511156093a01fc011000a0364067803107ea006401980070f6e00fc2488543028e26a459d8c43121e13a42374147819e004406c803f0066001400387b7006200640458147197237e20a3c031002200cc00280070f6e033c06c803f0116137c3b2827307ea006459d8c430d32036c167835113f6093a01fc033000a001c3b280110032268c59d8c431212036c1a882d5114500c601f803101b22642018c03f0062010e0028013160d00fe0218147030a2e5c01f41859a5a2dda0a3c0110086264c00c8033000a310c6538b3b01b633d449d890506a2001c3b2892102961ad44cc86171335010e00c8033008600146218b3b1a56142c00880db0d32241467a893b06a20b3c0038765191d010e43e803f94d20064696850f0d320bfc18280db0066004400289ff1b3a051c35a832b0b46273a00cc033000a004c01f8a1f12fe185c02180310a1600644c38985123e25f434c89390ad60b3c18382fb01b60d1c13c81171cd21da41bc87e30a7211a41e283be824f13e425b8c03024e0de20bbc75318210086224802082eb12446fd84c682bb112421e85fc82b32a0c6d74157806625da061c2c911ca0942051c0a30185050e13b831c80ef01dc3e5414185ee0b1209ac4f30fb904be0d1855a823f05fc1b14113890a17c432c40df830617640db8a14819f033c4e380df1391043e261869081cf0d7c43440e1832614340368d3116c1037e35989ca81b7259400280df021e25740738d870062254c06d895b0d6a319c48d85c501c234ac49a89590226255c61e81748227047c1bc40e792c6036c073804312bd043e002801312aa185c4af80e78d6a2592059c27701ce02cc5e340e181b62cec06fc951000a1adc4b240db92aa03660098004815728ec1e6407989fa01e203fc1e90c5e087203cc3e50bd62a7414d810709b100fe189800480370bdc241847f10f221a200cc0111966006c1898987109600642858043006226145a1891f12fa385c023803f0a161a6416781b70ad6004433d80cf006606a413988810e761f7c3ab81f70e1e325c39886f703a60c8c001403f807e00c44be891f0a162d0c0238699059e010c4c281b70ad618f4008867b0c1600cc0d4835306aa1cec3ef81fb0e1e0ffa01fc91f0a161a641678043130a0f643ed8761110200ca00dc0110626261c00c850b12a2247c50f80430062261470b85a30d46134c356803e803300446fe801380221adc35a8079003215d4067848b0a5201fc1c38013144602ac6d680d9158624444cd88671b3a051c2e58e2b008e29e42a1808b07861b444eb87b70f761e3405a83a3073a1f043f1851d033e113c00d40d980f2004c51180ab1b5a00642ba80110d6a1adc03f8387019e14a4659897d1c52261c71e8543079e0e6c4eb40ab8026006400884ff194e3274659401380f2006400886b5015617bc0708013122102ae00c807f033a126c03c80cf0a52004434b86950b1e164416784df0a2e) (ReplayFast.packedGroup 6 0x1ca437586bb0096053c091403f870618ca004c049028e049c039800900ae087c01f81e9045e062413880f701b6015c01f818904e207a40bb81a9036e01d4335849f16f22dd203ac0db00ae05dc13881a9036e01d42ed8185063215b42b7818504e203140db808d16fe1f6c3b0888102ad02363048027011903de0d4805702ee049c06d818501ee051624580ce81ef176c06281b719a601d42b7856d01ed01d660d8b74807f013c60b81c08013012409380db00e6002401f822f028e05842708177091207241ba818500ea1adc1284075835206dc317818904e212142f58147030a068c01e8dcb019e1964292853f0bfe01d40ab808f865622041a8875b034101d637b87d10eae32942c2403f8092051c0b0800909c205dc2f5807500e50026024814702c2072409380db00e6002410f803f045e062413881a9043e05dc0a3848901b606142ed8cd3011e15bc2b680c501ef009c304825f00dd03160db860b06662b8a047c17701b6176c0a38489030a0b5455d86a7078500fe0bb8161091207241ba8185034606a40db85db038200fc05884ab082e1ea43d787b30c1618243668783141e1d84067854b144e333c29485430cda15bc28f851d052e2f0c0fe403f809e12240c982fd0252038c18c84a70f521b3401f40098092049c06d8073018a08bc0d4818902c207241ba8147030a068c00486b7033900260db8271090a14542f583f50c5e044401e8dcb019e1b7c3fc85250a7e023c12c853d028a03dc2b7856d07aa003419f86e90f3a1c8c01280090e761edc0f88b1f119500262448a410f82001c0378009154503de2448d3710b2309a03ac62f19f60abc3b181c080930604039804909da01d402b899f0d66268203ac04909c6093c35989be80930ce421780af00e6012402b828d0d22202403a810b067210bc039804900ae0a343488809015e01d41568a410fa61acc70489a1126606dc5bf8a2717421a9c62f4075855a29043e989d3133e2c7430289311aea20b45bf8a271742333c62f84370436009a024c0750216012403a8339085e1acc12e89bf1c1224cc3488d33036e202435086a511d1012603a833900e6042c24285eb07ea10bc31780af03821acc32c803d1b96033c439825d137e24cc2ff88550a4a14fc348870101be05144048807017215b400386cd0091031601c81c080eb26f46908339085e27a44e9886f0c7a092c4988d750d22202440387d314820ab43668075133e334c5138b9901822a141b7821b081901d631780cf10ea229a039c07300ea051c08a8cab02ee049c06d81850352055c1748bbd04e60cac3358aba80eb06040b18073067201d406280f70d66245a07bccab0d6624cc4b287c7134103166558963122a03dc4cf407580e601e408e8339030201e41da828d0d22202403a8971000e274a03ac7d300ea001c679891d120225a41698bbc80eb24544cf8227126101ce03a822f00e6036c0938147022a05840c481a904e206140db8319018901ce039818193621acc4d7407380e6058e4e9810b8d662752039c33900ea08bc0e3810b122e24cc4b280730305042e19c80750d66071c4b18915049624c41aa8073942601ca03ac1c10392071c03a818501b6049c0a3811502c202fc24481a905d2334c3178177051e229c2f5848510f20f141ef859d19f619640f182af10aa0104085818b030214fc46380ce80eb071c03a8e570d66398a03ac3b5009a18bc2f58485051e229c2ce87f919f6198432c887907be073c0f182af04b221541e0810b0082062c20c8181058e155c067837702c602c419c83ff080a269c03a8922880b2b4c6bf43ff93a624c403ac5d9036e01d40c143f78d662532062ca4f157d028e1398809100e0ab44fb8adf052a0ca405180c50e0a0f5459b43ef88fe21e21f3c4f1017e15ea1f0c2fd03290d361a7834d07ee0ffc1f08324879704ec09c80508787036c0a3821f1b0905d62a181748707062c1af8382831b0c0c0c680d102650efe1768c2e862721e4189423f90f208fa1dec38b0afd0ed66e18238871b150c6188cc90d61059e0b3838d183d0ece2458b1a874b03bc618439390061ed21c8c62f1a11010e02180f28033117400c438f8c7e05b21c3c4e309da26fc03c89a086f3122c2958d6486e3151c22a851c86df10d421b8aa485131f4c52087c30512289a1b5c48b0752302a0a1c275028501de03b854e86b30f2c2a08b0e86ab1acc348894b05da2452036c1930a1a01b209ec03d08f604f2086c1e302190b960c481e902ae07fc41142a385ca1f2204ec0691b7a0a8c0ac809c869714945af43498c1606e42c043478a0204147294339929a0c8e359894a863314a4067420381a621520e1c07d015a070c10181e6862f0c743d243139b363944163430d802a18dc5f3430b8a8635f212bc25708150c262ed8be8860f178c267425384ce094c32f4305808e0b740fc430184e206ac0c98b5f09f6345c0588df5052a0d143ab89f7022d0bfe56c8e410ce90bee174811485df049c0ddc1bb03510b8e09c8137826e1282170c3d10742275a16fc7c10f8630dc13f83dc85b7078c3c041a18cda0682005c5c5001501fe2f1807e81e30f3c07842d98916315a16bc55110790026294800882031a0c53b400b8016040203fc61100fd017e16f805e85ab176c64640f189ce03c210ac215030900e62f5803885a7)))) (q (q (ReplayFast.packedGroup 6 0x1d94404836114c6258c26f8073137a25ac319808d00af015c6948076811b013c4cf8c170e2e245203bc485126e015a039c4e709d6267c48a806f9b9600f409e8d1710f218541348da0809321bc3e982ad07b22f6c5be8adf086a0ca420640318ea6098a001c16303ca0704002803b051a013c01886b3129a24cc4d0897b0d6621cc0e0836503ca18f405780071012060c14e84df09ce245c4df8193156e0b5c4b28347045a0124335856f019e26fc0db88810eba283c667875b103a1d5c3c18731065621cc0018b7f0d520e6c1a540038d42182c30483dd0006147c290834f08ae01da024c1b711021d745078ccf0eae1cc4003873b065609cc2c085830dee182c1fd81f7182207443a78745062202a418f4031800a252c6ba824b126207940e089e90076267c027804912f213d416b862f04e600c42798915032601b455b834712c6020c133806f0eca0ab456f8295064202c41c08e7b097101be16b8347010613d431782b51696073c07180dd0256063c21280cb10aa08242fe403189ea0d9431e886f015e126c0c18809101a1f4c156870b199e2df4037866b0ade00c448a8193156e258c51880a28063011c6708031182101264bc899f137a139c0c18809055a18f4437859904e60a5402480ce80df060c40487d301be160c21a806e8093139c0c188070d9a1cdc406870b015e150c248884117a2152c1c5837b0fde1ac45cf862a807714242f584850092023468b82290446198431b818b007501be437863d09362024156806f081a01cc4b180b9019d01ce138873d02a20a42037c86f00e601ba05cc80f152a20243e082ad01720a6414a8149029a19bc28f81350a8630ca05cc0b1017624542868c38811b17ac0248485179a345a039c15302aa0a62037c2a30a6d01262f58509007a36040268637046e1b7c012c2670029002624285eb0cb100160f28049024e051c002806f045e00240bb811d09c205840bc81ba801301bc02481270376009403780050092051c09380db001206a40f082cf021e15ac0c281b70b8a0ba408a819502c2122437b87d10eae160c2c084a30d460a5a037c025009200240f0800501b6043c2b58147024e01bc24e84a30dee1d5c039829480df009400481e1000a012406d810f028e049c0d4856b036e2f6c62087d1093e1bda012c04901ee049a002c04901b60024087856b028e049c0128177043e170c00281e100de05144fc406f821e078431e81a3030a0dd40a285c30ad60a2470c814f0dee3174614878f0fbe14c43e8860b01720adc51381b100b900162e1856b028e01bc002837480df19bc142828714d500160a3866f000a334c0d4400584e206240a38185016202fc08a800519f22dcc0b04025801201240878147024e036c0f08375011a03dc0a2856b024e061437b87d1018a0d240c281470ad61bdc3d4806f0fa21f0c3ef873b045e0aac1fa81270c7a050c2b581850346030405f80b905160aec2c186eb0ea21dbc01580250d6e0bd464b81d304c607d20a1c4a9000a149401e8101822a0ba40d440f784e6055a046c0490012043c06d8147011a03162e281a8811b0784087812701b6061404680f7018a182c19981b905221e2451240f7830a05140a740c5830a051407b408d81b6049c062810f0ad60614337827104ea09dc0c481c107c2045405f808d020200ac1b4860b06660a643c4840082030cd429981010951023604684aa818b0784087856b030a058424481c1018a1bdc3e887a90eae050c0a784010c1603da0a7c3350a66030462a40f78ad61bdc3d4875702861f4420080f70d460f8a0a1c0b9091e1a9414940f78ad61bdc3e8840100561a8461340c58ad606140d1827504ee03141d0814301ee016c30583330372100463187db103a1d846e386a881ef0ea41d082bf004e03dc19a853302031ecc3d68761103a0a642be86a881ef0afc0138e3a818b12240628115007a149464581a8818b301c046c7af141e160c039c1b70351017602e826d0f4e0c4423c839f07920ff2024c18102c60ce400480491ce201cc03a856b0d66268470484ed011a20241988a62811b13b405787d314820a246e68a2f144e123430586a10362009c25740739ce2267c58e84ed00e610bc348407393b615ac27680af101205141444049801234740048339009201cc0628485015e1acc4ee856b0382372c1f080cf020a25942458267011a24ca062c485015e276c2e0856b0382372c1f080cf020a258c2458267126202361388255159a0402039c339009210bc0048073011a02bc359887313ba26fc5d784e314c620243e98a410c0a070401e852508be2f7c4994073867210bc00489db0ad617044de8d21049e27a40248339015e298c404880d100e1f4c3e187e30d9a09c46e7896300e615340e08bf9032600f417e80e308821494058821480e715ac43789311aea0e3a024c3f5067200240398048811b170403ac6b313b901ce03989e913ba245c17684f1017e298c4048a41190a033a039c6b3122a276c2e081c100ae14940a28a1680af13f42428dc90ad234040824049838e01244f489dd122e2ebc2e0856b05da02fc50b83e714c614cc13b88090d4a33dc15683690531012635981c710de245469089db137a0bb405f85c10ad6298c1f3870110122034403880f04ea09dc52087e30d9a2a545298dcf195a0e840b68143064a) (q (ReplayFast.packedGroup 6 0x62c2a9856309ae345c05d817b1be900b620d851c802f005c02381d7046a169a013c1c1005a055c0c28127000e1edc3b28273021e0dd401380cf0316014c0bb806102c2150c24883cf0116133426f822101c602da030c185000e1d94139810f06ea0304087837509ea25ac05040538316055c0c28127000e1d941958273021e000c5f6802f028e05842948061022a00f46e5809902fa05fc0d485a903120bf4220837f02be0d0a016c1c1004e0214001802d13ba27a44a6897b000e202402989a10b9a028c38b86911362245c26f84e7137e154c07f896b0052136c4b283f10e860914180893280a727745f6802f136226fc27186910b9e24ca016c02d064500be0c58485011d00b6013836502ca033c0018575016609cc01786b310de276c4d7848b01be267c2e680c5014613b45e489bd101215cc5208379005a09bc48a402d8146203c54a8809055a02fc0168abf05260e8c10b82bb05a21c9c397818700a606f206fc02f0d6626bc24589db10de062c242808f137a093c2a180df0a4a184408989310c3e173c02f8701142e258c058891501fa0bf422040df84e6037c19383290316121404789bd13b6093c24989af10de00f448a80bf1262173c38086910a4e2024403826d055a1f04366834117c60e5c528841c81bf062c242808f049e26f44d789db10de037c2928bad00c218440588915022614546e589310c3e05f402f812d05fa258a06fc18b090a023c4de85f1135e00f448a86111c3e31ba017c18b09362fb435989db133e03144de84cb0aa625ac2b189631a2e09a401783210f26135a017c99f018a26f40278931005e0d8448a876d10221c5a059c6b312f1023e2a984fd0acd009e01381570382000c0678127016605dc0c280070f6e1d94139810f06ea023c0a3830b02c2030605c81a9009e16a460b81888173051c0c28115023a32ba047c003019e049c0598177030a001c3db876504e6043c1ba808f02c2150c24883cf0116133426f822101c6064c05bc1a9009e04c417e85a90311023e00180b3018214ec38c8d1709ea18cc61a847f0ab20054102827b09a9009e067808f0a4a02e406f89e91296276c4bc899f04e6173406289bd016e26bc24580a309da2f2440485710ae6290415684a709520e8c0138b7d126102de00180cf011e02e406f89e91296070468b82690a761c644bc899f13b60234027893101ea0c8407b89150e2e201c4fb836112c609a431980b7186a0fbc1c040f78326305c1c0896306c635bc2c5830081eb24c427a849b12f209cc4f4802f122a1c5c40482ad052602c425c839b027e11d43198c34805f09cc4378111182e258c1b08765055a1dcc21c8adf05262bfc0d6813b005e30aa06fc3f70172023c00186b313ba25ec08189a1000e17343b288090d821a4438b80a3131e137c27389171362064c4df8d170052013c4998ab71d422594071811702560d142598df50b2902ee29d884c816702cc0e0408f819e02e405d833901be277404789e881bf1acc065c9db137a267c062c5cd09ce096c04540bb83820ce405c8003018a27744f4897b1342001c2e688090d221c5c05184df122e26c45e0877b00da31f41f880ba818b0d9405c80cf00061acc43789db12f2267c06089af0916028c2768809100e203c52082ad13ee2a541bc804f12620d844b18c17122a02fc0168047026a0e8c0b383be818313d463e84b517821dec3a183bb0177109430886330bfa08246bd40b98382000c059c5f1011902a600180a58bc60bac3088e35034a2e02051c5cd09da1a42050c18906a2045c0d440958b9e1734490408f934226fc4bd85cd09ce001c73c408d8c2201da001c1c1011a07840e4800306ea036c00280cf012a0282046c08d0006036c002808f038202560d4803b0bb605da047c08d0006036c062810e811b0704001837503ca033c04a8157000602840b084910a86049c06d8185034600140038765011a06242838b4b022a038c077806d035200ec054804f011e0f540c7852d0a5e01a4106826c811b000c0c28127000e1edc39d80db000a06a401d81b70152013c0d9856f0ada0234286819300da30e417e80d301361a2c42a80691b660052050c00302ae001416b84f5097a000c09380db030a068c139800706561cec3b281a9007606dc44081770eba1d5c5078731199e02840c4835116960ad457f831b014a07440ea8139064a0db4386874d01ea0804023820f03f502864b58879061a00541f5886d04ce0b341878106812b000c06d810f0ad60dd40f280cf030a049c00281a90146058424880a902ad01ce28484850142360401e8a8f032201342aa846d10aa025403940a984e60d6c44040a382ae13d40d480db021e15ac0c282730656165c41081890bfe25ac319807700ae0362046c17702c2045411080470a9632b40fb81fb016608c402840738a122a3c24280a11b0200f41f981910c66013413e8db48007000c0b1404989ce022a001c003000a347c024807303ca070435989dd126615ac046873b0fbe202453184df014626fc0548057009e268438b8917182e259412483f9058102a630f8633157a25ac4b240a389ce13ac4d08917090a372c01e8d170c2a30d430f8633157a05fc09e8964811b1acc003897a80ef18cc32c865b08fe0092039c3f70093000c002894b13b635d44f481e503821ae44bc89310092) (ReplayFast.packedGroup 6 0x67c5288b0f0962151404f8017008501be00186b3001624cc43989dd00de259400889bf17da03844d0891701e20a72037c025001501960018193060614040984063800601940318191067a0272036c00300360bdc0f9844b084211ac43c8555010601046aa40618006006c17b85f100b601340308065067a033443483af10f20f6c2094061800617c41db8504804b000c17b801b140a1c6428283bb0a7239dc25d844b00fa107c2ca8879053e0dfc1be818b0049016e00182f70be20bfa025c09513321784495402980061cfc0bc40218be200bc046401980060bdc00d803319ca030c58085790212184404686330b16197c12380248023000c27a80ad03ce019c282833b038a1c641348245045607ac63281c309ee0414259877b1372158a005c00b0381003627587f10a0d002e00889d313b617042b5800b137a27a44bc886f015e00644d78d21049e1a44404880d100e29043e087c30fc61cdc36682650502373c010800d063a0c943ce837b019e150c1b586b10c520bc420e81390a4500861e882b10d562fba00cc0030022274c4ed85c10ad6002c4de89e912f202bc0f280e1122a13ac348880d100e1f8c3668dcf019e12444658c3104ca0f440008c9712610046001800b015e079435986bf13ba21cc4df897b13aa15ac2e0801112ca006448b80e101122ebc01489a0803309e405784eb01da1a44404880d100e1f0c3f189f70d9a12546478ce9047a0d3c0ed83950b42006445d401180061acc4ea89dd0b8215ac4bd800b137e0794057801b00422ebc4d884e30d22202440387d3103233dc1328dcd074238240258525019e00443058055865a1aa2008c0af0f860a04520887300220b7c02a8916809702bc2e084e30d22201c2b5826510e60e8420587250dd220243e18281064a1b3440687e314c20e9c3e98dcd101e2a5440c8a4106ca00f448b806100e201b402d8bdf0c160cb40c3804b0d521294091406d84da14cc0084061874e0e8427180af00020be45fc883902d202f40258bdf0055008600181e50d6627544ee85c1001626fc070891709d61a4440688070e161d643f186cd0042033a02ec0030a1204ba010c00305ee28144df80af0036038442a891709d625b45288021004f0e0c60940218006038448b863d137e09a44998d1700e6009c4d0400b801600840e0805d13b625e44e989af00c2000c53180a309e2267c044891480c3258c4ed89e9100e27dc1b0893080bb0704010800b015e1acc4ee89b112f627544b2856b04f2017440480cf09161f0a02ec00314c6028c27889a10112245a018c1af19960c5c66a40218006002c057802113b625e44f489d3135e17040e081e50d720bdc019801b122a13c434888090fa600c468d839b163a13f401781df1a4d00c6001880d0fc61d644048a410fa6201c17b8033122a274c4ed856b13d221bc067848b06d609943e182810062267c16c8e4f056e02f410c805c8063000c4048a4106d6122c3e982f70066245400d856b10de13f401781df009a10441cd85830956086405e840c8043070408580750006002c68f82f703ca1acc01989b110e625ec48b84f10d22202440387d3148224cc5ef80cf09e202bc2458529190a099405a80108017000c68f800b13b625e44f489d3126215ac010896306c21ae43b4876d13c207043f1881101c22af453189150c3e13cc02b899e8043070400381e48017000c68f84f5015a12f405781c103ca1b0435986bf019e03844ee887312f627544998917000e259413c800b14c60a744d08097041a00840ec856b0fbe1f9c3e1811b0eda0ae408c81f903ee06bc1e68117046600c2010c96513ba27542b58933157a187c02b400b92ca09e44ee89d50ad624cc4398809101a201c3e984390f861c2c3f189f717be12641248abd022e090422d834f069a0be41788047064a29540054007800613d4056896b000e21e41ae85510ef6354c4fa8539037e2e9a003c00300360bdc27a80ad028221a4033802113ea094c08240058506000e0f28003000a02a41774005800608e40028dc305f6049a002c003045e001c167808f03260014345803b0a1a01b402781330136034c31b801500d211fc1348c350ad2008c6eb4007800602a40938101038201840548161021e0dd4093818503c2000c11782cf0c7a08e4037807702ee013c0598147016e001c0ab40b7891213842e883cf0f1e1edc3ef8bef0a96153435585a703ae07bc0b740b383261a2c286806d013604cc00a80d308fe119c38c8db480ef000c11782cf00de17c428a803d17da064c04680fd013204b456c8dd480df064c001822f059e0014286806f009e036404d8133040601da054c339085e000a030c00300c2049c0dd8127000608bc16780330201018619c8003059e0b9c117803305da0cc43598914806706540bc40298b9a00ca013c3cf002d000e0e080270392078400181e900f202bc0678029011e0182050c5e30c6e350c67d8e8502b200541f4846d1a82157c2b3865902b61c62047c19305fa1a2c047835f01fa0e0c1bf844104d2312a047c5e30c6e00542da8e8508fe078c1f4865901f21c640638440811727a451886b3137a24542fd8962804f009c0e04061824e02e40ab4053890a13f41f28d46804f02a401340298bc61c7c46880530c6e00541838a190b6a099c5768029032e39f2029c4f50bc6))) (q (q (ReplayFast.packedGroup 6 0xc1c550826b00bd00560e0800b002a008c013c91505e624c2011c0150016008c1cc89628047000c00a89db00160b3c4bc8023133e17344f480af01c2064c00d8029019e01e44d7868b137a348402487b70f761f4c52087e31262009c1c480630a0a019c01e8beb1cee00b4105815d0ca200fa01ec00307360ec425580b1088234f407c402d800639dc0364027933e276c72781ed1489008e001811113d2276c43780af0112016c155893113a615ac07081930336372c01e80cf135e26f41278d210a7e149417080230f6e1f7c52880a71862325c071842b088205ac0588b2b0a3d008e00280af14821f043e18cb1186e0a0413f8058802b002c045800b002a01ea00bc0030036142400b8d170a720cec4348ba718f621e40df84b31d1e01f200bc003151e017400f83f304fa34c460e8c7a802b000c00d80cf0106002c16780af022203840c983b30d160054048801700c61c6428280670d6627744df89a1136214a40118445097e39dc10580270ca20572013c0030036009a011c3cf0aca14fc6be89d70f6e0e6c3e0802d0895005e048804b01b21acc4ee89bf13aa26844d8806b10b629040b840158006033c04180e10766064c00582cf015e19cc00b803d0a7e347c29286b313ba21cc4bd8933137e27544d8856b09c60b8400a8023084e023c197832d05be09b43db8257014e1f441d6408f89c615ac05786a9062a207440b87d50db61e0c1328bdf1a36029c0ee40238006064c698853d01a2110415480e303562ca465a8580802b000c00582cf002a138c070803d013214940c986730a7e145400d80af0bfe182c304808d05be1a3421e87b717f22fbc07183c5049a19442fe88450591005601e81930ce61a2c1c18dd7002a008c6d0408d8006038404c847c8107002c041808b8d660b0a041c00b005201ee3598076805f000c014804d000e13f401781df140601ec04c84451a6214f40e58dd280f7000c27e802f03be00a40268a031b921dec082887917ca21a41d5857880ef24cc17989168057000c43c82cb05362f9407c400d8be22c22005c02b12f2002c0f281c113d201dc03d8071000600144de899f09ce21bc05789d30bae1a444048807148227dc041896304f200345a5891501de03844d78d21163a1f0c55284ab07aa054c71b4083800626f44cf84e713a6175c34888070d9a1cdc406870b1012290405782f71262013c067838d0922150c1ac8c3104ca2fdc0718081122a011c11a80008103000c0708193135e04a405882d880f7000c015807703ca0704005803b049e25e401b8963011209e404580ce80ef00ac4f481c103ca25e4005807712c628c40388cab133e01e413c863d13d221bc05789d30bae1a44404880d100e29043ac873713ee0ad45a580e3019e24c402781d500ca24541ab80e5008e01ec4d78b1d09160dac3e18cd507161e8a03dc0af09ea135c26c853f078a1ac4201845302dd01e600184ed09e626bc070891480ef000c655899f000e0bdc4d789310bc22a9c404880d0fa629043ac80770bc61c7c1894077995600a4003811d122a26bc4e980cf05b20dac05e8b1d133e274c31e886f122a02d44988cd50f421e8c1ea83bd057608645ba402b8056079203ac0030606143406a402b805601c4005407382fa0a6a038c5e300860bac422839080bf000c17b82c914f613741af886c805707040f280cf0056017c039800300e2184c698885500be002c31780cf0056035c1468b6118f6088434886b3100e14ec4bd89a1126626fc4b2891713ee1b34248807b15ea09e4446853f078a073c6f286530b6d01c602f80cf005601c4039c091051a1a444048a410d6601ae4d88e0900d626fa038c00300be0d94067802b015e01c435980e112f6268449989bf12ca245c110829d092209e40768047100e203c4fb86cd152a08f44b68459010101c6005805f00df000c17b8a050c5e038400d810d1ae630d46ab820b00d201f421085fc80bf017c067802b0d6626c44d089331c12122c553852909da1ec202fc00300be215430a80d70485017e005802b000e0156001805500be14e4698405f800618bc27a80551a2e09a461a8cd10ab202ac1f584d480ab000c31784f505ae31f425a8bff0bfa069c2ce85bb01ba102403e843f054e0822029c1a70b7500ae0f2802b0381010e72080028057000c005803b0086022400e80530d6625ec4df8baf122e00ac05289d4805700ec4d880af0c5e033c12e80090a521a4438085ff1a66202440380bd016a206413280550055014e2f58052808700dc0054041800600ec01c82f700f2028456c80e6806f000c2f582f705b61de4147803707be010414d40178006016c044400b8382079400b89e912f2276c00589310b9e010c4d7805f12c60d843b6881101461a444cf8021049d017e00b80cf0016010c4f4801900c2032a021c003002e002c49880cf13b600445f680e1004a26f44cf891512c61244162401783ca033c359897b10e6277400589330b9e01bc4d88529002e259402189bf09c61a4402f80f10c3e08444d04043926625940ec89b1091602bc01089a1009e028c2768809100e29044fb84a719d218441cd859501c606ac0328213122d005e06786b300de26c4245852913ba002c49985cf0c7a21cc05782ab003201844df89a11abe34cc38080a3079e0e74404880d100e1c2c3ac87e30d9a) (ReplayFast.packedGroup 6 0xb74023830903320f141b885bb07ae073c3c282b50566001200bc0011956013c00a8dd703260194133837f01fe0d8a009c00b00da000c0038147019e14a4245800109be007400a8cab0326087c00980b1095a1eb440e86a90642375c1bf8267009e05cc04940138326000465580150f21000e036800b0022001c0a380cf0a52122c00085ff0c5e0dd40f4800902ee087c001816109c2150c5fd89d70f520f143c1851d0836014c2fe400380da002c03786a3000e000431785ff0012087c00881e906ea036c304860b0312051c06785290916055c0ff8003003a2fec61387a90ada15bc39883dd15fd000e0058011000218bc2ff81ff02ae002402781e906ea0624067800700ca000c07f81cf012618e42dd80fb1ae60824241844280230704005837500da002c03780070026051c0678529002205dc00b881d0d521f1410f80390556122c06d8001004605840e4854309c206a44eb851f0a3a2fec2ed83c702921ea43d786cd141e1d646188bc30b0e05ac1de83b90e1a10a45c180f2802f1eb4036800b000e051c06785290916000401b804f043e2fec25684df003a02c461c401380da002c01c8001000e051c0678529091617fc317803706ea05dc10f8023003605840e48659186a150c2708aa513ae1ea41e28783154216ec28e841b0241004601b8000800f00040388006801b081c0ab40078382002c0d4815706ea001c08a8001007600340c4801102c2088410380ce8023003427a8049000200ec42a8054801b000401c8023007a00b2003c063038100060e0800b019e0dd400881610a8600040d48007028e122c0ab81e1021e1844009800d02ee138418585d1079e1b6c1308825039e07643588189068a019a006c00b0002033c00380110c220dd40b08543028e122c0ab85f100c22b64006805b031207fc020806906a2017401f82cf022a071c1c9401380da002c2a185290916187c3138629022605dc270830b0ba20f3c3db87bb13ae1f043f1839d186e067c1e5401180da002c00081a9019e001c0a385290916055c1ba81e1021e18440098019004206240ff8177009e0d440ec85d10006045408e804705ba052c02287650e72336c01a4003801601b40a385290916064c2808003002214fc2b18db9090614f2009c00b00de01b400081a9019e001c0a385290916055c1ba81e1021e0064010818903fe05dc027835103b21aac008811505ba052c40987650ece15cc0d08a41065a10ea008c06d00de0d4400a819300ca038c07f82bd01261d943b382670f860e1419081a0800f07040058001019e043c00381610922002c30885dd02ee06a403a8025022a0b140c44007802200060e0800b00da01bc067810f01b615ac1ba8157000e051c294848b0352171400981610a86206c0bb8001002e07fc11282e5043a1f4431386290f8a2f7c6e682e3186d0006036800b06ea05842a1810f01b617140a3848b0a5215ac0f08115038e0b840138ad107a600a400f86f302ea1f8c600800080530d4c64b87e10d61009e005806d00de043c0b083750a86078406d852905c2122c2b586270c52007c10e86f702ea309c3e287d101d60ea461b8bdf026d007e036800b0a8614a4140827f0002014461881390f6e1f0461b4017890a238404c83670072005c309805e802f00e40c9868b011a057410581a5108a007c0158043004e012c6c94013801606a40678007028e122c0ab810f01b615ac1ba81e1002606240ff835103b21f0c4098765059e0b7415e811501c6065402780648027002c036806f021e036c0d485c5028e122c294856b0c7a00e4017802902ee087c08e8115002638545fd879705021ebc30487590061004e005814702ee047470c40078016055c067810f01b615ac1ba8063022a001c0b084910a8606a4009818903fe0d4416e86848027002c08780db03521714031804d02c204542b58039003600f400b817701b22d3c30f8012800f002c031811502ae043c06d856b06ea001c27a818903fe01241a881a90b8a07640a587690e161f8c55e861f10aa015c0bb80d9060a096432d406f8016068a036c00b030901ae2f1862f00fe2fac11d85b28007063400140678282000a00dc01b0005018e070800280bf11f4001405d819a000a02dc12500050166434800280970dcc0014049815a000a00ec01d0005010e1528002808334c4001403f9b7a000a01eca05000500e617b80028067034400140278542000a002c005066d005618180028017079400a81cd001500560e08003002a002c167801b004600cc01385e30086010403180690e3212fc32c81f30c6a01cc31b40278066005400582cf004602bc01389e9137e01dc5d789b1007208fc06783870c6a01ac3d486cd007a078c5508adb059100f6001800b059e08fc31a801b007a038c07c8bf907d2108c29f8472807b000c11f86350326006c164844101a203241f4803f0b65009e005803d0d66009a01ec0030066005400582cf0046006c0578039047e064c06780910c6a1acc4d789bd0a8600f43db8bef18620f1407185b3154216ec22080d1019200fe42a8423186a048201ec003135e00e458e800b059e008c4de80cf076608fc31a8087009e024400d8a41010212ac55280b10a4a07cc4308aa11aad00ce001801500160b3c0118025140a00b642a806e8047000c01980070626021431a83ed0aa2)) (q (ReplayFast.packedGroup 3 0xc0c48007028e033c294848b01b6150c0048177043e2fec4eb87a90f5a0f1c3668783103a003c5c683a50a3e1aa408a80e30642052400a81931bae11040d48269016200cc2ed841700d2109c1dc40098016033c0028161002600440c481a90012003408a4009800218bc00486150bd61fe401f40138016001c000801d002a00140b0814709c205dc24284df032631ac0748dcb0bd6004431787f9023e0162002c06d0016036c0098007028e033c29480011956087c5fd87af141e000c0bb87ad103a1aa419081a90bb615fc2b681b30b0e06d43d9871b0eb21ea43c189f7097a0d940088189091616641ba8017022a) (ReplayFast.packedGroup 1 0xf280070002000c0358003014a0002001c1c100160dd4036800b002600440028afd02c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h84 h112 h117 h122 h123 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1027 u5 5) u53 53),Z1823,Z2764⟩,⟨⟨(R u71 Z310 71),Z3944,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1235 57),(R u112 Z2048 112),(R u57 Z3013 57)⟩,⟨⟨Z510,(R Z4018 u93 93),Z510,Z510⟩,Z1411,(R u112 Z2256 112),Z3390⟩,⟨⟨Z735,Z4092,Z735,Z735⟩,(R Z1637 u128 128),(R Z2563 u58 58),Z3615⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1095 70),(R u117 Z1884 117),Z2811⟩,⟨⟨(R u1 Z373 1),(R Z3961 u109 109),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1317 u89 89) u122 122),Z2126,(R u64 Z3172 64)⟩,⟨⟨Z552,(R Z4036 u84 84),Z552,Z552⟩,Z1481,(R Z2301 u61 61),Z3445⟩,⟨⟨(R u1 Z811 1),(R Z4112 u127 127),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1701,Z2615,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1130 7),(R u70 Z1946 70),(R u64 Z2867 64)⟩,⟨⟨Z440,(R Z3981 u84 84),Z440,Z440⟩,Z1356,Z2183,(R u64 Z3277 64)⟩,⟨⟨Z607,(R Z4054 u109 109),Z607,Z607⟩,(R (R Z1530 u93 93) u126 126),Z2393,Z3514⟩,⟨⟨Z878,(R Z4133 u109 109),Z878,Z878⟩,Z1744,Z2649,Z3733⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3926,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1181,(R u71 Z1988 71),(R Z2910 u128 128)⟩,⟨⟨Z473,(R Z3998 u109 109),Z473,Z473⟩,Z1385,Z2225,Z3335⟩,⟨⟨(R u70 Z679 70),Z4074,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1584 u93 93) u127 127),(R u112 Z2483 112),Z3570⟩,⟨⟨Z937,(R Z4163 u126 126),Z937,Z937⟩,Z1777,Z2667,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u117 Z1043 117),Z1828,Z2770⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3948,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1277,(R u57 Z2067 57),(R u64 Z3057 64)⟩,⟨⟨Z519,Z4022,Z519,Z519⟩,Z1420,(R u112 Z2260 112),Z3417⟩,⟨⟨(R u112 Z772 112),Z4098,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u1 Z1647 1),Z2580,Z3647⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3895,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),(R u6 Z1909 6),Z2824⟩,⟨⟨(R u1 Z386 1),Z3967,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1321 u122 122),(R Z2140 u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z574,(R Z4041 u84 84),Z574,Z574⟩,Z1487,Z2335,Z3471⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4117,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1710,Z2620,Z3707⟩⟩,⟨⟨⟨Z163,(R Z3912 u93 93),Z163,Z163⟩,(R u71 Z1146 71),(R u70 Z1951 70),(R u64 Z2879 64)⟩,⟨⟨Z450,Z3985,Z450,Z450⟩,(R (R Z1372 u89 89) u123 123),Z2194,Z3318⟩,⟨⟨(R u6 Z641 6),Z4060,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1538,Z2398,Z3521⟩,⟨⟨(R Z894 u84 84),(R (R Z4138 u109 109) u126 126),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1749,Z2653,Z3746⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3932,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1204,(R u71 Z1997 71),(R u57 Z2922 57)⟩,⟨⟨Z480,Z4004,Z480,Z480⟩,Z1389,Z2232,Z3351⟩,⟨⟨(R u7 Z695 7),(R Z4078 u93 93),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1595,(R (R u112 Z2487 112) u128 128),Z3577⟩,⟨⟨(R Z947 u84 84),(R (R Z4167 u126 126) u127 127),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1784,Z2678,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1063 6),Z1847,(R u117 Z2780 117)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3953,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1291 u58 58),(R u57 Z2076 57),(R Z3076 u58 58)⟩,⟨⟨Z527,Z4028,Z527,Z527⟩,(R Z1427 u84 84),Z2265,Z3427⟩,⟨⟨(R u112 Z781 112),Z4102,(R u112 Z781 112),(R u112 Z781 112)⟩,(R u1 Z1659 1),(R (R Z2589 u113 113) u122 122),Z3656⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3900,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1116 7),(R u6 Z1921 6),(R u117 Z2835 117)⟩,⟨⟨Z421,Z3973,Z421,Z421⟩,Z1339,Z2158,(R Z3237 u61 61)⟩,⟨⟨Z578,(R (R Z4046 u84 84) u126 126),Z578,Z578⟩,Z1494,Z2346,Z3498⟩,⟨⟨Z854,(R Z4122 u127 127),Z854,Z854⟩,Z1725,Z2639,Z3713⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3916,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1153 71),(R u7 Z1965 7),Z2892⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,Z1376,Z2205,Z3322⟩,⟨⟨(R u6 Z650 6),Z4064,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1547,(R u112 Z2413 112),Z3546⟩,⟨⟨Z900,Z4150,Z900,Z900⟩,Z1760,Z2657,Z3775⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3936 u126 126),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1220 57),(R u71 Z2004 71),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z493,Z4010,Z493,Z493⟩,Z1393,Z2239,Z3375⟩,⟨⟨(R u71 Z717 71),(R Z4083 u93 93),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1608,(R u57 Z2502 57),Z3589⟩,⟨Z972,Z1795,Z2685,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1076 6),Z1851,(R u117 Z2786 117)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3957,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1295 u58 58),(R u57 Z2083 57),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z536,(R Z4032 u84 84),Z536,Z536⟩,Z1445,Z2269,Z3437⟩,⟨⟨(R u1 Z795 1),Z4107,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1687 u105 105) u113 113),Z2594,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1124 7),(R u70 Z1935 70),(R u117 Z2844 117)⟩,⟨⟨Z431,(R Z3977 u127 127),Z431,Z431⟩,Z1346,(R (R Z2167 u105 105) u122 122),(R u64 Z3269 64)⟩,⟨⟨Z596,Z4050,Z596,Z596⟩,Z1505,(R u112 Z2366 112),Z3508⟩,⟨⟨Z863,Z4128,Z863,Z863⟩,Z1733,(R (R Z2644 u113 113) u123 123),Z3719⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3920,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1163,(R u7 Z1976 7),(R Z2906 u128 128)⟩,⟨⟨Z468,Z3994,Z468,Z468⟩,Z1380,(R (R Z2220 u105 105) u123 123),Z3327⟩,⟨⟨(R u70 Z673 70),(R Z4068 u109 109),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1558,(R u112 Z2463 112),Z3564⟩,⟨⟨Z907,Z4155,Z907,Z907⟩,Z1772,Z2662,Z3782⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3940,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1229 57),(R Z2035 u48 48),(R u57 Z3003 57)⟩,⟨⟨Z503,(R Z4014 u127 127),Z503,Z503⟩,Z1404,Z2252,Z3382⟩,⟨⟨(R u71 Z727 71),(R (R Z4088 u93 93) u126 126),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1625,Z2548,Z3599⟩,⟨Z976,Z1808,(R Z2697 u84 84),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3841,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1031,Z1824,Z2765⟩,⟨⟨(R u71 Z311 71),(R Z3945 u84 84),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R u112 Z2051 112),(R u57 Z3014 57)⟩,⟨⟨Z512,Z4019,Z512,Z512⟩,Z1413,Z2257,Z3408⟩,⟨⟨Z739,(R Z4093 u109 109),Z739,Z739⟩,(R Z1638 u128 128),(R Z2565 u58 58),Z3620⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,(R u70 Z1099 70),(R u117 Z1890 117),Z2812⟩,⟨⟨(R u1 Z376 1),(R Z3962 u109 109),(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1318 u89 89) u122 122),Z2132,(R u64 Z3173 64)⟩,⟨⟨Z553,(R Z4037 u84 84),Z553,Z553⟩,Z1482,(R Z2302 u61 61),Z3446⟩,⟨⟨(R u65 Z821 65),Z4113,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1704,Z2616,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3909,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1139 71),(R u70 Z1947 70),(R u64 Z2868 64)⟩,⟨⟨Z442,(R Z3982 u84 84),Z442,Z442⟩,Z1365,Z2185,(R u64 Z3279 64)⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z4056,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,(R (R Z1532 u93 93) u126 126),Z2394,Z3515⟩,⟨⟨Z880,(R Z4134 u109 109),Z880,Z880⟩,Z1745,Z2650,Z3735⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3927,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1187,(R u71 Z1991 71),(R Z2911 u128 128)⟩,⟨⟨Z474,Z4001,Z474,Z474⟩,Z1386,Z2226,Z3337⟩,⟨⟨Z682,(R Z4075 u126 126),Z682,Z682⟩,(R (R Z1586 u93 93) u127 127),(R (R u112 Z2484 112) u128 128),Z3572⟩,⟨⟨Z939,(R Z4164 u127 127),Z939,Z939⟩,Z1778,Z2674,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1051 u69 69) u93 93),Z1837,Z2771⟩,⟨⟨Z315,Z3949,Z315,Z315⟩,Z1283,(R u57 Z2070 57),(R u64 Z3058 64)⟩,⟨⟨Z521,(R Z4023 u109 109),Z521,Z521⟩,(R Z1422 u84 84),(R u112 Z2261 112),Z3422⟩,⟨⟨(R u112 Z775 112),Z4099,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u1 Z1649 1),Z2583,Z3651⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3896,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1105,(R u6 Z1915 6),(R Z2829 u53 53)⟩,⟨⟨Z391,Z3968,Z391,Z391⟩,Z1322,(R Z2141 u58 58),(R u64 Z3219 64)⟩,⟨⟨Z575,(R Z4042 u84 84),Z575,Z575⟩,Z1488,Z2336,Z3488⟩,⟨⟨Z845,Z4119,Z845,Z845⟩,Z1720,Z2626,Z3708⟩⟩,⟨⟨⟨Z164,Z3913,Z164,Z164⟩,(R u71 Z1148 71),Z1952,Z2882⟩,⟨⟨Z451,Z3986,Z451,Z451⟩,(R Z1373 u123 123),Z2195,Z3319⟩,⟨⟨(R u6 Z644 6),(R Z4061 u126 126),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1541,Z2399,Z3522⟩,⟨⟨(R Z895 u84 84),(R (R Z4139 u109 109) u127 127),(R Z895 u84 84),(R Z895 u84 84)⟩,Z1751,Z2654,Z3754⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3933,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1210 u84 84),(R u71 Z1999 71),(R u57 Z2926 57)⟩,⟨⟨Z481,Z4007,Z481,Z481⟩,Z1390,Z2233,Z3352⟩,⟨⟨(R u7 Z697 7),(R Z4079 u93 93),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u64 Z1597 64),(R u57 Z2490 57),Z3578⟩,⟨Z950,Z1786,Z2679,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1067 6),Z1848,(R u117 Z2782 117)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3954,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1292 u58 58),(R u57 Z2078 57),Z3098⟩,⟨⟨Z529,Z4029,Z529,Z529⟩,Z1431,(R u112 Z2266 112),Z3432⟩,⟨⟨(R u112 Z784 112),Z4103,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u65 Z1670 65),(R (R Z2591 u113 113) u122 122),Z3658⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3901,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1118 7),(R u6 Z1923 6),(R u117 Z2836 117)⟩,⟨⟨Z424,Z3974,Z424,Z424⟩,Z1342,Z2161,(R u64 Z3265 64)⟩,⟨⟨Z579,(R (R Z4047 u84 84) u127 127),Z579,Z579⟩,Z1499,Z2348,Z3500⟩,⟨⟨Z856,(R Z4123 u109 109),Z856,Z856⟩,Z1727,(R (R Z2641 u113 113) u123 123),Z3715⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3917,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1155 71),(R u7 Z1968 7),Z2897⟩,⟨⟨Z460,Z3991,Z460,Z460⟩,Z1377,Z2214,Z3323⟩,⟨⟨(R u6 Z651 6),Z4065,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1549,(R u112 Z2415 112),Z3547⟩,⟨⟨Z902,(R Z4151 u126 126),Z902,Z902⟩,Z1763,Z2659,Z3776⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3937 u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1223 57),Z2005,(R u57 Z3000 57)⟩,⟨⟨Z495,(R Z4011 u126 126),Z495,Z495⟩,Z1395,Z2243,Z3376⟩,⟨⟨(R u71 Z720 71),(R Z4084 u93 93),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1615,(R u57 Z2503 57),Z3591⟩,⟨Z973,Z1798,Z2687,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),Z1852,Z2791⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3958,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1306,Z2117,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z537,(R Z4033 u84 84),Z537,Z537⟩,(R Z1450 u61 61),Z2273,Z3439⟩,⟨⟨(R u1 Z798 1),Z4109,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1693,Z2598,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3905 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1126 7),(R u70 Z1938 70),(R u117 Z2845 117)⟩,⟨⟨Z433,(R Z3978 u127 127),Z433,Z433⟩,Z1347,(R (R Z2168 u105 105) u122 122),(R u64 Z3271 64)⟩,⟨⟨Z599,Z4051,Z599,Z599⟩,Z1518,(R u112 Z2368 112),Z3509⟩,⟨⟨Z866,Z4129,Z866,Z866⟩,Z1736,(R (R Z2646 u113 113) u123 123),Z3721⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3921 u109 109),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1168,(R u7 Z1977 7),(R Z2907 u128 128)⟩,⟨⟨Z469,Z3995,Z469,Z469⟩,Z1381,(R Z2221 u123 123),Z3328⟩,⟨⟨(R u70 Z674 70),Z4070,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1559,(R u112 Z2470 112),Z3566⟩,⟨⟨Z913,(R Z4156 u126 126),Z913,Z913⟩,Z1773,Z2663,Z3783⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3941,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1231 57),Z2040,(R u57 Z3010 57)⟩,⟨⟨Z504,(R Z4015 u84 84),Z504,Z504⟩,Z1405,Z2253,Z3384⟩,⟨⟨(R u71 Z729 71),(R (R Z4089 u93 93) u127 127),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1630,Z2557,Z3609⟩,⟨Z977,Z1814,(R Z2699 u84 84),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u117 Z1034 117),Z1825,Z2766⟩,⟨⟨(R u71 Z312 71),(R Z3946 u84 84),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1271,(R u112 Z2054 112),(R u57 Z3015 57)⟩,⟨⟨Z513,Z4020,Z513,Z513⟩,Z1414,Z2258,Z3412⟩,⟨⟨Z751,Z4095,Z751,Z751⟩,(R Z1639 u128 128),(R Z2566 u58 58),Z3644⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3883,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),(R (R Z1900 u69 69) u109 109),Z2813⟩,⟨⟨(R u1 Z379 1),Z3965,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1319 u89 89) u122 122),Z2135,(R u64 Z3174 64)⟩,⟨⟨Z555,(R Z4038 u84 84),Z555,Z555⟩,Z1485,Z2329,Z3469⟩,⟨⟨(R u65 Z824 65),(R Z4114 u109 109),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1705,Z2618,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1142 71),(R u70 Z1949 70),(R u64 Z2873 64)⟩,⟨⟨Z443,Z3983,Z443,Z443⟩,(R (R Z1370 u89 89) u123 123),Z2191,(R u64 Z3282 64)⟩,⟨⟨Z633,Z4057,Z633,Z633⟩,Z1534,Z2395,Z3517⟩,⟨⟨Z889,(R Z4136 u109 109),Z889,Z889⟩,Z1746,Z2651,Z3737⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3928,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1191,(R u71 Z1993 71),(R u57 Z2920 57)⟩,⟨⟨Z477,Z4002,Z477,Z477⟩,Z1387,Z2227,Z3339⟩,⟨⟨Z686,(R Z4076 u127 127),Z686,Z686⟩,Z1587,(R (R u112 Z2485 112) u128 128),Z3574⟩,⟨⟨Z942,(R Z4165 u126 126),Z942,Z942⟩,Z1780,Z2675,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1057,Z1839,(R Z2776 u53 53)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3950,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1286,(R u57 Z2072 57),(R u64 Z3059 64)⟩,⟨⟨Z522,Z4025,Z522,Z522⟩,(R Z1425 u84 84),(R u112 Z2262 112),Z3424⟩,⟨⟨Z777,(R Z4100 u126 126),Z777,Z777⟩,(R u1 Z1650 1),Z2586,Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3897,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1110,(R u6 Z1918 6),(R Z2830 u53 53)⟩,⟨⟨(R u65 Z396 65),Z3971,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1330,(R Z2142 u58 58),(R u64 Z3220 64)⟩,⟨⟨Z576,(R Z4044 u84 84),Z576,Z576⟩,Z1490,Z2337,Z3491⟩,⟨⟨Z847,Z4120,Z847,Z847⟩,Z1721,Z2627,Z3710⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3914,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u71 Z1150 71),Z1958,Z2888⟩,⟨⟨Z453,(R Z3987 u93 93),Z453,Z453⟩,(R (R Z1374 u89 89) u123 123),Z2196,Z3320⟩,⟨⟨(R u6 Z647 6),(R Z4062 u127 127),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1545,Z2401,Z3524⟩,⟨⟨(R Z897 u84 84),Z4147,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1752,Z2655,Z3756⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3934,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1212 u84 84),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨⟨Z484,Z4008,Z484,Z484⟩,Z1391,Z2237,Z3372⟩,⟨⟨(R u7 Z703 7),(R Z4080 u93 93),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1601,(R u57 Z2496 57),Z3579⟩,⟨Z953,Z1789,Z2681,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1071 6),Z1849,(R u117 Z2783 117)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3955,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1293 u58 58),(R u57 Z2080 57),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z533,(R Z4030 u126 126),Z533,Z533⟩,Z1434,(R u112 Z2267 112),Z3433⟩,⟨⟨Z786,(R Z4104 u109 109),Z786,Z786⟩,(R u65 Z1673 65),(R (R Z2592 u113 113) u122 122),Z3660⟩⟩,⟨⟨⟨Z88,Z3902,Z88,Z88⟩,(R u7 Z1120 7),(R u6 Z1924 6),Z2838⟩,⟨⟨Z425,(R Z3975 u126 126),Z425,Z425⟩,Z1344,(R (R Z2164 u105 105) u122 122),(R u64 Z3266 64)⟩,⟨⟨Z580,Z4048,Z580,Z580⟩,Z1500,(R Z2351 u48 48),Z3501⟩,⟨⟨Z858,Z4125,Z858,Z858⟩,Z1730,(R (R Z2642 u113 113) u123 123),Z3716⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3918,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1156 71),(R u7 Z1971 7),Z2898⟩,⟨⟨Z463,Z3992,Z463,Z463⟩,Z1378,(R (R Z2217 u105 105) u123 123),Z3324⟩,⟨⟨(R u6 Z653 6),Z4066,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1550,(R (R Z2434 u109 109) u127 127),Z3550⟩,⟨⟨Z903,(R Z4152 u127 127),Z903,Z903⟩,Z1768,Z2660,Z3778⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3938 u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 Z1225 57),Z2011,(R u57 Z3001 57)⟩,⟨⟨Z496,(R Z4012 u126 126),Z496,Z496⟩,Z1400,(R u112 Z2250 112),Z3378⟩,⟨⟨(R u71 Z721 71),(R Z4086 u93 93),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1619,Z2541,Z3593⟩,⟨Z974,Z1799,Z2690,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),(R (R Z1875 u5 5) u53 53),Z2792⟩,⟨⟨Z368,Z3959,Z368,Z368⟩,Z1309,Z2119,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z550,(R (R Z4034 u84 84) u93 93),Z550,Z550⟩,(R Z1451 u61 61),(R Z2297 u61 61),Z3441⟩,⟨⟨(R u1 Z804 1),Z4110,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1695,Z2603,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3906 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1127 7),(R u70 Z1940 70),Z2859⟩,⟨⟨Z434,Z3979,Z434,Z434⟩,Z1348,Z2170,(R u64 Z3273 64)⟩,⟨⟨(R Z601 u5 5),Z4052,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1519,(R (R Z2380 u109 109) u126 126),Z3510⟩,⟨⟨Z868,(R Z4130 u126 126),Z868,Z868⟩,Z1741,Z2647,Z3722⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3922 u109 109),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1170,(R u7 Z1978 7),Z2908⟩,⟨⟨Z471,Z3996,Z471,Z471⟩,Z1383,(R (R Z2222 u105 105) u123 123),Z3331⟩,⟨⟨(R u70 Z676 70),Z4071,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1565,(R u112 Z2476 112),Z3568⟩,⟨⟨Z924,(R Z4157 u127 127),Z924,Z924⟩,Z1774,Z2665,Z3784⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3942,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1232 57),Z2043,(R u57 Z3011 57)⟩,⟨⟨Z506,Z4016,Z506,Z506⟩,Z1407,(R u112 Z2254 112),Z3385⟩,⟨⟨(R u71 Z730 71),Z4090,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1635 u128 128),Z2560,Z3610⟩,⟨Z1004,Z1820,(R u117 (R Z2749 u113 113) 117),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u117 Z1037 117),Z1826,Z2768⟩,⟨⟨(R u71 Z313 71),Z3947,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1272,Z2060,Z3052⟩,⟨⟨Z516,Z4021,Z516,Z516⟩,Z1417,Z2259,Z3415⟩,⟨⟨(R Z763 u48 48),Z4096,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1640,(R Z2567 u58 58),Z3645⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3884,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),Z1905,Z2823⟩,⟨⟨(R u1 Z382 1),Z3966,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1320 u89 89) u122 122),(R Z2138 u58 58),Z3178⟩,⟨⟨Z556,(R (R Z4039 u84 84) u109 109),Z556,Z556⟩,Z1486,Z2334,Z3470⟩,⟨⟨(R u65 Z830 65),Z4116,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1707,Z2619,Z3696⟩⟩,⟨⟨⟨Z161,(R Z3911 u93 93),Z161,Z161⟩,(R u71 Z1144 71),(R u70 Z1950 70),(R u64 Z2874 64)⟩,⟨⟨Z448,Z3984,Z448,Z448⟩,(R (R Z1371 u89 89) u123 123),Z2193,Z3317⟩,⟨⟨(R u6 Z638 6),Z4059,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1535,Z2396,Z3519⟩,⟨⟨(R Z892 u84 84),(R Z4137 u109 109),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1748,Z2652,Z3739⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3931,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1198,(R u71 Z1994 71),(R u57 Z2921 57)⟩,⟨⟨Z478,Z4003,Z478,Z478⟩,Z1388,Z2231,Z3341⟩,⟨⟨(R u7 Z691 7),(R Z4077 u93 93),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1589,(R (R u112 Z2486 112) u128 128),Z3575⟩,⟨⟨(R Z945 u84 84),(R Z4166 u127 127),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1783,Z2676,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1060 6),Z1846,(R Z2777 u53 53)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3952 u93 93),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1290,(R u57 Z2074 57),(R u64 Z3071 64)⟩,⟨⟨Z526,Z4026,Z526,Z526⟩,(R Z1426 u84 84),Z2263,Z3425⟩,⟨⟨(R u112 Z778 112),(R Z4101 u127 127),(R u112 Z778 112),(R u112 Z778 112)⟩,(R u1 Z1653 1),(R (R Z2588 u113 113) u122 122),Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3899,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1113 7),(R u6 Z1920 6),(R u117 Z2833 117)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3972,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1336,(R Z2143 u58 58),(R u64 Z3221 64)⟩,⟨⟨Z577,(R Z4045 u84 84),Z577,Z577⟩,Z1491,Z2339,Z3495⟩,⟨⟨Z849,(R Z4121 u126 126),Z849,Z849⟩,Z1722,Z2630,Z3712⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3915,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u71 Z1152 71),(R u7 Z1962 7),Z2891⟩,⟨⟨Z457,Z3989,Z457,Z457⟩,Z1375,Z2201,Z3321⟩,⟨⟨(R u6 Z648 6),(R Z4063 u93 93),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1546,(R Z2407 u48 48),Z3545⟩,⟨⟨Z898,Z4149,Z898,Z898⟩,Z1754,Z2656,Z3763⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3935 u126 126),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1214 u84 84),(R u71 Z2003 71),(R u57 Z2928 57)⟩,⟨⟨Z490,Z4009,Z490,Z490⟩,Z1392,Z2238,Z3373⟩,⟨⟨(R u7 Z704 7),(R (R Z4081 u93 93) u109 109),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u64 Z1607 64),(R u57 Z2497 57),Z3582⟩,⟨Z959,Z1794,Z2684,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1074 6),Z1850,(R u117 Z2785 117)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3956,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1294 u58 58),(R u57 Z2081 57),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z534,(R Z4031 u127 127),Z534,Z534⟩,Z1436,(R u112 Z2268 112),Z3436⟩,⟨⟨Z792,Z4106,Z792,Z792⟩,(R u65 Z1679 65),(R Z2593 u122 122),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1122 7),(R u6 Z1925 6),Z2839⟩,⟨⟨Z427,(R Z3976 u126 126),Z427,Z427⟩,Z1345,(R (R Z2166 u105 105) u122 122),(R u64 Z3268 64)⟩,⟨⟨Z590,(R Z4049 u93 93),Z590,Z590⟩,Z1502,(R Z2355 u48 48),Z3503⟩,⟨⟨Z860,Z4126,Z860,Z860⟩,Z1731,(R Z2643 u113 113),Z3718⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3919,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1158,(R u7 Z1973 7),Z2901⟩,⟨⟨Z466,Z3993,Z466,Z466⟩,Z1379,(R (R Z2219 u105 105) u123 123),Z3325⟩,⟨⟨(R u70 Z670 70),Z4067,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1553,(R u112 Z2462 112),Z3563⟩,⟨⟨Z905,Z4154,Z905,Z905⟩,Z1769,Z2661,Z3780⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3939,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1226 57),Z2017,(R u57 Z3002 57)⟩,⟨⟨Z500,(R Z4013 u127 127),Z500,Z500⟩,Z1402,Z2251,Z3380⟩,⟨⟨(R u71 Z726 71),(R Z4087 u93 93),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1624,Z2547,Z3598⟩,⟨Z975,Z1803,(R Z2696 u84 84),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),Z1879,Z2806⟩,⟨⟨(R u1 Z370 1),Z3960,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1312,Z2121,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z551,(R Z4035 u84 84),Z551,Z551⟩,(R Z1453 u61 61),(R Z2299 u61 61),Z3443⟩,⟨⟨(R u1 Z806 1),(R Z4111 u126 126),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1696,Z2604,Z3680⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1129 7),(R u70 Z1944 70),(R u64 Z2861 64)⟩,⟨⟨Z437,Z3980,Z437,Z437⟩,Z1354,Z2179,(R u64 Z3275 64)⟩,⟨⟨(R Z602 u5 5),Z4053,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1529 u93 93) u126 126),Z2382,Z3512⟩,⟨⟨Z876,(R Z4131 u127 127),Z876,Z876⟩,Z1742,Z2648,Z3724⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3925,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1174,Z1979,(R Z2909 u128 128)⟩,⟨⟨Z472,(R Z3997 u109 109),Z472,Z472⟩,Z1384,Z2223,Z3333⟩,⟨⟨(R u70 Z677 70),Z4073,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1566,(R (R u112 Z2482 112) u128 128),Z3569⟩,⟨⟨Z935,Z4162,Z935,Z935⟩,Z1775,Z2666,Z3786⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3943,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1234 57),(R u112 Z2045 112),(R u57 Z3012 57)⟩,⟨⟨Z507,Z4017,Z507,Z507⟩,Z1408,(R u112 Z2255 112),Z3386⟩,⟨⟨(R u71 Z732 71),Z4091,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1636 u128 128),(R Z2562 u58 58),Z3613⟩,⟨(R Z1025 u5 5),Z1822,Z2753,Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
