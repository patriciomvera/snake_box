import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2440934 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 66524279119913) (lf 122060489179290) (lf 3391803)) (node (lf 101715094446217) (lf 1564735) (lf 7181459523) (lf 139648178307096)) (node (lf 55528088969251) (lf 47833655337027) (lf 9298240007368016167084) (lf 139650862661696)) (node (lf 16040468655) (lf 16040845519) (lf 2089087) (lf 16040468655))) (node (node (lf 1679533) (lf 106115288703129) (lf 139103322218653) (lf 3490135)) (node (lf 120409073885339) (lf 140200551866551) (lf 57731139051561) (lf 102266661453876)) (node (lf 100617059377319) (lf 128107132035269) (lf 1144046262788145326) (lf 136353804124246)) (node (lf 132503030833321) (lf 186923151458372) (lf 8523751489) (lf 132503030833321))) (node (node (lf 99516071190675) (lf 103916399583387) (lf 140202833862871) (lf 3506547)) (node (lf 14832345237) (lf 106115557171361) (lf 59930565173291) (lf 117659958689846)) (node (lf 8560118009301034123400) (lf 129206375243971) (lf 1085497268139327664) (lf 138553498501216)) (node (lf 11363464596172608782356) (lf 8120901719) (lf 3260675) (lf 11363464596172608782356))) (node (node (lf 963857191877664914) (lf 95509714830349899919622172) (lf 123710025212113) (lf 3441023)) (node (lf 123708011454623) (lf 13624729795) (lf 68726792478797) (lf 1523770)) (node (lf 4094042157) (lf 14832771277) (lf 8523849851) (lf 139653681234026)) (node (lf 855785096552431766) (lf 136904298930377) (lf 3244315) (lf 855785096552431766)))) (node (node (node (lf 13020446866) (lf 66524279021593) (lf 8389369947) (lf 3547567)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 13134568226422340206660) (lf 109962437656616)) (node (lf 55528894308389) (lf 118211393151171) (lf 69826572574827) (lf 125357748158536)) (node (lf 12819226791) (lf 114912858317001) (lf 17114710206) (lf 12819226791))) (node (node (lf 1695919) (lf 106115288604825) (lf 1135030266232406172) (lf 3514795)) (node (lf 837756402579759250) (lf 140200551833759) (lf 132506789388489) (lf 119858847760436)) (node (lf 100067236438178) (lf 8560262142083443769540) (lf 132507192107217) (lf 125358956118106)) (node (lf 1080961229026328744) (lf 1540282755513507910) (lf 8389599297) (lf 1080961229026328744))) (node (node (lf 98966516727957) (lf 855787295844155546) (lf 122610245099727) (lf 3408249)) (node (lf 10805829783) (lf 869299194305118384) (lf 131407411765419) (lf 1490998)) (node (lf 102816082665643) (lf 129207314800843) (lf 2040037) (lf 131956697071716)) (node (lf 12685058197) (lf 6510288969) (lf 3547567) (lf 12685058197))) (node (node (lf 84628054252200188107210772) (lf 139101174472891) (lf 123709890961617) (lf 102264782405656)) (node (lf 123708011454617) (lf 5167947843) (lf 68726792429613) (lf 138550948364346)) (node (lf 12684992683) (lf 15906611405) (lf 8523833451) (lf 138555109113976)) (node (lf 31339772813353) (lf 1117012018962432152) (lf 3375413) (lf 31339772813353)))) (node (node (node (lf 145140367032329) (lf 136901614297269) (lf 6510321693) (lf 3211601)) (node (lf 7969822190145161560200) (lf 140200686117051) (lf 15638241477) (lf 125355600674856)) (node (lf 1026915284316102818) (lf 40136939708425) (lf 140203907735759) (lf 138551887888456)) (node (lf 1450033) (lf 123709085556937) (lf 8523849849) (lf 1450033))) (node (node (lf 10403094675) (lf 9150418326558640242840) (lf 69825498701911) (lf 3457381)) (node (lf 10805813403) (lf 9371806279240076607646) (lf 136905372803241) (lf 128654940913716)) (node (lf 89464347826477860678582280) (lf 8560262142083443769480) (lf 132507057856689) (lf 136354072559706)) (node (lf 3557187619) (lf 122060287959238) (lf 8121098337) (lf 3557187619))) (node (node (lf 47832447049751) (lf 35738222026805) (lf 140202699612319) (lf 3187075)) (node (lf 12819095707) (lf 869298094524989600) (lf 129758144315562) (lf 138550679928886)) (node (lf 102816082649251) (lf 1053962173398221003) (lf 1876149) (lf 1917034)) (node (lf 11437260579666835947558) (lf 5973286937) (lf 3227913) (lf 11437260579666835947558))) (node (node (lf 84122774184073) (lf 106115557138605) (lf 8302034753247350751392) (lf 119856968712216)) (node (lf 6644080675) (lf 6778626117) (lf 139104127639757) (lf 119859653066816)) (node (lf 12684992677) (lf 14027448519) (lf 8255266875) (lf 12684992677)) (node (lf 66524816023607) (lf 12765696388745191309338) (lf 3506485) (lf 66524816023607)))) (node (node (node (lf 13423149193) (lf 101717107875993) (lf 123709890977949) (lf 3473749)) (node (lf 10404224882845128286226) (lf 140200686117039) (lf 62129454227529) (lf 136350717116456)) (node (lf 1368103) (lf 119311039013063) (lf 1144046262788374734) (lf 125358687682646)) (node (lf 106114751783081) (lf 1008921229322191048) (lf 8523817073) (lf 106114751783081))) (node (node (lf 3556941843) (lf 94905178124558541550665754) (lf 123710025195727) (lf 3359091)) (node (lf 10805813397) (lf 106115691421857) (lf 1117024664621449384) (lf 139650057355316)) (node (lf 101716705222793) (lf 58829979607107) (lf 1085498367919587504) (lf 1835104)) (node (lf 3959840803) (lf 122060220711062) (lf 3162371) (lf 3959840803))) (node (node (lf 118208171548823) (lf 68723570860085) (lf 9371954918371161129118) (lf 3441021)) (node (lf 14966841503) (lf 6644392003) (lf 68727060930667) (lf 117660227125306)) (node (lf 837765199746654370) (lf 13758980293) (lf 16712016089) (lf 2080894)) (node (lf 105015642742935) (lf 123709622509721) (lf 3260685) (lf 105015642742935))) (node (node (lf 101715094462601) (lf 139101174472861) (lf 1013430876934635680) (lf 128653061865496)) (node (lf 11476983971) (lf 1026932878649893058) (lf 132507057823917) (lf 128655746220096)) (node (lf 4228243499) (lf 14966972619) (lf 16980484317) (lf 4228243499)) (node (lf 35737953542185) (lf 122060556427466) (lf 3473719) (lf 35737953542185))))) (node (node (node (node (lf 1335443) (lf 66524279119897) (lf 1810525) (lf 3440955)) (node (lf 119309428007061) (lf 35738356244535) (lf 7181459491) (lf 98967321215016)) (node (lf 55528894275619) (lf 113812943986883) (lf 8855504637150434525356) (lf 117661166649416)) (node (lf 11745452199) (lf 8781650092566125297862) (lf 14093884496544365527102) (lf 11745452199))) (node (node (lf 13691617436) (lf 136902151184565) (lf 1135030266232520908) (lf 3359067)) (node (lf 102815008776339) (lf 140200551866543) (lf 66528037642281) (lf 105565196386356)) (node (lf 100617059360931) (lf 128107668906181) (lf 1144045712696787118) (lf 138552827412566)) (node (lf 132504104607917) (lf 186923151458324) (lf 8523620417) (lf 132504104607917))) (node (node (lf 99516339658901) (lf 105015911211163) (lf 123710025162911) (lf 3539315)) (node (lf 14832607389) (lf 106115557105825) (lf 131407546245323) (lf 119858981978166)) (node (lf 8560118009301034107016) (lf 129207314784459) (lf 811059) (lf 139653010145376)) (node (lf 11363446580124630417428) (lf 5973401625) (lf 3416479) (lf 11363446580124630417428))) (node (node (lf 963870386419859607) (lf 106115557187765) (lf 123710025212065) (lf 92369177608216)) (node (lf 106113677893785) (lf 111063963566275) (lf 68726792478765) (lf 128655343566906)) (node (lf 7315365933) (lf 15906513101) (lf 8389615723) (lf 136355548954736)) (node (lf 104465886920854) (lf 123709622395033) (lf 3277083) (lf 104465886920854)))) (node (node (node (lf 40134926082057) (lf 106115288719541) (lf 6241869853) (lf 3490115)) (node (lf 7969822190145161576596) (lf 106115691405495) (lf 13134568226422340206628) (lf 117659019165736)) (node (lf 55528894341157) (lf 113263121064130) (lf 140203907735787) (lf 1638472)) (node (lf 16040452263) (lf 123709085573321) (lf 17114579134) (lf 16040452263))) (node (node (lf 13825851550) (lf 136902151184553) (lf 1826911) (lf 3375461)) (node (lf 981871590655615122) (lf 7084410014100092207262) (lf 132506789388457) (lf 123157382692916)) (node (lf 1384489) (lf 7969930299079227113608) (lf 132507192107185) (lf 1785946)) (node (lf 1080969475564880040) (lf 1540282755513507862) (lf 8389533793) (lf 1080969475564880040))) (node (node (lf 1237015) (lf 103366643761306) (lf 140202699612375) (lf 3449251)) (node (lf 12819112095) (lf 869299194305118368) (lf 130857723322570) (lf 128655075131446)) (node (lf 129204361732267) (lf 129207314768067) (lf 2039989) (lf 136354743648356)) (node (lf 846777897163456660) (lf 8120967257) (lf 3383707) (lf 846777897163456660))) (node (node (lf 84628054252196339615170568) (lf 139100906021045) (lf 123709890896033) (lf 105563317338136)) (node (lf 864779649745649816) (lf 6778560579) (lf 139104396091627) (lf 139650460008506)) (node (lf 15906218155) (lf 8707854109071898132676) (lf 8523833435) (lf 139654620758136)) (node (lf 31339772813337) (lf 1794139) (lf 3391797) (lf 31339772813337)))) (node (node (node (lf 110512261243017) (lf 106115288719529) (lf 8389369885) (lf 3375445)) (node (lf 1269787) (lf 106115691372719) (lf 128108474179749) (lf 1376296)) (node (lf 1026919682362613922) (lf 99135754527523827993837576) (lf 140203907735727) (lf 139651399532616)) (node (lf 97318524526761) (lf 132505178579145) (lf 8523849841) (lf 97318524526761))) (node (node (lf 10403111059) (lf 9150449853405299277976) (lf 69825364451415) (lf 3506533)) (node (lf 10537361557) (lf 1581121) (lf 132506789159081) (lf 131953475846196)) (node (lf 89464347826477860678565896) (lf 8560262142083443753096) (lf 132507057660081) (lf 138553095848026)) (node (lf 3557187603) (lf 122060287959190) (lf 8121098305) (lf 3557187603))) (node (node (lf 100615582834835) (lf 68723839311931) (lf 140202699579599) (lf 3375485)) (node (lf 14966579355) (lf 5033730115) (lf 130857655943338) (lf 139650191573046)) (node (lf 129204361715875) (lf 1679437) (lf 138555109966004) (lf 1966192)) (node (lf 11437260579666835947542) (lf 8120901657) (lf 3178765) (lf 11437260579666835947542))) (node (node (lf 88520954929289) (lf 106115557138589) (lf 1013431976714764448) (lf 123155503644696)) (node (lf 6644129827) (lf 112713432342723) (lf 139104127639725) (lf 123158187999296)) (node (lf 15906218149) (lf 14966989007) (lf 8255135803) (lf 15906218149)) (node (lf 31339772715033) (lf 122610379350219) (lf 3522869) (lf 31339772715033)))) (node (node (node (lf 147339658756124) (lf 136901614297257) (lf 139103053766861) (lf 3490133)) (node (lf 102815008792731) (lf 140200686117023) (lf 62129454227497) (lf 138549740404776)) (node (lf 30239321546787) (lf 128107132035271) (lf 1144046262788374702) (lf 1753174)) (node (lf 132503030849705) (lf 1080978823360118984) (lf 8523817057) (lf 132503030849705))) (node (node (lf 3556974613) (lf 94905178115550791936065562) (lf 140202833862875) (lf 3391859)) (node (lf 12684894365) (lf 106115691389089) (lf 1080992018976014504) (lf 102266795671606)) (node (lf 128104984289417) (lf 120410416455883) (lf 8892402629997261095088) (lf 128657893703776)) (node (lf 3959840787) (lf 1777753) (lf 3187075) (lf 3959840787))) (node (node (lf 118209782161559) (lf 68723839311925) (lf 9371954918370892693662) (lf 3473789)) (node (lf 1318945) (lf 11880144576919061954627) (lf 68726792478821) (lf 119859250413626)) (node (lf 1053937981860438178) (lf 14832738507) (lf 16712016057) (lf 131957099724906)) (node (lf 104465954168998) (lf 136903762043081) (lf 3277077) (lf 104465954168998))) (node (node (lf 88520954912905) (lf 7084401006900703232156) (lf 7181475939) (lf 131951596797976)) (node (lf 93469629776035) (lf 125357748953282) (lf 139104396091597) (lf 131954281152576)) (node (lf 11879702699) (lf 16040714443) (lf 16980484285) (lf 11879702699)) (node (lf 35737953542169) (lf 999920078253801626) (lf 3506487) (lf 35737953542169))))) (node (node (node (node (lf 1597587) (lf 66524816023593) (lf 6510321755) (lf 3522875)) (node (lf 101715631349897) (lf 69823350956091) (lf 59930162520101) (lf 100066832859176)) (node (lf 29140078370853) (lf 118210990497987) (lf 9298226494919463764140) (lf 119860189937736)) (node (lf 12819226795) (lf 1712209) (lf 140203773386943) (lf 12819226795))) (node (node (lf 1433759) (lf 136901614280873) (lf 1135030266232520860) (lf 3391835)) (node (lf 120409073901723) (lf 140200551866527) (lf 66527500509225) (lf 109963242962996)) (node (lf 95668787273890) (lf 128106595131529) (lf 1974385) (lf 139652339056726)) (node (lf 132504104607913) (lf 186922882859028) (lf 8389599345) (lf 132504104607913))) (node (node (lf 85772108734610) (lf 104466222637226) (lf 140202833862863) (lf 3252619)) (node (lf 6375596059) (lf 106115288670369) (lf 131407546245291) (lf 123157516910646)) (node (lf 1400875) (lf 120410416439491) (lf 203417839222834) (lf 1867876)) (node (lf 11363464594523139899412) (lf 66526963769431) (lf 3482023) (lf 11363464594523139899412))) (node (node (lf 963870386419851410) (lf 106115557187757) (lf 123710025179297) (lf 98966247473176)) (node (lf 123705863938201) (lf 1613893) (lf 68727060930661) (lf 131953878499386)) (node (lf 11879686315) (lf 14832738501) (lf 8389615707) (lf 138554572243056)) (node (lf 1515577) (lf 136904298930329) (lf 3457321) (lf 1515577)))) (node (node (node (lf 145138219417609) (lf 101717107974313) (lf 6510321741) (lf 3408201)) (node (lf 7969822186296669536392) (lf 106115691405487) (lf 13134550210374361710628) (lf 119858042454056)) (node (lf 99517145063587) (lf 117661570228418) (lf 132507192090831) (lf 128656283091016)) (node (lf 16040583343) (lf 132505178595529) (lf 140203706269886) (lf 16040583343))) (node (node (lf 1812111379) (lf 136902151184537) (lf 53332690034775) (lf 3391845)) (node (lf 1946378261) (lf 9371810785588751483038) (lf 128108474212521) (lf 125356405981236)) (node (lf 57727112241189) (lf 8560226109437932765320) (lf 132507192074417) (lf 128657491050586)) (node (lf 3691421747) (lf 1540279456911376406) (lf 8389533761) (lf 3691421747))) (node (node (lf 30238247673875) (lf 104466155389082) (lf 122610245099679) (lf 3473785)) (node (lf 14966595743) (lf 869299194305052832) (lf 130857723322538) (lf 131953610063926)) (node (lf 102815948431523) (lf 981897982156300482) (lf 2072805) (lf 138553766936676)) (node (lf 1499191) (lf 6510288921) (lf 3178761) (lf 1499191))) (node (node (lf 84628054252200188107210760) (lf 139100906021037) (lf 123709622460577) (lf 109961363914776)) (node (lf 1008894837821505688) (lf 5167980613) (lf 132507057873101) (lf 109964048269376)) (node (lf 12685025453) (lf 5436465223) (lf 8523833403) (lf 139654889193596)) (node (lf 66524279136309) (lf 12765696389844770185290) (lf 3424565) (lf 66524279136309)))) (node (node (node (lf 11275534473) (lf 106115288719513) (lf 123709890977997) (lf 3391829)) (node (lf 50031738724379) (lf 106115691372703) (lf 1908841) (lf 128654135607336)) (node (lf 1026919682631049378) (lf 99135754527527676485861384) (lf 140203773485263) (lf 119861129461846)) (node (lf 106114751783085) (lf 132506252353741) (lf 8523849825) (lf 106114751783085))) (node (node (lf 84672462880915) (lf 1531963) (lf 52232909938719) (lf 3285391)) (node (lf 12684861595) (lf 106115691421881) (lf 136904835670185) (lf 136351522422836)) (node (lf 128105521160359) (lf 1663051) (lf 132506789224625) (lf 139652607492186)) (node (lf 3959873587) (lf 118761685827734) (lf 8120967233) (lf 3959873587))) (node (node (lf 118207768879251) (lf 33539064504365) (lf 140202699579551) (lf 3391869)) (node (lf 12819095703) (lf 6644342851) (lf 1941613) (lf 105565599039546)) (node (lf 129205167055019) (lf 7315497035) (lf 2039929) (lf 2031736)) (node (lf 11437233557518980268054) (lf 123709622509769) (lf 3195149) (lf 11437233557518980268054))) (node (node (lf 101715631349911) (lf 139101174472885) (lf 1013431976714698912) (lf 125354526933016)) (node (lf 11208532131) (lf 125907840311491) (lf 139104396091621) (lf 125357211287616)) (node (lf 15906349229) (lf 16040730831) (lf 2072701) (lf 15906349229)) (node (lf 66524279136297) (lf 122610379350171) (lf 3359031) (lf 66524279136297)))) (node (node (node (lf 1417373) (lf 136901614297241) (lf 139103053766813) (lf 3359063)) (node (lf 120407194837147) (lf 105015911309487) (lf 66527500738633) (lf 139649252048936)) (node (lf 96218610196643) (lf 128107668906183) (lf 1080995317913600174) (lf 128657222615126)) (node (lf 132504104607919) (lf 1080987069898670284) (lf 8523817025) (lf 132504104607919))) (node (node (lf 3557007381) (lf 105016045559979) (lf 123710025195679) (lf 3424627)) (node (lf 14832378013) (lf 106115691323553) (lf 1117020815994978472) (lf 105565330604086)) (node (lf 6789194545579406164104) (lf 129206509478091) (lf 1085498367919390896) (lf 131956428636256)) (node (lf 1482805) (lf 6510288983) (lf 3219847) (lf 1482805))) (node (node (lf 118209782210711) (lf 68723570810925) (lf 9371950412022486253726) (lf 3383707)) (node (lf 106113677910169) (lf 13356277955) (lf 59930565189709) (lf 123157785346106)) (node (lf 1417261) (lf 15906480331) (lf 136904835801273) (lf 136355146301546)) (node (lf 104465954168982) (lf 119311441666201) (lf 3375385) (lf 104465954168982))) (node (node (lf 101715631349909) (lf 9298010295745849426076) (lf 6778806339) (lf 136349643374616)) (node (lf 1351717) (lf 125358017388738) (lf 139104396091565) (lf 136352327729216)) (node (lf 11879702695) (lf 14966972615) (lf 16980353213) (lf 11879702695)) (node (lf 66524816023605) (lf 122060556427418) (lf 3522871) (lf 66524816023605))))) (node (node (node (node (lf 1597603) (lf 66524816023577) (lf 6241869901) (lf 3277117)) (node (lf 6789122479188201341064) (lf 69823350956087) (lf 57731139018789) (lf 102265856147496)) (node (lf 55528357437477) (lf 118211393167559) (lf 1957999) (lf 123158724870216)) (node (lf 16040452267) (lf 12396716473473078771788) (lf 17114710238) (lf 16040452267))) (node (node (lf 1695903) (lf 136901614280857) (lf 1135028616763637916) (lf 3440987)) (node (lf 120409073868947) (lf 140200551833775) (lf 136905372803301) (lf 117659824472116)) (node (lf 100067236446375) (lf 128107668971721) (lf 132507192107241) (lf 123159932829786)) (node (lf 864788446912544936) (lf 1761367) (lf 8389599329) (lf 864788446912544936))) (node (node (lf 98966516703378) (lf 104466222637210) (lf 140202833862815) (lf 3375481)) (node (lf 10805829787) (lf 7121298999747529801888) (lf 130307900137643) (lf 125356540198966)) (node (lf 10994736874783114616866) (lf 129206509461699) (lf 2072825) (lf 128658162139236)) (node (lf 103915996881045) (lf 66526426882073) (lf 3514795) (lf 103915996881045))) (node (node (lf 1253401) (lf 106115557187741) (lf 123710025113761) (lf 100065759117336)) (node (lf 123708011454621) (lf 4899512387) (lf 68726792429645) (lf 136351925076026)) (node (lf 11611234469) (lf 15906480325) (lf 8389615675) (lf 139654083887216)) (node (lf 35737953558581) (lf 136903761928345) (lf 3162411) (lf 35737953558581)))) (node (node (node (lf 145140366901257) (lf 101717107974297) (lf 8389402717) (lf 3457353)) (node (lf 7969822190145161576584) (lf 106115691405471) (lf 13134568226422339960868) (lf 123156577386536)) (node (lf 99517413531813) (lf 1646665) (lf 132507192090799) (lf 136352864600136)) (node (lf 8781505959783715651750) (lf 132506252353743) (lf 140203706269886) (lf 8781505959783715651750))) (node (node (lf 10134659219) (lf 136901614182553) (lf 69825498701915) (lf 3424613)) (node (lf 4093878293) (lf 9371810785588483047582) (lf 136905372803273) (lf 1474612)) (node (lf 57727112224777) (lf 8560262138234951729288) (lf 132507057856721) (lf 131956025983066)) (node (lf 3959857203) (lf 122609976533143) (lf 8389402689) (lf 3959857203))) (node (node (lf 47832447000599) (lf 1548349) (lf 140202699612367) (lf 3506553)) (node (lf 10671579287) (lf 869299194036617376) (lf 1071986469458493610) (lf 136351656640566)) (node (lf 129205167038635) (lf 1053955576194228418) (lf 2072757) (lf 139653278580836)) (node (lf 34638307680279) (lf 8120901705) (lf 3211529) (lf 34638307680279))) (node (node (lf 88520954929301) (lf 139100906021021) (lf 1013431976714764496) (lf 117657945423896)) (node (lf 1008911880453079196) (lf 6778593349) (lf 132507057873069) (lf 117660629778496)) (node (lf 15906250925) (lf 14027448523) (lf 8255266907) (lf 15906250925)) (node (lf 35737953558553) (lf 12765696389844770185242) (lf 3473717) (lf 35737953558553)))) (node (node (node (lf 13423018121) (lf 136902151184567) (lf 139103322218715) (lf 3424597)) (node (lf 50031738707987) (lf 140200686117047) (lf 66528037642341) (lf 131952670539816)) (node (lf 1026919682631073957) (lf 128106595147973) (lf 140203773485231) (lf 123159664394326)) (node (lf 132503030849709) (lf 132506252353737) (lf 8523849793) (lf 132503030849709))) (node (node (lf 1220629) (lf 94905178124558541550665770) (lf 123710025195735) (lf 3482023)) (node (lf 14832345243) (lf 106115691421873) (lf 1117024664621449416) (lf 138550545711156)) (node (lf 128104984289445) (lf 58829979623499) (lf 1085498367919587536) (lf 125359358771296)) (node (lf 3691405347) (lf 999917878962077846) (lf 7584096321) (lf 3691405347))) (node (node (lf 100615985504407) (lf 33539064504349) (lf 8265145767599913156766) (lf 3416479)) (node (lf 14966579351) (lf 6644359235) (lf 62129722712165) (lf 109963645616186)) (node (lf 129205167022243) (lf 14027432139) (lf 1693419987324829752) (lf 2064508)) (node (lf 105015777091735) (lf 136904298930391) (lf 3244301) (lf 105015777091735))) (node (node (lf 119307817394327) (lf 139101174472877) (lf 1013431976446263456) (lf 1245208)) (node (lf 11476967587) (lf 112163609419970) (lf 132507057823949) (lf 1572928)) (node (lf 8707709976289488486564) (lf 13893198023) (lf 14020088513050138345532) (lf 8707709976289488486564)) (node (lf 66524279136281) (lf 122610245001371) (lf 3408183) (lf 66524279136281)))) (node (node (node (lf 1679517) (lf 106115288703145) (lf 139103322218701) (lf 3408215)) (node (lf 102814874558611) (lf 105015911309471) (lf 66527500738601) (lf 100067638165556)) (node (lf 100616656707747) (lf 128106595147913) (lf 9372026984762365821102) (lf 131955757547606)) (node (lf 106114751766697) (lf 5973254165) (lf 8523751521) (lf 106114751766697))) (node (node (lf 10182836931263069331474) (lf 105016045559963) (lf 123710025162959) (lf 3473779)) (node (lf 12684861589) (lf 106115557171377) (lf 1925227) (lf 109963377180726)) (node (lf 8560118005452542083208) (lf 120410282221763) (lf 1085498367650955440) (lf 136354475212896)) (node (lf 11363464596172608782372) (lf 5973401673) (lf 3227907) (lf 11363464596172608782372))) (node (node (lf 819742003801809042) (lf 68723570810909) (lf 1843297) (lf 3408255)) (node (lf 123705863954585) (lf 13624713411) (lf 59930565189677) (lf 125356808634426)) (node (lf 7315234859) (lf 14027432133) (lf 136904768684216) (lf 138554169589866)) (node (lf 101167352037526) (lf 136903762043033) (lf 3490073) (lf 101167352037526))) (node (node (lf 119307817394325) (lf 9298023808193998979228) (lf 6778806307) (lf 138548666662936)) (node (lf 29139809902627) (lf 125358017413317) (lf 9298240007368016167116) (lf 138551351017536)) (node (lf 12819243183) (lf 16040714439) (lf 139104060407996) (lf 12819243183)) (node (lf 31339638497305) (lf 120960977551514) (lf 3359035) (lf 31339638497305))))))
set_option maxRecDepth 524288 in
private def p2440934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186424646178c96185a317c64b0c5d17f630485fc8f9308a4163461b8c361f240e047af874218563d786149073135c41bc47b091520d615085889067042424646398a42132a2e5c03b03850e7e2a286390b9617a431581c3073e1232418c05b042a023a409c3d30076204c2ab482f8aae0eac30e8646905b12942ab482b809e0eaa2e3c6210b8e155a413c827038120a617783a0904f18742f447b38f66122a412c5630aed208e10582d09043136c2bb45f5809e0a0c0e944dd88f6137417884888bbb17d432e85dc875b11ec26b849709110c461d6831100d5207e01d83a4903b11ec40dc55710331ff432345d38ba6006a40bc42b08e9205601d83a28b770bbc24445b98b7616e2409c64f0f9a0e8a408c297059d203e01d81c0866f0ce419b8788901b0b7c1ac82fc8f9f09e43e7480b8426076a404c5870b160a6c3dc480786d2008c2108504900b0d9417e48038e1612843494797883a1e5a400c5770fff194c3fec5cb0c7215123fdc511071a14fa3fcc2970b151fde11480e9011d1fd61f184768f5f1ebc2ab47d181d21f423f9c1a505911fc62a081810a6d18de08e813e8c1f18dc30745c78b8e193a3f7c50b0b0d187632e861c8fdb087c3e947eb843e1f423f4c259047113de27b80228fbf13ec3ef47d7852e1f5a3f3c28b03b91f960c4802a8bd7195c2f547e3886e0eca3f0c3970966069429f462d8cae18b23efc4fd0045177e31485de84d709ac12347dd8a2217961c7853c8b8b17142f247db84d2091a3ecc4410b15195632b86548eff0a443bf47d7841607723eac3d5072e11da3e9c1a5059d170e32485c30c2a0e923e8c1a505a117ce1a584008b9317242f947cf84ee008a3e6c5c70c3518c61d286198c6218dc30c47cb8c361f2631485f08f8f195c30a45ef8f3617ba3e2c44b07711f0e0e185f10b8e186c1d245ff8b9617fa3e0c3d5088211da3dfc7af0bd51ef6177848c8f7715bc2a247b986fe1dea3d3c15709a51dee0c6802a847b08f439d85690e861dec2c3823d0e7615a43a1856f0e4e1eac15185890ef708f439d85630e8215a43a1877b0b0a15bc39387ab030e091413486f30a261e9a3bdc77b047a1cec2b487430ade1c9c3dc87b506f60fe23dcc23d0e7615a42c587428f6b0a94151802a8ef708f439d85630e8215bc393841b083a008c13687b5048a091c0a480a50ef600aa3dac23d0e7615bc39385690e860a4415282a30de600ac3d587b48f6f14442c347b58ac61d042b487430b0e14443d347b38c5a1ebe32b86488f2b0dec2c3423d847a1ecc3a1478f854a11542c7423d8f5e1d0411e878f02aa055c0a7856b0f2a1c9c1a58349068600240158023014e10743d847b38f1e08f426481550f661e3c11e84c90b111ebe11e878f02aa055c0a785610aca1d0c393834b06920d0c004802b00461ebc05382a50186091a3d9c587054a1e7a3d8c24701b20ff23d7c23d0f1e05540ab85610aca1d0c393834b0f561eb600487a1814e0ff23cfc37900551e6e2e286308f33013c0e944c58f3e187211ec78f02aa053c3cd823d0e8615842b587410e4e0294050802b09e2008c265841b07020fe211ec79b0f1e05540a7823d0e82159439380a501421eac3c8802307f20da4265423d8f1e1e6c12185890f321e3c11e84c50afd1e663c7879b04861e843cc87908f4302dc27884ca8f371e6c20087270ad61d0c2c3823d0f361004393856b0e861e4415282468f3708f43c78155029e1e6c393856b0aca1d0c3a0879d099613ac39e87ad05221e8437947ad847a091a3cec585048d1e6e1ff87ab0e8615843a0879b083a008a11ec78f02aa09043ce8743047a1d042b2872708021eae22887a9889e00aa11ec79d0e861e3c11e82690de61e943d3c73d0f43151c3d047a58a1616223d0c5b30e7d1e7e2e586128f0f000408587868f3b1e3c120814f0ac215ac3a0872704de008c3cdc41b07fd1e5e20d80228f1f1e3c12587970e861e743c884d3099a1e3c3cd87410aca1c9c1a4802b054609323cec7970e861e3c152824c8f3709bc27847978f1e15843a0879704961e562b0874104de1e523cbc4d109e209bc125478f8f3602d43c780a506ba1e443a185610f2a1d0427884d086bb1334269817506ba008a3c7c79b016a1c9c3cb85650f1d1e6e3ce80a7013e1c9c12285650f361d0427884cc8f3b1e7c05280a1048a1e6c26684d309e20d243a0802b0ac21e723cfc79f0e7e1c9c2b585650e861d04122879b0522133437984eb0b661cf23cfc24501a21e6c26684d306ba1e7c00487a101420d24011802b02e61e8e0c480fa8f431c9c2b285470e811e7e1a583470e4e00ac2b5879d85461d0a3cdc0d1031a00ac28a837b0e8613442b0856b0e821c9c05084f08f2f1c9c2b287410ad61d0c268823f016a09b4011833d0f2e1e66069858a8f2f1c9c2b587430056145c26647958ac215ac3a0872704da1e4e1a180228f23145c2eac515005516f600d85bd0ba91e3e27887408b7316e4000478d869613423c5c5b30de51e260008787803616e432885d28f0b19742fa44f189e613c4011478386921e0622783f88eff098c123477d8b2616643a085470e7d1dee2b4856f0e861c9c227858706f61004121858a8ef30b7c265477783fa1af23bac1ed03e21a8a3b9c7550e8a125c3a9476f8ede1dc61e583c10e2d1dbe39083bd0e7d) (ReplayFast.packedGroup 6 0x772024c083009116ee24c85ba92ab029c1ff49538122023c017806492a30cc44828332929f069429c4817902e077a3d1c15709a1130e26181730f460d722ddc4d70b7525361b480c30045252e1e7881a92931154496494783a61bfc2ce876c83a716442d4870080db0f3c03641078e36074c0278676820702d405440b981720b3206dc2f105d6040a034c3ab01b601a2080c10702021e2240bc81703b9170e2e185568c6300ec318494587c224c24a1c4b10abd25060678060927f14a423a463189420bbc31887bc8f870e5c487461b824a062c30d47bd82121f0c2a187bc927b10cc1d5493b8a2a161a49cc42d075524de20783a0926b0fe41c084ca91770a5c3ec481783120492307c21501d20b1a2fcc12503c50e1e0708470870b0a5c2c4436d86da0e1a036c2ef0749002e00585f70bf217ec3e3860f0bbe18841d088bb00da0e141d540db81b6205a499c3c31055205620483a28c37060c26645f1831a0aba188c3c3007624240e085e90be218742ef83108bbb00ec1e1861b1029075603585dd03a924c6257855e8f8704243e14607805a0262243c60b0a8a18ec3e685c90c920e940e184870aad098613085c10c0d23c61f288f0925f111c2c54839849e15fa24dc49b107123d601d88f4925b0a6c2c5492b852224a61348244924f098c1224925830206a2491c403074524861e083a2923f0f741d9491d8452224248dc43b0b152466090829303c1122e24f810908f6122a48bc0d901a609222dcc4450f6d11fe23e847f0b711f0e17787c2870b0e14215840301b611d2413c3c30076209c415491589d6132a489c2910b15244617882eb0f1113161de882b098a22ba41bc10b106d141600f801d0a09243e25783328bfb17f42a2490d880a22ba485c3c3103d24261e1803b0c360e92483c3970661241616e830c92070e5c23c49018786205247fc24702d2093241cc47b0bae20e247ec543037d033606680ea91f70a84122423d847a15cc36e48f98bae12223c3c3fd0802030c1ad80228207040c3c348f788fe06c431d48f584b2102446248f3819e017a478c0e9012123be1ca847891db03a410a809091d7068c29e48e981d20b2a473c3c10755125e24b869091cb1f3430548e3862e0b7417c48e1893620e246fc24f107920e608488388baf1e6c2eb483189aa22e212bc0e907b220c20e2c1af04ae0712203c40707412376128872891b70b7c1ac82f88ba3174400d480f83fe203a46cc377069d235e1fc80d307fd0c2e170837706152356066845a914306d445048d386ae0e62322c4bf0c89071601e81c491a30f7c45448cf80720e8a466c0f902b1232e11683df1112016c1d981dd08922326149802a918f1c0414186d2918b186c1d1448b8ffa18ac24542d585aa18ea174c2e90741123e177848e918711ec38e48c187b60cca45fc1af04ae00f40e048bd819a0b32098c00b026122ee00583149173042424748b786f220fa45ac2ef0d49095610081af04a922ce30b83a0916312843de48af879a2052456c37d11121162455c4a50e1122a602d83b2914f120431d48a580b6077212ac255020a06fa451c3bd077e1c1a450c28903a5025e04b8788913f06bc31d489d8b7e1782314c62903ea080434f46298d0607b4342425184a218a244dc56d0ad61b6a38ac89b0e2a1c9c21987168e2b10bc218871491371d0c392842d0e6907460da81d09133114c22a802a912f0dcc1be8330912b225434282090ccd22560fb81f50cc5224e36584db0d8d224606680ec911f061c0c580fa911b21bc265488b80520de4269816b02b11f6e2b385630dc5018e06b80628cbb0df418646578aca158c3964285850a0a2435e46518ec2136c3a7464b81a602a2322c84109b61222321c47b0911136626c875b09b61d22320c5670ac21baa31fc0d700c1128e24d84a30e95136626c84e50e8d18f62b285670db518d600f80a88c5306bc0fc8109037d05ae265816b09a5189614587da8b8318d42e040018c6a00022dfc6450b7d174632285d08bcf19442f345d98c961762311c6570c49180632b86008c13197431146058c12181216dc62905b5188631486208a8b190c2a2460b8c8215122ecc63d0a89175e31f854485b7182c16d401b8bae006a2e0c5d9003500062e080008b7f16fc00047bb88f61eea409c2031025218e117886291130854425485f82ce217a3bec59f0ef920fe1ac883e878f0f1c415427f818610a4010827e910f004c047488586920fe2441c3890655220623a846f01d20fa243fc0e305a121f61c083730a7d21ee29c83750a8121e60f5879890ef004c04845ed8c9617b243ac0b1059521ce069824690e30e5423a486f89da13bc011486d829e0912435c16b02b50ea621983a888db11b42a04869819a0b3a433c0e70599219601b81c090c712d41f3855e90c300c4059804690bf03dc08a485d8026021a42dc0f9048921660ab824490af031c05880ec90ab12d42af4501872e14fa1aec24d048a02d41ae44f789f213da27fc4ff00421402429c1b5051208e2428c18702b5213e3df81be909b107c210802284f7007c010827a90970a5402b81dc8c77195c31d85449093144c15185888337066c423c5130a7d20a61e48828908b06bc0d686ba8f770bbc3dd84890f3618fa421c2a908aa162a420c47b0ea120fe16f834e907b06bc0df483b8742)) (q (ReplayFast.packedGroup 6 0x1c17e880d05f600841fc80d900561f940a8828d0546297c25a84af13aa153c09a49d58eb228fc4ea8764947f164c51f44d78ebe135c3b24a5f81b200ac151828d03a628f61ff823f0afd158651e856094a312445284a5d831a06142664a5b8876277a528c00705fa203400f8a5094b31c042d687668ac315843b64a5791f206d435e85b70d8929465288a5581b203441fd4a5180062942529c1af0fd124e63ad86e50e921d9434b86cd09b6096449c479589221e52520c6b3103e19ea4ebca4113ad1e563ca8027101a000c00382fd003e294605483fe949f20341ff4a4d8c5e1d14525ca430c8b123432286b102121a52524c439147115862b085690ebd251e22787b68f2b1e540038947147712bc25382fa928f124451d41d383a6251a51dc795000e0bf440682fb00420d7c2598a3a948f1da43a085b50dfd28ee01483ff07f2090c21c844f070228ec07d8117148b153c51cca4514721da42cd8740948b1d0c3b585a70ed928ee093828b13b128e62c885950e7d27660d3853c8f2b28e42a48a390f2a001c17e880d05f600841af8317096a276451d4a4390821d124ecc43907fe090c52181170a9e29044ec8764948700a45214a4194821d9c2ca873c948703ec093828b0a8e290c4ebc9d70ec9290e51f8a418efa16ac3a14a3f8ece165c37d4a3d8ac2158c3b04a39892228e251dc7a3084a0e0a218c72108621cfa51cc80d07f20ffc21c823f0afe277a51bc7650eda16643b44795889e1e541fc4a35901a0fe2519c7650dfe16dc3a04a318b5a16ac3794a2f945e0ef41e18672945f1c5c1e6866e93bf277c3b287690b621d02516c49105f922360118343111928ae06a80cf049928a6067803300c9289e3ab84090e5509f600f802104f928961e583c10e8610dc3924a23888626a2510c35f06ca11e250fc293059d287629e853702f6059425581a683a7074c37e85970ed5286e01280270a391fd61cb87f49433043c0e54097812a025a50bc05b07b20edc3ec858705521ee20f0c05b042a078250ac5130b11284e1538a11855200aa507c4450b0d28360cc813c94170f4c1e7866c94130a2c1234a078b4a1d9a502c17f0a79280e1c080d90ef50db614a88c882df14fc29b816f034d0c562d4875684e709cc076431386260db418a420d841a2612500c2a10b1d273e21e89ce93ff05f40d449fd90921624288802a84e309cc13880228f270ff41fc80a10f2527ee10e821b002921b6136886c93f327e433581f10ccd27e610381f70d79033623c80cd08dd1b6e2b8856f0db505160a284cc925f0a6c49749f7802a0caa0a9c153005527d615c858508e927ce1338265004527c614581da93df0e0401549ed8a1a143c01549eb8e8a127c34949e982e204524f3c45100550e6e2c4882703c50d86239847706c20e6a4f2c3b107720f7402f49e386f610043e283f913c302dc4c649df93be16942d3873c93bf1cfc2d5876293bb16942d486fa90e7036443949db800a000c17e802102292766227843913af1db42cf874093ab168437f473593aa1db42b2873493ab15842b5873282b31344265818702b1251e4a3876893a71b542ce86e6928708ac4a149d186ee0b841a64347800e0d1c0ad49cf8686008c20c809d07f92636067898c939b03644e5c0d107f920de050824a8c0f12cc41b45e781d211da1f8c5e70ba503161f883ed018a181a4e4c29b0532271e2dc802a938b12cc2a0482f83b6078c0f2804b105d270e0cb853c934b162c4d2858893830a6c14c802a937f068c16849bd836a206a4ddc57911d621324dcc5390a6e068c1ca884d136f1f3c2bf48b391661962482c0d5006904e648281390029234e1b788d2936b085c4d9c0d701b207724d8c55b059d26be23380e710de14f24d6c121101526ae1eb83b0935310fc015465f8c76197c2c149a7888a00aa261c34b068602840538023098600224d2c381088e268e289802a93430f842cb85930d461acc2578397126208b41158015120914061f085970b261a8c35984af12621404116822b033a005444b802a933f12bc1cb83e1126211bc116822b002a2676487833105ba20124ccc4af1331266e2a586ae93330f8419449978d4206d434f499586b60d3a4c9c6df02121a1a4c8c3b112da0eca4c7c01d0851263601980a892db162c4b6858693171ce44c4c5af0ded1c9e20784090e4d261e406840107f202dc1b28428930b04840ed49838436093407c81249303035c413497f854e25ea4bec453127525ee28b858892f3063428e497788a625d618383b08bf7151c3ab4069835a013c01d83c303d61e642fb85fb0f8e177c31083a3080601a24b9c30d12e30cbc198835f05f925be3ec83d708820ecc2c383b112db03543dc496b8026050a41bc0130281209e0c5802a8a3701741d94519835a209a26fc4df106d109628c80290a35108e211801f08491ef625087bc91eb06bc47a482783d6209a453c56f114d222e1c0888a8b7711ec2dd48538ada214a48cc213123123360c188cc91e700cc4794941806625024b4c6d10a8e1b3a0e8c28903a1259e15081da92cb00140544963807607ac0e0493983d2042445c85ef10790f161e2893892c303dc088495f82ae13324aec003008d256e2858959852216224abc297101521e60d68878902f018440b4905921e24141984135822e03ea041c1e3026a) (ReplayFast.packedGroup 6 0x86403046bb8b1e1aec1fc48538b261b32422c19905911aee1bd883e855b2014156880d11ae27b426542878daa0a1c35d45f982a6133217cc845132d0ab61568571026a0b9424a8993100a28d417d8323064212cc52182fd101a007c1ff898d0126034c2fc843708f215fc3f480e90a9e093c16081dd13de1abc17c86e70d9e01a6144806885f318a417c8649106727742ab42f98c5a17ac30082f9107a214c36381090d0917e64c98805146a0bec19182fd101a0ffc00f82ad148612cc18b8571026a0b9424a85f913de28943b7854f0eaa18a42ab86490c5a166c357873710661a3a512c98d076927be375876b0d3a1b4c51281b503ea206a2fcc805101a0ffc17e801f0c96000c069898d076a116c01485f893270ab43d4c7590eae16443aa47678e7e0f3433e450986460c8423742f98dbe1b8c4c9847b09190ad646d82f906ca0fe2156c1350b1628543d5423f8a26067429e4233900a11ba09ac491026906ae3a985090ea104d6156876713de0ad416e82df046604d41b282ff0f2a12bc25a81ab084a08fc00e854708522754146802b048710e41c1423f8f2e008c20c89d68357001c15182910f5206ac20080b7048608fc01181770a96044a524c4a7095e0be2119c491046528c60c2817f02ed27be16f84d114ba1de4121840101b227ba119c13506ca0bfc19182330ece0b74156840305ca125451884170efa0a841488a6f0ede153c35786350f5e222a518c2ad0466136440bc29107e51ea615187a884671d9c16f82ad026a29243cb8233076f053c268423394920ab409a879704da107420b836505fe12cc19283230f2a1d9c16e82df000e0ad4119828d11d600ac2a78381022610041218a6a846728c450283b7055e001c002829f01de153c0238a550466205a524c13506ca0bfc156876705be0b743ca8a3109660c8c20182e5092a29244c383b103a60a2c2f38a738eaa22544ee87ae94d705dc502852d070600aa524c2ad0ece0b7c16e8795146203645248a6b005528c615182a50056113c2888382856b036415a48c391861c621dbca31055e035406c83b694630a7c51883b094e3112c53787b90b0d291e5238a710dfa16bc39f4a718b4e16a43794a6f88960ec23b3c1350b43124440242ad89220ab22cfc7670b3e1cf42d086f28b3f167c2d186fa8ecf1d0c3b385b70e01295e20c8022947f16443ac457d804e15f2519c18d0b0d0aee15d847693bb0f4c1e0866e91171cfc3b185b70df91d964ee87648d67169433d88130d6501a639086cf0d6a01a433e43f387e61da43b2c7630b5a1bf21f9c9dd0dfe16cc3b242ad855a04d452b83f314d20364402800711151a8e12c82530d4528160c68a04910b22143a085a30dfd22162cb85950de515f601482b08a430e6451942b5804e034441f8400855b04d4172880d0f2a201400282b50a4210042a384950afa036420b8797110a00ac156838111d61df2442c417031a05fc29e877c8afb036420b87970806112c227802b142606140bf8299148615f42a7817701fa1abc2a3876f0c6a1ebc41d874a8a4304d41b282ff100a1e5440682e5110a295c06c8521147e00aa290c49514d612bc3ac875714860bdc3ed85210b260a4c37287490d9a29b60da88f894af04d44068805000a0ad420043ad8e760eb439b48858fb6001415a8495080203642c2844f087600ac509817f0532290c29e82f707321ba43a68a570ec90ad605b80d1015104d62488135056a2034268824307fd04d615a8a5d026a221406c888b911600aa4e5c0d90055221615a8a5d139622140154a6b82fe063429e84d894d306342654a3d8f4228f41fc4a6787720ec41ef88f294cb16443ab4a6391ca0e8215ac4910569295604481d70121293e01482aa947b0b7c004499393261a82518c449005501860198060873328c437d85af0e790ade190835f07310ad640682b5147a0ada51bc3c90e2d25961ff8939814e002215bc2b71272203452a802b07f210e43bbc7570eeb18143ac42b7856a20340c6828d054605fc1ff823f0afe0ada31ac6350d9e079c37e46358eea1dda15bc7950a7a275215ac80d14aa1e5415a8a3712720ab4527863500560c8c4b283f907020adc2a3877d94a21df43b18a598b361cf2528c7670e8616c43b542b78a7a0adc2bf4939901a295449c4a37901a295451b8a4f0c6a00ac1fc8a3f8872292425789d6946f203449cc781005518162ca8738856b1e544068135004a06340c4817f07fe18d41928605127214f42a382b492cb15fc15c8478856b12e42a7857f13d20ad409e4939804a20341ff87e90c0915c62b8856d0ad21b8a2b8c6eb0ae21d823f4c57f0a9e09ec05a896505f91816012880d07fe18d41fc818d05ca125451f87db0c0a1fa414984d9096a1d644eb854b0a021ba43a6875f0eca1b4434d86b7036a126a280c593127214023f4c80d07fe0fe44ea86058fb60a0415382990876277c5198a430126266c37088450fd218142a247db8fb61ba42b8875e89b328dc26c876b0b261d8a51fc18d02fe1e5429e4a07879e1c3231ac2fb05fe001431a479586420d7c17f4521947e296226bc4d709b3164450344d78eda16643b242f789b2135c3a641358f2a001c528813509261ed4531802b014a03641fd883f0686055c17b84cd09521482531c18914c3054407d4a5f854a00aa09aca510f2a))) (q (q (ReplayFast.packedGroup 6 0x3a4127899b0c7e246451286ba826f275417a80070c8a044e089813705e612ea35dc71f0d9a146433d464584c6088c24946358c6a190c35846358c8622e434a4493848a05ec16442f589260bd409bc9f3026e008a0e7c1cf064212bc253806905be001417f801f0c960ffa2acc19d05990c5e156864a839f0c842a381ce85f722143b687430b5e1c020e7c06905be235c18b875905f60c842a3806905be10f421c802b0f0610dc09a8321123612c425784a7000a0b9424a8559039e168e3ac83590ead073e233856108560674074854b0a7a18fc28388270eb2078c5218757149a19842c185a30e8a1914315861d039e18162eb870307a219ba2ebc3bf078619b20e7c1cf0e35168e52187450bae19122acc4a70f2a156423c43598b2e1bda0e7c3ab039e1b22190c06905be0fe403482df000a0d6419083ff11ae040c2bf459f88720b34284c19d00550d6603482df026a0ffc46b80a1064212442bf826906b214222cec59d0ed61bf42d1873e8b3b167c2ce859b0de5167e3a185b50e0114263aa85018eb20fee2ce86f686b3113c0158a15096e0bcc011826d0afd0c8603482df11ae1ea4162c3ad089e10ec0158a47056e08fa0bbc17d02ed09f61328137829225a2091c3cf0e0d03be46b893501131e0c0154069826a02242a3806907f20d64524858b13ae142424888da80d301a404482c5026a03bc45b895511ae048c227800900560544424827d0489048e03480890a8e03bc45b88d712aa0b1409a82e5092a1584004832113aa275c2128439086e00ac0a8824513e6124417b8a43026e12ec1918a210586063c09187570eb226842c987490d9a0c960d688f8826f066409b43219476022217dc6050ead09f624887e902e20bec25a811684cf1b2c38e85190cf103be09a8069064209f44b2408980d204d404480ef064a28b41d6854d04cd0eb652d84d8864b15fc3c084d881df28b409a806901120c940778267901a099a077c13500d20224192854d01de099c0e9835913e50c9642c87ad10b225941fb824686431e8c1fb863884cf0ffc12084d081df24d4034850b0876133415b814f111a099c4ee408980d20b142488a3d01de28b445b88d7011215fc136826905f61e5425981170a0200a41c089d8811302243d44137823a063a077c08900d228f42488135097212dc212832109b215fc1368269146e167c40683fb08720ffc0158241023a063c09b80fa811301a441f80a5011203bc18bc44f0433212401540ef826a1aea044c069107e02840528a3d00061244162813505ca125425c84b706460c9418b8a6f0d76113c21d802b02a2264c49580ef008e086451480890d5e18d41d6888a947b01a451e88b712c929061b983810a7928de1fc83fd06b202840114a2d87f20d645164a35829a03ea342c1ad0d9a238434248a38ea6164c3ac47e98b161624227888f0a391e0648d89de8c73055c12642c58b420b14191849105f50b162a5854f058a18e451c450180561404447817d0a7918e609a806904fa153c4aa82c500121e043f4802b02a209141318a46870f153c4ef42c589220bf401080690a9e1e5417d81350c7212cc1c382c5022203dc122826303a50b16034813504fa153c4aa849105fa18e417d8795070e228c00f8a351206098c0748509048a011421c81cb058a14f40c38522946b0e1c0e948a38f46002231cc4910a9e1e541c384d88a0329840154387887611ba13ec491101901a60348547092209f403482fb095e275c51a806909220bec25a84af06460bf400f880d0f2a201413e813505ca125445183870a1228dc3ac8639084a14043ab4a37842e28da451c06909220bec25788a2946f07744c683fe946b152c0344a258b261d5a451c27d13a918e63c189350c7109f613e854700d109463a286930dee0944357427d826a01a448d849105fa0bec00f8021095e12d4451854b0b16162413e8451124a0b24166822d01d9228e48d8520903f228c51b870280d31244034477d8d461df435046b38d66207a50ec029024927be29a82ce926f1d7c49b873a93b700cc00448c7918e1baa218c4310ed50fee21e89db07f5277650e84cc93b7031c23a4997833e0b3249ac349126925a60ca817682a7054c07d4875869210e41fc4387887a0e1a41fc3fd07fe113c41f48338e3620ac33b478b8f161cf20bcc9dd0e420f0c33e4147847608e40bc81468fd3114409a858a8efb096c36a42ad816a21d205cc0bf0171052e16482cd0452215a034c80500d2203446b4069829601a2017c02f0011052e40282fd101a007c01083ff0152000c0ac4069829620142ba82ad026a125451a877d087610e421b8571107e0ffc17d8795064612e4521854f04320be435784790fd203a431d864900d20ad441940698dce25a4034876a8efb052c4028a35055a04d424a84b709720c9417e880d003e0ffc3be80a9085615d4172844f089600ac2a7821913b61abc2bf87e90b12093c0cc818b027a079411483ad12d2265c39043ad8ede155c324862d0f8e29042d883ac932f146433e414b855a265c4f7814b09b11e0e265818709a10ad60f682030ccd052e402843b0f060ad41fc83fd06460c841a18471018e02c4015814b004527be15689de903f1adc40f867e8297145c0a584cc932f0ab409a899709b1086610c802a932f20144c9ca5b0d75086609081db03c6) (ReplayFast.packedGroup 6 0x36445e4069882e15fc29780690fbd03f641b80a1016306141234069882e02c2030c19d0a1e26ba024c59b0e7229940308633064a12542a78437087210f41fd87790d5e0c24189824f04d21f3c13c857b072a1bec02484bd00560694502853d104e202c17c806901d20b0400b82b5027a03f4427855680d3069447782cf04520fa2024c437072a01a41b5833f0cba0fdc21e843908560c942598117075623bc25986fb072a093c19284950a1214f419d82cf0092209c314882f0e3101261ca806906d60cfc24a853d0676148c447804900110eae23280e913ed012647782cf03ca01242ab80350c92191c02585eb0c3a0eac34586d9021220f237dc3bb02f203a447743138c6629941fd8061086e153c192857f0a6214bc3ef80e708f20b4416683130c5212f435b83e88c5312cc1f18230862710f421c88c886130c4c27589b680c3166c39c8a650c660c941fd83fd07f21de43b78a4300c21bec185857f04d21f3c13c898d072a0ee444040618ef21dbc1fe854f092a12cc1cb8197061211bc07480e109f60eec1ea857f00c209a416082b90ae2077417c862910351de627e82770afd1bee29786fb0fbd1dbe18984eb00461dbc2bf433b872a01a41b5853d140a0cec291476f816a0ff23b5c9f3051a0b32380c21f021e04f2319c59b14ca105c39c46118db206bc35345cf8dba06bc35544ed93e618ca189c39509d900362e78611001a0c4a37dc193016311d405883fc8d6f08a4359c0e905a1196e1a5816a8c970c5c482802a8c8b05540154633848e0914050864489db13b403486328613008c07383088c8b053c011463389da0d0c20a836a8b43059c4b0459f81d21fd22cec2690afd158e1cb83d508dd157618280088ab30e540114207840a081c331449180a60022226c3b9063a0eca224c259035e08da1c1c201041219921a2c1931471063e289819d031d0c9e288853c853f0a7c14e802a864b15343d44323860a0b8a190c3fd07f2028419f8022862f029c3d088ff048e10040c980c306b610a20e7c8ff039d0c260c9819684cb099442d8a34839f1e1c123419788ea0c9c2394193882a295a0b4c3d90bcd053618583b882930a342ac4137868a00aa09ac021131d048e1e581228227164435b40a98802029c0a6814900120c2403ac02b014a1002034c075026a162c09b80a900d20d940c98196815301d409a858b09222034034836505fa01d409b8401082e10743cb8005026a073c05480c7022612e42ce87cf132d044e248880d00d20d9417e8075026e1004002841d039e02a40638025004e105c3cb8135062e1de43c6852d02d2044a18bc7950a4623ac2ce41cf892201a41b28075026e1e5c136841705fe0c8c4718403026a0b9424a83b1048a1dbc0b2859d059207943d78754826f124403a8135026e246c4c34137826e01a41b2849105fe0bf400283230f2a203403a898708021064190413780d20d9424882ff039e12d40c982fd0f2a20344718075026a261c2008419014a008c1db8425070604dc01541cf892201a41b282fd000a0bfc1918795101a01d44c3840108320c8409a806906ca124403a8987062e1f6420c8023101a100417f83230f2a100c1728495014a0edc52181cf09720bdc1f989f30bce067c3fc82c902f2079410f84490e961da43ae86cf0d6a158c19244498c2a1aca0e7c1cf0056144c2c6431780d20d9424882fd00ea261c20c880d0802001417f83230f2a0c5c190c0a9018e11da18bc4d9062e01a41b28491101a01d44c3841900460edc17f83230f2a100c09a82e5092a12cc0e989f30bce068c0bc82c903ca0c841058a728643290c3d786990e961ad4084883a862f01a41b2849100ea0bfc19188e30761040e0818124850b0a144634197882e065a16fc46b05990b163b085970df1073e288858c80eb01a41b28075032604d40e7891b09220bfc25a85470852148400e80bd018615720e7c06906ca01d40c98135032e105c20c846313aa008c17a81951361065e2a389d68327129c25782fe80eb01d403481cf082e10743cb8365026a153425c81930e7e1d8c2db86fd033e0b7a0c9c2c514a2113c228802b0326065c16fc7cf059a247416442c58b32296215bc88b032f1e2c2da81778b621bea081c18302ed01d603481cf082e10743cb810305ba0d9409a82b7058a11240cb859d0a9a01d419182fe80eb1f3c16682c9112201d41da42c5856e01a40e784170f2e0d9409a859d0f9e068c1668a4111a90ade03481cf082e1e5c2278451056e00ac28989c2839f073c1d6843b00d20d94231843d026a12440e9859f04e2154a0e7ca3908a20b12089c2cd0b39040e2d0806980d20b7c190854707f2073c03482df01de0c84002813502260c5c48d883f08a2192c081801d0162124422684b50a42157616689250b11113641f864b003e0bfa18bc113039e01a4190813513ae0b7c00284910f2a27541ff864b062e02c42ae847888931124226802a8a3f0e0428f42f5887210f40154113839e01a416f80ef064204d4172849507fe235c050870113ae14842c4844f089600ac17a864503020bdc5218113029612d4127881f0eae1c1c24486330f361f3432d8937104a103c39c47078e6e16ac3a4411385ea001c089470180d20b7c1ff80a111ae073c2158321000a04d448d8439086e00ac4ea8137045606643ac82cf0592)) (q (ReplayFast.packedGroup 6 0xa34249449b87821eba24cc4c7098505ce1e8817288db0f3c41643f7833e1c021e1c4fd11d50d662208a16868f0e5c4cc4285846a0a12188c43b0b0d0aee014834684a705d44a6422f928e27042c54227845225aa112c8330d91002e2a38549001508462c3858b128e144c05940c787ca031a083c3e5044e157a063c22f0abd002e0058756808b0e5c083855e80171d14108800b008a1fe44514045808a002c10882250e161d4c24c80c704a6228a141c3e5045a157a129c4f91235089603488a307c2157c48d892d05320aec111c38b0055084600581e7909e1d4a0a6c1b503de17d2005c04507ee07940058217133e088c115822d0b6e0be409c86df0d8e1c6435686750e12013c12c831082731c6c2eb846d0d5d002e1fb804500d2002c1eb83b30b6e0e5c083c49b08ee11bc05e80c901d5002e02283f700d2002c108821b043a041c36f86d90d421a1c33483c302e61b5c1f0814d0271041e1fb800b13f6087410d8211008a1a8c3a2871b0d5e1a4c33b83c3035e05cc083870b05ca0f843e1400b8dc201141fb81e500d21d1437b86c90e36094c14181b50016079c3cc8677045e126c1ac88030eb21fbc06341e78ace17dc31d88410fde079a005c71b03ca0f841f2870b0cee0bbc48486af044a200c005869289370e5c3fa846f010a267209cc39708ee11bc05e819301d6009c01281390a8214fc277852287ef1b8402280690abe0f941f0801707760fdc2a5899b022a1d14236c6770e161a4c0b9c1ff0c6104560d28141028603d44f4811505a205cc23643f7808a01a42af83e507ae0f841fb87450dee19dc364871b0e16094c0da81ef05de24244cd43f7829a07ce37b81e78b2e1d620a6c6fb123501162fd8045094e01143bb814d1336159c12c81e70ca61ce4207862905ee15da0f3c5671336162c14085870bfe294c049840106f61e820a6c0450a4102ce1ed802b01a203540a68400808b1ddc2c385130fde290c3ed89470b16152c4cd85fb0056034414d82a907fa0be420187ff008a16bc12d873710421cea022c6d50dea1be43518820806300c4059804480d301a42a380690a921b843ab881f0d5e09640d7861500d207cc3a984950e8a20dc48d8587093612d438583f705de1c6c0f38515018e1fe442741e78b0e063401582a9125a032c36486f706c2079c1f289090ced126e30a88371236161c0c6875703e61d4c3a286e1103e1abc0d785670d2616b437b892d0056126c28a8750909f16b437b48378eae07cc417c7530b561ce230ac75703e6228a27cc6150b0d0fde2c584f90b0e0fdc4be877a8dbb25b41d845b585de1c4a253c6e50b561b720f9c75700d216d43f784af103e07cc2db877483e71b843578259035e01a42538745095e1c2c177875909621a4c38d8775020e19dc3f18358820f07fc484400b8dc206d438d83bf0cee07cc027800b020d207e2a580688fc71f8c3f4c4af0962006411680e907ca023c23b895301aa27ba3f1c217095e12c400c80e907ca023c048847300a6106402347dd8b2e1bd23c0c2ef1495017e002805e8b6f0f5c3f183b106161f722dac069094e290c3ed84af092a1b843a287510e161d5c26d82ef11f212de0d7899a82d71ce44c48756818f290c3ed86e10ea220bc3ab4069809201a40b587ef02ee031c25b41778fde05dc3b1873f0b6e18a437e41778fde16d40bb86298b0e162c30ac5170a2a1e2a0b5c04900d218544ef816b07e627043c0461580d21fbc024436b87821854490406986d618a4034854d097118a61b580490c5212cc3aa87ad0e7b1d4c379c5b10e7116d62d985b50e7905de0bb86f28c530dac03484b78a9a12da27cc5870fd2162a034c75500920dac034827b097b1ce4232c5b50ded09ee3db862880d301a413d43fb8da2169c362436b80921d5440f83fb106e11943ed849506d612a452186e10d261c6c36481f5078226f21b5c7550eae169c39c80490eaa207c41b84bd08ca16a437b878306d61444496802a86d71e0c1b584f8907f1ce42d38756906f1d443708757103e12ac52184b300921f6c24a83fb105f1d1438586c909b60bbc5364825872a09c240fc80b0ea920363ad85a50ebd202e3a985a50ead1fa63d189788fbb0fe44f084008f5b161c20b83f906f625e42c547a98df207c43654197804e293a063c417032e161c28a8517018e0ff20b5c515069205ac0c983f88f470dfc4f1416b869205aa3d0c18d0f15020e015805701051e6e06580d5011d1e3610f810d03951e2e14d802a8f0f067c16347838a260a642c64509854a0c5c00440c7818e00aa27cc4f911020fe41ca838f0a1113e60c984f903461f7401544498ace11223b7c4eb14b91bee15482a7128e00aa034c43b00d2105c3e785870b160e544fa463385322852314c58b0b0e0a6c4d1452f87821c8a293c2a113f9143e150858a84f7105c4a385870b16149c289857f0a9e09ec1fc89cd0a1304dc1a7446588960eac4a3858b0a260fdc01543fb928e0fea226c2a70b110fee2c3858b0a2628421fbc44b01aa0344200844d02990fa6073847481df0d2c077418f8532063a1d5c44b0b0d0dae14d84510b190cfe02a800880931d640248755067716643a943258ada227a0fec6f703fa1aba08ec11d14190c4e20a839108dd0c2638f85930e4501260248758858315fc16880e30fbd01260248754856b) (q (ReplayFast.packedGroup 6 0x291c31989de84330dc4212827b043110961b8844f08a20864319802a8433086439e822e86e3086425e822e84330864489844f08a20dc4015421980160adc10c89470f6a162a10cc00b056e113c228821887970f4c1e5867284fb016448f40d181aa034413e87c4879b089c07a812882cf059c0ad428d87561d8c14687488757128c24b869886ef001418289e486e30a641348245030e162218bc70b062b12743a24313835a078c36443098e761cdc35588e10d1d0bfe30a8a4685eb068c29c42c58e6e169c3a6407d859a01f4164427d84fa100214ec01312a10a3624f869684fb0ddc170882084a3286c068858e843708a4443413b82761b820e7c2990a2e16320d0c3150ded05ae4898a4682870684087814282771abc12c8756827303743e441378eba1d2c26d8768826b127424f8688822b0944370410586ca0bfa07ec16502b502e6082824c81670a0c1f083310f420052054c14f09de1332053c68b11c21c72022c6ad035a1b1a005c0a7008a10ec00587f1008a17ec053843b0016244c0f34045814e15544cd804502d610dc00540458a92152c2a380a7016610dc1eb89ab076603f402280a912ea267c189802b051a04da054c437076603f43f4830b082a064c4f980a9048a0a2c14687ff005603a41b88476808b029c059843707ae0ecc2a480b908ce12bc02240fd814a03540e740b98166029c21b89ab07ae15242a5899b0a8e1fa418584030832064c20080a9014a03f43ff89d5018e09f43ab85610172096c37b40b981721d6207ec0a7016610dc4d5830b080202941eb87e9032602a420c84030a92152c4cd854711a203ac233827d08ee15841c7802b04360a74122824f0eae02e4389874f0d3a05cc34040b9894e0b1432c862f0e8a1e0438540b38a96266c2a380a7096204ec08a842b087210f405c83e10d4602cc01580fd04ca156c249824f13e6105423c80e90be102e641985490a96266c2a38135002e02e409c41358eae02cc3ac802b079a0c2409a8519049e0eac09c41158962029c2a48547022a267c17d413793e6073c18b84bb048a0294050842509fe04da08ac4b1027615242a580a705ea00642678115027112ee25d84ec899f151c17d42f5896215242a58547014e005c17d413b814e0a2c10b87e703b6192c17a82170516029c267813b01d20f8c18989f30595192e0c1817d049a0b3c07489408277085c14580a70a92152c0e784cf10c20a0c07483e50fc604ec048421b843600aa2d1c3bf1075133e0e7894103b912c62a385a2818f12c4063421b8436207a25dc021082a1e4a233c54713a909f64f6886f099d09961f087a10506192a07ec39108ce27cc25d80fd004504de42f802304ca09f40048137005517c638083090a3204d433f42438be21dac157413787160c0c09b82428f731bbc35e89330cd51e661c784390a7e068c15e819308e9129e4018744827304e43a24115894e10f41bd40178962045406380168f1f250412642c5858a15dc26d87dc8643064c190476b82fe14fa380c7250da61ae428c8680897706543b543cd850608b407483e512a604ee25d813b059d0eae115884486f708b4074870085f7228c3ab4211835a258a09ac5930cf502ce3cc86d2814f04d43fa844b0016244c2a3854b0166029c1088a710b1502ce225854713220bec1d5858b05460a843dc837b01650bee013878f054a0bec50d40a7804e029a1bdc37b079902ee0ce82930175213e0c584d2906f0a3c419c28d005507ae0f585ca905b04840a040b18162092a0d3c5410a6e06040d3482b89b61ac21e6ca6708010f261e483cd0cd91ffe1d883b306161ffa410c401132a0ff240fc29d13091ffe479840082e305c408b47e987620c2c1fc40bb859e0b2405d80ec8b9b23944574135826a17342aa822f0fea18cc3f447f58a8e1dda2e6c5470a131ce43a985ab0ead04ce10b8966820b23fc0ad400f8b9a174c0078105026510a60158451054a162a1a7c1ad0bb104d62a381350a410bee0528639004a1144284834b00e909fe0ee898303c504d62a387f505f5029e01280a507fa10041ad827f026a10a412580c1014e1ffc1a7800702b51ffe1a5815700111fd62aa822f0fe321243f4c94713ce21243edca5f0b151ebe168817f05951e6642986d08e030f944a946b58ace15b43b6422f8e021e6435a8a450f5e1e6438086b50a9e277c11789470f56270450a47c3828604fc0be81288f5f1e6438086b50a9e291a3ccc70113351dbe1538a148e0305ac3aa45d78ede28520b5c5d702d61c04370843b087210f43cc85470eae0964451802b0e3610ac0de80b9033a19dc28c86c9042e15241498a4300c20b3a3d0c22b10a91e662a3843b0b451c062eb816b087610e421e87590e0217ec38d86e10eb215b40d7860b0f9a06f445180b90d4619dc385890b05de15243a247018dee165c2fd46fb8daa165c37446d987c2240a351c0b9095e0f841cb89430c9700544a840b9850603a411683e50bfe12c400c89530122023c029802b008e067414980b8822b08ac08a89428c6312bc1cb87f082d7175c2a3816b0eee1d5c39c844f08a200ac31985ab0ea518a6371802b0c2b0a644bd45ff845a0f9c49845f58d0220ac36945d780161d522dbc3e301be11ca27cc7ef07e5131e01e83a28107083404140a7814e192a261c54f0d5d129e3f482828927) (ReplayFast.packedGroup 6 0xd7e1af884c86df000c092435f84ee26fa1aac19d143d0d463fc892f134d0cbe07483e308f109d613a857e864725f44bf884300550c7606c80528637111418d41a98702014a0bfc2cb05a205fc0d4431b888e00aa18cc0d700550c364e788d68607084c3f341eb835a07aa16cc3cb0ecd0af6505867d07a21c3a11cc409074108de01d83d1021207a40d685cb0bde1ef20afc3df00b60ed445683b281e7159430186270cb208e411b83ed0aee03cc16c835502be025a0a6c6e10dee1b240a68676850f0e5c0cd416582ca06a2142c20f1149050e1f18013028502f6015843f017909ae11487d284c324bc30a82278056086e222893a83b31bc446e868c832f065c2c483810b15071e177866c82d71b2c2dd86c682c711040b540af838606fc057816304c1066614581e282870e5c259833082830d9c01081a6827f101421684c4827b0f8425789068187030c21340eb8cc2160a05ec46f08ee02f4075413987c21e82094c8c7050a0a1a090c8930da10476328876c821b1ca439984db0e59023640a83a50e220bbc3a6408388121bfa03fc12112ad01f62b4856b0e5901de3938733080a1d0203ac8a903be0774221843f0fc901a60f681ad093a252a02bc4830c750156466884e805f153c02b83e307ce00bc02a831d0632277c0d28a390fae066c032405580ae01f403f807700ea015401483e307ce112c0348065044e071c411407d80ee01d402a802900ae0f8c1f3802f0452004c1b8844b00d20e24032832d0fae109203bc02f0452010c071885c80eb00bc009822901ba021c012805707c60f9c2258069044e01940e38295027101a60d289de80cb08a400983cd0281015602b83e307ce08a40098055008200ac1b881990896050441389df072614ec1b3832c80ab015c1f183e70896004c114805500ae0f8c1f389df0452004c0a1802300260e4c19682f30011015e01780130a9e1fdc03a802f0436004c114808d00ae037402a802b123206643e18141038e1f9403e405790c6153c01780130452023402087f70896277c1148013034a0e340a08227066203d4181800880ab043408e802a80a7115c068845a805f153c017805900aa014c25a84b3095a01dc114801300ae020c27f806913be136403284410f2a179a041c02f00b2015402984b5009201dc04180ab00b608a40098129027e06640c4813d07ee0434011800905e60d04191413f80560ac418382630496053c0ab802300120bcc4414129853225f4015411f88a60ec2034c077010600bc02d8053096a01242568013000e0c14034832b05e609c4011810f07ee28c409440838452010c071887680d31e54171835706de0d4202bc053096a00bc02c8055096601dc114801300ae0194182832b00d20e444ef406980ee08a4034887701c60dc2034c229008601bc21d40658012043408e802b060e0cac1b9897480af014c25a84b300d200bc02984ad0f2a12d425984d90f82277a017c229005e015c032804300de153c08f808307160e4401582930875020e03b8053005e153c08f84b5096613642f38297088a020a08fc05300eb12d4225406580a612d425980770452019443b406981d2277a017c053096a12cc03b8229002600bc4a9806581d20e1a024c0d1009100be02984b5145212cc03b82290026009c01280d501ba035c43b8043005e0c6c18682e1023e179c032807504d6108a032c06900ca108a08fc0d501ae11c44ef806584ea0b2a017c0d5087612d42598065005e0bcc1958391070d019606a843b01ae12d425684b3000e153c4ef839106562014238405380ee004c029802700b21544032800712e5019603b822900a6037443b8057002603543e181c70595014e03b82290026019443b835f01d2152c09f802b060e225c181837f023e000c029854f0252050415e858d147104fe03b835f0452004c0cc822702820434090813f00aa1572032c0770452004c020804300de113c01781d9065e0c0c182802b00ca0664416444f800e04342a886370056047c183897083b300bc17982710046067c0ec443b84e21e1c011407787ce0f8c03b843b0fd60e1a21dc43b045201dc1f183e704ea112c4ef81a50ff6181c3f6829b0fc9112e25989de88770f8c1f38a4483b310ec0a082c703b204a221dc029004a06640a087e5058d0d7e114801310ee0cc419780e306be0dc61388a19004504fe0948029004a0dc208fc00900ca043408f813e884b0d9c2a084d886e30c34002806486230a64167427b86ea0e0423b425b837a266a117c3b300b200aa0fdc1fb04b610242ee421987821bba0f7c5b50e9d034600580d0839f07bc33e40d184f6034421d893b04f60864068843b039e0dc210cc27b01a210ec27c80d1087608642c5802b045e034213dc27b0ea90bfe2ba880c84f70bfc068843b084a01a4188827b0a221e642c6427b84f610a62ba880a86231094188827a884b034410c827b0aea06841b8c92f00550c464a3876485ff0864214894704f6034421d89130ec90ade1e0871c84f71d5c13d821901a210ec4e387ac84f7034421d858b045f105c4e6421981a210ec188818d0b1505de14c82c882d728cc3ec40d1801605ac06887ab02ed05ae06882ff01a218542eb82b681a305ac22585870b160634068802b0f46251c0058291056d05ae005821904f605ac41f822e82d71eac0b5427b8432))))) (q (q (q (ReplayFast.packedGroup 6 0x194c2dd858d0aed04ce2fd899b012603cc099858b031a0764111802b0a2a0dd40c48a43023a11bc20187530b5a1bdc48987f90dc20be412c88008447009c1b041d981e6063409985110fde272401581891486047406582a9054a11cc17c877d08062002049c22301e6076418d8517148606240c385130b0a10ac0688547133617ec17b81fb0106196432985d90c1206bc0d686e1058a093436180930509020e2bb8083081216b4397422381e6076418d8517148606240c385130b0a1d1409980d10f42151c4cd853b0bf60bdc0fd82230cb2289c2bb42238c5e176434281ad0d9507ee1278259048a1b820ecc0f303b204cc3d080d10a8e162c4978809031a00ac1c5827b08de179c0738015084e0d9419541d981e6162c0c681d9054a17ec015851103cd07660ec818913361b840d7854b01e6162c0c681330bf6290c08e877d0ffa194c2bb840308e611bc065822283b303cc28581e70bf503ce2a582a30dc203441eb83d10a8e266c4b785fb0b12161c12c828108560c6c14c844703b21cac513871b0dee03cc0fd88630229076614c80d10c7a1b8412c85d908a21ff431386590c4217a414381d908120fb42bb833509aa29a408e4287896a218c3dc85ad050e1d4a223c0d10c7a1b8412c87450e561c2c513871b05de0efc53183a10c2e03ca1ebc2a307ae0be2151c5890b0e0a8c18d43d7858a12dc37043d1941e0f44226802a87130a6409042c5854212c428785890fb20874223831b088a061c1c442a785de1a22099c3d70e36151c09982c5054e0aa4015831b052e1edc186c1e70ead0b162a4874502660a041f083e50776034438586770d920bbc16285f710f2266a162c7c70742242c2618a26850b10241f7413387ca0eec162830d0b120a142c5831b0316152c2c5842b026617ea1c4c78f073504ce2ba80d10ea61abc33b8a271202184c30e82510b5a04cc37b430d861a06241f083bb01a217ec2ba854b0e16289c09d85490711166647a86768b1b10243824569836a1eea28dc3a10c32190a1c4c745023a0bbc459857683f71d5c0fd8676858b0f5c38d428590920f9a12dc849026e0c6c28887da819b110c28d401f803e0e541b280cc83ff0c6c28741f9834a0e5c4e241b78c6611c44a4802a826f2124090c31b0b0d04763a284db0ea1015e0db8056821b04343ab838904b604dc0fa812103f207fc1628285052e0472162c1ff0eae0e2412d813703ea04840fc81e511120bdc2b482970b1a0d5401585110a3e0b142d384db0e75163614b80e90b0716240d487f88ad31d5c12d8137023b164408e44a787c6240a12dc25b021b1d5c0ff81f905ee0e242c68201026e07a409085ff0ad200640af8a43094e002c08684090e8a136c08482ef0b461c722b4c70d09b61c220afc257119612f40af455d8a2216220fcc55d0d361bfc10281f90ad115761c485830aba1bd22c1c38909b61be42aec20503f204dc2a5858c83ff160c2ae81ff0711163641586ac8b071a6c33f81ff83fe08242b4c99b026d157633c84db0ce9147e18d858c89fb13f4067800289fb276c06780aa879b03841e6423f8bce08fc18d407587b201d2276c5a90da912fe2bd84fc86a301fc1a8426b81d209aa03ac21500e90f2e2208990863b0de418e43a781d2085416742778966066a044c1930112086e28f83ca83271ba426780d10c7902262ae81930dd602242a084ec83270e9c044c56904361bac44d841710ea15fc3e782770686064c044421b897e086a2b4c4bf09d615a42a386e70b061bac10dc92f0435160e2cc86e48ad31b5427586e50b6615762a386e68a83108c28584eb0f4a29741e882aa84e7069414b87d70a821fb406482728a830a5c10982c889fb06941cb84b30fc2150427584f509fa1f7c403855b87d2039c1c082b50ef60b3229dc21706a20a5c226818b03b514e63fc82970b1226d40d4451f81a215c218cc76f070a084c14b87f90a220c640ee4519836600e40e14227844e25fc1f3421b843618a21d3c6fb0a8e274a019c0d1006509461d382248147034c128409f81a21caa004c09f0011011e0518008808301040044005800a011a055c0050155000e00180aa89f30aa43f2408381061bc2277c5b30ded13b636a85b30dc910d64bf835080a310d402888e6844f25fc1548226861b162c2c485170635064e0c9830c899f1ad432086e8899b18e450187a682fb076c0be8350898b127c40e407580b601d225ec22d052e076c2c5858911120e0441344bb8a921d22258c9670542162c2c48447088a209a256c04b1279128e14882ca88cf1f2c480434f869e1b320b5c16b0d7d06260c480d10a8e1582137c65708ce1d7a0c4c6570bf500ce150850f0b120e0450d851d0736061c47d824d04de00cc05541278312049a24bc4410b0d0f261e488af0742071c33a436181960d82238c4530f6d119e2b7873288b7239448644579132147a228c1af0c1505ce3a281730e150dbe0ee81db06de18fa227c41f0f9d112e425802a82e71abc34981730ced10ee4f6853c846f1b0c39487050d1a1aa411b8670884b009c0128522884716e44d2876f14210fde34381af0d0500d601a800887cf0c6c2c543d18b1203642c343cd85360b321e5c6db0dc615cc39641158bda045205dc02501750e363b783508623067418843898d2a136c3484387835216221b8c9ff03b5) (ReplayFast.packedGroup 6 0x86061854f000e0f7411085550042072c0378307016e01ec03883b3031e036422a8a3881b300ac1888458816f15544ef80b70766023c06e8459005606740bb40b78aaa01641d7802b0f0628e2037c2210042072c0b280070a9e0f74017855500de0ec41da8071016e04f4165812701f6061444c8a38816f0bcc195835705c500860b28021005e037c07b80f501b2153c00380b702f622620c7c55513bd05ee2aa818f13bd022e06e805901150366003854f07ba155406c83b104fa0c1c015878313bd0596003816501b208840bd8899053208dc0718023032a0b2211bc89905320884165417b87ba00bc11083b104fa0ddc1d98307005615443c1829905fa0e741998073058e0654492858e82cb001c1ee802f0aaa059406e80d904b20ec40bd8307046d09660718023044222640ca817682f7154425c406f839601bc1da4165800e0f741108165060e0c7c047809100b2010c0158023032a0b420b2c54f000e0f7411085551472277c1d883111131030e2a78555018504f6020833f0115001e2a7800681cb034411082630efe0a4409e82ad059203740d180ab00060104072415982f6059209ec2630945001e41f8221000e04f440541078aaa155c1d5869702821d22003c00701b3155452240078a9e155426c82850a9e09641c88107065e0d6c1b483e301d2288423b802101b214dc194827b08ba109432e800702b103660838221050a153c12c8391065e03a41f1847706b60da4201873504e6099c24a84a901b2290c14d80370116012c3ac86e1036a17f445040d9899627b429680d9059d041e11081070a9e09641c880e907c611dc19783690806099c017826305960a3c01583810a6e12542548287006e0a6e1b587250b221c8a12cc3e304e20a14074802f0442135c1cb890304b2109c2a88043050d0a162aa82850b3e153c26c42878396022c2d08a2904950a161108555087210f401581070a9e0eb2083c3e301d20e5c083890284e708842a786d104e60fea133c26703ea0a142a783fa850b099c0fa854f0da20884139413d81d204f2139c0e90b22169436986cd027b04f42cf4267805e1a4a12cc3e301d2240c2f381070596090c18d857d01b211720fdc0e9044211cc0fd832f087e0e4401582710f5d090e1cb85e7020e288a11dc0e9094d08de3c1802a84570e3404942238b12161c52e889884230e3413941fb888616da0fcc3c10d8107a631e85730e6507661e083cf0e05011e0ab814f008e026c1a08022838b151c3aa41a78966253a008c5d1002101960c58064831303a4114826b0d6e0c4408a878a830312cc1cb819b06361f840fc81a50a2200ac07083cd04a611d20b6c1a502d905be25f81f882db08a430340098012008a0b5c22911d1057e21f897482a712742ab4147872a0c4414d831b005611d41b48326828b100c2bf4141893e155a090c0e108d610ea04bc2210d6501de04b8077147e1d5208ac38f10f614fc43e8253127d025e03b857502420fcc03b8755022a050404b8129125e175204bc121012e0bfa0a0c121012e15d430a880c812f096432a85a50ace025c2bb812101a210243974097824209642d280d10e5e06bc2b384e1012e18ea09ec3110635025e2b3848309c6025a090c0770eaa04842888513005616a409e829b0ded04f609081150a260f9a090c11500ee0484094c3890b1104863aa85a90ded045608a80770e7e045e2ba883e822b01dc2d38754812f180445384c1012e08ea03bc1150eb2002c2a486010caa159c12c857500c601dc2bb84d5023a045c28585890502051422441178e0e13943a941158016045408b85490e51045e08a85970b26165425d8259035e152439b86f50bd61f1c0de81170d8e085c4a28709002e1a4400c880f0cea0f940af88ed0e3200dc1df8814822f084433a822d0bfe031c00c869111e207a443241158caa159c12c85750e56289c2bb84db09ce13a430085eb0ace09640d7832511ee11f42428097028e07141f84111925e27b430a8120820f067407486b3059e094c50240eb8042007421340e58396037e2a881108187034451c40b78aaa28e2042c6d303ea1a72040c5c10036178c2df82d3018901e61b6860e80ab13542bb403587c20ccc19882dd02d5007e2578397006a050401a801f07c212bc2af839700aa1b64237808501be039444b813d00560b7431884f705f9015601a83e1095e157c00f821d020e0e5c2a380630a92201416e800b027a1cd40618079010a0ed423b80eb005209ec0b74035895e0e5c1f0855f003e243c0428479022a15241a3847706fa01e4040821d020e151c031800b0e6a27440618427003a02dc0d381170a0a03ac1828443006a00ac121863900aa054a075c42b08ba0094439816f0eb2141c075411580420da40d340eb82520454075401f872e12bc1f08015027a0ccc16e801f02d7152417e413392822822079c0f301620ff43cf83fe81e702943d84093852e085407483a7059605b41b8408387e615d44ea839900c715242a5809301e603442a3899b0bf604cc18d85850a2e144c0c081870312290c08e81fb02d619642bb80830a76018c167822d0456102411b416b8312024c31785d9035e06b437082c502d60d3a031c5fb01e60c6c28b811d148606240c585130b0a10ac4b7899b01261d14068853b01d2018c35d826703b20c4c3fe41d98c56)) (q (ReplayFast.packedGroup 6 0x96c15081e301a604940c580251401034e150824d01a202a4069850e81af001412d80b58606291a00ec2a101a2007406f8244803b02d415080d1003a061c41a401d8172056c00e84fc816b0a8406880d702a202d206bca2b015102d60ff850f01ae22640d488348153091405a824c80df01bc13780d10ac101be00280a90e6a01bc285879101de0014054873500de142c1f940ef925e277a037c0a901de01bc2c4873480df0014054806f102e1cd2077c0a900de1cd4002813712b6291a054c0d1099e03cc05280a91272055c07784d306ba257c24c8349106e0a7c15740ef800a0344267813101e502a606884cf01e60294077800501a228e426c832113da02a2077c00501a2133c07980a107ea03bc43784d881e7034426780f3027217cc1a581348273001406880f306960d141ff40f3800a034426781390496053c1a280f28273001406884cf0272074c00280d113e60d0c51c87a7082a259209cc00501a2133c09c83490992093441b81d28273100400280d1099e04e4266834512c904e60a7824b02ea134209ac65b0702053c1db81750492245c3bd4131814a27b426c40a7814e1c62093c297017702ec2c5810503b6062c44c41058b0e113444c40f781ee059a07dc2690522244c2c481a901a61e7205ac0b50005037e06f824c81e314a429584fb0fbe1f3c210855a81d721c44db40e381c61f3c20f839509f611d4161853c81c7011c07187df0a66219a071c395137226dc29a82de808f26ec2bf83e90fbd00260aa814f008e00ac19e82bb001103260a382708183089c01940bf8b161edc50940b3813e1d62002c0050bf501f6104813080f303a4107826305160b2a029c19d0a56147a01fc22910fd005e0d585070a8e1d5400b8079080600fc059809501d2014c02489b9109a0d7c0488693092a05740f28221042a1c2c35786c908da06b403e40b38a8e1d543e7841f003d01e62a38755003e06ac05980bf0f9e15fc27a874509aa1de401180e30d261d442a380170eaa014c2a7847308f21abc24583730a6606b403c86c8817f06ac2a387550b361ce4074805311dd02ce0d585470eaa141c0d2822905821f3c27d853d072a007a04ac547003e1d52048c3971376240a03ec649079e252c031c7c707420e8c16a82ed01b2120c3a840538356141c029884d08d20f0a029c3bb0356151c3aa850700a60d4c27d83950afe26e413a853d049e09a424a86af034a1b8434981af0402155c32485eb064a20f40e0825501e21d4424080d880a70f8c38583bb0356151c3aa87cf136e135427a874514860c542a786af00921a4c10081090f66155a024c1a50d6d00fe0d585470eaa1f7c210801f8b361ce200bc1ab0a0e16042b0807d0ae2012413480170f2e15e417a40178afe03cc05087de80171ac401d8678800b15242a5801700a6018c3ac85970b26007c2ba8753007e1bdc1f2800b003208b447880e9011e024406b8095000a26a201fc01f02e6005e2a5805300c61d642cb801f007e005c37b4091812211cc23b80eb0182156204ac3e5050603a4116808f012a02cc3cd80d7059e14d42f340b3845a03a4064837a812b0f94074822d011e23c4013838f06f6179c23c837906fa041406082e312ba124202ac02b071e10fc0b4400581d2016c0ce86b3059e05c405f8127030a03ec002833e806b0bbc2508642803f1524029803f00aa12bc1cb801f0272267c04a8015087e110c01a88c0815b04240f54095895e0e5c4cf80b306fa099201ac03500560d9c318405580a6018c0f9403f80a6018c4514001812a00fc00085da80a7152c417805500a5020e424847111321f6a02ec1ad0d9101563ba87390b5e06dc37b40538e7216ac38d80ad00ba1d4c2a4805301861dd4068872b0e720ef44cd80830aca103c2ba86c90e8a1bdc0d6882905de184c30b8a630c12196442083ed0a16256c19a84cb02760152041c70b0bfe1bda02ec99b0cee28bc02980c30eea03443958739121a184c30e822480a701742ba877500a614e404140bb8b1626cc1c3405d80a61dd44c58297042e0c6425e80bb06de162a029c13d0a921dd4068872b0aca1ce42078575133601741ed83230792290c30987fd035e1b8409a80530a4101763ba814d0dba05943ba814d00ba114c44c8a1303b6209c22641658eea05342ba821703ae162c44c876f0a4105361d9845308aa284c1cd413d8eea08741ef805b115222940ef845309f102b62d7873881331a9401d866c805b00b40568098826b256410b850f13e21f9c1c0898080a7014c28740f585e2101a06fc0b509f9036601c803d0f11030e06180d900161c5206cc71b01a21cac2168738818715d441f80c280a70a843b7852701ae034c13f40298b120c7426540258052009402940c986aa00aa063c0c903b9030e39f8721086210b40688730816f053438d401f818e17fc00f408b826a22ac348407b8d260824103866a80e3171c12840218e7211943aa40078442001c01080730a9e155403880d109b101c600380210aaa01c2039c0e907ba090c48140718a9e03a41ee802f044207ec075824309b205fc3e0839104e101be0f481928043008413880070a9e030c1ee82210aaa0724045818f00de024403882b90056285451c406f87ba0e4c038802b00de067403983b507660c7c423845880e315544bb8a3880df155401583111471) (ReplayFast.packedGroup 6 0x8e09a81c503da155c3248023004e022417c863a809b17ac3e381ed0a861abc33b803b0382248c41c4011807606b430585450b9a1f342ef85c9081a10441d281eb0216036c008804d00d5002e177800a806702d42a780058a9a031405186af0182078402e8005148600cc10d80fd1176024c37081af020618ec324810681fb001405180c500ba0a5c2c48a1b0ff2030435781a901fa1d4c0f0813102ed001606080a3018a01743fc82970b120e043578005013e10d44bf80a782aa1ce433b8405102501763a980c50e7a05d452180c10d5e027c08f805d01be06b415b856f0ffa18ac1e080a6823f031439e817501461f64220849700ba20244bc83bb023d05de08386490c5a16c418440c18146031406083510146084c09340c18ea60314379817500ba0eec1e580c080bb03143798175148602e40f686af00ba027a0bac2610145058e051828b1251053e1018678828b1b1433983c70e2d01b6363869f0cce1afc01d806c819b0eec0818135019a0652082c0a302a2288a07bc3830d250226051883710da24a44268088819705c40c78177029e11bc1ab810481830eec05181d90182040a05ec4d50289022605e8644804715ac0118088818b0cec3ac40c182ea067a04ec09d014502f60518269051e15fc123809b09e102760bd817f031626dc04e84f0816f150c0d688b50911028e2a680a281031f1c1d183a1119e188c2b780b705d2020205bc56f0f8e188c46783a30b7e0cdc2f080c4805b1f1c01688cf1139028e01080b5041e153c0fe80a3084602e40608557017a02da060c20f0a9e1abc051822701821b840d78a4304362062051c0a30776083c1e580a307821c6a05bc1f301ed028e10780a3005213bc3a940a38a9e083c0fe8a43014611043ec849702c602dc17c821b032e0aac4bc80cb0c7619242ab87d5062d02de10780a31486153c35781fd013e020c05c805d8aae192402e863b0ade1d42051ca430a9e083c35781fd013e083412d82f9043618ec32480b70aae12544f5831700260f8c1cb819b03b6028c28f80270555083652181fd0172155c323805d0ffa15bc3ad85b30df10776222831b1426083205ec3bb041e1f641ac81dd02c60aa409a838b017907ce1e085b30e3d00b63e38623074600b41f7417f82fe07ca0d9c10b01b106c6084856f08f6155c2628649036206cc31687c709be12340b38910831b155c24d8649080617ac46f857e82cf102c26340b1831a05c43ef857b014202c40b3818a841f140405a4153879e054a0e4c17102ee063c0c585630616053c1dc83d911e506360b881c8830b07c4364414f82ee0ec2011c02309e6053a0b3c1790055059623e80d882bf03640e1414f82e2063c01181770316059c0b2826d029e02940158185048a06342fc4023909a05dc0c7818b02be0284011420b82f600aa044c56d011107ee27881fa831f05dc0b8818e83330b9c19c830105b502de2fb80b6832315cc0444133885a10bc3924119893a1c4a03ec19100fa04644f88199057e04ca103c4230ec1002e33c800b0406170a0b3c167031d03ae075826a833f067c227832f07221f3a0ffc3d903f107ee0fd84ca833f1adc2bf819f109907ee0af802283f3288c117406580ca069a0f4c1710afd044e08986b8807f069401f417581d213fc0ba850306c607a20bac19f02ea1ada0f6c6c90d5e07b405a41f382be063a075c7cf04f209a43ef844f072a15f450289cb01d505b62cd875880cb05b425981a500c907a64268478807f13ec3ef87cf007d0786100869283bf03a408141dd94261f620b9c58b07a2144450940cf819e078a0b4c16902e6008a0edc33106fe25420ebc57f109a118c23089bb03460e041b682cc83a70e3c1f441cf833a061c29e41c9814a05ec0c54183871e05e423a414d850209aa082c2e111b103f63fc8297020a05340f0404183060102055c28b048a27c424982c910b603f2020c17f0045000e0558003008106ae05f876f1131068614b855c832b051c015417d841605f207dc1b701f5000e1f5800281570fac055419387d60d320c7c3f90e55062e1fe872a830b24e43954183883a1caa04ec09d0e550286050872a814b0294395417f88361caa0bdc43d0e5505e621c872a82ef10dc395417388321caa0b8c4170e5505a620a872a82cf0d24395416586961caa0afc3430e55055e14b858282ab0854225407d894a01f20a8c293135903ee12d80fa8183096c060414d8316115a0a3c3d502bd00260ab800881bf07e406f40f7843203da09ec1fd0169034e29780d2827720fc05a4139901602d2079c7a901e504de50380f2800b00141464021800a008209ac005057904c600282d8824b00144404103800a05e207bc0050df903ce002875c81df001411840df800a1b3a06bc0050aa5034e002876881a3001439040b9800a1dca05ac0050ea900a6002802901721d52014c4eb016a142c2c38223005102e641f80b5822202d4054c005015102d6088825b0a8102a60d08754814712cc14e4025800a27e436781cf0df90076002802511f60a8400e81e30306216c051825b016a0492051c005004a23ec150801d03c6216c0c1815b01ee21ac0548102804b0a8400e81e3004a03e40c18241017100960028025003a028c054c30307e5028e01282a1049a00740f180d1014602a450e82a10735009600e80d70106))) (q (q (ReplayFast.packedGroup 6 0x560e681ed0d6219e405683d3002317ac3248140801300343498745000a028c00480e9001a127c00882690292130c0f08015003e06c4365401f87760f3c06f81f9028e1afa00ac2150155004624f800501460024074856b001a004435886cb0dc607840848215035e0d7c11d80190e1a04dc12b82ef02a6252c461818d0c9213543168634802300242b5800d00160784357400b800a028c005801100460f3c1e082f9035e1b5c308821500e5004605180e90d3e08541e7835f04761a92005c49f0362050432487c70c5a193c23d849f014603a4006869f0d42085426e835f098a08ec0dd80190d4a095c17788b10d4e0e840cc840b020100260068693001a03dc002800b00121d1c35886e30cf2127c1e98109035e155c3df85ca80130014005800d01ee15ac00486650cea19a40d7802280130014005800d01ee15ac00486ad0dbe0f4c0d7802c8013003407b83d30011002e00680f7002a028c00887470d621b2c33c849f07a60a2c312803f001500460518269001a03dc00886650cea199c24f81630362282c0668397003d004600680f700221a7c363849f07a606c2008c00d01ee0054051828b0c4a0044356803513d600fe1cb83d30076028c13488130aae100c324859d0f8e03c43ef83a501c6039c04d82e502920b34015853106fa0cb201ac3d301460a2c134800d01161c244098557080619342ce85c501e21f7c07180e702920b34511807c8023058c0518269001a03dc00883970012033400fc149039e039c3ef400980121aba008c0a304d2003407b81350282192431687c700121a9401a82ef017a0e82004c49f036100162a780b50a9a001404f8010800b001400481ed001a028c01f8771003e03ec01482f9043600b64f58a431035007e3ac859b007e1dc4002800903da003439b868f0e2e1b1411e86ab093e050408481b1035a1924323863b0e7617ac47b861d08fa23f401484eb00a2093c3a1801f0afe10cc11a8403005900fe00280450021008e084849f08f60e7c0d840098a9e153401980b5001206ac008c16d0e710026051803300120044134828b0c4a058c02f82151282215c0f18149059a03e40d1815a8023004400480b5014600cc0068023052e28541c286af0a2227ac0534023801a05b410d87710e6e1a3c39d86ab0b9e08042624011801202d43b88033001a027c00886e104361abc0f081af0046166c3a78761098a1a72011c7710e6e1a3c262873a801302d40518033001a00a4275801f04d20a2c312816310b2002448a89ed0c36033a00fc6e10d5e1d640d7800d03c21dc42cd856d0e6e1a3c38b849f021205040c6864905aa0bc42f588f704aa057a008c0a304d20a2c312805f0142029410a87df01da167416681a3008100362a6854f003e00cc051801102de003401181ed007e1d6407d821b05f2017405a403f814604443ac401f8066004400684230eb1004600680a30066008c00f854f0022034439287170e321b04353809f01f600a40d6821b1186116c034866f007e1c0a008c033001a007c03680a3004607b405a877100e203ec17c821b009a00cc006801f00d601b4051807101f6086c3578023016a1dc40f6812b061e01940498a430021024e39b86c7027e19d2032c0a3007f00fc0324071804602d43b8801f03da00cc006806b00da028c3a787430da61d8435c8133035a15bc23d860b0c76188432485f50aae00fc032811880db00a43ac406b801a02ca00fc00d004600cc05181a504261d6405180bf052e21a40ab400d8066008c0518581016a0034035816f00da153c00f80890e3610cc0f68605062e01c2044c0a304d202c40f4401f803e086c019800d00d6028c0b780b50046153c0f682f900b901b603680a280bb0764026ca43062e206a00fc00d016a160405180330046153c27581ed0e8a1c6c36486af0782007c0b78017062e1c2c2b5855700d21924036804c804f02242ce838f0a1a26ea00bc0a309d605c40f48779013a09e44f681fa801b02d405180330046024c02e821b00d6117c0b780270e361b84219854f0d5e02540d780170019025622f8a430d5e06bc006814d0cbd009e05181a50426009c0b7802302e20544015838f02f2049202ec0330146084c0d2805d13da0a5406382ce80bb017427580a3034a14f40d388d31229024e051821304d20a2c3f9406d81d203ac02440238a9e1534011406b803e02d2011c033008a1d64011809480231ce436480110ced008e0198023014603a401f822907b20d7c47789b6804700cc02280230eb101160db80a28047008c01980a302de06940228213020a009c0358171031e062c18583b902a2017c4c681d3005501ae02280330046028c05a816f08be0034051821300be1b840d786ae80bf028c13480aa80171ac4005870c801b15ac18b8a43026a18ec3fe860d0c9218ac309855700be1d14292812b0d5e04d407a84df02ce080c2de866d038e003202fc14f0d61011601980a302de008c05a8317148604d40e481ed0ad6155c324862d0f8e017c31d84d5008a02dc036405f8f8e028c31d804505f21674201892307420bbc04c40238066028c0b781a5022201740e480230eb1017605184eb034a084c0a8802713da1794015402781c20a5416740238146071418b84eb026a07b42ab8649009a008c4f6853d09960e541c78193061626dc02f84690769) (ReplayFast.packedGroup 6 0x7400880648057002400e802b04220a5c02881dd0b1500ae00e802b009a0142015c07f1112068401540578d1207d435f40478d9a07d434b40458cf6082434b4041830a015a00dc01b03ea010201bc6490c8e1f1c30e84ad006d00f600d8209007900fe01f81f10081002e34982050ded000600587c70c46011c4908045037606e40004053801206740d1807702d2014c412812480ef05e410540758cee07dc36440738b220212038c68f03ea1b12036c68f041219ca01bc0e9010e00dc03640638b521bb437a85690d79015e376849d0de9014e0048221012e03a40ce81a303060b2c01580d502f6021c09280430ab1013e0f78238803f007c01c404d801203a4110829702fa204200fc5a5003e1d4a017c009000e00bc115401f803e00e2009c39709660f8c0a1801304ee0ccc16e831b0465007e006801f00d50126004803b83ba05ca00fc01d003e27ac18b818100c9007e004801d0052290c08e809f0dc21d143a88065071a1b240da80470f7619243858557000e06dc08140118012069410f80e904d603243e8400f801203a411083d9011d00362a88008801706f4004c061001204f4006800b00120e340f6400d8042002c00481ed03ca049a005c0b5001a0054004820303c207f400786810012080c0f081fd0016003e0d2800903da09ac02480e906da0454255800e8017164401e400980d602d401c806500ae01c403186af013e01cc00581030e361b2433b8693081206b401d804f10260024096812f03a9002e04f802913921d4438d86c90d260f0420481ad0022014c385846d094a192402680770016138c00f405381d20e5c1f1823b047e094c02982cc80e7019402b80630d5e027c00784ab0302096c0ec80730b321b82039c1a5031101c605a806300720e3408b4057836e018a00fc4090caa015c040825d003d007600e875880c71d6405a801d8b2200e2002c0050039002e005806280af002c02b406f800a0432036c005011901ae00280a880d300140694065800a04ea030c0050271017e002830c80bb001417d4051800a1422026c00b1295011e005863a808b002c1f74041800a1b4201fc0050dfd00f6002867e807300143ab4035800a1d02019c0050ed900b60028710804f00143914023800a1d3200fc00b0aed006e002869a802f00143744015800a1dda008c25f082600f4462400f800a035a006c0050225002e03780058a9a153c002400988ce172a002c033014600140068009022213ac0e28023001e007c00886910d3a1a0c1fb800b0806113c42680151026068c3318121059a29741588041056a1a2c2cf82a70935002e00280170146008c3708191038a13ac2bf89b70016093c1a983bb0aae19242f588f7064a20f40e0847d0365004605180050012007c08881c5001e008c37084eb00221ab43a7801b0806113c4268015102605740d186c70cea04841668a5d0562010415a87190b3e0f0424d836b0e12155c17682e70c8e03643c2811b03a1006e051800502221d3c00f80230dc2071400b84eb0afe26dc005824f06a60eec00d8556803f071400689ea80370eec0d786490c8e1f1c2f583250c3a059c41e82550382203c00d80ff007219d42df83d905ae0ea438c4011814600240e2849f000a008c37084eb0222007c35781090022100c227884d002a204c0d1868102420b3452e82b100820ad4392859f078207bc0c6401f800a008c00f86e0802b028c42681a3089e13ac09082cd002a075c14a846913da011a008c0230dc206bc08481c509d615fc005824f077600440df4023814613ac013401f800a028c0e286af002e13ac088800d046a06bc01f83bb0016113c42681a302420b441668a5d002a15f415880ef03fe0ad42cf81d8802b028c0eb8477071e0db2005c4eb014615fc4db839511de11bc0708061058629040154009816a00343498009001e002c3a2400f801a0784261400b893e001400780890dc2086c0a086490c5a17ac00586b111ee22fc0848255107a14641278911106207a2007c17101460eec065810304760762005c47b000a0224370821b02e2028c35781af091618ec26a8649136e05041ca83bb0196077c23c4009801a028c00486af03c2003c005869d0d2a011407d856f0d160fdc00a400f801a002435781e1000a028c3a3874f0ade011407d84230e320be400a400b801a002435781e1000a028c00581ad001e1d8402280fb056e0644016400f835a00340f0856f0045002e00686af03c2001400582070d95002e2b7849f0d5e001405181b107a60f04007800b04b61b4c03a8724801f199c21186808013028c002800d0b0215ac00481cd03da003c34886950d0611ec0d680690d120e5c00f866301d208ec1f1844f084221344dd87df034609ec2918a050599007e1e9803b090d003e0078744802b0f04016400f801207340f6856b014600141598575093e005403380e9006a08d413481490d5e04240d68041003e0adc0a086490c9a18b43e385eb0c76171407a81670a3206fc23f80af0ba60584247800e8083028c07483d903fe288c1c7827b008d00d600280a30012005407481cd03da15ac17c80350d621b8c144803f077604dc2cf80910856141c521865e807f04242b581410c921f1c2f588f7064a03d412a8165038500d60e682f903da15ac01186ae802b07340f6856b002a130c00fc1ad0045)) (q (ReplayFast.packedGroup 4 0x24000800704c6003c148816b00a1003e02e800780120004003801101ca003c009801a801f0024000801101ca001c00a807900e5001e00480010442098c00880e5002e00cc0118007003200b40078153002a03a404b814905960a3c02a8027006e014a003c009000e000200bc00900020044072822104c6005c00c808b001e155c32487c7002a03a404b814905960a3c02a80530b22013a007c0090002098c09181d901d2003c0a4805900a9005e00480010022001e0728007002701e400a400b80120694131877f0522052a000c00100be007400f80010016009403d80490041002e0048551003e0004005800100be007c01580010026010401f801d013e00a4079811d00c613b2009c00100be007400980168057000402f8009002e00ec00e40178042000600e802b003e000444a803d005e0e3400b402f803e00ac000803d0b4e01b200bc5a500890006006800900ce00ac00e809f003e00bc00b802300361f5c115804b00b600d40348027080a0f14216861f0f8e0e841758051000200a4521402f8056007400f804d045600bc2d28046805f007c015801d009a08ac0178057079e027c204808b005201bc34981f50d8e1b2c177851a809b00ac00f804d003a0a5c00f81e5017501362d380708057007c026802b00e9013601c84290023) (q (ReplayFast.packedGroup 3 0x1ac001831713d602e4000801d0302002a001c039000228fc007800303ce014414880090252162c1c081870a39000e0018007000228fc0078005112a020c08185570c8e187412d85a70006030c0a2400f80520182003ca3f000e017c51f80070002096c01040078002000c009800f00320a440188009002e0054008800710a21622003c02904c20142001c003000e017a004c927001100663bf8008802f1e34004401583960022009c263001100460878008801f087c0044007800e000412d80030041001e1078003801215440008007001e0174004822104c6027c3bf8291124e16840ac81cb058e010c06e8002801f) (ReplayFast.packedGroup 0 0xb5001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440934 : (runProg 6 (evenMask 217) (s2440934,get4 s2440934 0) p2440934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  intro h41 h42 h51 h58 h59 h64 h115 h122
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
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
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1390,(R (R Z2328 u105 105) u125 125),Z3591⟩,⟨Z567,Z1534,(R u57 Z2505 57),Z4031⟩,⟨Z849,Z1748,Z2801,Z4101⟩,⟨(R u71 Z1146 71),(R u71 Z2004 71),Z3211,(R u71 Z1146 71)⟩⟩,⟨⟨(R u70 Z279 70),Z1413,Z2371,Z3722⟩,⟨Z616,Z1573,Z2663,Z4049⟩,⟨Z929,Z1837,(R Z2857 u115 115),Z4129⟩,⟨Z1202,(R (R u42 (R Z2138 u41 41) 42) u58 58),(R u64 Z3273 64),Z1202⟩⟩,⟨⟨Z450,Z1462,Z2414,Z3840⟩,⟨(R u70 Z677 70),Z1625,Z2707,Z4067⟩,⟨Z1002,Z1884,(R Z2911 u128 128),Z4145⟩,⟨(R Z1292 u58 58),(R u42 Z2226 42),Z3323,(R Z1292 u58 58)⟩⟩,⟨⟨(R Z522 u67 67),Z1505,Z2463,Z3883⟩,⟨Z775,(R u65 Z1679 65),Z2761,(R (R Z4084 u51 51) u115 115)⟩,⟨(R u6 Z1071 6),(R u70 Z1946 70),(R u57 Z3106 57),Z4161⟩,⟨(R Z1373 u123 123),Z2266,Z3445,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1395,(R u42 Z2335 42),Z3620⟩,⟨Z575,Z1547,(R Z2562 u58 58),Z4036⟩,⟨Z860,Z1783,Z2808,Z4106⟩,⟨(R u71 Z1153 71),Z2038,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1418,(R Z2381 u106 106),Z3763⟩,⟨(R Z627 u69 69),Z1579,Z2685,Z4054⟩,⟨(R (R Z950 u67 67) u115 115),Z1846,Z2888,Z4133⟩,⟨(R Z1212 u72 72),(R (R Z2191 u41 41) u59 59),(R u64 Z3277 64),(R Z1212 u72 72)⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),(R Z1478 u125 125),Z2419,Z3859⟩,⟨(R u71 Z717 71),(R Z1635 u128 128),Z2742,(R (R Z4071 u51 51) u115 115)⟩,⟨Z1032,Z1892,(R u122 (R u121 Z2974 121) 122),Z4149⟩,⟨(R u122 Z1314 122),(R u42 Z2234 42),Z3339,(R u122 Z1314 122)⟩⟩,⟨⟨Z550,Z1511,Z2472,Z4018⟩,⟨Z784,(R u42 Z1698 42),Z2771,Z4088⟩,⟨(R u70 Z1091 70),(R u70 Z1951 70),(R u57 Z3116 57),Z4165⟩,⟨Z1377,(R Z2273 u106 106),Z3563,Z1377⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1405,(R u42 Z2342 42),Z3690⟩,⟨Z579,Z1564,(R u122 Z2581 122),Z4041⟩,⟨(R Z894 u66 66),Z1803,Z2840,Z4111⟩,⟨Z1163,Z2048,(R u64 Z3265 64),Z1163⟩⟩,⟨⟨(R u65 Z399 65),Z1425,Z2388,Z3780⟩,⟨(R u70 Z661 70),Z1586,Z2691,Z4058⟩,⟨Z976,Z1850,Z2898,Z4137⟩,⟨(R u57 Z1225 57),(R (R Z2217 u105 105) u123 123),(R u64 Z3281 64),(R u57 Z1225 57)⟩⟩,⟨⟨Z493,Z1482,Z2424,Z3866⟩,⟨(R u71 Z726 71),(R Z1639 u128 128),(R (R Z2751 u113 113) u125 125),Z4075⟩,⟨Z1041,(R Z1902 u69 69),(R u122 (R u121 Z2981 121) 122),(R (R Z4153 u51 51) u115 115)⟩,⟨(R Z1344 u59 59),(R u42 Z2238 42),Z3353,(R Z1344 u59 59)⟩⟩,⟨⟨Z555,Z1518,Z2483,Z4023⟩,⟨(R u1 Z802 1),(R u42 Z1710 42),Z2787,Z4093⟩,⟨(R u70 Z1100 70),(R u71 Z1991 71),(R u57 Z3123 57),(R u70 Z1100 70)⟩,⟨Z1382,(R Z2301 u41 41),Z3569,Z1382⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1409,Z2359,Z3712⟩,⟨(R Z601 u5 5),Z1569,Z2659,Z4045⟩,⟨Z898,Z1830,(R Z2853 u115 115),Z4125⟩,⟨Z1194,(R Z2059 u72 72),(R u64 Z3269 64),Z1194⟩⟩,⟨⟨(R u42 Z431 42),Z1451,Z2410,Z3833⟩,⟨(R u70 Z670 70),Z1616,(R Z2695 u115 115),Z4062⟩,⟨Z994,Z1869,(R Z2907 u128 128),(R (R Z4141 u51 51) u115 115)⟩,⟨(R u57 Z1234 57),(R (R Z2222 u105 105) u123 123),Z3317,(R u57 Z1234 57)⟩⟩,⟨⟨Z507,Z1488,Z2432,Z3876⟩,⟨(R u71 Z732 71),(R u1 Z1659 1),Z2755,Z4080⟩,⟨(R Z1051 u69 69),(R u70 Z1938 70),(R u122 Z3092 122),(R (R Z4157 u51 51) u115 115)⟩,⟨Z1365,Z2256,Z3376,Z1365⟩⟩,⟨⟨Z561,Z1523,(R Z2487 u128 128),Z4027⟩,⟨(R u65 Z830 65),(R Z1742 u66 66),Z2792,Z4097⟩,⟨(R u7 Z1124 7),(R u71 Z1999 71),(R u122 Z3201 122),(R u7 Z1124 7)⟩,⟨Z1386,(R (R Z2323 u105 105) u125 125),Z3577,Z1386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1391,Z2329,Z3593⟩,⟨Z569,Z1535,(R u57 Z2506 57),Z4032⟩,⟨Z854,Z1773,Z2802,Z4103⟩,⟨(R u71 Z1148 71),Z2005,(R Z3237 u59 59),(R u71 Z1148 71)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1414,(R Z2376 u106 106),Z3733⟩,⟨Z618,Z1575,Z2665,Z4050⟩,⟨Z935,Z1839,(R Z2858 u115 115),Z4130⟩,⟨Z1204,(R (R u42 (R Z2140 u41 41) 42) u58 58),(R u64 Z3274 64),Z1204⟩⟩,⟨⟨Z459,Z1468,Z2415,Z3841⟩,⟨(R u70 Z679 70),Z1627,Z2729,Z4068⟩,⟨Z1003,Z1886,(R u57 Z2927 57),Z4146⟩,⟨(R Z1293 u58 58),(R u42 Z2227 42),Z3331,(R Z1293 u58 58)⟩⟩,⟨⟨(R Z525 u67 67),Z1508,Z2465,Z4015⟩,⟨Z777,(R (R Z1687 u105 105) u113 113),Z2762,Z4085⟩,⟨(R u6 Z1077 6),(R u70 Z1947 70),(R u57 Z3110 57),Z4162⟩,⟨(R (R Z1374 u89 89) u123 123),Z2267,Z3446,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z161,Z1402,(R u42 Z2336 42),Z3629⟩,⟨Z576,Z1561,(R Z2563 u58 58),Z4038⟩,⟨Z863,(R (R Z1795 u67 67) u115 115),Z2834,(R (R Z4107 u51 51) u115 115)⟩,⟨(R u71 Z1155 71),Z2042,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 Z1155 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1419,Z2382,Z3775⟩,⟨(R Z628 u69 69),Z1581,Z2686,Z4055⟩,⟨Z951,Z1847,Z2889,(R (R Z4134 u51 51) u115 115)⟩,⟨(R Z1214 u72 72),(R (R Z2193 u41 41) u59 59),(R u64 Z3278 64),(R Z1214 u72 72)⟩⟩,⟨⟨Z474,(R (R Z1479 u89 89) u125 125),Z2420,Z3861⟩,⟨(R u71 Z720 71),(R Z1636 u128 128),(R (R Z2747 u113 113) u125 125),Z4072⟩,⟨Z1034,Z1895,(R u122 (R u121 Z2976 121) 122),Z4150⟩,⟨(R Z1316 u89 89),(R u42 Z2235 42),Z3341,(R Z1316 u89 89)⟩⟩,⟨⟨Z551,Z1514,Z2476,Z4019⟩,⟨(R Z786 u72 72),(R u42 Z1701 42),Z2781,Z4089⟩,⟨(R u70 Z1093 70),Z1952,(R u57 Z3117 57),Z4166⟩,⟨Z1378,Z2276,Z3564,Z1378⟩⟩⟩,⟨⟨⟨Z187,Z1406,(R u42 Z2348 42),Z3707⟩,⟨Z580,Z1565,Z2583,(R (R Z4042 u51 51) u115 115)⟩,⟨(R Z895 u66 66),Z1823,Z2841,Z4112⟩,⟨Z1190,Z2049,(R u64 Z3266 64),Z1190⟩⟩,⟨⟨(R u65 Z405 65),Z1427,Z2394,Z3782⟩,⟨(R u70 Z664 70),Z1587,Z2692,Z4059⟩,⟨Z977,Z1851,Z2901,Z4138⟩,⟨(R u57 Z1226 57),(R (R Z2219 u105 105) u123 123),(R u64 Z3282 64),(R u57 Z1226 57)⟩⟩,⟨⟨Z503,Z1485,Z2425,Z3873⟩,⟨(R u71 Z727 71),(R u1 Z1647 1),(R (R Z2752 u113 113) u125 125),Z4076⟩,⟨Z1043,Z1905,(R u122 (R Z2998 u106 106) 122),(R (R Z4154 u51 51) u115 115)⟩,⟨(R Z1345 u59 59),(R u42 Z2239 42),Z3372,(R Z1345 u59 59)⟩⟩,⟨⟨Z558,Z1519,(R Z2484 u128 128),Z4024⟩,⟨(R u1 Z811 1),Z1720,Z2788,Z4094⟩,⟨(R u70 Z1102 70),(R u71 Z1993 71),(R u57 Z3124 57),(R u70 Z1102 70)⟩,⟨Z1383,Z2304,Z3570,Z1383⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1410,Z2363,Z3713⟩,⟨Z609,Z1570,Z2660,Z4046⟩,⟨Z900,Z1831,(R Z2854 u115 115),(R (R Z4126 u51 51) u115 115)⟩,⟨Z1196,(R Z2060 u72 72),(R u64 Z3270 64),Z1196⟩⟩,⟨⟨(R u42 Z437 42),Z1453,Z2411,Z3835⟩,⟨(R u70 Z673 70),Z1619,(R Z2696 u115 115),Z4063⟩,⟨Z996,Z1880,Z2908,Z4142⟩,⟨(R u57 Z1235 57),Z2223,Z3318,(R u57 Z1235 57)⟩⟩,⟨⟨Z510,Z1494,Z2433,Z3877⟩,⟨Z739,(R Z1661 u41 41),Z2758,Z4081⟩,⟨(R Z1053 u69 69),(R u70 Z1940 70),(R u122 Z3093 122),Z4158⟩,⟨(R (R Z1370 u89 89) u123 123),Z2257,Z3417,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z564,Z1528,(R u57 Z2493 57),Z4028⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1743 u66 66) u106 106),Z2793,Z4098⟩,⟨(R u71 Z1139 71),(R u71 Z2000 71),(R u122 Z3202 122),(R u71 Z1139 71)⟩,⟨Z1387,(R Z2324 u105 105),Z3578,Z1387⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1393,(R u42 Z2330 42),Z3596⟩,⟨Z570,Z1538,Z2548,Z4033⟩,⟨Z856,Z1774,Z2804,Z4104⟩,⟨(R u71 Z1150 71),Z2011,Z3257,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1416,(R Z2378 u106 106),Z3735⟩,⟨Z622,Z1576,Z2667,Z4051⟩,⟨(R (R Z947 u67 67) u115 115),Z1841,Z2859,Z4131⟩,⟨Z1207,(R (R u42 (R Z2141 u41 41) 42) u58 58),(R u64 Z3275 64),Z1207⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R (R Z1476 u89 89) u125 125),Z2416,Z3854⟩,⟨(R u7 Z701 7),Z1630,Z2730,Z4069⟩,⟨Z1004,Z1889,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R (R Z4147 u51 51) u115 115)⟩,⟨(R Z1294 u58 58),Z2229,Z3335,(R Z1294 u58 58)⟩⟩,⟨⟨(R Z526 u67 67),Z1509,Z2468,Z4016⟩,⟨Z778,Z1693,Z2764,Z4086⟩,⟨(R u70 Z1086 70),(R u70 Z1949 70),(R u57 Z3111 57),Z4163⟩,⟨Z1375,Z2268,Z3512,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1403,(R u42 Z2340 42),Z3653⟩,⟨Z577,Z1562,(R Z2565 u58 58),Z4039⟩,⟨Z873,(R (R Z1798 u67 67) u115 115),Z2835,Z4108⟩,⟨(R u71 Z1156 71),Z2043,(R (R Z3261 u125 125) u128 128),(R u71 Z1156 71)⟩⟩,⟨⟨(R u1 Z373 1),Z1420,Z2383,Z3776⟩,⟨(R u6 Z638 6),Z1584,Z2689,Z4056⟩,⟨Z955,Z1848,Z2892,Z4135⟩,⟨(R u57 Z1220 57),(R (R Z2194 u41 41) u59 59),(R u64 Z3279 64),(R u57 Z1220 57)⟩⟩,⟨⟨Z477,(R (R Z1480 u89 89) u125 125),Z2421,Z3862⟩,⟨(R u71 Z721 71),(R Z1637 u128 128),(R (R Z2748 u113 113) u125 125),Z4073⟩,⟨Z1035,(R Z1900 u69 69),(R u122 (R u121 Z2977 121) 122),Z4151⟩,⟨Z1322,(R u42 Z2236 42),Z3351,Z1322⟩⟩,⟨⟨Z552,Z1516,Z2479,Z4020⟩,⟨(R Z787 u72 72),(R u42 Z1704 42),Z2782,Z4090⟩,⟨(R u70 Z1097 70),(R u7 Z1965 7),(R u57 Z3118 57),Z4167⟩,⟨Z1379,(R Z2297 u41 41),Z3566,Z1379⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1407,Z2357,Z3708⟩,⟨Z590,Z1566,Z2647,Z4043⟩,⟨(R Z896 u66 66),Z1825,Z2846,Z4123⟩,⟨Z1191,Z2051,(R u64 Z3267 64),Z1191⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1428,Z2395,Z3823⟩,⟨(R u70 Z667 70),Z1614,Z2693,Z4060⟩,⟨Z986,Z1852,Z2904,Z4139⟩,⟨(R u57 Z1229 57),(R (R Z2220 u105 105) u123 123),(R u64 Z3283 64),(R u57 Z1229 57)⟩⟩,⟨⟨Z504,Z1486,Z2427,Z3874⟩,⟨(R u71 Z729 71),(R u1 Z1650 1),Z2753,Z4077⟩,⟨Z1045,(R u6 Z1915 6),Z3052,(R (R Z4155 u51 51) u115 115)⟩,⟨(R Z1346 u59 59),Z2254,Z3373,(R Z1346 u59 59)⟩⟩,⟨⟨Z559,Z1520,(R Z2485 u128 128),Z4025⟩,⟨(R u65 Z821 65),Z1725,Z2790,Z4095⟩,⟨(R u70 Z1103 70),(R u71 Z1994 71),Z3158,(R u70 Z1103 70)⟩,⟨Z1384,Z2306,Z3572,Z1384⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1411,Z2365,Z3716⟩,⟨Z610,Z1571,Z2661,Z4047⟩,⟨Z925,Z1833,(R Z2855 u115 115),Z4127⟩,⟨Z1198,(R Z2061 u72 72),(R u64 Z3271 64),Z1198⟩⟩,⟨⟨(R u42 Z440 42),Z1456,Z2412,Z3837⟩,⟨(R u70 Z674 70),Z1621,(R Z2697 u115 115),Z4064⟩,⟨Z998,Z1881,(R Z2909 u128 128),Z4143⟩,⟨Z1269,(R u42 Z2224 42),Z3320,Z1269⟩⟩,⟨⟨Z519,Z1499,Z2434,Z3881⟩,⟨Z771,(R u65 Z1670 65),Z2759,Z4082⟩,⟨Z1057,(R u70 Z1941 70),Z3098,Z4159⟩,⟨(R (R Z1371 u89 89) u123 123),Z2258,Z3432,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z565,Z1532,(R u57 Z2496 57),Z4029⟩,⟨Z845,(R (R Z1744 u66 66) u106 106),Z2794,Z4099⟩,⟨(R u71 Z1142 71),(R u71 Z2002 71),(R u122 Z3203 122),(R u71 Z1142 71)⟩,⟨Z1388,(R (R Z2325 u105 105) u125 125),Z3579,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1394,(R u42 Z2334 42),Z3602⟩,⟨Z574,Z1541,Z2557,Z4034⟩,⟨Z858,Z1777,Z2806,Z4105⟩,⟨(R u71 Z1152 71),(R Z2035 u8 8),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1417,(R Z2380 u106 106),Z3737⟩,⟨Z625,Z1578,Z2684,Z4053⟩,⟨(R (R Z949 u67 67) u115 115),Z1842,Z2886,Z4132⟩,⟨(R Z1210 u72 72),Z2170,(R u64 Z3276 64),(R Z1210 u72 72)⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),(R (R Z1477 u89 89) u125 125),Z2418,Z3858⟩,⟨(R u71 Z714 71),Z1634,Z2736,Z4070⟩,⟨(R Z1027 u5 5),Z1890,(R u122 (R u121 Z2973 121) 122),Z4148⟩,⟨Z1312,Z2233,Z3337,Z1312⟩⟩,⟨⟨Z527,Z1510,Z2470,Z4017⟩,⟨Z781,(R u42 Z1695 42),Z2770,Z4087⟩,⟨(R u70 Z1089 70),(R u70 Z1950 70),(R u57 Z3112 57),Z4164⟩,⟨Z1376,Z2269,Z3517,Z1376⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1404,(R u42 Z2341 42),Z3656⟩,⟨Z578,Z1563,(R Z2567 u58 58),Z4040⟩,⟨Z882,Z1799,Z2836,Z4110⟩,⟨Z1158,Z2045,(R (R Z3263 u123 123) u125 125),Z1158⟩⟩,⟨⟨(R u65 Z396 65),Z1421,Z2385,Z3778⟩,⟨(R u6 Z650 6),Z1585,Z2690,(R (R Z4057 u51 51) u115 115)⟩,⟨Z967,Z1849,Z2897,Z4136⟩,⟨(R u57 Z1223 57),Z2214,(R u64 Z3280 64),(R u57 Z1223 57)⟩⟩,⟨⟨Z484,Z1481,Z2422,Z3863⟩,⟨(R u71 Z723 71),(R Z1638 u128 128),(R Z2750 u125 125),Z4074⟩,⟨Z1039,(R Z1901 u69 69),(R u122 (R u121 Z2979 121) 122),Z4152⟩,⟨Z1334,(R u42 Z2237 42),Z3352,Z1334⟩⟩,⟨⟨Z554,Z1517,(R Z2482 u128 128),Z4022⟩,⟨(R Z789 u72 72),(R u42 Z1707 42),Z2783,Z4092⟩,⟨(R u70 Z1099 70),(R u71 Z1988 71),(R u57 Z3122 57),(R u70 Z1099 70)⟩,⟨Z1381,(R Z2299 u41 41),Z3568,Z1381⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1408,Z2358,Z3710⟩,⟨Z599,Z1567,Z2658,Z4044⟩,⟨(R Z897 u66 66),Z1828,Z2847,Z4124⟩,⟨Z1193,Z2054,(R u64 Z3268 64),Z1193⟩⟩,⟨⟨Z421,Z1450,Z2409,Z3830⟩,⟨(R u70 Z668 70),Z1615,(R Z2694 u115 115),Z4061⟩,⟨Z990,Z1860,(R Z2906 u128 128),Z4140⟩,⟨(R u57 Z1231 57),(R Z2221 u123 123),(R u64 Z3284 64),(R u57 Z1231 57)⟩⟩,⟨⟨Z506,Z1487,Z2430,Z3875⟩,⟨(R u71 Z730 71),(R u1 Z1656 1),Z2754,Z4078⟩,⟨Z1048,(R u70 Z1935 70),(R (R Z3076 u58 58) u59 59),(R (R Z4156 u51 51) u115 115)⟩,⟨Z1354,Z2255,Z3375,Z1354⟩⟩,⟨⟨Z560,Z1522,(R Z2486 u128 128),(R (R Z4026 u51 51) u115 115)⟩,⟨(R u65 Z824 65),(R (R Z1741 u66 66) u106 106),Z2791,(R (R Z4096 u51 51) u115 115)⟩,⟨Z1105,(R u71 Z1997 71),(R Z3183 u58 58),Z1105⟩,⟨Z1385,Z2317,Z3574,Z1385⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1412,Z2369,Z3718⟩,⟨Z612,Z1572,Z2662,Z4048⟩,⟨Z926,Z1835,Z2856,Z4128⟩,⟨Z1200,(R u42 Z2132 42),(R u64 Z3272 64),Z1200⟩⟩,⟨⟨(R Z442 u2 2),Z1457,Z2413,Z3839⟩,⟨(R u70 Z676 70),Z1624,Z2700,Z4065⟩,⟨Z1001,Z1883,(R Z2910 u128 128),Z4144⟩,⟨(R Z1291 u58 58),(R u42 Z2225 42),Z3321,(R Z1291 u58 58)⟩⟩,⟨⟨(R Z521 u67 67),Z1500,Z2435,Z3882⟩,⟨Z772,(R u65 Z1673 65),Z2760,Z4083⟩,⟨(R u6 Z1067 6),(R u70 Z1944 70),(R (R Z3103 u123 123) u128 128),Z4160⟩,⟨(R (R Z1372 u89 89) u123 123),Z2259,Z3437,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z566,Z1533,(R u57 Z2497 57),Z4030⟩,⟨Z847,(R (R Z1745 u66 66) u106 106),Z2800,Z4100⟩,⟨(R u71 Z1144 71),(R u71 Z2003 71),(R (R Z3208 u125 125) u128 128),(R u71 Z1144 71)⟩,⟨Z1389,(R (R Z2327 u105 105) u125 125),Z3589,Z1389⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440934 ok2440934)
