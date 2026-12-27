import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2175752 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 62129856929839) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 3391851) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 139654620758136) (lf 35738356244535) (lf 35738356244535)) (lf 12617996333166656798742)) (node (node (lf 1433735) (lf 140754200363224) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 16107044869) (lf 102815948431523) (lf 102815948431523)) (lf 5033746499) (lf 122610379350227)) (node (node (lf 6715326495144419672198) (lf 3350935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751783081) (lf 15436226662) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147973) (lf 140202833862815)) (node (node (lf 14832345237) (lf 3522871) (lf 14832345237) (lf 14832345237)) (node (lf 66524279021593) (lf 116561118134336) (lf 66524279021593) (lf 66524279021593)) (lf 7449862223) (lf 1071984270166999206))) (node (node (node (lf 565253) (lf 132507192090831) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 3408249) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372719) (lf 66526426882133)) (node (node (lf 1543675923) (lf 1720445434923302974) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 12483354682) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 53332555817037)) (node (node (lf 88520954929301) (lf 3326221) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388643) (lf 119856968712216) (lf 12282388643) (lf 12282388643)) (lf 8560262142083443753096) (lf 70925010313297)) (node (node (lf 14966595743) (lf 3178821) (lf 14966595743) (lf 14966595743)) (node (lf 16711622825) (lf 128656283091016) (lf 16711622825) (lf 16711622825)) (lf 62128917192781) (lf 62129454227529))) (node (node (node (lf 79790579942186610048679940) (lf 8855513644349823500462) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347790445215167578120) (lf 1105925) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371810785588483047582) (lf 66526426767385)) (node (node (lf 10182981046450943836164) (lf 70927023808577) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228259887) (lf 15436144742) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 15101305037)) (node (node (lf 50031738707987) (lf 3424537) (lf 50031738707987) (lf 50031738707987)) (node (lf 101167016476820) (lf 11275108392) (lf 101167016476820) (lf 101167016476820)) (lf 129207314768067) (lf 9445746397716005191888)) (node (node (lf 87045020344130017658339344) (lf 3375445) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559987) (lf 126458199326806) (lf 105016045559987) (lf 105016045559987)) (lf 14295916739) (lf 136905372803241))) (node (node (node (lf 1679505) (lf 9445818464106941382832) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 13422362629) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421873) (lf 136904298930377)) (node (node (lf 30238650327059) (lf 17249018097) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040583343) (lf 12483436602) (lf 16040583343) (lf 16040583343)) (lf 127008023044291) (lf 69825364451415)) (node (node (lf 981886983952621714) (lf 3408169) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (lf 13758980293) (lf 1612349146718330950)) (node (node (lf 15235063971) (lf 3342685) (lf 15235063971) (lf 15235063971)) (node (lf 35738222026781) (lf 136354475212896) (lf 35738222026781) (lf 35738222026781)) (lf 117112149942421) (lf 130857656139946)))) (node (node (node (node (lf 1597573) (lf 69826572574799) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 3309935) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211759) (lf 119311441649815)) (node (node (lf 1695919) (lf 1153058409375531192) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 17046683653) (lf 129204361715875) (lf 129204361715875)) (lf 14161584323) (lf 121510733439131)) (node (node (lf 7896026205551422750854) (lf 3514795) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607917) (lf 16107315312) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906183) (lf 140202699612367)) (node (node (lf 2214846487) (lf 3506491) (lf 2214846487) (lf 2214846487)) (node (lf 12416639129) (lf 12885721152) (lf 12416639129) (lf 12416639129)) (lf 16040730831) (lf 1908841))) (node (node (node (lf 1613957) (lf 132507192058031) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 3506553) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117023) (lf 53332287348761)) (node (node (lf 12013707411) (lf 141304358887647) (lf 12013707411) (lf 12013707411)) (node (lf 368677) (lf 13422878792) (lf 368677) (lf 368677)) (lf 117111478853827) (lf 12839352759550854397980)) (node (node (lf 101715631349909) (lf 3260687) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685090995) (lf 128653061865496) (lf 12685090995) (lf 12685090995)) (lf 58829979607107) (lf 106390194929471084095471648)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184537) (lf 117661971955796) (lf 136902151184537) (lf 136902151184537)) (lf 114912858317001) (lf 57731139051561))) (node (node (node (lf 6198790635083801870468) (lf 1974385) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 1089553) (lf 97318121824421) (lf 97318121824421)) (lf 35738356162593) (lf 119311441764505)) (node (node (lf 14295408787) (lf 70926621089889) (lf 14295408787) (lf 14295408787)) (node (lf 7449468967) (lf 16107233392) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 8265136760400524181660)) (node (node (lf 120407194837147) (lf 3162395) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638441930775) (lf 136350717116456) (lf 34638441930775) (lf 34638441930775)) (lf 1053962173263995074) (lf 9445746396616225063072)) (node (node (lf 123708011454617) (lf 3359063) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399583387) (lf 139652339056726) (lf 103916399583387) (lf 103916399583387)) (lf 14430134419) (lf 1117024664621465768))) (node (node (node (lf 1417373) (lf 1728691) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 14362001413) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744817) (lf 8265118743802991411352)) (node (node (lf 84022336846697872777953286) (lf 17248952513) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688745) (lf 13422960712) (lf 62125695688745) (lf 62125695688745)) (lf 8486466157489772093574) (lf 69825364418639)) (node (node (lf 4093911069) (lf 3522857) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552431766) (lf 109963645616186) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 1612349146650951718)) (node (node (lf 12013887651) (lf 3375457) (lf 12013887651) (lf 12013887651)) (node (lf 12685107373) (lf 16107044964) (lf 12685107373) (lf 12685107373)) (lf 121510330671253) (lf 7584178277)))) (node (node (node (node (lf 1335443) (lf 69826438324303) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 3441009) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956063) (lf 999917878962176198)) (node (node (lf 270353) (lf 17181671612) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 1187975) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235342531) (lf 120410684874907)) (node (node (lf 48932092846103) (lf 3211529) (lf 48932092846103) (lf 48932092846103)) (node (lf 8855301943827497320592) (lf 17046839422) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906181) (lf 9371954918371161194702)) (node (node (lf 4228112411) (lf 3375425) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184567) (lf 136352327729216) (lf 136902151184567) (lf 136902151184567)) (lf 14966972615) (lf 57731273498665))) (node (node (node (lf 319495) (lf 131407411994831) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 3416479) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551866543) (lf 53332287332425)) (node (node (lf 14161207443) (lf 140754603065566) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 14362402902) (lf 12684992683) (lf 12684992683)) (lf 918844288368394372) (lf 121510733455565)) (node (node (lf 7969822190145161576584) (lf 3227925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685041813) (lf 100066832859176) (lf 12685041813) (lf 12685041813)) (lf 120410416455883) (lf 141302345490653)) (node (node (lf 1318945) (lf 3457353) (lf 1318945) (lf 1318945)) (node (lf 34638710399003) (lf 126458065109076) (lf 34638710399003) (lf 34638710399003)) (lf 132506252353737) (lf 66527500509225))) (node (node (node (lf 368657) (lf 7584161841) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 11274616837) (lf 128105521160359) (lf 128105521160359)) (lf 35737953509409) (lf 119311441666201)) (node (node (lf 14295474325) (lf 17249067257) (lf 14295474325) (lf 14295474325)) (node (lf 11879702695) (lf 17046757502) (lf 11879702695) (lf 11879702695)) (lf 113812943986883) (lf 69825498701915)) (node (node (lf 102815008776339) (lf 3522847) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396149973103861782) (lf 109963377180726) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 6241755211) (lf 15772442819)) (node (node (lf 8265006124671490523280) (lf 3490135) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 102816351084699) (lf 128657491050586) (lf 102816351084699) (lf 102816351084699)) (lf 1744981) (lf 1925227))) (node (node (node (lf 253969) (lf 827477) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 15033171973) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545776) (lf 52233044189259)) (node (node (lf 118207768879251) (lf 141303956119745) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446953) (lf 14362484822) (lf 62126769446953) (lf 62126769446953)) (lf 57729796874311) (lf 123710025195735)) (node (node (lf 10805813403) (lf 3522863) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558553) (lf 123157785346106) (lf 35737953558553) (lf 35737953558553)) (lf 5436465223) (lf 131407277777095)) (node (node (lf 24741763391523) (lf 3490145) (lf 24741763391523) (lf 24741763391523)) (node (lf 12685107357) (lf 131956831289446) (lf 12685107357) (lf 12685107357)) (lf 990909030104334484) (lf 7181475885)))) (node (node (node (node (lf 1089541) (lf 110620845065368920025317422) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 3539313) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672799) (lf 999917328870719638)) (node (node (lf 1319057) (lf 2089087) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 11275395112) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 990912328639266970)) (node (node (lf 84628054252200188107210772) (lf 3195149) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1532083) (lf 105563317338136) (lf 1532083) (lf 1532083)) (lf 7969930299079227113608) (lf 9371954918370892693662)) (node (node (lf 86441664369572614550798358) (lf 3506497) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526441) (lf 119860189937736) (lf 12953526441) (lf 12953526441)) (lf 1712209) (lf 66527500755017))) (node (node (node (lf 1368199) (lf 140203773452495) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 3441023) (lf 26940786663433) (lf 26940786663433)) (lf 7084410014100092207262) (lf 66526426865689)) (node (node (lf 1220629) (lf 140203706269886) (lf 1220629) (lf 1220629)) (node (lf 846773498580123812) (lf 15033491552) (lf 846773498580123812) (lf 846773498580123812)) (lf 1630279) (lf 14832853149)) (node (node (lf 50029725442067) (lf 3277079) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416491669) (lf 116559507521576) (lf 12416491669) (lf 12416491669)) (lf 129207314784459) (lf 141302345490593)) (node (node (lf 35736342732825) (lf 3342667) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414164371881811994) (lf 139652204838996) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8855446076609906933904) (lf 136904835915977))) (node (node (node (lf 630829) (lf 141303419314385) (lf 630829) (lf 630829)) (node (lf 128104447385737) (lf 12482723845) (lf 128104447385737) (lf 128104447385737)) (lf 96718788228421268288176160) (lf 123709622493337)) (node (node (lf 47830433718291) (lf 141304358969585) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 11275477032) (lf 12819226795) (lf 12819226795)) (lf 127007486189767) (lf 53332690001951)) (node (node (lf 837756402579759250) (lf 3522851) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091751) (lf 123157516910646) (lf 105015777091751) (lf 105015777091751)) (lf 663629) (lf 827429)) (node (node (lf 2886000675) (lf 3440987) (lf 2886000675) (lf 2886000675)) (node (lf 846779546229620890) (lf 15033204832) (lf 846779546229620890) (lf 846779546229620890)) (lf 119311307530437) (lf 131407411962059))) (node (node (node (lf 1302673) (lf 141303956185305) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 15435874309) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602263833815416992) (lf 1558297154291458122)) (node (node (lf 100615985488019) (lf 3195139) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494649641645356941328) (lf 15033573472) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 99135754527523827993837576) (lf 123710025162959)) (node (node (lf 10805813397) (lf 3408183) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136281) (lf 131953878499386) (lf 66524279136281) (lf 66524279136281)) (lf 6375989323) (lf 131407143526567)) (node (node (lf 11342749859) (lf 3424615) (lf 11342749859) (lf 11342749859)) (node (lf 12953559197) (lf 136355146301546) (lf 12953559197) (lf 12953559197)) (lf 1540282755513507910) (lf 1639371843725525036))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69826572574823) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 3309933) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 1540282755446259734)) (node (node (lf 1695879) (lf 140754200363192) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 16107217008) (lf 129204227498147) (lf 129204227498147)) (lf 1450199766641705027) (lf 122610379350219)) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 15704342545) (lf 132503030849705) (lf 132503030849705)) (lf 110514274869385) (lf 122610245099727)) (node (node (lf 14832607389) (lf 3178809) (lf 14832607389) (lf 14832607389)) (node (lf 11511308765289750265880) (lf 117660629778496) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14027448523) (lf 1044962122311188646))) (node (node (node (lf 1122437) (lf 132507192090799) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 3424633) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372703) (lf 48934106603545)) (node (node (lf 1812127763) (lf 14093889002892771967038) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 12885426183) (lf 4094042157) (lf 4094042157)) (lf 55531042054213) (lf 53332555816989)) (node (node (lf 101715094462613) (lf 3162383) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388627) (lf 123155503644696) (lf 12282388627) (lf 12282388627)) (lf 1663051) (lf 70925010214945)) (node (node (lf 10671579287) (lf 3342661) (lf 10671579287) (lf 10671579287)) (node (lf 16711622809) (lf 131954818023496) (lf 16711622809) (lf 16711622809)) (lf 62128917192777) (lf 62129454227497))) (node (node (node (lf 79791760533807327459983364) (lf 9372026984762365821102) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826474012186542088) (lf 1089543) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371806279240076607646) (lf 123709622509781)) (node (node (lf 10268876947) (lf 70927023743073) (lf 10268876947) (lf 10268876947)) (node (lf 7449485359) (lf 15704342535) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 15101304989)) (node (node (lf 10404224882845128286226) (lf 3473689) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366039732372) (lf 126455112319016) (lf 103366039732372) (lf 103366039732372)) (lf 981897982156300482) (lf 8302034753247350751392)) (node (node (lf 106113677910169) (lf 3391829) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559963) (lf 128657222615126) (lf 105016045559963) (lf 105016045559963)) (lf 14295916691) (lf 132506789159081))) (node (node (node (lf 1286277) (lf 1153054011328954544) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 13422862408) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 123709622395033)) (node (node (lf 47830836371475) (lf 17249018081) (lf 47830836371475) (lf 47830836371475)) (node (lf 8781505959783715651750) (lf 12885426193) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023109831) (lf 52232909938719)) (node (node (lf 2214830107) (lf 3424553) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552530086) (lf 136351656640566) (lf 855785096552530086) (lf 855785096552530086)) (lf 14832738507) (lf 1612349146718330918)) (node (node (lf 11476983971) (lf 3277151) (lf 11476983971) (lf 11476983971)) (node (lf 1423171021246398492) (lf 139653010145376) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 121510599237829) (lf 130857655943338)))) (node (node (node (node (lf 1204359) (lf 69826572574767) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 3342703) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211743) (lf 122609976631447)) (node (node (lf 927837191354318982) (lf 17248788669) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 17046741118) (lf 129205167055019) (lf 129205167055019)) (lf 15235326147) (lf 121510733373595)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 16643981329) (lf 132504104607913) (lf 132504104607913)) (lf 119310502125705) (lf 140202699612319)) (node (node (lf 4228128799) (lf 3522875) (lf 4228128799) (lf 4228128799)) (node (lf 16711622839) (lf 126456722931776) (lf 16711622839) (lf 16711622839)) (lf 13893198023) (lf 62129454243941))) (node (node (node (lf 1105927) (lf 140203907735759) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 3539321) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309487) (lf 66526426882121)) (node (node (lf 14161191059) (lf 141304358887615) (lf 14161191059) (lf 14161191059)) (node (lf 499757) (lf 14227767303) (lf 499757) (lf 499757)) (lf 117111747289283) (lf 123709890978005)) (node (node (lf 6789122479188201341064) (lf 3293455) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416606373) (lf 131951596797976) (lf 12416606373) (lf 12416606373)) (lf 12175256455500821782594) (lf 106390194929471083827036192)) (node (node (lf 14966579351) (lf 3375433) (lf 14966579351) (lf 14966579351)) (node (lf 136901614182553) (lf 119860995244116) (lf 136901614182553) (lf 136901614182553)) (lf 132505178595529) (lf 66528037642313))) (node (node (node (lf 7379382255801213173892) (lf 8657969263) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 1187973) (lf 92919941079177) (lf 92919941079177)) (lf 35738222010401) (lf 123709622509769)) (node (node (lf 10537345173) (lf 70926621089857) (lf 10537345173) (lf 10537345173)) (node (lf 7449600047) (lf 16643981319) (lf 7449600047) (lf 7449600047)) (lf 98530627489893313900199942) (lf 1826911)) (node (node (lf 102814874558611) (lf 3195163) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772698647) (lf 139649252048936) (lf 31339772698647) (lf 31339772698647)) (lf 1053962173398212802) (lf 15772475619)) (node (node (lf 7084274890716363292816) (lf 3408215) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911276715) (lf 123159932829786) (lf 105015911276715) (lf 105015911276715)) (lf 14698569923) (lf 1080992019110232232))) (node (node (node (lf 1679517) (lf 15168323762) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 14362386518) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 9150593986187843141784)) (node (node (lf 84023517546408279781031942) (lf 17248821441) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446959) (lf 14227767313) (lf 62126769446959) (lf 62126769446959)) (lf 8486466157489704943750) (lf 69825364418591)) (node (node (lf 6241394717) (lf 3195179) (lf 6241394717) (lf 6241394717)) (node (lf 855784546461073558) (lf 116560715481146) (lf 855784546461073558) (lf 855784546461073558)) (lf 990906280989769924) (lf 131407277777123)) (node (node (lf 15235113123) (lf 3408225) (lf 15235113123) (lf 15235113123)) (node (lf 12685107357) (lf 16643981412) (lf 12685107357) (lf 12685107357)) (lf 990910679573217476) (lf 7584178253)))) (node (node (node (node (lf 1597587) (lf 69826438324271) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 3457393) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705591) (lf 999917878962176150)) (node (node (lf 401425) (lf 17181671612) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 10200743943) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14161633475) (lf 999920078253867210)) (node (node (lf 48930482233353) (lf 3227913) (lf 48930482233353) (lf 48930482233353)) (node (lf 8855301943827497287824) (lf 92369177608216) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595131529) (lf 8265145767599913156766)) (node (node (lf 4228112407) (lf 3408193) (lf 4228112407) (lf 4228112407)) (node (lf 101717107875993) (lf 139650862661696) (lf 101717107875993) (lf 101717107875993)) (lf 16040714439) (lf 66528037642343))) (node (node (node (lf 581639) (lf 131407411994799) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 3359103) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866527) (lf 66526963769429)) (node (node (lf 12013756563) (lf 140754603065534) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 14630469639) (lf 11879686309) (lf 11879686309)) (lf 954873085387358340) (lf 14832853205)) (node (node (lf 7969822190145161560200) (lf 3277077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12013838485) (lf 102265856147496) (lf 12013838485) (lf 12013838485)) (lf 129206509478091) (lf 123710025179345)) (node (node (lf 35736342749209) (lf 3490121) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064422427) (lf 128657088397396) (lf 33539064422427) (lf 33539064422427)) (lf 8265082710607389065360) (lf 136905372803303))) (node (node (node (lf 630801) (lf 7583965233) (lf 630801) (lf 630801)) (node (lf 128104447402121) (lf 11275378728) (lf 128104447402121) (lf 128104447402121)) (lf 96716463925156082222497824) (lf 136903762043033)) (node (node (lf 7822122132367603810436) (lf 17249067249) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 10200743953) (lf 12819243183) (lf 12819243183)) (lf 118210990497987) (lf 53332690034719)) (node (node (lf 120407194820755) (lf 3211553) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396146674501730326) (lf 116560447045686) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 630859) (lf 15772442787)) (node (node (lf 1335331) (lf 3539287) (lf 1335331) (lf 1335331)) (node (lf 855787295844221098) (lf 131956025983066) (lf 855787295844221098) (lf 855787295844221098)) (lf 51132995510293) (lf 7449960523))) (node (node (node (lf 385041) (lf 204517216649300) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 15033475168) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545760) (lf 52233044189211)) (node (node (lf 100615985504407) (lf 9482770504547611443392) (lf 100615985504407) (lf 100615985504407)) (node (lf 91880723694654925561987088) (lf 14630469649) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 44535120453641) (lf 123710025195727)) (node (node (lf 10537361557) (lf 3178801) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023607) (lf 12483067962) (lf 66524816023607) (lf 66524816023607)) (lf 6376005711) (lf 131407277777063)) (node (node (lf 55528088969251) (lf 3514795) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953559197) (lf 136354877866086) (lf 12953559197) (lf 12953559197)) (lf 990910679573102740) (lf 7584129101)))) (node (node (node (node (lf 73733) (lf 110621361574202983892762670) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 3228021) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405495) (lf 1777753)) (node (node (lf 1450129) (lf 69826438225983) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 12214255623) (lf 3288703019) (lf 3288703019)) (lf 46734143692867) (lf 999919527894007962)) (node (node (lf 84628054252196339615170568) (lf 3244301) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (lf 8560226109437932765320) (lf 1843297)) (node (node (lf 10805829787) (lf 3522881) (lf 10805829787) (lf 10805829787)) (node (lf 12953526425) (lf 123158724870216) (lf 12953526425) (lf 12953526425)) (lf 53331750412361) (lf 66527500754985))) (node (node (node (lf 1630343) (lf 140203773452463) (lf 1630343) (lf 1630343)) (node (lf 31338833174537) (lf 3473791) (lf 31338833174537) (lf 31338833174537)) (lf 9371810785588751548590) (lf 66526963769417)) (node (node (lf 46730922074131) (lf 2105473) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 819207) (lf 1433647) (lf 1433647)) (lf 43435608825923) (lf 123709890928845)) (node (node (lf 50031738724379) (lf 3326231) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684927125) (lf 117659019165736) (lf 12684927125) (lf 12684927125)) (lf 120410416439491) (lf 123709890961569)) (node (node (lf 53328528777241) (lf 3178833) (lf 53328528777241) (lf 53328528777241)) (node (lf 11584834534455803985946) (lf 119861129461846) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609772716176) (lf 136904835915945))) (node (node (node (lf 9887797121271134814212) (lf 141303419117745) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222793) (lf 12483338298) (lf 101716705222793) (lf 101716705222793)) (lf 96718788228421268019740704) (lf 136903762026697)) (node (node (lf 30238650343447) (lf 141304358969569) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 12214255633) (lf 16040452267) (lf 16040452267)) (lf 127008023060679) (lf 69825498701903)) (node (node (lf 981871590655615122) (lf 3227943) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091735) (lf 12214632502) (lf 105015777091735) (lf 105015777091735)) (lf 630853) (lf 6778560549)) (node (node (lf 1306066984232058915) (lf 3490139) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 855786745484361882) (lf 126458870415456) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311307530389) (lf 131407411962027))) (node (node (node (lf 1433745) (lf 141303956185273) (lf 1433745) (lf 1433745)) (node (lf 96218878664867) (lf 15436128358) (lf 96218878664867) (lf 96218878664867)) (lf 1597507) (lf 1558297154291458074)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 819217) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877768) (lf 140202833862871)) (node (node (lf 12684894365) (lf 3424567) (lf 12684894365) (lf 12684894365)) (node (lf 35737953443865) (lf 136351925076026) (lf 35737953443865) (lf 35737953443865)) (lf 7449731147) (lf 127008828350631)) (node (node (lf 11611185315) (lf 3457383) (lf 11611185315) (lf 11611185315)) (node (lf 1548461) (lf 139653681234026) (lf 1548461) (lf 1548461)) (lf 12617996333166656798742) (lf 1957999))))) (node (node (node (node (node (lf 1204357) (lf 62129856897103) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 3342701) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244511) (lf 122610110881991)) (node (node (lf 1433759) (lf 140754200232120) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 16643981317) (lf 129205167038635) (lf 129205167038635)) (lf 13356277955) (lf 122610379350171)) (node (node (lf 7896026202252887867526) (lf 3449251) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106114751766697) (lf 15704662122) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013063) (lf 140202699612375)) (node (node (lf 1302559) (lf 3391803) (lf 1302559) (lf 1302559)) (node (lf 12953526455) (lf 119859653066816) (lf 12953526455) (lf 12953526455)) (lf 14027448519) (lf 1071984270166769830))) (node (node (node (lf 1220741) (lf 140203907735783) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 3449251) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117047) (lf 53332287348809)) (node (node (lf 10134659219) (lf 14093889002892771967038) (lf 10134659219) (lf 10134659219)) (node (lf 401453) (lf 12886007872) (lf 401453) (lf 401453)) (lf 97926681115943859833552900) (lf 53332555767885)) (node (node (lf 119307280507029) (lf 3211535) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824099) (lf 10201366552) (lf 12550824099) (lf 12550824099)) (lf 58829979623499) (lf 106390194929471084095537232)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (node (lf 106115288604825) (lf 136352864600136) (lf 106115288604825) (lf 106115288604825)) (lf 101553901283135817486237712) (lf 66527500738633))) (node (node (node (lf 79791760605864921497911300) (lf 9372026984762097385646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582280) (lf 1106053) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1581121) (lf 119311441764553)) (node (node (lf 117108257235091) (lf 70927023743041) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 15704580202) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 14832804045)) (node (node (lf 10404368998033204142098) (lf 3490073) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366442385556) (lf 128654135607336) (lf 103366442385556) (lf 103366442385556)) (lf 1053955576194228418) (lf 9445746397716005191840)) (node (node (lf 123705863954585) (lf 3424597) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399648939) (lf 131955757547606) (lf 103916399648939) (lf 103916399648939)) (lf 14698602707) (lf 136904835670185))) (node (node (node (lf 1417349) (lf 1859795) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 14227767301) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389089) (lf 136904298930329)) (node (node (lf 47832446984211) (lf 17249018049) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 12886089792) (lf 1450033) (lf 1450033)) (lf 7896134315035445444742) (lf 69825364451407)) (node (node (lf 4093878299) (lf 3457321) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552530070) (lf 139650191573046) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027432133) (lf 1612345848116068390)) (node (node (lf 12013854883) (lf 3318163) (lf 12013854883) (lf 12013854883)) (node (lf 12953559227) (lf 15435874404) (lf 12953559227) (lf 12953559227)) (lf 121510599237781) (lf 129207784521898)))) (node (node (node (node (lf 1335431) (lf 69826438324327) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 3375473) (lf 30239724199971) (lf 30239724199971)) (lf 69823350956087) (lf 118211661586583)) (node (node (lf 1187857) (lf 2097372) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 1187847) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 122610245066907)) (node (node (lf 31338296188951) (lf 3383707) (lf 31338296188951) (lf 31338296188951)) (node (lf 7084346957107568115856) (lf 16644186232) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595147913) (lf 140202699579599)) (node (node (lf 6375612447) (lf 3277117) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719529) (lf 128655746220096) (lf 106115288719529) (lf 106115288719529)) (lf 14966972619) (lf 66527500755045))) (node (node (node (lf 73735) (lf 140203907735727) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 3187075) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309471) (lf 48934106505241)) (node (node (lf 10403111059) (lf 141304358756543) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 14228185172) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 123709890977997)) (node (node (lf 7969714099905612644488) (lf 3326223) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416606357) (lf 136349643374616) (lf 12416606357) (lf 12416606357)) (lf 12175328513094859710530) (lf 106390194929469984315408416)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (node (lf 9150449853405433495704) (lf 123159530176596) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 123709085556937) (lf 66528037642281))) (node (node (node (lf 7379454313395251101828) (lf 7584210993) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 10200743941) (lf 128104447402149) (lf 128104447402149)) (lf 70922862567481) (lf 136904298930391)) (node (node (lf 117108525703317) (lf 70926620958785) (lf 117108525703317) (lf 117108525703317)) (node (lf 91277957943850287122169894) (lf 16644104312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 98531217785703672605851654) (lf 53332690034775)) (node (node (lf 120407060603027) (lf 3244315) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 102266795671606) (lf 34638307581975) (lf 34638307581975)) (lf 1679437) (lf 15504007363)) (node (node (lf 8264866511433774596240) (lf 3424599) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105015911276699) (lf 14630551642) (lf 105015911276699) (lf 105015911276699)) (lf 14698569875) (lf 1117020816129196200))) (node (node (node (lf 1679533) (lf 991333) (lf 1679533) (lf 1679533)) (node (lf 32438613270563) (lf 14630469637) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728417) (lf 9150593986187708924056)) (node (node (lf 87421443301523) (lf 141303956250849) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 14228267092) (lf 35737416605737) (lf 35737416605737)) (lf 1646665) (lf 105784551419033653416149022)) (node (node (lf 4093878293) (lf 3260715) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 128108608643271)) (node (node (lf 8338730055520019054755) (lf 3440993) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1548475) (lf 17046683748) (lf 1548475) (lf 1548475)) (lf 990910679573217428) (lf 7584178221)))) (node (node (node (node (lf 1597603) (lf 69826438291535) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 3482023) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705583) (lf 972895731106496662)) (node (node (lf 663569) (lf 1802428) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 10201653272) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235375299) (lf 999920078253867162)) (node (node (lf 84626873552489231146975240) (lf 3326217) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8855301943827363070096) (lf 100065759117336) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107668971721) (lf 9371954918371161194654)) (node (node (lf 6375596055) (lf 3440961) (lf 6375596055) (lf 6375596055)) (node (lf 136901614297257) (lf 116561655005256) (lf 136901614297257) (lf 136901614297257)) (lf 16040845519) (lf 62129454243913))) (node (node (node (lf 1122439) (lf 140203773485263) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 3383707) (lf 1384489) (lf 1384489)) (lf 140200551833775) (lf 53332287332377)) (node (node (lf 14161240211) (lf 140754602934462) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 14630838362) (lf 12685025453) (lf 12685025453)) (lf 954875284410613892) (lf 121510733455517)) (node (node (lf 1269787) (lf 3162391) (lf 1269787) (lf 1269787)) (node (lf 12685090981) (lf 105564391079976) (lf 12685090981) (lf 12685090981)) (lf 120410282221763) (lf 141302345490649)) (node (node (lf 53328528793625) (lf 3539273) (lf 53328528793625) (lf 53328528793625)) (node (lf 11584834534455803985946) (lf 131955623329876) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855378520966094717072) (lf 132506789404873))) (node (node (node (lf 630789) (lf 111225898279995991730552880) (lf 630789) (lf 630789)) (node (lf 128104984289445) (lf 12214255621) (lf 128104984289445) (lf 128104984289445)) (lf 96718788228421268288241712) (lf 123709622493385)) (node (node (lf 1237015) (lf 17249067233) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 10201735192) (lf 16040468655) (lf 16040468655)) (lf 127007083520195) (lf 53332690001999)) (node (node (lf 120409073901723) (lf 3277089) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835849238) (lf 117659958689846) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448837) (lf 1053968771877191842)) (node (node (lf 2617548835) (lf 3359067) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844221082) (lf 136354072559706) (lf 855787295844221082) (lf 855787295844221082)) (lf 12544200349672429617172) (lf 7181262891))) (node (node (node (lf 647185) (lf 2039929) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 819205) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595480224) (lf 51133398212635)) (node (node (lf 118208171548823) (lf 3162371) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494582086001678942224) (lf 14630920282) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135754527527676485877828) (lf 140202833862875)) (node (node (lf 12684861595) (lf 3309873) (lf 12684861595) (lf 12684861595)) (node (lf 31339772715033) (lf 126456320278586) (lf 31339772715033) (lf 31339772715033)) (lf 7449747535) (lf 128108608413863)) (node (node (lf 55528357437477) (lf 3539297) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581245) (lf 139653412798566) (lf 1581245) (lf 1581245)) (lf 1761367) (lf 7584129069)))) (node (node (node (node (lf 172037) (lf 132507192090855) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 3252619) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405471) (lf 53332287348821)) (node (node (lf 1712273) (lf 1720445434923434078) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 12214919222) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 1810525)) (node (node (lf 84628054252200188107210760) (lf 3260685) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1466515) (lf 116558433779736) (lf 1466515) (lf 1466515)) (lf 8560262138234951729288) (lf 53332689952801)) (node (node (lf 10805829783) (lf 3547567) (lf 10805829783) (lf 10805829783)) (node (lf 16711688377) (lf 13422592072) (lf 16711688377) (lf 16711688377)) (lf 62128917192783) (lf 57731273269289))) (node (node (node (lf 1122313) (lf 9372026984762366017742) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 3506559) (lf 57727649128457) (lf 57727649128457)) (lf 9371810785588751548574) (lf 53332287234073)) (node (node (lf 46731190542357) (lf 70927023808625) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 1106020) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 15101305045)) (node (node (lf 50029859659795) (lf 3375385) (lf 50029859659795) (lf 50029859659795)) (node (lf 103366442500260) (lf 119858042454056) (lf 103366442500260) (lf 103366442500260)) (lf 129206509461699) (lf 141302345474209)) (node (node (lf 53330676293661) (lf 3211601) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414163272302936090) (lf 123159664394326) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14430150867) (lf 128108608430249))) (node (node (node (lf 1286289) (lf 1085498367650955440) (lf 1286289) (lf 1286289)) (node (lf 128105521225897) (lf 12885426181) (lf 128105521225897) (lf 128105521225897)) (lf 96718788228420168508112928) (lf 119311307448473)) (node (node (lf 47830836387863) (lf 141304358969537) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 12215001142) (lf 12819226791) (lf 12819226791)) (lf 118211393151171) (lf 69825498701855)) (node (node (lf 981886983952629915) (lf 3309863) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (lf 761933) (lf 1892455)) (node (node (lf 11208532131) (lf 3178845) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 128657893703776) (lf 1548349) (lf 1548349)) (lf 121510330785989) (lf 129207851638955))) (node (node (node (lf 1695889) (lf 141303956054201) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 15704342533) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 12765570287955624935450)) (node (node (lf 118209782145171) (lf 3227907) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783085) (lf 1187940) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527527676485861384) (lf 123710025162911)) (node (node (lf 14832378013) (lf 3473719) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023593) (lf 139650460008506) (lf 66524816023593) (lf 66524816023593)) (lf 6375989319) (lf 131407143297191)) (node (node (lf 11611218085) (lf 3506535) (lf 11611218085) (lf 11611218085)) (node (lf 1548445) (lf 136355548954736) (lf 1548445) (lf 1548445)) (lf 1540282755513507862) (lf 62129856929895))))) (node (node (node (node (node (lf 1335429) (lf 62129856897071) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 3285391) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 122610110881943)) (node (node (lf 1695903) (lf 136904768684216) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 16644087928) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 121510733439179)) (node (node (lf 7896026205551489900678) (lf 3482023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833321) (lf 16107044881) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035271) (lf 122610245099679)) (node (node (lf 2214846491) (lf 3440955) (lf 2214846491) (lf 2214846491)) (node (lf 12416639145) (lf 123158187999296) (lf 12416639145) (lf 12416639145)) (lf 14966989007) (lf 1071983720075411622))) (node (node (node (lf 1351813) (lf 132507192058063) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 3473785) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117039) (lf 66526963769431)) (node (node (lf 10403094675) (lf 1720444884026638398) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 13422362631) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 53332555767837)) (node (node (lf 119309428007063) (lf 3244303) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824083) (lf 126454038577176) (lf 12550824083) (lf 12550824083)) (lf 58829979639883) (lf 106390194929471084095537184)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184553) (lf 139651399532616) (lf 136902151184553) (lf 136902151184553)) (lf 101553901350691461298487312) (lf 66527500738601))) (node (node (node (lf 110512261243017) (lf 9372022478413690945710) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 1187845) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356228129) (lf 136903762043093)) (node (node (lf 10537312403) (lf 70927023611969) (lf 10537312403) (lf 10537312403)) (node (lf 4228243495) (lf 16107044871) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 14832803997)) (node (node (lf 102815008792731) (lf 3522841) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 131952670539816) (lf 1499191) (lf 1499191)) (lf 1053962173398221003) (lf 9445746397715736690848)) (node (node (lf 106113677893785) (lf 3473749) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399648923) (lf 136353804124246) (lf 103916399648923) (lf 103916399648923)) (lf 14430134467) (lf 1117024664621465800))) (node (node (node (lf 1679493) (lf 1859763) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 14228168788) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744825) (lf 136903761928345)) (node (node (lf 47832447049751) (lf 17248952545) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622121) (lf 13422362641) (lf 35737416622121) (lf 35737416622121)) (lf 8486430125394151096454) (lf 69825364451359)) (node (node (lf 6241361947) (lf 3506473) (lf 6241361947) (lf 6241361947)) (node (lf 828762948696850582) (lf 105565599039546) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 15235080355) (lf 3342687) (lf 15235080355) (lf 15235080355)) (node (lf 12953559227) (lf 15704342628) (lf 12953559227) (lf 12953559227)) (lf 119311307415701) (lf 1071985919098699946)))) (node (node (node (node (lf 1597575) (lf 61030076833871) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 3408241) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956079) (lf 122609976533143)) (node (node (lf 139273) (lf 2097340) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 1105937) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161600707) (lf 122610245001371)) (node (node (lf 48930482233367) (lf 3178761) (lf 48930482233367) (lf 48930482233367)) (node (lf 8855234388183685070992) (lf 17046683665) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035269) (lf 140202699579551)) (node (node (lf 2080595991) (lf 3350935) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719513) (lf 131954281152576) (lf 106115288719513) (lf 106115288719513)) (lf 16040714443) (lf 57731273498697))) (node (node (node (lf 188423) (lf 140203773485287) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 3219847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866551) (lf 66526426882073)) (node (node (lf 12013723795) (lf 140203773386943) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 14362001415) (lf 11611234469) (lf 11611234469)) (lf 7822338331541218279556) (lf 15101305051)) (node (node (lf 7969822186296669536392) (lf 3178773) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685041829) (lf 139648178307096) (lf 12685041829) (lf 12685041829)) (lf 12175328519692063694914) (lf 123710025212121)) (node (node (lf 8191210140627843104918) (lf 3424585) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 14227898452) (lf 1531963) (lf 1531963)) (lf 132505178579145) (lf 62129453998121))) (node (node (node (lf 237585) (lf 62129856913489) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 10201636888) (lf 128104984289447) (lf 128104984289447)) (lf 35738221944865) (lf 136903762043081)) (node (node (lf 14295441557) (lf 70926084087873) (lf 14295441557) (lf 14295441557)) (node (lf 11879702699) (lf 17046683655) (lf 11879702699) (lf 11879702699)) (lf 98531217821735768159698950) (lf 53332690034767)) (node (node (lf 120409073885339) (lf 3277083) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149973103861798) (lf 105565330604086) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 5436448843) (lf 15504007331)) (node (node (lf 8265006124671624773776) (lf 3473751) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911211163) (lf 126458467762266) (lf 105015911211163) (lf 105015911211163)) (lf 8043744303020015894674) (lf 1117024664621220008))) (node (node (node (lf 918828892453732484) (lf 991317) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58826892337187) (lf 14630821978) (lf 58826892337187) (lf 58826892337187)) (lf 7121298999747529801888) (lf 1794139)) (node (node (lf 100615582834835) (lf 141303956250817) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446957) (lf 14362001425) (lf 62126769446957) (lf 62126769446957)) (lf 48933703852103) (lf 105785658223678075989245982)) (node (node (lf 6241361941) (lf 3309867) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558569) (lf 119859250413626) (lf 35737953558569) (lf 35737953558569)) (lf 5436465227) (lf 128108608643239)) (node (node (lf 1351717) (lf 3473761) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 128658296356966) (lf 12685107373) (lf 12685107373)) (lf 972894631594852500) (lf 7181475917)))) (node (node (node (node (lf 873787397950718084) (lf 69826438291503) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 3506545) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705567) (lf 999917878962077846)) (node (node (lf 1187977) (lf 17181671612) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 11274616839) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8338874188302428700867) (lf 999920078253801626)) (node (node (lf 84628054144109948558278664) (lf 3178765) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1499315) (lf 102264782405656) (lf 1499315) (lf 1499315)) (lf 8560262142083443769540) (lf 9371954918371161129118)) (node (node (lf 6375858207) (lf 3473729) (lf 6375858207) (lf 6375858207)) (node (lf 136901614297241) (lf 117661166649416) (lf 136901614297241) (lf 136901614297241)) (lf 8781650092566125297862) (lf 62129454243881))) (node (node (node (lf 1237127) (lf 140203773485231) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 3408255) (lf 26940786663461) (lf 26940786663461)) (lf 140200551833759) (lf 48933972287513)) (node (node (lf 7748434236364146507923) (lf 1153061708313116862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 15033171975) (lf 12684992677) (lf 12684992677)) (lf 954875284611965060) (lf 14832853197)) (node (node (lf 50029859676187) (lf 3227927) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685090965) (lf 109962437656616) (lf 12685090965) (lf 12685090965)) (lf 129206375243971) (lf 141302345490641)) (node (node (lf 53330676293663) (lf 3195211) (lf 53330676293663) (lf 53330676293663)) (node (lf 1414164371881812010) (lf 136353669906516) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8855446076609906966672) (lf 132506789404841))) (node (node (node (lf 368669) (lf 141303419363561) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 12214902838) (lf 128105521160357) (lf 128105521160357)) (lf 96718788228421268288241696) (lf 136904298930389)) (node (node (lf 30238247673875) (lf 17249067201) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 11274616849) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 69825498701911)) (node (node (lf 120409073868947) (lf 3457315) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957927) (lf 119858981978166) (lf 101717107957927) (lf 101717107957927)) (lf 6241787981) (lf 860261)) (node (node (lf 2885984291) (lf 3391835) (lf 2885984291) (lf 2885984291)) (node (lf 855787295844155546) (lf 139652607492186) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237843) (lf 1630363545428901930))) (node (node (node (lf 9961593105864873607174) (lf 13872528070709319761976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 1089636) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933327044768) (lf 52232909840411)) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494649641645491191824) (lf 15033171985) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135164195684672269221896) (lf 123710025195679)) (node (node (lf 14832345243) (lf 3359031) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136297) (lf 128655343566906) (lf 66524279136297) (lf 66524279136297)) (lf 5302214727) (lf 131407143526599)) (node (node (lf 95119098552483) (lf 3359079) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953559213) (lf 131957099724906) (lf 12953559213) (lf 12953559213)) (lf 52232775720983) (lf 1639368545190641708)))) (node (node (node (node (lf 303109) (lf 140203907735787) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 3375481) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117051) (lf 48934106603593)) (node (node (lf 1204243) (lf 1720445434923434046) (lf 1204243) (lf 1204243)) (node (lf 368683) (lf 12482723847) (lf 368683) (lf 368683)) (lf 46734412161093) (lf 53332555817045)) (node (node (lf 84628054252200188107194376) (lf 3293453) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12550856883) (lf 117657945423896) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443769480) (lf 53332555800657)) (node (node (lf 12819112095) (lf 3424579) (lf 12819112095) (lf 12819112095)) (node (lf 12416524441) (lf 126457259802696) (lf 12416524441) (lf 12416524441)) (lf 53331750395977) (lf 66528037642341))) (node (node (node (lf 40134926082057) (lf 9372026984762366017710) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 3539327) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588751483038) (lf 66526963769369)) (node (node (lf 10182728842672787832836) (lf 70927023808609) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288719399) (lf 15435874311) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 123709890928797)) (node (node (lf 50031738740763) (lf 3408153) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442500244) (lf 123156577386536) (lf 103366442500244) (lf 103366442500244)) (lf 129207314800843) (lf 141302345441489)) (node (node (lf 53330676293657) (lf 3342673) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414164371814563866) (lf 14362116182) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14698586323) (lf 136905372803273))) (node (node (node (lf 1417361) (lf 1153054011731607728) (lf 1417361) (lf 1417361)) (node (lf 128105521160329) (lf 12885991488) (lf 128105521160329) (lf 128105521160329)) (lf 106115691421881) (lf 136903762026649)) (node (node (lf 47832447000599) (lf 141304358772929) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 12482723857) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 52232909938767)) (node (node (lf 981886983818403986) (lf 3375401) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015642841239) (lf 128655075131446) (lf 105015642841239) (lf 105015642841239)) (lf 14027432139) (lf 61029808136231)) (node (node (lf 11476967587) (lf 3277149) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026797) (lf 131956428636256) (lf 35738222026797) (lf 35738222026797)) (lf 121510330785941) (lf 130857656139978))) (node (node (node (lf 1302663) (lf 136904835801273) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 15704563818) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 1558297154224209946)) (node (node (lf 118209782210711) (lf 3326211) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849709) (lf 15435874321) (lf 132503030849709) (lf 132503030849709)) (lf 119310502125765) (lf 140202833862863)) (node (node (lf 12684861589) (lf 3506487) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023577) (lf 109964048269376) (lf 66524816023577) (lf 66524816023577)) (lf 7449731143) (lf 1071984270166999238)) (node (node (lf 774711505958748292) (lf 3539303) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1564735) (lf 139654083887216) (lf 1564735) (lf 1564735)) (lf 1540279456911376406) (lf 69826572574827))))))
set_option maxRecDepth 524288 in
private def p2175752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb46bbc90513d935d63d988809a8b35146874d73917e1b6c39585758aea227268ac01f00361e243e28d149ae3008400d87891a7a13f42d18a809a97193c6a54d59873a221269fc61b1ab2186c2de8ce30c2a29c426d8d3e9adf0fd444b4d6d9866257a642cc9709b629e41058a51190a0e9c4434d6b93e625126b3c8a114c226cc51e46398c7218d46b34d698c7a19046b3ca7111e22a126b2cc8313d1356653286350c6e29c453086fb1ab1358e44087bf0f72354c5408a791006227a69bcd37150a186c00f801b19c6220453887890c7a29843df87c5150229444678d1384860bc44b28d1308b535863df88809abf290463c85bd11021b2c30a85911aa622846aec8c5118e2a0453887bf0f661af427384850bd532ae31e86351955356e45d8cf1114229e43658d5989b6185a6abc80d0ed13556538863514ca31e436588a11aa728e4482897b069d354625685ea9a9f25dc6a6ca351321349e63c888511021b2c68f8d269a6b186c69a4d4b990a220269fc63d14c134d64408c8514c218f431b8d34990b08046428d3e9a9324145114d4785e234ea4a4ca2d1291351630d88ad1a6e184c54285bd11b6299431a8a709a87288c51289949a8326443658d1e9a7b1ecc3e08d3d14f1349e4af8d269a7f29e43e28d3d8416294269dca511a731f146634d378c7218fc69aca6519c629c2699c8d511a229c431f8a849a6322842c0889e9a5f0f744474d2d881a0d3a695c6fb116934a618c83d4924b1b4403b8145124a252e517894a9a4f349c1d08a509a4f1e2400f801b0416091c53c82f10f662a02616c31f185934963e08a809a470e44472888300320fd418b8c8f067a11e40ee824d056607fa690c5f90afe227268fc90d1466228268ec3f5070a11ca68dc3ed07a934661c588849a2f0e2c442865719f534561218a509a27241c4cb4d1189f22944262822314f1329e4718ca69a1f0c5c1c583649a1b241c4b24d0b8d7a342646a888c9a0f23941f3888e9a0b12ac2f54d038f760e9c4414d01904a22ca67fc6c5111933f63238cfb94ca21c453a4cf78c8e221a65cc3951971093e1278cf6916f0e4446e842506ca0da4434822b116d33e6323888498cf319c5194cf7836229042838a71037e29741c888dd084a0d941b4847706420b4411745078c9a236c37d87470c26185c2e385851102141c2734cb984461eec1b38cb909c23062678c8bb11da227c4018a80849f0e540d88a4119e229c40df8a5d11ba10941b48477049e220a67ac5bd0c2933ce3c487970f3a2a0453088d90c9e2202678c64d11b61bec3a386130c2e16142e388810f8a139a677c5bd19db0c5c4354ceb917e33a636888a099cf1b2c3094ce5862e0e141b24ce38b7a190c37d861299c31c1c30c4cdf87da223a185c30b08f122de5238a41116e1c34387808a916f291c520861909c61df40458429116d33763fd878099af16fc66b4cdb8402336606a8cce99af1aac34a4cd58e0a22d2669c70f105a022a668c3f700dd333e18b838706cd33364728884999728c44e14cc9998226aa663c3a1110d331645e880310ee227c661ca1f198328d45194cbf89861d8265ec201191d32ee471888e9973290400c83230642005a4adca1d12b532de4728391110532d61ce88829967291c520839106d2108c210808a91271af44494cb191ae2232657c8e5195b0e444424cab94ca2984654c4db192d26ce27c8909921226ca653c6bd1119329626485f90b021d82651c9cd144a28e2650c39d11de220a4d3ca1d134d327e406889e993b1af464dc8e711191b7e36f84c90bf1326634e8678992b32545424c978b7a191430a4c9590da29d2649c82510c132461fa8478991f0c5c1c58366991b1934645c7b311da2202644c8d7190f0fd44474c8589b61ee4327878310ca18524b6c94f140e25b2641ca3513ed32062b4806e98ff033c1d188e511c6222c36386c5067e0d140378869063a0c6c0fe85ef002e12a4026812f026606740e74c7d91b619944424c7b8ac6223263cc5bd0c8e184a13bc2bd04ed31c62c98c7098ef0a343f34c75843a1eec3c14c73903a1f9a638c2e1011531be3a7801698db1ff45ed4c6b847e31a64fb8c67946a257a632c869078e1a52631c27d07ad318641588d31161317e07380e5184931761a7876318b725f462cca1513f5315e3f48bd898ab10cc38788b8989b245c6264c5382ae1a52628c0df06a1313e105834e989b1fd402d4c4b8e9621aa624c6b700dd311e1928327002d311646888b49233249447dc05b11f62462621c22105c531063fe8762987f1fa45ee48f591ea000a61ec7510a821f9261dc7510ea6005a61cc00300b623d45168916986f0d3c61aca1f186728d44bb4c3187de2252617c53f0e121a4a616c3e507a930664338c189857104c44f4c2989b61842613c53b092d309610882131847000c03b88f9145e2492610c92500ed307e24584870fbd30762e385c9002d306e07b86149833088c3c14c178ef60daa60ac0c90bdd304e43485c10b86033c00b8c1183f20d02607c0cf0bdd30365a78c0b86fa2cc2604cc09177a18ec5cb4c098c4e18ac5cd4c07980e2fac5f9878b17f9301e6038be50f262fa2603c78d0f3e2fc2319cbbf0c4e2f62310cc070c422ea43138bac8c4318cc3108bbc980f2edc5e3861d17c13016436886f175d300e0ac800500dd) (q (ReplayFast.packedGroup 6 0x30746878c8f1b260dec528822314f236841ff88bb11c223445408a890bee298432d8cfa983b0db4443878911762904010801b1a1e323c18b83ff05ba3074528837b14ba23c446e88ef08c629c45448a81067a351c0ee8a33045e24343dc89ab1a2530763c48021003634e43dd8a611b2e29e24a1c9f7146a26aa49fc24f01be295406a810f127e307452e801b003a250c08f81b11a45307660e81bf1a2e29c260ec01d0036047c4a1c943120e25964b289b11a212706366867a927f368452a893f037e364a49fc01b003a047c49e890d1466343c45d83ff1a8e34ea27bc8670fc1093e534810f01aa093c27b8cfd06da221227bc8e514ba0dc427b8d8314a913de27b864d14e2193c53088d115120dc41bd8a5514a232e449f8a7892c335ec2ea493f917617dc4708a808bef008400d85a30f2a200c66484fc89ef364c5238a4100320dc41bd8a5514a2343c647821f0436307430a86130b2206b4045424f94d2043c06a8021003a006c2fb8ce30c9a191c3278a7114ca298412783ff127e29740df84f7023e3354544493f916e270c48189611a6922de010801d0baa1c8634e888c89ef0ffc69b424f8c9e29843238a650c9a29c427b8a890e422974010801d127e34542ea89c31206258452a88b7049d258665a8723935a2584010801f00361e246b8824309fa29442d18d2489ef1934538864714ca193c530872114ba008400e801b09ee24fc68a87230baa270c48189ad09fa1e2465a44f78c9a29c43238a650c9e29843908a5d0042007400d893f1a2a17544e089c3121a240c51989ad11421b2c38e86d109ee29b425c85c50c3124fe010801d0036047c49f89031386175468ac69d1add1c86010801d003606fc68a811f118e24fc4a18a891206241c4e189b10baa1a7c3908a6d09ee17143828d2699c717dc6718d5914b9335649f89031386175434f8cd514d9338e06a810f14d217dc6718cfa9a2b008400e801b037e047c49f8941120624144e189950baa115c34e83dd1121338e00e801b0b7a31e430a86cb110a164468a89071286047c0df8a7119c62a2469e840d1a7d345644087890b7a185425c8021003625944d884f914c2346468a8d4b14a934f625c88811482357469e4d45890a139a69ec8810f12008400d8d3d1acd34fe1c58a549a7b22043dc87c51a3229e45288a550416358a2fbcd930bee34ee4688a888bef17dc1ff80d51a6f103469acd0f14a934ce40a889c8bef364c45d8a69021e0354010801d003617dc32686470c9e29c45328a61037e047c49f89411286240c4828907138627b44d885d50d3e29b447085c51502168c39584f70d96349e25c86188bef22ec0878021003a006c2fb8a8911b623645388a81037e047c4a08943120a241c4ca89b108b60bc45288cc71a721e24689ca610c73168c27e45f794d2043c06a85f714ca22ec31c8da099e30e2c44346398042007400d81bf023e24f449f890d120628cc4e185d50d3e29b42e286130d9622822fbca69021e035463c86cb1176007400d88a11466243449e811f037e3682087c10f0bee18e2659c15707b531a66348a2a99571e2443146398c723252634c24312d3242c4b4463994d2044430d80d518d2297431c8d58990b200c3b446398c3622ec47888dd11de35a431c8a7115122a045308a651956325c26b8c7914f212e43658803113a28cc51c890d120a257c4fc8cb314aa32143b38d150f2e221c1d38a5099670e44659888704023452634cc6914aa33c46894963944a258a689c61b1a3133c66348a5514d2044408780d51b0633c46a28a8899e706b416e843e99e30c5c647838b0c36221c3c482011176290400f801b0032368c528824312be258c48689051466265445084570d960f74309833d03ba3072634ca690c3603545238a4119e233cc1ff834d081a2a2469f88b5116629e437d870f0e1a29c4045863d0c6a20b45308a651502325c25c888118d21f145284cf38222043c30d80d519e62a2469a8d3f1a6e29e453286350c6e29c453088810df61efc3e286171502294425c8c6899e7044430d80d5110233cc4628a811a7a1efc6894cf38222186c06a8d331a96349c6794d338c36358c689cd5f19e7298431b8a6499e329a4088810f01aa33c42068d33151131a600f801b19e60bc41208c690ec933c645d861b19e22a2469f88db11b229e45388a810c7a298469d801f003633cc1058d1299e322ec30d801f0036368c5288cf114f232ac53888ed15020bc422d8991132a24344828a3312c6356c12387af14c133c66d18a511176082c6aa88bb19e223b45198a81121a0bc44c8845a9b47186c69c8a610c7a36864718a709b3f1b6c4524d9d863e0f526cdc36d0042006c1bd8a51191e088c4418a790f121f145308d979b2e13144d9c9b313f9366640187608e77348c1fa873b112d365e3c4820104461f1453c8a611b2b13143b24cc99992227a6c9c8e514b93646401878b0ec5363e26285f89b1b088c3c04d118042007c00d8c8f0716080444187891a2a090c6888a609b170c7c21783d49a8f1b5c45045f781be295406a861b0c5e18a431685f702222a145388a611a32360c45d88f111da236c52e8a8115122284519890d1322351c22d4d898e1a361e41c88b09b0b136c3bf4d8387fe343a6c0c89d1aff33044f44cd39166334c45a4d7d85ba022a6bdc9c51af3) (ReplayFast.packedGroup 6 0x234c44589f700f601e402f805d11720c641e983d51876056c70080111ce221aa61dc68902ae30ec43543d190d2150434d83d1187930ee03e807b1522292c6378c3b108137f606a8dfd13d139c63ed82909cdf026404b83a30cbe3932736c8670fbd39ae32f865715aa2be4734c1bf1bfe398c3934dd186da0ea46e883509ccf237404d8099084a39961c884769cc7240c4f449f793ee382403e80790d661af43894e6190062272486ca1f121a28cc44e8e5f8ff6217a72ec0791522048c05281009cb728cc51a8a0c9cb321143ef4e578132025c1b6837915aa1924726c0cf026527de4fb8e4c9cab1fa45824e539bee200c5828c4b1601394604c809701ee393e1cb81309c9b382403e80790d661af438b4a098136026446b8a089c831ff43b04e3b9192168c31d872493ef39045848e090b7a391458688d10c8e2214440836d0f122bf41d0838b1ab22b6456e8ae513ee2c047158e3b111d27de178820b13ee24344af8759047d27de4bb89f7069e1d8c1ff87fb1165392e06483429c93026404b836d06e60dfc56e8ad501ee19240984e419c12027404d88d31bbe218c7208e47961a39164368afc9c8703dc67a4e418b7a191c3df8e3b110938fe06783ac9c7b06fc56a4e3b80c2292c194833710d617bc24584b09c73382c435490793f6241c4be834e9c6f194c5304d9d95c2367456e4e3591c238ce3d988629c63027404d885c90c3027404d88e10f662182482c9f9120a28e444e4e2f80f6017c00a87510fce21ac18f828e9c5b0c841474e2b813a025c714c4db0f72193c28f4e278c9e221a712c6351c4706fc3934e2195b2387e10587629c3b18c470dc5a30e493866462840d1aa624fa70bca3912f728944bd4e159472384e51289f89c231d2c3ef4e0f93a238364f9897e9c170044009875498df2a44525874d18dd35de6bb8a229c1338145764e0785e20912702c87115f9380e1c58adc9c0301e402e80b502b537fe06f85fc9bfb24344e485fc88bf221422f807b00f20fb468c84389bf7027404d881f10bd37e604d8097072a357a6fbc7ff113937d62e681589be7231c4e14df18d661a4a6f7c39506cd376e6ed8ad51b7a197c6e14ded87ba22526f5c3a1110523de04d809706da0de447b4de984521e1a6f1c06100ba378a6f3c6af112137960df8c1c9bc717943644ddb960a1fa45848ddb11c2370a6f0c5450d3533a62038ce89bb7376c4474ddf91a6223a6edcddb1b853776469888c9bb7042c582809d0136017452587e9161223844318db10f66179406983310022004c0558dd98eaa21aa4cdca3f08ae242e485899a9baf13146eac80d0ec1374e36b889c9ba3037c56a4dcf87160c5c19e4dcd901a1d8a6e5c38110ed372606f8dc788020d426e2c099012e01e454880cf068204ac18e83170211370e4368b0c9b831a7424c85f09b7f082c3b24dbd90e22bb26ddc7b31b7323844414db7866222526dac34506820fd41f6831715ca2b8456e837b037e100406f8351023a36ce4bb8a35127936c6470888c9b5f23444464dad8d6622326cbcd9b1b2d23e651788f89b5706fc22e4da9837a246648c80769b4f12e42ff4da581be0d4a295c7d70aa614aa205c1b70816116a6d1cd971609324e04e809b11a6324a6d0c7bd0efd245e48b805a9b37027404d88629b2f1fa458448f784ce088c56e48f591ee23d26c9c47915c928262128476903301dc40c892b13ca2822138c27104ea19ec33c8d838276050429485251871228e4628407114535ee2438561096935c60ee835d068135a62df86949acf23a467fc88f19fe33426b1c0af0201357e111826699a30fe46684d5d844e1e0a6adc38d06c535566aa86c111193556446888f0d863342257c569095d352e2b484b49a4f349c6a58b370f462e726a5c7af0f422d0269fcba70f522fb2693cd2717d134f658488c3162134ee53187a914ed0fde446888f07ee312269bc03f023d34d65e486471771349e5d187a9168d34966928b9f0f522d0a692c78f0f222cda624c6b91891348e21288b49a2f0fd419f4d1589b21dfa67ac64919e9344e20084569a2317a42904cfd8432099267dc21b06cd338e4348364936328544d84cd584520d9a664c4131a8d24b61d18882916f1d2c3bf4723950a1c8c45b892c936726cc3b0492d86da043c526892d110932e61008366938f24344e485f8916f1c8c54289c710f222da4e3c36d021e293449688868e471c8c54249c38dae24fe20688a08e47043c526893f1386271c3918a60992b1b5c6a38c7f994617e2609ca25139929861d18884938f0e8c30d88849387043c52688b7125b197c67d48b799f6043c52683a301aa291c5208019019e04bc45b804d182624b24b2c3a3110d22de1d18887019e291c52080190a2631fc2f94723821e29341d1888301aa197c333866514ca29845388723116d240e51a89c88e47270c4e38903120e1c8c4b28a5493cf0bc4123493f94d2043c5268cfb0746194c4428a471482006406785bd125b31fc2f6476784021d9a480c3fb111d15d626287608ae715cc2ba430b87320c2a31cc30108dd0086010801b0f5618e2087c10f19291cee1a6845a8bef279c127c077120224b2087c0d5049e037c52a893f06da043c2fb8d9b14ba22140858cb90e7629c265ccd0f08460c5c523871b07ea348c19f8179039930762d1872a8bef))) (q (ReplayFast.packedGroup 6 0x2c4436888e515ca2384584888b1176023404e8099012e1a744f889c3147228dc5198a25146228d44e689d7132219ec09a8d9d1b8a2ba470684b90c0617e406a862915aa04c4096887b1a21383645d809d0132025c28c851f0bd21f1456c82f108b621ec0998e3c9b8b189470d49c395ea1b446a389c3113a101c6ce8add15c2380418f8e5293e31b444f8405f8d7a2be457a88d116221b444728ae511c22c2444588bb15fa02344fb869d06da380c578805f1b8a2ba431285a30e4a27c64f589f1146227cc4eb8a3d0cf6351c09a8d9c9b8b0db404e8099012e146428f85e90f8a04cc56c837b15a9017e57e84b900be2c043c58803120a366202fc36d00be292c548807d110e1ee43dd84e515b200541bd81ff1b8a2b52701c5bd1a7a1844443878909722bd4368807d00c2228451c8a2513f2366458084e10ee21db42a187df1ca937ee6a488769bc71fec3ef4dd18c8221da6dac803161136761ff840d080e367269ec3ff00f20174206840715ba2b8418f83d502b638040568612992712e42fc4c91942a284a637c7950ae9311e3ca8c3b8c4a1314582c5a309e9117e447845f11692a3618e886a948f16f43084163880e227a046c08d02c62c3432b8e089447200c2628a0998fe227249cc0df06e237fc20689279c1e0d42486c09b01320e7464844f1802200542e7416382c60232185c92700ed058e43786bd15d9023630d8af513ee026404b805d00c21a7457c86c91bc60c2c523812b0c92197432f836d15e22ba458686cd011a2c44637816310ee23341cd8ae482c7288c51289ed1c762c244698a091161023632f8b0d0c922bc4366865d15d2042c30d869d02c622fc0468b090f5635dc71d408d917e1a7430d86cd09e2351c0c9889d05961fec546808d1c621e2443b8a21143e28c451a89d7139219e433d85f90aee028c03b8929121a281c474893915ca24fc07444f1947228cc5128a35139a288c4f485f910ee13c4392490d917e186c04e809b1b361e244868876948f2be42eb861b13ee027404d869d15aa3914586865b0c8e2ba457886cd148e2c144708e3311c2186c04e809b160213142fc89d113e628f442f88e11622027404d80990ff6227445388c707fe218c572887f08ed2c1658886cd00f6017c5258a91161234f42d1872513da27ac4f88a25146227cc4e689d7147a37fc2fc8679113a37dc56e84c50a461fec5828b010e9638bc43587e7188e38b2523c64715e2196c574861b11a222c445a87fb14122c245238c3b19262c046cbc4c51af317e44e78cab942a27ec3b04c9391a2220c30d87bb0ed62b64435888f007e0cbc6da4c3b87fe191c578861b18762b947338add1bfe27447068dd09877191c578861b119e39ac7014a478c8e2bc432d8ae90c361e243ca87af11062c0456c8d03072a2b9456e88cf1cd528263fd809d0136209458084c50bf2273c50a89fb19561d824bbc7b110ed2516474885e888f37dc296430b81aa0c2c588894502c71b4430d8a8d011a1a7408586490cba197c5788ae9161a22fc2fe89cb139227445188a3513e6275c4f48a1f147a19ec71d87270e4a351c44e8b0902c6061c2b987fb059638c403b8789125221dc503844712aa07024a2c30b16221b4406a861b013a026c04c807915221a7456a8e7715e2041c2fe89c913a228d44f989e9147a251458689771176231c69e8ae5072211dc1ff8e5f114d25de04d80991a8e1c9c1ff81bf15ca239473249458136026445f8d470e4e0ffc0df8ae507ea0e1423748f79afe1c9a185c5d70c3627dc34e8c3b15c2282432286490c8e2ba456a8b0d19260c2c36786d3128a22d4458897710d623dc580876b105e2c146cb8afc92ef01e4548835f1ac5251663788bb11a6235c43b8b0915ca288c2d181bf1af123de6378ad501aa22d445883ff0ff623dc73c8ae5037e233443b8a27144628a450a8a2513e627ec4f689450ec21cb4279811c91ef0354546808d00f22a445238add0202027c1a8897d142a27ec3b18761097e3092185cc6f15aa035404c80791522364c5728e7911ae2b746b188b5116221ac1ff87fb11ee0d44580897d12ee285451a89fb13d21d8c71d820b16122b641fa830a91ef1dac47b4d93837e23343938d779aee21da649ce571c922b7473c8ae491ef31bc6498b09119238ec4f68a25144621dc1c088f715b131be3c487990f562c046498b0894132bc43668d931cf22b9457880d50c3601e454885fd139228d44f48a1f141239ec45a835f10d631bc56a81030022004c6fd4c6f8c36197432f80ef15d22c3463788cd10ee1e645804e7b8c3622ec46987250e4e2c240df85a315aa19745744e7991ae348a6fdc1bf0e4e22ec46788b11612209440f8754941327a430d836d14122b946fd8ad5037e0dfc1bd8727161a2b6445d88cf11061f045844dfb8cbe391a6c9caf10d9a035430d8a8d0136026404680791522291c56e81070cba197c09385fd15d22c344e589c913a228c451a89f3130a275c4f4897f1c762c244698dfb160a09c473c83b706a20f741b98d929cf3026c04c83ff080211dc5724c3b93ee39e461d88b49cf3035430d807915220ffc20f842f15ca2b7473b8af1020e1b3432f85fd161a27441b989f312fe0d4273bc6471c8d39d64f989f09ce701e454880cf01920402738c5bd1851378618c886a987b004c0ab8de09877) (q (ReplayFast.packedGroup 6 0x309271cc0b31c7134f60078d3c987b173461e4edb91d20fda22fc65b08bd35c61908d709d6f0eac75b4d4d86423532757c3ab1d5d346e18c8d1a9abb1d3c6ae40218c76008217bc09305ed31ce3a58c7285eb024c17a42f981260be20e0c0910381030600e80c085e7024c17940eb805e03aa074c02f01d108560188214842f00c410b44cb8066132a267c033099d133601984cc98eb1d3c63a40438036010a020c01b0081169e04a85a68b4b02542d240458036011205fc01d017d3b5604d8ed49ca3194c7284d4580763512257c029095d37e63dd8df89a9700a46a54d63806e358a2dcc09d0b7113ae01d84ea89cb00ec27244e9807613a2273c03b09cd12ce01484b2809b00d402645bb813a16ea2dbc09d0b6d16d604e85b481a70094069430f81360c3a186c09b06190c4e04d8312862b026c18a41cb8132072a024c0350091074604c81d0809700d40254277853609da0e6c099039931c601d8c70820300dc0804103806e040a083c037020d041601b8104845b00e41164109806e0422188c09b0621073e04c81ce846300e41184233807208ca117c039045d12d601484b4896300a425844b7805212da0ffc02703fd05c604c81709cbb158472e4d7b805235ea76cc1f903fa0a4276bc62f1bfd3b5615683109da7011c0984ed18b521462767c4e30f0d3b3629f87de9d9714fc3a588310fbd3b266bf872a9d8f011c0994a0194622802762c1a707a93b0e14283d29247248c03b44a589f613f423e84a49d830b2c164834e9d7f1b744504ebd8b161f7a48fc05b13ca247a75dc6e10bf1284e5098a1513dd3ae64d884fa91f323e400144f789ee0f4a75bc7c51d6b199c4444eb38d3a2252758c5990972147a757c0470cce04c2756c0df16393aae6518dfe9d53199c4434ea7855e0f4a752c2110ec53a8e2d687429d43203444e4a33864e28ca74fc4d30c213a7638288b89d3717144354171833605c40e64e998fd22eca4e6ca25139a17f2713c7c51c4d27e651c88030f1627e274bc7c5110d3a5629e84969d2701dc491890e9d230b5c3f04e39816a38e2747c22306c527e651289f90ec53a3620983b89d1730ac44f8e85880e2d3a6a6c22906d5249e06f89271cf910f60d481ad18f110ee21e8085087527261b881bf1bfe115c6a689c89d071bac4504e7d81be18b42ff4e6b9956227a6efc9f9144a28e444f4ce3823604640df8b3f007e2e6a669c6c70d8a01ba361c6c10d8601ba4fdc6d50e5615c42fc446b88d6118c1b149b3872e03dc4fd81310a1a26cc44249fb82f2073c0d0819f19c6184a4d9c6150c2e21a41b28367115a33ca483c1ad087d141e1a0833d02fe034a046c507006e00e403f8081191e241c6ef83f50119241e7418507158200dc01c8c8f153a23647448a9904163584554879d11661fec3b189fb142a25f46ef83f507da2a94550886386de16ce200834e8a0f39f473588d919a6141c169882d11b239ac45886fb1cfa35842d9885e8a0f39ac73e83ff1d0623646b0808b0e1e10a421b819f035222c428387fb0b66241c2e384e70c2e194c7428e8910c61e245c48b5b17ca2c944d98b4090c723647448e6b10c53a1646c8e851d131f046f54e859cfa39ac045870f1d0606a446c8d61120e171c27386170ca622c43fd8c79086e10a41ff8d2510e22e045d88b53163a2ce44d9c37b04163172431cddf10c60fec186490791b21c3c45887fb035231e421b84291cfa0ffc7418d610c26186430d86530972139c248886b1bbe0ca444187890f82241c5c48b2516820dec74249079d0e241c4388b38920f3a2474589b31702241c5a94e8b96fe2d44483c37b120d26ce251803f13653a2658a8b1906de241a743c87117613a165ad8be5173a2d043ce89078416241c3b04e839cfa39ac46c882513ee35d43d988b30e1e18143c28d7d807235f2740c82d1cff10c44594e7d8e1a318273dc025005217ba6b0c64f1ac139de2de86470bd916ce2d98e718ace2232735ce091bb9399e21b870f11693996566808a9cbf06a430c4923945a248a72ec4870a89395e5ea865b1731395601280290be1394e46888b09c932364440445f8f7e117a722c28d0fc9271651289c49c7b15043ef4e33905e22c2718c31f10d538be60985f89c13017c3598e0880bb0c6402e4941944a2502655ccab14752436472890c91df23bc6ba49af944a26ba716c6451ce1388642b87de9c37203470f4e0d81920cfa4c0c99d1301380e25c80d50c3136763ee83da80bb01e402e8d9b8166056269ec01309c2040430c4a33815a0f5202fcafd1b7a2bf402f8dc293ef234c41288b093e331644e7445f813a025c548807d0a3e148425484ea811b0fb421c405f811a27dc02f89f108be2c424f8c6bd15f22bd4368805f011a1a744f88b091a2235d45808d3d15ca231c44e8a391466289451a89f913d2366c7018add1b3a2212701c7890f8238826cec39711022b543df81bf15d218f43934d3d80be2432688c09d0136397a4f8c9f1121a2b924f8c8c315ea1b4444783dd1a322b74206893f146628d44c8888506da115c22a81bf05e22b541d58ad880bf1af457c8afd011a2bd44fb8a4b00c222ec44588d111c223945888b0915ca1b4402f8af10b7a31e469e8e030c2212e44e18b011c56138425885ef071639724e1c78b1b323854450405f80be1af457c8af511a2) (ReplayFast.packedGroup 6 0x115a717ca39098a38ba7e9c5bd0bdd3f460be81329f9f063c05181449f9b00344e84fcb801a28527e4c80d17e53f1e2cd872a9f8b02e473b4fc38c8e197c58f401d803a006c087811a9f83028c2fe4fbf8b8a194c7b54d218dd234827dec6e918fe34ca7d1c6db1f453eee3da8d849f731b5c2fe4fb7901a2f727dacbdf0ffe2f727d9c20b1aa7354c44f4fb183c60a3a673c979146e0d4445080d519cd3ebe5c9840116c93eae2e28fab045218643818f929f5b194426d86149f5708a42718f929f53023c04982469f4f0b0c164823e9f4b35244c34fa38ae61c92728cadd15aa39445784fa18c9e3ce27cfc803171525b60a2896d04f13e765f487ff17cd3e6e5c687ff171d3e161d48f849f33199c79c4f978ea60a0c3f04f9581be2c4a7c9c00f001600e27c8c03f09f93d264098f489f1f1fa45fe4f8d80b627843544f8b8b1a39727c4c95107713e1e3ff8c2a92a3254451f4f858ca622127c1cbdb10062f7a7b1c6a51ec53e0670e8b2a9eff168c31e87249efb1b2c06a8c789ef711f42674f798fd22d1a7bbc64711013dd657f8abf12313dce3d88b9c9ee31efc7b7c7e917fd3db62de86491ed703dc3094f69841208146114f67922e3d963508f638b3e1c927b0c2f108a9085e07b836483ab091c12281d5042d3d7e1788a8e9ebb2fdc2d18ba09eb739d43924f59930e276413883b69eaf200c6c08e1c9eab3d545d6861f17353d5630e862517293d4e651889c9ea3242c51f4f4f88260d427a6c59309c93d2e17488549e9330843f788fa9e8f105c20a89189e8b219c1b24f438cbe3d061cb88849e7f03541b24f3d828230e2798c65f1e613cee2d184fa9e731ee44404f37812a02443954f3599a2223a799cbd9177e1b345e64af595ea003c005800d133d29be1788a6e9e630ea44424f2b9e56050a797c1c111fe2552796c0330aee1334001c00313513cae4a58c209e4f3c9c7948bcb0dc22ef2794c6d10dae2eea793cbe317921b345eb4f2584fe1f8a791c70d0e1e003a790c5870b22147a78fcf090922185278ecb350f462e3a78dc5a10b3a24621f9c0d107e60cfa78cc0df0c013c5e78b8b3107022c5278bc37906ee2c4a78ac2db05be07b2789c2270f0d3c4614687e09e1f16343ef4f0d8f4e364a785c07f01061c4a784c03b006e1852783c1ab020d3c162c385b89e0706fc3944efb9d0a3bea780c40708262d3a742c8a11df23a1277fcef916c237dc5af4efd834e05626edcddb15f93bee5b3893f16993be620988a09def168c01f84fa9b7f2d2c5fa8dbf16c93bd638885950e2e02140d588450ee21852779c595108a3bc604287189ddf009c01283409ddb1d4c38ac31b10d51c4638a80870e213bae041807f0e313ba62e0875110d53b9e0d581029dcb3b94773863b0c822c8a773cb9b0c7e2c6a772cbe1165a18f45d24ad189521462562cad115893b8e0d581089dc31d343bf4c6d98da2f7276fc7a30f5a2faa76ec31b10d6078419e4ed5867e0d1418d81fe809b025c0264d99840607cc13a835303b625f26aacd5516620dc45894d5586f60dbc58a4d3d97b218fc5924d139642037c5ab4ad195a22ef43178b22998b0c742e1886a985b03f41b24ad18c4e18fc58f4acd9436189c5174aa980220c745544ac98f021e1c28487ce958b2f845e3862916592b060358158957b009c0128344957300ec01c8786956b0db41d1838b16562d840df8d1295631e2c5a14aad8d061f7a554c0c9154b0d0419f8aa1856e07fa54ec65b15331ee44434a9588020dbc22a4a918a82125a547c1bf06f61172537c40106de082c1a78d4f08a9294e4758d54948b1e4c6624a418b8e34f251ac78b1b31005e5418016945f29ac5174a2d94ce28b2512ca5f1449287652b8a1c943729cc50d4a15950e2852503ca8b140d27ce53f89f293cb298c4f249db949e276a4ebca7b13ad275653b89d493a3294c4e849b794b626da4cfca6f133d28c620d8c2c8117292c045499d949626724c7ca49131d00d601180348057290c015498b8032262a167c2cf1da90136011804c8093008c024404b8046012a021c08f008501060478040808b023c0224043805a010a020c02d00810116016804481172914045400f801e022a006c00d0115002e005808a802f2b2400b4a2f9562005a516caad002d28965528016943b2a7400b4a1b9572005a50acacd002d281e568801693e72b1400b49e59552005a4edca95002d275e560801693ab2af400b49d19532005a4dbcaa1002d267e55a8016933b2a4400b498f951e005a040c081002d01fe03f8016807700ec00b40398072005a01ac035002d00ae01580169317290400b40838106005a01bc037002d016e4c7805a8007263c001493b931e24ea48ac98f122901de4f28076923b281c48e48ff940e23fa439ca1d10e523f650e88fc926f287449b4931943a24c2489ca1d1225261651789b692d728bc4b54935945a24d2241ca25090525c651889d692b328c44c24957946a2752166c99d059924864ce8920833326740cc4951933a262a4a3c99d128d24ae4f989da925327cc4e841db942a076a439ca1b10e5120e4cf8482859b25c416641db92ae076a490c95903b506664a8819880ef24ac03b491d925201da02dc92100b5246e48d805a91ff247402d400391fe000a47ec8fd000531de3a98c7698bf00bc62f4c258062)))) (q (q (ReplayFast.packedGroup 6 0x140319089942a42164368a768b6316c42904fef8dfe3182045c82d1056022a771c64d1cab23c46ac4c0390ce1dfc3c188290459018e031909521192af607a81ce94ff194c527c3ab1109292e178823e90ff0bc454a406380c6238c43f888c9273131472049278c4624e243fc0630d7a4232031c8690052009403185ef21191d9e099812f033a073a031c06321190f066c78e631c39018e30d865f14d60014004800700c62a2c4ed8a7318060c5c1e0441f8fd2005a1e0c009000e001452b8939144a0d5e4728c8680cf14747f7852080c70c645358a4f00120f04468886900c6019c20f88b30b2a1d9c41d808b0e1606ac3648e7b0cb61394850835711061dcc1b4435790ce0d5c43f87828ecf0014003800911a2107c45987fb14d6293c1e08a73180621a4031806713ae249c38581ab0d9239ec32d861b0cbe298c4ed8d8f13a626043b38a572112037c1b683a106a6082c4e847678c36298c6c789cf18b21314525888306d21e243b34a4b94c6131430d8009000e00141ca89d11a7635e2493ca6b149e0f04468841f116616545398c030e261acc533861d062e296c46880650012001c0028a571dc6423c8428abd13b60db452f8401212d107e5358a4f000a001c00483c111a229cc601806507fe06b420f892701161c4c21a86b314ae3b8c533908f210a18744ed836d212d249e0d68089062e10e2226c7b909c90f064688e53116a0b841e0844d1072022c21b8e54889b0f0452d88d1116a107c52f8e5305c20ffc5398c030d3a21a45248a4300c60024003801900ce00144eb8a4b133e1b2473d865b0c36197c53189db098a363c0df8c1313da420c3938a83103e20ac53f808b1eb210dc226892714ad0f0646888b50782223a601c8690012001c00286cb0dae1b34545899f11a2394c45a82e1149610cc1e690a50115292e72988d1116a0b844348a4b00ca018c03390a1086e022c60190a58b1e1a6a850c8d11cab3b8c447441f883e10947718abd873a2af2527d09d062e36bc5458a6b14e621a472a8a670c3a295c36b8a5f1272293c4638063004a008c0048007000a0c641d18efb147228f46098e750bfa035409581b121421c9c34f899ea14721f444650a190d2073c0cd90910d29427e0d88726a13b2394446509b906239b284cc58d0d313b8e1fa80630012001c00283291dc642244ed509590d2191c73d508991a2296c52b8009000e001455e888507ba0fd430d8a5f08020dc484486cb212e28bc37d909514e5425e06f835112fe24a46ff5095837e1b2c0048007000a1c14323864f011a267c5338a63002e1a7c4678f7f2127405c22b508994ae2af41fa8a5f14b610041ee88d1110622144348009000e001472988b505c2422421c8a73010e06a43768a2f0c9e18643b884e68ddb06fc72987fb06e21e240048007000a037c1a8897d12f631644ca8457119e2a0c4fb87bf0dda275a844c65721193b8e4688885004a008c0028c7d2112194c771812b212306840e7508f874642141fe86b30d6e3824037908d94ce422e4388a76a113394c45a82e1087206a40cf812aa10f231c36b8efaa10b2af44488e091891420e4678dc49853190c6145081874641fe067833ea0fb17fc4f8c9f10ec9250e4a184faa0f7082c06f84c50f3a00fc73e89cf13a634344a38981048a04742248354a0f3131c2648c22a0ef0fec1fe806e9903223c44683fb07fa320283ac5b10a3d41ce24284eaa0e30f5415883daa0df0bc43d68854a0db06840e5506b8716323c1b180a5085a040a834c42f07a5419e57c800d0016286a832c38b06c5418e3868839117141860d18100a0bf1d343a789f2897b12f42ff505d84460e54132505b895a402a82cc00d001e00da82bc81d0f01415630a85911a89414e320862d178d414632b8caca09f025404784fd15cd4136372889c853b1b845df427991ce224a0ebc1d7053a09e2504c80909822822825c79f168141264788f30a08f04744a389d2a08b1404821c485096141062df86ab0bd940fe3f48bc28ddb15d453145f78bee1bb281ec48d0b16139281dc89d1bee200c5f750398dfa1be47c9503796821fa45a25035812a024c42a5033882a40c6405889ea05f1abc446502d804a00a453386bd0be540ae35e8c298b7a17b2325c64b18513dee31e8f7aa0531a746f6502786f606fc22d50258b8a19447b55023840a1d8a810c487203f1584258501d8fea23ea80dc4071fa94066489891aa02f242c4fa50158b4613142fc90139ffa13d2808c4bd0bf1403e0de816f0e4d40363f48bfaa01716f432285eaa0131acc44a50078c9217b2802c5bf0d6617b2801c5610d3134ce2de85bf1e4d32ae40a84c3195634ca800c0951e353ffe3008ffd920626aa7fcc03f1ff13fee3dc8d849533199c54c4e4f81ee194c7274ff99f2213ec24d84ce9fef193c6144ff592ae27a27f9c40711413fc60da89189fdf16142db4fed9dfa1a627f0cfe10d25280e2e6832310d5247e48f8a030fed3f963518fe49fd71fa45fc416b8c4a168c6e2816b0e553fa61908fe78ea621aa7f2c13b0cf53f8e3a585bf0d6621ac34983230642150455c4f4990223d227f0c1a70d3125560e0891d12a9155e39585570e4d3f7e11587869fbb035408d4fdb84162fca7bdc03f09f63dec27e4f3b806600b479d8aa69fb3010427d4fd78b36130427d4fd5837e) (q (ReplayFast.packedGroup 6 0x1e1c3c487bb0ff621544e882f1144a239467f4d41800a008c00b889510d20cc42f88081078a219c0418d41210a1f944f987e913a942162b08542878b0ac41e24eef856a0c423c9c00510ce00e401d87890f263bba6a0c00500fe22548428869133a0cc42f88d4120ee0ff42b08fec9a83001443483ef078e0fc434c856100dd33d617282628653191c7844023800a01fc01b803b010626746b38c9d144a286c011888d112a377445d88e107ba281c50a907b0652421438c8cf513b60dfc0df8d4108ad4216434869518ca300e0ba8158865300144ce8d67144a281c83d8acd143600e401d8035133e1b444508a391a9241743c48317065e0ca41328c0313aa1e344eb507b881a423a011c9d5000a267466983fb111e2384011505d90ee39f418b8a2506e62872566c005159941460c086c90bd2179428c4fa7855e0a3a62ec00518b939f664388e51cfa2852777c78313ad39f643689d49cf721c44ea4e4982fa073269dc17702b532e64748c8699171d2c417878698bb1fec4018ab913ad30e619f8343074207fa566c61b159a21a47844a53800a294a545c6d70e492a1e2d6856a950708247d3876283eb07d40f98c3894f70e341b44a7781be0462539c6611e7123c6478905094d720bc4594a678346040a531c6e11bed297e3db8d8c8dc71314031c6cd0bf1002606e8008803304fc202819880131b8c2fe400785da07d411f4005800a0024003806314ee00641c5802294b703fc1b54a57845e0b7c7484a4981aa32e2521c20104c9249637085fc8ba7195c46d88848afb1b8445044bd91a622d220cc6cd0bf90d56472888280c7018c77742c78f76417211ec6930b2a1f7a0c6c18b031a228205dc3610c31022e169831080cb0b741174027898a41f2012c2c7057e115200cca770012001c0028019004721b450a4019a16e297c52b8009000e001400c840114f626da00cc009000e0014032801700c6009401383410746276c1d089d106860f74011861b216642dc52f8019145e431c326864f14ce29cc5318d3b037e233c01f85a308ae26544cc8941135e39d408f85d309f9006685b8a5f0012001c0028063004a009c1a083a113a2019400b82f10746276c1a183dd0046186c8598a571492290c00c80df06a225f44bf897b1a1a35ac494899508a606fc0d98a730cc2430c84b8a631a7600fc25e8e7d048a046c2be8203040e02ec6114065801200140038063004a009c1a083a313b6008c43e83430c3642cc85b8a5f14ae0194545840d07da022c53590c5212e4324539408b80c600940138343000a001c00483ed14b6295c85b8a5f081a0d041d189db074227441ee80230c3642cc5248a43218e19343278a6714e6298c46381bf007e406c4ca8993132225044bd89591982047408f834f08320ee469888a101ae02f4103892480cb008c0318025004e0d0443e90b714be295c0328009000e001411e83ff080226dc4598e81116a022c40f8291034e0f6a11ec009000a001c11e808d145d08f60048005000e2a0c4eb8063004a009c1a083a313b60e844e880230c3642cc85b8a5f14ae08f4539866120f6298a11ec009000a001c54189d714ae018c012802706820e844e8820b21660e8c4ed80df06aa25ec4ca897f1ad60d0c1ee80230c3642dc52f81bf08a6047411e90bf0d96394c3fd8c5c9507008c53b8a8314e6195c4388a669507295c859802300c600940138341011a29ac0048005000e0e8c4ed887d150639ec4fb4a8387fe340253dc063004a009c3764023a16e297c52b8063004a00240038005004e008c20089b70ddb0fb41a14023801200140038063004a009c8598023068229ec54383a313b60d0c1ee90b714be295c6458a73118e233c5458a83011a392453586ed1cf71b2c85f4c8b94f62a1c84590c294f742cc01190b714be23346454023a16e297c03180250012001c00280271cf625f44bd8c59132a4214543834106860e841d183dd13a2276c22b845505e206fc5418a7314f623b40118009000a001c6ba89d70eca42340048005000e35d44eb90c714d6131444087bf13c939ee0048007000a422452b835100c600940048007000a009c1a083a313b6037c5178e7b2119174e2e9872ca05b23846ba4c8b94e621bc8164a7ba16e297c52b8063004a00240038005004e0d041a183a107ba274422a820b05e229ec6458a82a1d70bc4874c5a310a9439e1508454a1cb23444474fd38c923f4a871c28b07b5438680c8040a1bf0b8422050dd851610c41ed502f91c640ba86dcd4308ad1ba637484c10bf143663ff889ea1af067408450d58f76221a869cc3313d143461168786a19f2044491441988320d440ca88a0a19b106406d8350a1971acc4c6c5bf0be116c636888a10cf60ffc09a83d4805323fc4c640238052008c3c485b11a754326370902f133d431e3238e7b8b7a39ea862ca5b08261b5c85f50c38012001c0028a2d0cae40b2860c98106a542fe3149096a17b039c2fe50bb98660d4a85cc6190c8a139a62ec20b2166317285bc063004a009c85ac3f5068542ce031836d1ddd42c61f283d2882f105c75f4d9f9012367a857c6cd1b8942b622d816908a942ae46a88b0a15319443094ded9bda11521e2c3c5051d28263748a08a14f1b3484150a591d62242850c21f08420da284ac86f1429423e50e8407063e26da031c009000e) (ReplayFast.packedGroup 6 0x156439649118db63f1a03ec911008501866e1805d00c21e2403e8df915b21e8c584838b1b7101f60308b010f221e2c89d8ad880f307fc19e40619b8601842038ae107fe36f402e913700f101ee368889c80f3017418f8da310d60c7c03c85bf0b861704700899d07b6078c1b1836b072e040a030c05d00be2be4463807915ba2c044368b0d00c22bc436b88a51472384c2ba876315d208044388e6f15da196c1c58c8f1a722aa4081406190da2c3456e8b0100ba0d1c02f8af9118e17d472881bf00c228e451e8e131cea1d8c100807d226a111444c807b00f210fc8a4c31720c901f602f8af900f601e403e85c50b7a2bd457686d10c6a1a7c3934add80ba2b7456c8df91b853ee630e8fb8a2870d8c71ac1dd03fd2b7602e886d161a0c5c7048da310d62b7488e8ae095bb017403c807b113211141d7843f00be2be4463806114720c5c51f890b18260d1c71a8d0f07162c2406a80b106c60bc41149027133a2b5472885c115321b5c7aa85fc80c3017c57c88c7113d017656e806115b201748a28b012286370a8a3c7f3124642b4626514586de1e44105876313fe2604696514380ba2b740308ad9081a017c57c88c72286017c57c87a90f462ba45848e2b205a2bc430d86670dae2b5475588a4a28738d48a18b089c6b027404d8e34a28701740308ad915ba103402f8af9118e0bc48a18997132232446608855114a168c36b8ae91c562bc28a1c06115b20bc47048add06de103402f8af9118e37b202ec86d161a344402e8b009cdf21c47378aec9a23200c58488e11a21017602f8af9118e2b740308ad906de01744368b0d147e242c3fd8e09081a21844268b0880bb2b74704807900f601f402f8af9227e2bd44638df3127e2bc436585c500b945063e0885ca27f231c368893ea27b123427340619b86018489dcb09012f238474440619b8636f456e805f15f244e457485a300c22bc4312913b15aa197c1d58096a2771b5c20688c7037e347c739c9e90e5501867048061216616f43238e731ced44e632d8d389ce739cc8218614a26f16f489acda31c6144ce3708d8ea26300440ac512f832617f2640c2eb1901271e26289c7135544b622081e307b544ae6478440a253172c43546eb81ba1bac2fe5127871a3a3a690c90319823482629c5cd18a544963d789e7807e0dec4f3405d9b461a5402e886a9c8f1ffc0b1405f80be238c72351238a821a4a890c2f108b9017e02f888ca23f1034628405f8d5e017a88ec3ed1129446e2078411219d44661a080a50a0d445e24884e6a22b1244275511387ea2252888c8d5112121364268dec9b47368c723510f82ae0f62882c867071a0d92702c0c50cd5376e4de85a49b472bf46d18e0900c236f47028ddb0ea61d448824e0590ca196c88085f09b4721947048e0515da17ac24585ed1b461d4c882c0c91339368e57e8da311c24412886c7170c25442e0df88f6a213122c25a510782ae1a62882ce091119440624584b0815f1e5485f4099816202bc43540978132025c03c9100a207240c3745101826604c40528108a1ff0ffc45050fd819e17b287dc7c121f30e5444150f787da0c641e950f5917a227280fcc1f203d43ce51f890b08a943c61b3806506c912be0c084af21df004c06950ed86320cf41f5c3e907d601ba505c24f141540c61609030a1931eec66350c799061d82862c3a107460122861c92b147942fe3168d96a16716f485950b78b9a1c1c0a98694a167191c2f54f2b863241fa0c8c3ef111d059e33f86790322059c795509984421e0284bc8d71b124234845870f211f10a445a508d91ae20ec21388b291bb2374681508b95ba0034005800f143942260d58100a10b227c698818d0586308283dc0c901a2056a83bc5bf213235a282ec0b11dcd276e56a800d001e002c4ed5059837a1a9c393503990d20d8c1b38fe38352040a7d5cf93069e0d4410580df164d3e4e6278bc09e6b0d04055850699030bbc48c4005800a320278fc00520ed3c6e00290389e17001482c4cff800a33fa784c0051f253bae0028faa9db700147f14081800a02026b3c0051dd501fe002807e806f001401b4083800a020a01cc005007135060028f088077001401d4ab9800a2ae2669c0051e3d33460028cd28d8700143614507800a141a624c0051acd0fde00283f6959b00146684a15800a3b6a4cfc005189101be002806e8f271ff46cb43298dc22272011c00510d200dc01d8023002e350434e86bd14360ca450a88c90f262b3482e8a291cea267c5178619192e1b2c71d89e4933f00141948a150046005c3c98d410d7a286c4648acd20ba28a473a8a1f1206330404186c50b6e1acc4cf899d19a60a6434e8037007600d4015898f131617d43668f0b083238ec393872513ca06c40c490511e6a276c0df81bb1bfe289478d8a1d063e39e44db9033140d3cd632e812c8653350435e8a1b0d8a008c00b899d1e6a289419488cf20f628ba194c00510d20ca283dc0051a821b1c03f86bd133a1b1479a81cf144a286c04180230b6e1acc4cf869d002e00dc01d80350d9a42144f290510cb6147c3e289d105e204b44ed81bf0c520dec39389f51216117481383dd20f6223c4688a069e6b00144728f34a10b00146a086b3133e1af450d86cd0d3a008c00b8867007200ec4ce86250b4637144f689ef182632446c789d70f06))) (q (ReplayFast.packedGroup 6 0x24146e651cb8f222efa7e1c5bd23962e0c44c85bf23722f1c8e7861b0bae195c32d8fc3177a3c9c5cb81bf114228f473a872b0b4636c45e251cfa39e16f48e58b83113216fc8dc8bc7110a238c79388a1147e242c2de91b9178e22144708bc50b86170451785bf177621a443291d1163e42040678f1f11160d042f981df0ac22efc3f2903ea3a322144718bbd11c22f14434810b23a22d5481c821b167647561789026a3a30dc48e88f0f16760f748e9c1f90679473e2de91cb170646e45e385bf17760db41d1838b07422c7c5aa8b3b239e47446538bbca3a344fc51c8a3f12f6242c7c99027205a0bc45e251cf86da16f48dc8bc70b7e2eec2eb865710fa22445de83dd239b3c3c7a8913ea39716f48dc8bc72393239467f4f4d8f023d343c151c788020eda8e2c2890019470e6688894a3832254231888ca37f12b43e751bd90d207ec1fd8342a37720ec45951b98b7a46de4368bbea36b177c44a51b387b206940ad51b187de01ba8d7c8650fc146b619e8e3f0685439e3f48bc4854f0a9c87351ab86de080c69651a9946e256474651a782b601bc0d283ef05020f4a862c8211046002a3cdd0c516821e6c5f250c58f1a1e9c5a1405d80ba4312876c05d21d9001602e80049e3f017478f4f1b80ba3c6a785c05d1e1533fe02e8cfe9dd70174775400d80ba0032005c05d0015003e02e800e9e47017479149b380ba26ca668c05d19a11b0e02e86c29893017462443f780ba0fda529c05d14a52b3602e8acc942b017450a499f80ba267a024c05d0091012e02e804a98e30174638406f80ba01ba8d2c3d907a634ee0d28d3aa34713643c251a180ba3374005800f001a00ec3c2519f80ba1ad4358806ea33b21a42e085c3068207e401b519b819e05ec0be907f10d217b28ccc37f0c5e21da8b4c05d22d13f2e02e800f1f95399602e87090e1639928cbc6cb116946565ff840d171d39ae5ac820b17b51d1e40187951cd51d163a287470ace16d28c9ce4118b60d428c8c5c902010fae02e83eaa31f01741f883ef078601bc4cf85390d2d3f3602e800f1f993f1e02e83670f063f1c3c0518d82ee447a8c5d1890c2616f42e480d2a31302940804ec5835a3b128c3c4c30b3613ea8c2c8670f063b848c1c2df0459404e80985fea303017435d86bf00dd45fe1918011191e0e2c0528aa4a2fb22948bdce150ec5017e401805f1b2145e63588698a2ef23148bac40d114945ce3f287df05b60a3a8b8c05d001a002c00789b6a2df1f7c3f1875322db0b64147516b80ba1adc8b4cf1f111d459e5b388c116f5459602e88e507ed458e4fe89290c4a1b5c6c751618dae288a8afc20b0f3a1d928aec0150a7a0a428adc0fd06d545660098102a2af20ec45c511f8346447a8aac14f07b1454e26b8610a2a335fc6a3482b905622c28a7c0fb00fd096e02e825b00914536076807ea29706dc8005141843a099289ec64d0c2144ee115878092af20348a248199982255c450889d0cf20b2c2bd8818a26f158c2a251358c3a1b34392511f815a0562582c7a1094618c458250a18f1e1e2c5d1508780ba002c78550798ec21e44837c78b168d160e2c1855f0b6d41ae10f8362a0d30b643f0502b886a40aa830c70d20bf20d4458502b906e22ca80dc61d0f16131425185a32026363a7fcc2e110813f5e28e851f0aca12d27e3c1a918e13ec602382689f4f011c1334f7585be33727b4c0ff0c25337602e8cdc9e1b11148434d9386fa3c32616c371223d2c0631f8d92909b230c580483f864630b241ec83d011220fa425c84b1099272631b8ff883eb18a44e4401f803e07d27b1c03320f13c3631f8f0c9e5b00c47b440af8ffa02ba789c31f20d53c3e463901a92ab02444aa4a7994f23dd26c9c37f1b25367e4618d9e9e13232c8374e938c623d8a737c6251fad39462408f2c9c8b16547874cd390ca334a49cc795127138ae3a78f129c131d4c7224e01871a42826fcc6432055370e18f90689b7b0b5c7d843c58b1644f20f4c1e9078936e60ef8fa69b5302b48304da38e96417a6bec05d001a002c00789d6944b0174006800b001e289268acd151ab5299e0568a669ab70174005800f001a2ae2688cb4904462fca677c05d1af933760068f0896230f9c4484afd81720cfa02ec05d15f929264a08963023a2924121445188a21caa586c1b71b512c262de886a96031b5c6fb4af98c4a363a578c31701ee0e241b34ae9862e141c88c801121e12b960678ae1873e0d020f2c1e504592b761008cdc95b312347364ad58c4e10621f1c1df03fd00a601483e294173a4c020490d819e0d0a430c21b06c5206e1cf865d019e3b1a02ec86d00ba2c3222fc7c50a41017602e8b111c1236ba04ec01103ba141a04dca0b103501862128d5a80bb370c02e890d15c9017e70a88a480bb017402f8af11b4633bc6de405f80be370c03087fb00ba027404d8df91602200c8a08b0880bf370c22f8ae900be2be45708ad50dae01740308add0ff6231c56c8db5161221846888b009b6b1ea401f837b037e0bc42d1872b13da258c4d782470eb63e4222fc5f51b86018402e8dbd08be2bb61c58a9c95c339bc6e14add80be2be456e85f50c4a18a430e8ae915aa2bb41cb8a9d08bf2c0422f8db495bb186c1a3805f15f22bc4728863d15d238ac580880316121efc67842ab854a0aac22e499d8aba) (q (ReplayFast.packedGroup 6 0x5d444a446588ce1192969c0a725a51d262e585cd010111962328748a60b185438c5303896612dc0098ac0a5f3143c2b284b6a5ef21b497551c18a0212142594feda3823fb497e800d25f24bdc7f69301a50249da97bd1c11fda4bf497b800ca5ff181427252fd835a06946b452fb85e22e2297bd2f725f31d4c83452f7810a3fb42df8015002249dc0ac92d300d64b3c25852f5850e07b2979c431086600327f6d11d1fd94bc644a83c30d314bbe43792ed97fa3fac5f552eb96822f945f38b5b193e4ba670a8e1aa5cf4a745f852d797662d4c5c08baf176a2ec459c87ff22893fb600a801125ae219425a8d7b00d63fb434952db9142227c9568803255d41a61709068a5af470496d85010a22005425a8d7b25b201ac96b8011001a0564170869725ce1a642e28e2b0e324ba472a843b11c63462974c88d11ce07e43e452e780220564972c69725c722b444652e1921645ea96fcb3125bb45ec58a52db802a12ca96bd2d725b306b40d28696a5af00440068cef02b20b6434c886903d94b4621b84350019470688e91c125a2144404385bf002241dc96985eca5ab0c8496380d103f601ba969c17302b130266048ba5178e18945f052d1810e44748e08015002212c4035815920ed36565e48bf51b2a2e9a967c5110bd94b3678f88949cd739ac59f52cb8b8a1842964cbb3120a2ec2963cacd258b0e1419e52c38a22140430851c1a23a02240438d7b0022005425a806b02b24b0c8e0843ea5871c2434b4dd797ce2efc5f28dd717394b061cd907e9f933f245fc52bf97ce20345f252bd90de2ee295dcc01257321b45f652b797e621bc5d852b584162412959c3a123a54ac61d0833ca5274a4c5df52af97b61b5c5e052ad97fe2f1436b8bdea5572fd45c58bdb17822d0c5f78b27109a4aa67a8917aa54f458c49c52a5978a2ffc5f88bf7253e4a8e4068d78a5432ffc5f8890517ed4a7e5f884c517454a763f48bee9ee33dc4259529b978e1b5c5f052998c662faa94bc74f10d54a5644a888d07ce23ca949c6d717b14a4619e8343073e034a947cc3f17b14a365d78bb30fd22ed2945cbbf207e2f12944cb29250f1fa45925285a50a4a1c58e862917594a1e30e862316454a165de8ba90c6a2c7a941c69725030f0c44a527f802a1f1c259874f0b7e21aa93ec3f100dd317662e88030ffe368c4eb527b8a721f7a8aac3eb22a949e60d180ad02111ad635a8e76a247172c8914195836a1c9c0ca811ca44f003491344218602108423b46ed86321bb27b8cbed1af612d43ef856517f63dc428f52778b7e41dc72e8698a3d747ac1a152759042208c843514183f24502939c2830fc949c62b48acca4df1b3431385f8a4db20bc45c526b90d60c6c18e803aa4d3219c1a052678b9203ec30c5265863a0c6c9205263a372498632490fca4bf192492c80cf0bda15a46688f1f24bb07f41a250e1837a06fc870525b8fd22d8292cc0cf1fa5452e8a5845a9e7b04ec79e4f6191960df47b052579c5a32a4387870d210d495646991cea4a710dc38088b8a4a3069c18f83db1d8a0ac414851f7967e1eb45ef515b8e1e1c348ad822b23ee219c19092410f0d47de115836b23ee183c715515b8646002c115915aa2a719148a9524f843e0da2926c7bd09aa3062925c6ff2155492681f8bbea48f0c8410d8a5aa48b003c26e91f4a34720e48d1524381e60da2920c4e1007548fe4ea923d883e27ca8fbca5b06d6456c8fb9205246200da52dc43714b548ee8068bfea47306fc5f152378e9e1e1c4138829001948d64d3891aa46739d4395523189c21e1a917c38d23cd48b620d83d4a45732a4914c0fd24093e369118bfe82df2e4c30d8b4b17da1e243658b0f15122cbc43a8ba70f9e00fc9148dd114521fc46b58e7524562f8c38b866d037e2c0433785d1023e155c0b78f8ca4571cd4399885ea4532e4c45d88cd17c61cbc44652278016003c50342a7854e0bb41235223a4462fea912c0fd0b921862911c7e917d948862118cef062e0e14210908706cd487e4198831210d48765c988cb17fd486e38780ff086e02146a6877d23ea18642e4807ea4330c5c1c38e8ea42f1384271800b007528be007800b001a28ba90ac31724270e1c8f35211a342356c3b688650c31483e5c188cd1779483605080eaa4170f8480051f38c7e1eb48f9917a8623099c13282b30621482641a88b8a40f0c5c1c3906aa40b1d3c3a68036a407141c900c0d323ff01a40ff4c69870200fc6348876a1cf439c5df51fd85660c3a8fdc659230217b28fcc43506c547de41c883b210d47d679185c70c3147ce6a18876a3e310bc45c51ef90460c0c42e51ed9b021ca28f5c31d0636281a8f4c7e30fbe07ac14750cf9026433a8f3c22306cd47962df8d690d26053c29c806ea3c721943ef51e18b9617344eb51df925a298433387caa3bb191c5234ec387de3b0a888c6bd2221476e46a8d2aa3b31f1432d8395110d475e8eb8b1906e62c528ebc37f06f22d3a8eacb2906fe2e328e8cbc7165a2f545fe8b9116f62d8c5f084010d9a233c0fa506d8e9241b43a051cf911e22343628f1e85270ac414951cb8f720d528bdc8cf23a93f0e2de85bf23722f1c2e185c1145e21a443288991f860ffc203841317062d54478839106c63c9c10081e3043608a459d8bc1239624145e187e10ff645ec44e4905901a) (ReplayFast.packedGroup 6 0x18540528d40a56f1d4c8e287e0a4e71d4c93941498292054c95b806ea73b068c0a9836b03c601fa9cdc61510d603f43a98036a7331a4c9c68698a72f40843e6881d1c214dee6de836aa56f3e5c03f4fdb9af64cfc3f1869905ae447c1b54aa982de1e249bd8aa910d216fc2e28d4b096a12cc6bd806b0f6a1f0c50a888d1176239c7ed869725764e5c10092f7256e30145a4820b16c54bde434836b06c60e2482e4fdba23e4e6495d939725ee2d247ed8b62a5ef38e497b539986d6080495d9397980a2fe45f08bf3178e1b5c482539597862f749be8d46a727104c5a94aa9a6da4e145548511271e12d46bd869900d63bf43da8e0b016621aa9c8cf511e1d4e3e93b9005271b069c9694e3990da4e0a554d36d270a1b2c9bd816f0f12408425884b30d3201ac44a8c49026a3bf488f888d07ba029c05988bb200a186c9c58aa90f6e38e2554caa906da4aec77d8a39146e35244ac887716f63a345b1538ba7161f341c39341049a0da29c5c86b0ede0daa9c4ce15114d4e1e58f862b16353c2e0058f0b19ba0daa86bc1331552435c0974c35986a31429c2c69326ea35ea9c1cb73080e2e229c0d021096215a4349537f901a058a9becb77080e2e329bdd36d1bb94de60058158a6ef1aac6a553758d264b3c0438e5ca6e72dec4368b72a6e30a54171876f10d54dbe2008b8886130c2440187ff17dd0c265f8880d17ed05be184816f0916172c6f0536d8ad21acc25a536b85b20b4c15c5369850a1f9297bd2f725714d9e3e184b0a6cb21ac19383251a8105be0b786b326c90f3e18c83cea6cb352c0b75363a0d20a149b0c7e10fca14fc422535f8352421a0c8c191133d4d7634187df0b2a21129adc33d068a0c7406941778b9605da9acc86b1dda0c7403f4177802615040bb5355a6aa4d5c5ef88c5170d4d5e46188c7171d4d565f18bff119e2e4a9a9cbfd11862f829a8c8c1117a2e3a9a7c31b063a35029a6cb95176a2ea45dc8bb1098a1d1a9a5c2d304c14d261a1833d0712034a9a3c18103060d0a221c08708854d061c39320a63f0b8445852c7862e4b1a96cc317068547ce5f08bfd119e2e4284acbb5175a233c5c0500386fe47ca7c2c38926410c26184816f1f0a1a0c99e81ad0d6615a46a591091c8a003a7c2c16f0d663e127f6c1a9034a01fc19180b69f0b35ec6a580130b9605da184c16f0d660c224a2cacd067d118e111878688870224221435f9c7205620bbc1770d350c260b785691af6470497c8d4b221212dc00985cb0a2205dc357869b035a118c184835f0e32022421f8caf08850d7e30a886b06be358c21d88e51f090c2623181ad133e172c7f6800f087e1654977830912893fb60d686af01120b84169871925de251421d8e9b06be1852231c8ad22d10fc69738be482ef05dc0d28158879f0fac1a1416f88c605bc2df889507de0fc41e1900300dd05be231816f1fda35ec96c9107263e4d041e788af0b2a003c2598083212a4d163df87b910890f3e3ef87e310ca0f3c34c534185c2307c040531f8d261a5c43283cf0fc94bf62e2931e9a87350c7b0501f834a01fc2e6869488c705bc7f6934125fa407c44a888d259e118c456843ea59f16fc349869520424b4c967501f9fda05bc9a085bf05c24cf460f901f0102144406485eca6872d6c1bc8b24a68335ec96c933d267e4c0c3498e450b2a4424036916ea67f35ec560800f0d3212d4432806d22e54cf61708f2522dd4cee70a8c9ea673314c7ea8692a66f002c2c691078b9a441a725c31d1c954cd630c86110ca636a2999c8431ab54ca69948bb8a6632dd44018b789f272d547c98b3aa65f2f7c5ed8bdd16b24b8c59f532d959a0d0a995c3b916f54ca65d3861f17911e4e5fd8ba717fe2f243c98bf4a64f0c5c88c8366a64b30045fc8ba5178e2fcc64f84c51c2a375200ec01d14994c8e5c18b7f171624e45c75095a12a28b2980cb8d193e2e2a230c089087105be230930102dd3f5672e8487010505be23092fd0b7e0ffc3c4889524ee22341ee92d302ea22ec231900502b2447c30d851110f202cc81086930d9622b439a843f0876022417082dd05a61c643248ccf06ce0db40b788a1147228fc6a4890b10ee2e445f08fd5165905be5fd816f18014c8618b8340a63f1c0c007800b1a814c6628092f1890a1392941c0ad020511961cf833e88c33fb46bd846125062234456846511c64bc2232c4611af611947f6931f26320f9c44a5319a506223445692d911e61bcc98c531f88c235ec941888d115a3fb447392f1a63e172c978531f9af612cc288931f0b8a17346b3531f8d32055c6a08d66a1a31eec868531d8016005a98dc63117794c660079317801648fa972c41f13a94b8e1058c4088cb11846bd8fed0e924bc2230cd7b25b24be47f692e325ca110c21f846515824c0c349859508c242749775315917e2f7a989c3171a2d4c465ff8be311923002987cb7716e64c363f48b7888c323a44a28461112d4b966bd92d926162b049724465a5f235ec34c869710d2172c2e285cd096600dc6b380390a2211941b3530b8e121a4c981c5cb0b9a020a560c00f00162b0425a52e39af63fb43a48699010a4c0c97187b9260f38e46018894a5c702146bd8fed0e921a6434992e32606144416982e101124be48e0930725df4bbc946530990e221bc5f5530790be239c38c8615223e))))) (q (q (q (ReplayFast.packedGroup 6 0x27ca999c081010601fc9995195a32a2d829eacb8b081a2d72890cbf7171a44845a253c9851a0f6a753c17502de0c649ea93c90ad217a48cf83eb1d4e0f3a975cb5b1712103497552e5a5ca368a1f2c31907ca4b029eccb890fd22e327b8c3190e9e07e410e8f70a7ab352c9e4d11d02e94bd64368bf8a4d32f0459d8b831786255c5aa51c197622ce45c08bb312ae2d4a809c5a3098a404a7b8d2f5001939663ef93b7108905d60ba936d111a21e444a8f1f0ac24f949b68175112a0ff478f856127a20fec1ee888d11ca238c470887b10f222ec9ec816f0f1212cc8e085130f8a1ee47b88e5910d64e649ea92689cb31ee43e293df0f12219472c92c9a5ae21c481dd38325d53dc69e88d0f20ca035488f82011c6a1a5c34c93c90d963bcc43291e325423dc418492c9207628e46098e130ec62aa47dc8bc09de30224778428f851e1f8a9f2c5bf273217b29f1c80322894ee611583629cb31ee43df93b71cb21f7c8b987e50b9a4d1404393b8a7c34a7c5e253df96fa2fd45ff8b4b172629bc5b253dd8b7e4e6493b8e5d27b7021c9694e59a76e08f472c53d982ea23446d68d4b11194f5e18b838b264221ac9eac1e115494c6e5b9887116d53d567aa8b9726362ea29e9c343067a0e8c06953d190d21a647f08d9a994b0bc4105836f0802218c4be897f12f6343462c8929132a09142059027008632943b1890f100e248a8a8cbe118122f1c8a88a8a9c5f2f845d28c0118122f1c94d8e2f1a8d49fe431927f12f9218e1058862a79f03cc84353cd9fe63e7c44e53cb81be3d3a9bfcbdb16e24dfc5c353c9862e085c5745387a70e414c3178b96a78f2da42038b7ea78b196487e53c391424e5e9be880d27793bfe77f939716ed37ee6fd8a38a78302b401b53bf85ae0ae27d7cfaf16f94c965bd93bf264933862e28ce0a77f101c5c853bd96ea101c5c553bb881a2d9a94dd29b18014e9e0d18618a73b4ed444e53979bee2de211ec53f04790bf613f82fd05714e2e2038b710dae2db27cfcf9f171d4e1618b838706794de634a86990e1239729bacbdb0aea2e6a9b8cbc11bfe2c9a1dacb71170e2d6420083b4a67f2cfc5ef9121170d0a961528854a5f32c7459c8f5f170130d62008c34a4ff31648af4f93898a457a77ecb6d16aa2e0c2008f929d332d446c78b5c95532f746208bda8def3cdc57b417595524db40ba85bf0b9a223444a84b509664be46bd806b0a223bf437b927f1dfa02140ba88650b7e35ec74c87e51b72173403f81e304d64db42598513112a0f748e085c510d22aa40b7870b272e32c434b87c91dde04d49ce826106da0e7c6028b7b178e2e445968b6308020ed462892fb92f6261a977cb8f08022d828d4d1a916a549fe1fa88f29e174bec5a04efd82ea16fc25a806d00d635ec2e6886526da3a643ef87e5277245ca74cc1750b7e49fa71ccd5b1c562ae20bad36d02ea3f840438e5d0a1f14e49664175a6da05d474c850f112a2234967873520824e6429c8f1e8e7338e495c450f82ea3a64287936d155205bc25a84b31af64dd403585110a261a4c34c93990f92366c88f86cb0de61bc44468a531e161ce409692ef18022f1c5db8b631722249c5964e9982ea4db4554816f1d321f1c28885130a023bf498cd3a511293f6e05280369dfb4db425a8d7b00d61a4c34c93991b36056488f86cb1dfa00443848705267e20dc7ed888d112a32c445d83dd039e04b49778b7b17c22f1c5b18b91165a10040fa52efa61221b45d751a988022e0274cc17526da2aa40b78ecb26ea4e9c3e792cf0a2214049c593970e3105d69b68aa9270a05d4977938f0e6a22321afc3ad154905d69b69385155205d43e38511271e12d46bd806b06be1a62560ce99175d05d69b693850d962aa40b78ac124fe22548629277111a0f740ba8511026a22ec4798d9b0f9e449c7c69283261e46a477f528396b6496e92d8b5ea4ff2aa49774ac1a6da4e14554816f0e121c1472e869927322b0444a9005111a05d4288866b1152366c9bc84b10f9e49fc435822100da0a541cf82e304aa49a2560d319096a12cc560806b00da1ef4846883b1b360c5471593708def1bdc94153b982b247142ca8696a76f1f7c16d87e4a6ef2dcc6158b5a8a1f4ddc37a93810d261a54288850f1af61d0c0cd92cea76b4ecc4018b611df22de29d9cb751df22d7277ecd4b096a35ec035806d0d323f8488f8efd0022185477987190fc6022414753b1906e3c929d7c1f703d94eb60428844a75709fc3f053a982a601fa9d3c7bd1d961d2c9ba902109624e043ef917900d620cc0d39378a72f49b43a58ecb14d61c2c4548c8b0fc20b5c6ad538b8e963b2c3088ca90e0e421c90f87e10f0e09fc6de53758e963b2c6a584b51af601b43f28fe1238a45ca941c6970e86066c0ac4f0b9e16087c1b1836b07264a0a9b9c83b04421e1a9b3c1fd0679095e19f825706854c1618d9296a18b4dd493b938d0bd92aa60b78aa926da37749cb930526ce1f0c035856109664e0434c93991fc2225462486cb026a3bf40568d9b111a0f74862938b11761f8c13592bb26e60eee7808e8512a20eea9cbc8650b7e22346bd8e20a60b2aa49cb85010a224db46ee888d112a215c4739305274b12b478f53a396ce10345a65305a6da12d46bd806b00da1a4c34c8fe123d23bf4056808926094e864a883b6a73f) (q (ReplayFast.packedGroup 6 0x16fc2f5898d0c36181c32480b9165a06fc39584f3199e047c08b834b16c551e670593f0a64b4c2462486b30b7e51d495f85af0f861e246b4869320420f144c68173142a4c9488f8618a57f51d42d787c30f1251e4365886d17ca4afc5ce8be71d4228e47098d491bae15d460286f10d6631245ec8b890c7621dc1bf9263164951e6a3a84b510da4afc88e8b73180a31246b48b89270604d40b19477946e22544ac83dd077151d60ba84b5111a2164a10d421259921861908860a8d7087c66e515587d207f418c833c8083010427e47cd8f9a14e43f247cd86324554037430787d20c1c14281fd057116be2d78b4917e61f340ba946b17f22034a3a8b7b28ee227451f890b261216fc3598c49112a17ac5c891e107ba19745f08b2d06f63c3aa3bd3090d664784805929aa8eb4c2450ac6b3223926f64de8a14a8d705d43e6946b28de4c22a39c7511c793c463a98f10902b20542648760a8e33d447f94a15984216940db87288b5f1f3450a93090b5e51be35992cca3cb467c8f254418ea21504a2045af8a7216bc25686b10ad551b6048809308b53f360058fcca8d714e42d786b70ad5518e2d7856aa4fb518c761927ca8d326ec2d2546387aa0f4c0a79462a04b1b2c5c38b4f16321b5c8128b82a8cf035408c4a918ea22a42a32c209102e1d8aa31c28500dd512e01980310ec9508629c856aa3c316fc32a942087c70abc1f14a158f9a4c244368a1528961acc95f8b4117122f641be8175112a44748f083dd16e62c949c88162a8c3035408e545f81aa0d9aa2ecbf11b9a2fdaa2dd22106c951661be837f1625515e5ba880d16ed5156064898ca8a72d845988f61169d51465bc8c2b16c1513e2df85eaa89b4d440b1937f0dae2e0aa25c6af19354d8606c8f62a3c3197452b4c0f81de00da52bc5bf181d169e52b85a7044a4d82284c6190a12184a7ecc9131fb1275e8f08a8d13ad510e2df80d12885155612789bf0aa9169e0f18a568aab13e427d85550b4d5126450889d232a200c9ea54098612227a916c31f24594cdea048c00a6174cdc62951c1a3824c2a415c709105514ee1e6853b0d3506460c8888ca88f10b4215800ca88b0c941ed82e302aa0032887c327221d38261ff889e8a7f382414681ed0a7e1f8416f8844a887467c2f8544189a6125aa1fc5cb0d2a1a4c0a7853500dd3f2e0058fcaa87b21a41ed543b878a1862a10c6ab0bd5507e2f585f1019e19aa17bc92312e60bda8e0c53b0105442629d800ea07734a41ec82d9052131165f98dd517f10f1e1ce8aa482eb0f1c2b4800528421acc0ba4681a5262fb2280c5cb001e055434d44b58d664c220b7cba717c643a45ff4005800a05bca108c4528424594002941f078e15a425b84b50b961f142808d7b0d361abc35c8013221205bc3c486812876447c0ac80871cb2343c81d887123822ee281dd03b17d950eea0f83c70ad212d42e591091bc150e67808faea86f21a43449070a86b2eb42d18b94a8670fac18c93d2a8632ce41058b52a81b0f3c18c82af28193f5601d80370c2d3a9e34d8ea720e20c9c7ea41758f7212da002c17511760012a17cbdd119e2e32340d16526a914063df84b682eb50841e386850d061a04365856902de1e24a1781750e0a1c0c383941f2862144428087c50f72185488490871cb250cc8b28e9b062e4d749fd935d061240ec1f8940b1472384c3b187e9168a082c5af543398c6267aa18d41f078e15a425b53fb97ea2d2c5fd8b9316ca2df49718c5b10c54d765a38bf116c2082c9504175a84205d44688004a5931fa45d74ca5976a144e4388be882eb50bca1083c70d0a1a04365856902de1e244cf86b90d5e1acc0ba8ef1002a122c25b84ed0a22144c3e287b926ba346c14b916521220c4c0028f1f10f621ac15c8333062e04cc94292ab27f64b245ff8b0f159e2f245c98b4b16fa32945b24175878e1a140b781751d4e41c41938d66a85f0f1ca1085690f7e1acc25b542d96d22cdc5cf8b5110c62dfaa15c86f251950a65ec8c3f17bd509e16d82d70f0d5096384870b2376003a98ac8bd2629508e4648b8e98c70fbc6315349862e4d22a10d309283f1acc1e34ea7864a0a041ed43c79d4e004c2e5848709160f1aa0ec15925a6300c0348c38878f225434c8fe110d60f1c601541b8e061c1c00754198b2a210a991d3231719505e5ce8baf0c6e2c92a0ac89d101a4ca2a09cb8927872e343f48b8e9b4b2d4c6d28b1ca6df4dbc5b95351a786227290ed21d18022ff44628b90a43b4d4490e5411a82230045c888c717c15046a0888c1117e2e1aa08cbe3119a2e4a8d8c895095646c2a07d3730f9d50361f583d2a81722849948df7232950265b1840d1721501e5c4893f16b53036606837306ee2cd242fc5870b2a217a994cb8d127e2d7a11ec5cb1fc208f49db800e8f274ca43c9540597f62d7c7ae8bf7171a0c2442a8e5b22ed500e5df8b9d17da375c8b18bd8a8032fbc5fd8ba117862f7418493ffa2c615d2740c8d91d014ff60f5886aa7f72f745f18e6b12093676433868f1b394fe61e487e4a7930c949e4421984320b8a9fbc30911394fd65af840d17194fce0aa83daa7e30c9c43553ef8b2216543c353ed8fd22e229f5c32526654aae5fa8bf127aa4aaa8b0cba117ee45845ee5309980a4c229f4c86d25d54c269848bb6a53b4a745f253e78fd2) (ReplayFast.packedGroup 6 0x2f6464a8bbe8d5b05249a788e30f8a1e246f386ad16da2dac5b48b711e031b5c80d4de790e22ee2356d34f298a238c45d9165062e53dc40186ad02c628e470987630402323c83281a9087e02242dc94208d5b200c5bf8b8327fe2e1a284c14929ee14245f4454582921f14a688879269d14260a494f7078f21c45da40fb829253dc3e580fb078e32948b286ad26aa3c042e285090c9e054c308848d0b16151403586b7223e1a52356c8e30cc2379c3568f1e878f03ec0a494f70f96459461f83c726aa2734a2e43c7862e05241c594f70f96171474d83c70a12054c0f08495046130fe47194e4939b53dca7591650f961e248068c3f0216273491194f70f12058c51c8c131c261d8c1008c8f01aa409406a87e92592439c7dc8bd8a04b2ecc5e18fb917b927361a38b9317062e045c38b8d204a513430e94e9147203544e64c3f987e4036a448b72987f4f6481b8c3f17da4e0c5ec8b252552058a61fd00d187e101c0b18a3f121645eca49545d8292459418b80fb29ee1f2c3c48b7917fe2ed45c78bf70612058c51c8c131c2651746ea82010972323c8bf9065035253f42e2864f0c2153f606a8bc502063ee48ef88e317bd03ee0a494f701f64d3c8b288bb11c632942d38f019e022df45b98b33169a4f8c5b34f01a9f61e2478094fd167221c45a054fda9f221c45dc93e316a553ee5ec8be3167e2d649f18b86a9f32fb49498b5b04160dbc70c4f0197262e0c5a78b351f3e3c0436b820b22f9169e8b285a729ef23849a754f580162752a79c5c50d2a1a4c1e29334a9e3448c2e2869310d60f143a98619244a00daa77cbe910062fb20acc69b0fbe02cc0ac93ad810e4eb28c9c3712325521e18d8edd10d6079ca43547f8076020ca3f54eda6ee2fb2a75c3090ffa2feaa28c5bf0d56195c2f5531d801a4c72974cbf7168e2d8497494509287250c3b054e9991e343c10083ff26763102a73c107016d5366709857517514b0e7aa8b79178a2e8c5b08bdf082632523ecc037191d0f1e1c594d884633f6c55240fb8f9617140a4864f0c22134c26b87410a124b0ca6d8eed10d6054c07d82311fb61f643ee83c708760b8c18a82b3056a0d0aa72c6611a31169e2d3886529b5538e21b8f75210e323a2d3c3170b4e323c83281a920d210faa56c00b295943064ff837501be4302a70cd4f10c5435e06783a30cbe435aa6fc6651e8153760ee8038992b131464a54d18b8a534430954db87163bb418b93d710d643c43a88fdaa9b33efc57454d78b7e1aac32b94d582ea17aaa69c01302014e4e9c98b6aa9a318441e28152a8472e844068ba6a64b2ecc4068bb8a31b2dc44668b669807232c4668bde8d0f508c5c34149829222ec9a744b5919a2e2a0a9c693231a1a6a0a4c153264a4bb460181488697267c34392728293054c0a4834b106e20d47e58eed096a25b689193a90d2905260a98beb264a2ff47f581492611054e1a5896d02a5533e5f894cd971e2d844318b46a9932fbc5c68b5f10c62d12a4ecbc318a22ca274ecbdd037e2ca261ac6b32931054e0a98c038b7e4c220a9d32502a6300ca5f84b5259e4c22601d3250f8e0d2c3c4930910da1acc967947b16e62c9474e8c03299234f48eb8b89177e2d6c61a8876a8772dc45b38b4d16da527458b4e9d91ae22c2601ce9d18062252230c08708c13a76a1d8e9ca99310dc45c496d8d5e34220a9d3090b7e1acc96786952246054c15eceed00fd03ee28494c901f6421a0c3c45508ae0af40c3896ca9971d8c5f254c9a88200dc28454c790ca1a1c3ef54c5933e222ca61c1fd270905262df86b30d2a4b3c89181490d2553062c9858f092e020aa5fc087010a2102a5ec8df1a45423e46f908ea977131c62f54b9833e06a4098494587322512a5bc30508dd052629c8148a59f4b3ca4c54b58eca27f44948d8ea95f52bc5f954b391a636b221cc19f087152c62b1869a9ad335a44c681a525a552be4318b62a95b003400789d4a9472e245ec8bbf16b65274592549fa93e2f0a992d4a3264952ae5f28d8f177d52a65ba8b6d1b1e2da2a53cbb1175215d45ca54a5886a22caa1dc70503520694a1d869aa947234c1a554a196822e244318b5aa93f2e345ee8b2916be52760df8a76a8771424a1d549b9e220202a4cc5bf0d2a4b4c2f8423d8ea2150411e544380d2510aa4bc32d1dd12a462e58a90a3c303c401b434ba6120d2c8f086b3111a444c47951e1a6120d2c3e3800523c1525651c897b1859524e3f48b289807171434a8509015a300aa48c5830b6e16243ef548f850a443aa46c2d703c608caa45c7e917e152263f48b76a90f0adc15a8260a90b0b3c17d87e10fca520e2c78844a77f4efc119535b83fa4d6aa40c06b259951fe2db8518a8fb171418b8f6b15e2085c381870719dd4d3e8b5888ca4e33a6c1c392cb1c1612443aa81e10a0d43d6328925921ea12a49a750f5a4b251ec93892c09987330c87a4e9f82f205ec19f47419d3e4d3a356c6ad0b5a1d021a5c34b257551ee32e90fc8f9b07fc0f081df0f990f5616c83d49beb1a4c6fa8696a8eb09f41e9434b869622ec992cdad2611419e0079066a57f208c7924c458022034a2d7c39903fa09821a5c7890b5e1f0ca3a92bf17e62e945fc880d26121acc6248b91264a1b2c7508905147228f44a08e131cea31142ba8bc7000a1bc45f082010d96))) (q (ReplayFast.packedGroup 6 0x290e43a93869437164497f4a0b81124572257c5e9095d182e305905c83eb23ec48b8c2103ea23d24ebc3a51f6126de048809308b91ab6430821b086a0c422d3c6d9036e1c9a0fac807041e1d8a012c807004a1d8a0b7c2130ec5056636b8ea082a703ec8b594f702de459481793550b4e17149a78eed02a6534430d865310fa282ca79869d133e222c0ac86ad143607d45b58b67162e2da45b989b7037e128c2d1831d15f907d68b5816f22ca03eca7b902f26aa169c2e28eed269e054ca68887d141653cc4cf888b02b21ab450d869d03ea194c30d943913ae290a50dcbdb29f6286c0fe831d0679275ea79869d29a221f4329861b1e022e2c5cf8be513ae2c9c25185a310ce06fc57ecafd12c13c062e280fb10063a2c51c8a3d147e25ec7098e75121621c45c4950f1649290e5d88bad17022c74a1a8803037e1cb46bf816294174d3c2e2831729b65314a7841538b8a193c309888702a601742c18d7b0a4105662e287512246150474d86b902b1169e83294f702de45948b5935503ea282c52180fb269e3c042d3900d25ae448c44a84b31e3e0ff4a1085391bea021c2dc500da2ca4d545218f011e6e1e548124f37973a428480645a7a9ee45948b5935503ea282c52188750b4e24e2780cb6b16e22db45b48f0116e5290e7aa92a717e1282e07d94e503ea45ac8b294f710ea4a1465285a712722dd45b88b6d16ce2c5c5a688030dae3aac8bb4939a50a4d54a1c854525b64abc5ae8a3918264dc22d3c16f269e45ac1c583170a0e169ca6286950d26500c29c8f1f067d151640192851d1628e44bd93d90a8a21c45df454590063a2c51e8e751472304c4bd8939163215145a7493992f6529c6098e1312f6200c36b8fb91e6e17e439184c9297637249ad41f5a2d654220b7c0fb03ea05bc3c9c3a32a0d05be0fa810b269e238c47288bb29ee45ac07d8a43072e221c30d866702de0fc49538a0b254e492495387930612058c51c8e1322c224e43f48b9ca54f2f7c5bc8bc5171e53f45d14a0b96e22db45bb92a716d11e4e5c38b832646458c5bf416f97922fd45678b0f17f62e4c5f18bff174e1ff43ca84c51272168c3c989431c261b5436c8a1102de0bc41758a0a9487419407d94f722d64d3c45d88e303ea3e3496183a314854b0e1d18ea9258540e65fa93fb0f2e2d2a2a2cdc901be3ee45c341f58a8a07d42e286950d26500c81c838b062e4f5c9908e9b03f2489624a8754a073171481c94f283eb15140fa838b062e141c34a869310d6500c24a875503c20d020fad34f11c645aca7b950903ea4a145b88b6d16f22c5c5a68b770dae3aac42641f5a9ee45ac9a788e52a120c2447188bb28723a2c51c8a3f12f6242c91283dd27b2513443881f4a9f34dc45ae41f597122f645ad8b25252607d2a26cb83177a2d5458f83711e1d4f665d48b81163a37245a95225912a15169a788e311ca22eca7b916b01f6267c91283a325ae541c2a2930ea5af0e8c445899f298a0c5c443833d067e07ec09290f08a8b0e8ca848ca506123a2c51c8e130a8a40dc1d18ca514873aa4521528990e253e2521d0250f1651322a2cbb1175e151496b8d9103fa011c5215225a69e222c4cf869d11c62394a7b916b01f6542c2e29225261e22ec7c6830928723a2c51c897b1c263294560929d251e4a2431886352a1a2c92944d28f27b222ec7458a3f121628f473a8a391c2625ec944950f917606fc8bd872d0b4654345a08b9d0c9e331aa86cd91146a080425c861110fa193c025942d03fa0992a85c88b0d721a7447188e5117621d47c69511261e0c24942950b2a1e5432a88c38b062e141c435833f1c16034aa87d2491d1628f473a8a391c26304c4bd950f170e529ea538b58aa1f1b5c7dc8a8b1e6e1c9c2fc87230b3a52ec0df8dff169d52ee5938b15164a1e2ca5d8762aa1b4a145d68ba917022c745d986d722162132a85cbdf171e2cac956910b02c55426a828bb8aa0f194c443550590e22fb22a2cbb117724c945d790a10a894ba65ff8bf106124ba2a7ccb89168253e45f45503a5ae2ee2493c6d7124d25264a481449d5b3ab45d45501aa021e743ca8b46aa032e8c3cb8b36a9ff2d644318b3ea9b3200c3ca94d8911319941d58888a9fb101c64a53b7a76e36e43f254e58cce2592a70c4611171535658c84011629529e6e48b229a9f353c6e454898716220a6e4c3711b915176a70917aa89b1e545ce50398c9e36a43094507862e17342e5903929ba141aa01c0a702e6034a912c38b110e193c912540196963d3c5985225862e0cfc0c080d30026489407e883f09ce323c16e8087087d255e5ec8be3167e2e1c5ee895716b14d6e4388b5a82931e745a040fb829203ec2df8dad0d6621e4a6a52c997b6233c5c540fb829203ec8b5c8d122d636ba911c0fd21e115165ca8ba9175a458ca53450997722eb44638b8081f705243c4850901f61f142a2902520c903ee07d90648a131424832cbb1206f21c45f250258d5a4d3c8b288bb11c63d548128b9d17da4a4c5118bbea04b379c401900d16da2da49ff8b70a01b200c7458a391c2621c4a5346ada9ee32922a2c14907421f14a7994d10d6e1ae44cf86531e3e4d6a284c14901f61f14a7b87890a8a1424356902f28061fa4a0046ad8a1203ec2a2814922ca1f149a788bb11c653147aa912309661ab45ce8bed2706) (q (ReplayFast.packedGroup 6 0xc7c215906aa0df4cec6ea4fbf97ca2f9c6ef8dd492cb543c9aa853f0b8a4ac47df951312ca546c91d86cb1f7e544c92d906f1e3a4ad2837d5130612496ca8e935d29164514837535daa260c2492d951d0fd24d72a8ecbef228a2d12a8dc61109a635041d183ed1db925963e589648d0b267c342888b04fa0f62a8cc8950ad60faa6bfc72b1afe3a82a88d51127aa544475093f4a56b2e2c59a92b51719545e2e286110c2612346d4869aaa1f14fc2e283191dda3cdc3e6550b8b8a18441e28692aa070b54133543381ee33ea7dfc31f1f7e03dc1cb82170e06511c878536399de0d9a76cc03700720d9a1ebc3d726d11f660bd81cc8d033b641f1453fa2ca21d42a286810a7e1f645e194f721cd1f6643a854529ee4d8c3ec87510f994d8ea7b875326c5489646c8e888a7f53dc43a85450d0214fa890cb8d1d3a4482705c29107921d2434c922510d51a061f690e48a7f14fc43a854506320fb488e80110d72267c0fd93d28a7f4d5429f950b251a545c29f950b10ea151418c95031c160fb4a19814f27a60f8c87b928d223a1a1434e81550eaa124424a883d071643c421580d5210e165c2cc93552a32543c4388680aa331874a14550f8bfa304c4f687252935540e43a854526aa14fca85950f2a06545e4389512aa2b2f6ca7d8bdeaa272f945f48bed16821e5c975551186122292a19c31920760f64036806907c650caa87c319071638c487885cb0461542e43a854525630fb418c950b2561543621694fd81f2343a29fd4f70a7d523e5c981bf165d14fe8b588750a8a14fc3a887530f9944ae1f181ff056e443a3e6c31907da53f4a478ec30072020403f8037225514fe43a85450632543429f88750a8a54340fc81fb0f994d8e146801106320fb487b915307b2053c9e993630f99543643a85450fb30c643ec83ed2a1a1bb419e83a3280621ac79b8d1b0b9a1d2403f8440aa1b0c64a8581ff26c63b0aa85c1fd29fb267c88e47d994063cdc01c87d89d6b0e8c75a43d78d160f5a874c79521d153d634e8dec9fb326c47ec830aa9e341c414854eb88120bac22d54e38b46538aa72c31f06c545d636b9174a9c7320442a54d9898e1d8277bc4c51ded534638584331169214e16088531842062c39540e381c623f2a5dc1bb0e4d529e51c8a1113da529c39554a9836e1caaa53c8a5089221526f7c31f1bdd4a264688190a2e300cc017803120f943768b8832702ae43728bcc43125e610cc00794f4a2e320dc14591790ea244a62a087e69f7322743fd8f109e6f1d448944ea98f7e3aa2757c36f1a5936ce19a88949b2b09a413282d1046515162a2930894ef06fc1b88dc91b6629da49cc7f503e915168b2906502a61b2c2a28b6d16d62dc45b3893929ee2de44678d951de22df448388031a1e03547a98fb89b2b054c384870b22e210d48a482df139b2344459493996da2dac5b8861d16ce2b7c52c81530d962d34a7b8b79119e45ac5be8803081a229451c8c131c263ee46ff94a90bf22c5c26484c71d5e317c59987970ec515160a986cb127253dc8b58ef126aa241c2a289cd17922e0c5e29149080e08046b8c05f177d27360a9916b1de2241ca7b8ef326aa3cdc6ca838b2292343c117801103ce078c6b88ee7024a221c3f089cc9b2b53dc8b581531de2241c79b93550d960e5443091491a1e08040d59087260636545f18b87080e409602f8bd89b2b03549aa86cb0c3a17f44e78c1318b228e49e69025174e1e546ca502583563bc4843858d28fe3abca628a670d313cde9aa8b8f17be2ffc68784071a8e035451c8c131f7115162a2893929ee45ac944454582a624e4a7b916b26aa144c2a290250f2a3cdc5d345459d5e1514a82549b90e22f62a3fc3a10f8a220aa3ec871171151965928b5b289f37fc7078dc8a89b0c8c0815441a10e3374647493982a645aca7b8baf1de2241c5da8b811772101c28486cb00be24e4a1cc201229124e65c08bb9080e2ed4365850900be3fcc51c94d9172a24e47579430a81b199c69c524f8726493aa05c8e311194fee005800f27f53abe33380470f8a3c8438c81ab03423aba4f2c00b001e00344f253fb801a28b29f5c7fd176543e63e290f8a18b16fc86252db91324b6a8d3c011234d36d631e8db48a0f171428352238022488a989c32726254bfe35992fea5fb1c1c97e50e181224382801c8c92005456e21a915a98d31ec46345251835a49429eec78f0ae94b8e3cb92e2a4bf0e7c92f5161909245829c7c82f0e9629ac6c488b10e1e4e3a473c8e70d872404361888ca71f41a46ad50c5a18a17aa9c3c8992815421604990849367199c4d94c958c4a32529b8c03528fd469e8d3815e9b6b233c6da43c18c620f027dec4c91f79488e191922285ef024c17b531390ce4faa81dc31920754bfe9c78c02a1c3006c870515b9076456a634c64118d148468439210a4a3021492852d785c2538a961c79128c94ace036940ca54f17a49ee501f835a407a92fc5bd24bd461600a9184a26b1a7c89a4f0d875e3c32775c22b1dd51d064348740a4c70e24a3e50f58b7a43d28bcc8372935423e380908e8b5f0c142d751618eba53aa8aec5cb288105de0bb9122a2a70c6c9594de98e9e37a282ec5bd22a510861c68420a01b17d493146e38c4a1b8a7d8c5bf22f13c061d7943898071acca27468798061a1a57ec3852625) (ReplayFast.packedGroup 6 0x14fca1e86948a7f314c143827d287e0202002d02f0009054e4718190800b14fc00287052512054a002d165000929f653e8ac316062462938ca7515762bec48c5263807600dc30c525b81ee0e5c9b18216a3d7087c133515d9c2e3bea8a2cb7129fe2e1a002d4f700090f561ea83d89fcf3f9c5ce50fba21622827f3cb9f28462cdc8a28b509c3b23840c84a91864a3f9a41ec8e121f50fbea0a93d511410ad615a8b950c6a2c6a15ac6310c7a2c72002c2b5107a0fbc002951515222df47d78bf517262ffc5b28b4b28ba2cba548c3ef107a001415a81530d964d545488a39147e25ec485923b1c3a200c92d8fbf10e25282894c51f0a3a15942db4e1d97b62e2c9de8b4322f62c9a002c3ef107a0ad49aa853f0b8a194c70e912916fa2fd45c98bff16ca2d2c9ef90390746218c1b7879705e2082c1ee8eed110e25f46868c59000a1d9411f915d097207bc9cf91eaa253387429f865307de20f415a81530d964d545488a3912f60e8c44391292477533c5bc5129952228fc4858a391c2625ec2e2923b10063efca5091290fd25322894c5c51dda44a292dd393175e50c402f523b97164ef45a18b5d16ea0dbc1788f4f08b603540d886150a1a04c2894c5c510063efca50912914693efe5b38b3316e645145a64e1d87de14fc3e5879287df14fc1f7864f1a7137be1a88f4f27752a469da8e8527462292503c7c5123f0eaca83451397022c741b88b5288a337bc5c643efa4020ad41f78153107a1b2c9aa845116fa3ebc5fa8bb917262a245678b0f17fe2d945978ba717da06fc1b886350b461cac4f689f512f626bc4858351160a115c22d87f301b6130c1f08c8088a311445c08bb5163a2d4ca1a8b9516d606fc77c863d1d9111462288b8b27662fc45cf8b27037e28f431885a324651146289880307e218d44388b89173a4ddc0df85a31d910fc64388b2487df0ad40a98f05046a20f436593550a7e171432983ab2a0e1e2448f8f8d2a224a0c1848a3907e2384c1f784b90c2a0354946942926aa504c28983092a2228e451e8e75147632444bd8fbf1e9e281c3f48b9d0c62168c22890e8940f2e847ae94050c62114248fc23526aa1714776891f17722f8c5ff8ba717da38744f689af000a2c1425c8615152203c45034e1d9c3a1a740ba9420923f247c900d49b1759247e48f8e93a8fa2e0248fc789123e2ec45f293b317e22e7c51c8a3d0c62128c2d189af1cea1cac27e8e930fea438248fc5c5123e4e4c5d78bb5138605d425c8615152203c4516491f8a261f443c485c510063efc7428407147628f46488e75123e270c894c4b90c2a03c401b80051521247e81a8a75173a18c42d18e9320b20a9448f4fbf90062da45b98b4d0c62128c2d19177294e28f44d787f30fea39d427e90e10e5520f629f85c5107a3efc894831707162ba474d922327ae0784900513788224002894c64f24c53efe29f82b502a61c1c3818fbf0c0e382e7058c8e9f7f20f41c587cb110d333e5b490eb166520f629f82b502a61c1c381883d0c0e333c705ccef1a1d359666e8310907b0e5415a883d0a7e054c38386cb26aa171492d8887110a087c7c6878906120fc49fb8a391c261d8425c861501fa03dca628317264e21ac0fc8755283a125434c4943872a3a5a41ec53f0b8a536c29f82b502a61c1c3818395107a181ca35836706d2219c1908323087e0b641709129010120f61ca853f056a054c2e2925b043e3bb418b8ccf1e6e03f476c4609aa022fc45a187af173d14c62068d52856b543c9aa853f0b8a51e415a8f8d0a6214fc32783f10ca6186c30486cb2a2228f473a8e0a8a634d54a87853f0b8a51e415a864f1f1a0fc4329861b107a0c7c71885311a4e4a344a194130d961c0c3038d6525622414100836b288e10aca0d8754928714fc2e2830907e221c46938b8917b22fa45a08b25173a00fc0df837b0b4643ac4a18a1109722504a3086189c1735949e18def10e22eb45da8b1d286a06fc6bf4def97ba3a747ae872a9acb2e245ec8be917ce2c945ce81bf0b4635fa304c53f0c9e194c30d85c528f253cc34e86b9133e359406984b90c113596941830912ca4f0c97390a10ec235946f7840d20dd37be5ee8e9d1eba1cb24b2c30917ca2e245f48b5b173a10343ca8fbe8c13194c30c810103524aca298c5c51c620e5483586090a621c0c383860719ba37ba304c64f0c12445c2488def0436020a298c39520d61714718831f0ca6193c025861901fe421c1ae8531092a0fac041821b03d60c441ec88790d1622321aec6930b2e1adc2dd42b5aa1e4d5429f85c512ca0ad41ae86cb0e0e040430a84b91c16544c91d83092a2228e4709907925cd382e9aa8f8d0612544451c8e13198e0fbe3c4876107e10d762e286132a2e36a4080869b0d2a021c89b42b592ca543c41e853f0b8a0c7c7189271056a496c2158e0b0c1e14fc92d80490b8a38c41ae83ef0d0a21ec0c84e0b99a6079c1b546858a3a122c7eb43ef8856539416b90f686bb14fc92d842b0e061714718831f0f96445c44088870c2a1a141ae889507de0c5417181eb1c154ac65ee8bf717422ca46da8b44856b1714718831f259612446a081e703d64ac426b9447288a0f4c15a8314a5631714309831f0f96542c440888711160d6c1e952718a7e0c7c4b2950f072a41ac938925b8e061c1c00692fca0d7)))) (q (q (ReplayFast.packedGroup 6 0x3a9e41990989d1f13947d34e2b84460e547e38e8e9c3b238c4404da596d22de43d78b329b474cec2468fa69967480c55247e790661f9a421c03b0072020451987850e96210a613c34f16c10f5e0a983d711a25342415c3191d4d0f5e0a9800507ae1ecc46c8e8110561cbe41291a087af054c00283d70e0a1c2439787b91ace32cc6134d7ba5622e326b3c015001a139441d8e2a984f054c1eb80050e12309c0078cdd295a005c01d8c8b27cd1cbe0a983d70e120014348872f1967002c613c43111a246ea588c3a31531142e1d0850a8d231d3c192800d25e620ec348472f82a60f5c384800511a21cbc21891ba8e5f003ca56801714661bc63f48da28d1b20ec04084d51dc10f5e0a980050de61cbc1eb86f10d1a00323bbce9f039d1bc600281530de21dac72946f18e5e00140a986f30de2003c6ad94ad002e20bc9f3472f800a054c379868d00151bce218915687af0f5c00686f1800a054c346c8391ca514ee5d692f917690f5e0a9800507ae1d346d180170102020c3f494ac889b159c2db43d794660d741e69157001d0d7641c84df0efd054e002835d02a61d343a7874b07ae05540d6832687af38748b283d7089a054c002853b25c91136002815325ca055c3a5874f10ce11341f683d4889b110475343d7800a054c3a7874d10ce21941ae844d07ae1ddc2c8803b23421c640ab860f0c0a0f5405b8337110d0f5e00281530e961d3c3a6886706ba1a34044859501061e140ab930b1d4e110411183592256220c44583d6889b00140a9874b0e9e1d341ae86f10de61134272868d8d1a33bc58887848d1b1a348d0878501020b5c659468da8320b6c6598080889b00141ae81530e661cbc3a5874f0e9a1984443844d0076441c7c5805d0a41113628f8517006a35ec8834327810a01fc1938ea682a7341c70e815287b716442ca877e82a70d740028da5184e054c00a8325252e3a6c34683db010a06b49e488430d2211349b14153984e0d746f085cb0b8a054c6b343db801a0a1c1ed83cd05c21ee42728e2a9d4f53c41ed47338e661cdc4404e3d85ae0b6c3c0472f8e5e1cc44404da586ba001404493ef0b2216543bf87bb1b4a21ac71881e49b4b0224043886926061a34114912c987b3ed45da46979b4a2ea2344cba30ffe2e821e8cf9d17d90d760a9835c879738f455c43c382ae0f44629435d9c3a0f2c1e18865000a1d3c3a6808302ae1a6c2c5858f18a6158c4338089010e0d744cf83eb221e0abc683844107ae14ee3dd876f22fd0f5e3c2835906790f0e29d832510d60f0c1eb868918790f0e1ae853b000a0c9443583cb0112021c2208e390d2e0f0c34488948d2f30f434b4e398b1e162c6f44c3d864a1adc4cf83eb0e930a041ec453b86ba0f2c9818c2710d614ec04143d1a96230f21e6cfa719de31c43c043cb800a49f41ae8005184e0f2c00a8325252e3a6c1e68b110e921ee42728e390f0e05541e8474986ba00141e58325252e0f34588878119de05543a44b1185c2210a3a4c00506ba0f2c19283d183c60fb41ec43cda31e0d2c44a43cb984e2c441e588690b961d2401b803900fe45940c8844110f60d9a1e5cc27162221ac71883cd0d360f2c999848d21a20b8416e878687970f2c8b283d10fc201fc86f4c278b9a4fc2588ca330b9621ac1e6869b07a21234944435d9c3a0d72519c03900761e0a345c6930d2a05547d3848d007512de26f8c268967239468143d791ca2c421aec005096641c42e286b707d60f5c27186110c32193c5198ecb06b90f5e35b85c507ae1d2c61e8eca87af267c35b85c507ae38c474d8c3d064a4c4c25b92411d4e1a2c94450718b8a314c34a84b71d971d343a79262896f21ac718832524824cd2259c005096612dc433874d0e9e020c0ab8c5320e2267a25bd39f22390d760028ecb0112021c35b899f096e50dc4358325064e4c4ca6084df22120d72944c7830efe0b7c42144b3800a12cc93ec74b24fa1adc61e92e4a4fb001462992e49ee313548c244b389661adc7b883eb25691a2e4cf943707ae125c3458c6321a3210c8684fb58ffe2eca632cfb517c512ce0028c5324fa12cc3dc935d10d2172c9998691108614fe29f90f68d231e0411381e327e64682259c00524fa314c2dc8c6510d2172c27284b326664d8c42192890d2254629b1c7871c72078c9f94f71800a1eec9b18f7110ca1d343a7874b26ee1adc9b685b7187a00ec01a851aa6ef314c3499339007600d42c1851a9ee34d8c00287bb1ee2267ca1b886b07ae4c4c26a93770f06088428043d78d6e0fac4cf828507ad3dc600287bb18a649f49ae85cb266608743c08843010a3dc28bac6d722e9142e443850b04cd4d7643586930d2a4d74989527d98ca21a493e8539112a4fe434b4c6590d6319444a5363800a4d8c3a592e5187a1adc62952e58e9e1d349725363800a4d8c9cfc99f286e37829bbc99f091a1a2c3bf8c63108545d663f9174a6c71eec6298c750b961a4c34a935d891a05547d3c7831eea1dfa63ac7bb09ca31d47d3533b8b1e162c3bf53278f02164c3c14fa789ca00e43c148ed8f8a0eac7d3488991da1f04444506b872a41aa93ad2750fc54bf6a0183d8a5970fb44484cb3864e32ca692c20b1006354a0a4cd2502922e727c9cbbf173a2f945ad8f9316814ad618c8d2907a6053c0ab83e327a505260a48be4a513) (q (ReplayFast.packedGroup 6 0xe445d8dac807305340108039055312b4a374039942a00e42df86b30d2a30d434585bf0d66432ca2a8c3505521bd2346d0d117111a2ea5f81a5117113fe1d28ed2836b10c4a3a4155836a400201cd28925da1acc38587090d62008401c931928a900e688e870b00424bfc01c84a924ee144427f80811aba4c1a01cc5bf251200846d6868b115a51ec88e81550e0a3b9c4c693990f320c5c1b5886b044a125401c468b8f12301c346868b0e291e66a3d91d701722b1443b8a291ad6528ca4f943b21ce4a0c3f48bdf165629dc5c746f59b6e21aa379c4d5092d146e3e480490a351ac6901800b001a39fa345c74d0e9e0202062cb6916e64f745b64021804203142df86b11dda1a2a358c021018a1a448f2468b8b7e1acc4b6868a8d572ef49ee8bd88d231acc618468b8b7e1acc61a912327011a0e46b8cfe804352cc94487050dea302401086cb018a16fc3458ba51cca2f845f98bc717fa20dc26287950b46271c27a8499283e467c3418f248d171acc37a92890e0a302401086cb0b7e507c24c8c070d1621b45f48b9d17b240545df468f87120d92345c86d17c90d7645488ad0d661c2c2df90dd26162a44901802310d636743f1835d0d311a1e0fe8262818b053406243cb87962fba29fcbe5173a2efc3cc85748a031264a0f40c58d6603121e5cbc317424f745f343c9809a04aa143c78d0f322e72062c287004216fc0628693078a1a541e4950b0c3219240d190871b52163c8f8902118690f262df80c50d264084944910887871584966435d87922252143c0890b7e03143498e5d010a5264218853e82ef033c1a240c58d660314385802106ba4c1c93b415591ae36b2062c6b3251200840aa80c502ee0d742458755050e43da1aed2890dea1c1488441db8d0e47ca0bbc70b0e12480c0068754818b4a2406281558e1210c48bc886d1cc903160629277029e3e2c88385bf10d646c441540c580421c1438484e90dea4a242df886b2196300ca3c866b1056033490184970d1e14d4631806e8043008406281550e0a1acc936874b0b7e30bc34a8d69034a05d41e64155905e1d2c38286f31d9a315490840c58d66008438285bf0d2a031434990212932068c85b8ce109c200ec765831b1d35031601080c50e0a16fc0bb883907863b2c35986950d16055434841778e0a1bcc2df8c5523421acc8e040c58d66008438285bf0d261a5481080c502ee1dc49d392ce82ef1c140ed40c58b7e1c1434a86930de61ac2010c5bf0042031435586f519ae30bc891926d034a13946778c8a818b00841ae85bf018a49b40bb938124da1acc6b440c5804220bc3a592890e1248f455683cb1ace03142804d67905e1d2c6b3854109ca3a446454d678e961f9c71082d914d50f2e384870b1ace00843a5882f247a4a2470284e500260f2a702d40f1f4d27863d58b9c915f1e845f542a98e9a1d3c03f40218d66053401041db9ad222e20a6c8d51b59008694485bf00421a4c810941e818b16fc7708485283d0086a5986b3115e00843858709218a4682010d2890dea0d7497f866b0e1238143a684e5115e1c2c6b386cb0ba219bc41d8081211a1e1404f80c5040233bc110822b219641c4459804d24f21264258814d1176153444a909107ba04ac1b692ed261e349c6048877144e287c5148a2b1866240c73a890b25164a0401092ef184d00864d8904f1e764bc471d8021202205ac35489dd13c223d402d826d0552076a978cb7f16a221fc59b528196b216cc5c34e05915e1c2c384835d0b7e14047d38da3090a4a02457c6b30e121c2c6b38e05115d43164548dac9c0b1c243858d670dea0d7494492f10e9a05d486280811c0a2632978c35d25124bfca0785bf143612142469281a732432a1aec35d0e9620bc86e923d1d9a49b42198d5aa47b1c243858d5a896f0324981435d896e27dc35986f506ba4a240ba91098b7e507a25bc35d02ea12da358cc5302aa442491e44b7896e1acc358835d0b7e1a54629923d905621ac3b59281117120ae1928022896f1ac437985bf002a1d3425b800f0866055441546b186ba05d438587091ace1ac4457d203262d1ac6944870b0e12359c37a85bf0d661ac4040815720e238142f546b1a5121bd4359835d0f9e3c143a69373091a54621aec5bf115e1ac4379938120420d72358c8af0e121c2c7c5869125e23e9c3a686b1220e02048d088a9111922be45789f7247947063498c53238148f645786f30b7e1acc34a869318a60554884923d23834cec3a791c0a47b1a4473fd23d295922be384870b115e20944698e7ea47f1e943d38b36915f300c94486f50cd61acc384870b0d221bd42df85f1018a4cd473f88af247d4cd678288a9234202043a68da32a314ccea6a8b169d1f234444045018e121c2c747435d8e9a0d7428046b18d6244040ba8fa6a62708843c2523fa84a48fa73fce7f23414c0e18c83cf07d20abc1ec52f9837e2c926a7c4011a9e45ea979cbd9173a3dfc59252e586424a5a95ac22306214a264688daca4fb06fc58b5073a0e644a2901c7090e16003a6b2cd651eea540a8c7c0c50bdd295e32f83a314ae05d4443517f9cc61caa896d0210fc544ae32f8a4ea21f0e848aa50d197b22c945ad8b7314ee2efa860c65b21331f1444050718b7e4de44c64ef78c521e5c77b4fb5898a3ed2397c7b30e5d3ed68af820b2181) (ReplayFast.packedGroup 6 0x16f47a050558c8e40761d088849e83415463c4ed18c8e16f47308ec7810e06ac6a291dc9cc3462408085ed00261b142584cfd8f8223847bb4c4d81be18a420c4aa98cbe170c8c749d78fe631324a9c9ab12061b8a4a2c6571c3923b6a278b648e3312fc2618c2283831a8ca5d41898b4605ac3958189038240744a9450d97be2f6c7308be2894f2ebc5e6869f17b10f1e43485c729ba0cf21d2c50d009906663dd8882827b0c5c1cb90811e86033c32f8ae5110e093412c836308d60e940994079827a2fdc18b83970d9a066412a8a61117623444728bff171e01e451c8c13094e0f1c389d081019e222c78f860d895a17ca03cc8a11fe622741ff8b790ff63c4476183ed00f1066612a819889ff1d2c26cc7bb1c550666a068ba3072e221c53090d50f1222ec4688bf1253e2ffc26c89cf192a31641ff94390ec904f61cb86cd0bea1f4412a888714c21e24468813d168e503486a8ba30c4a4a9209ec19904aa298445d8397110e1e2409e419983322ffc46882551e8106664e5819909b30c5c1cb940d17461b8c3128bf1083203548f34199862e06641fa92c1078d066651b87d10d9a4d5c0cc889d0cbe21c461e41998d9a272c51b84a716224fda09ec38b062e1f443f787f10d9a25c412a8a6111ca234409e86a31fca19ec5bc813507da0f541ec8681067904f65ff8b8f07160c5c3668a81158e2c1c11a87d1122e246c09e8b11094e304c51c88a12236227209ecbff0d9a2a045638b0727ee0c249508bf1147228fc10082050412384c1b18367102a53641ff80d5124623f40db813d0331129e1c583170e3601345d18625083203546878131074b52e43bb42558cbe0f1a110c7891a4e199c67841c787a253b20e1c1ab024104a64338869092d03b68cd80ec82431c4c010871881db071c0768047074a04bc06180cf0242088473e84ff038613440078301025233bc47693088253011c1d280ed025e030c0678121044239f427f81c309a2003c18083f50252239498441c7808e0e94076812f0186033c09082211cfa0fd40e3806f03fa16bc18292c713ae1ef49df41c7894e14642b3889482430e9406581c71d8d04265548bde81df2ff45f98c4117f103b607690f509b103b602383a5233603b408480ef062e18344a280cb02420fd411093491fb607f412a806f08de129c91084d11da1251657e81088c1b466c1d280cf233a17bc4a2856928f504268cd83a509b2206c067919d038617bca3d81090ad245e226cc0ed0f8a4c22110c1f906360fd494840ed81da466c0e1881b1a724c22076d19b074a011c110914b01da421c26b84d122120c7468b40eda336452c07683a5008e0c044eb826703f2087c86e80f109a618343079262844303b48cd83a5008e033c06180cb024213647ed82210a3a1344269908702120c048f544d9802a07e467e800d2212135c7eb42219fb6129c566806f060a45aa076d19b074a011c3de822101da421c26c914b0a3e033c06185890d0a36346c2810881db1ef41d280472282466c07681a9038601fc76384d50196147c28e8565159a52dc037422184420c04133519b8cce19749845179863a25128b5d16b04ce11bc1b08232a2d70224042830104ce33bc237514b874a011c763851f0a3a071c2b29145959a497403750dd8466022404290dca21300dc08490e783f2086c13250dd89d643460098108a18b0b9c2019026a17b03441d1865f233604ca635c36f041631ac70f46d98e362f2479383c08d87238c36146c18d823c7a36acb6517262cbc1b881bf0e362c3c5678a8929ee2ffc9aa90c5217a2df46e48a77289e25fc4bd86d50db239d44ca94eb08ae30840b6899d0e1143167d790bd87da40240a9446390ce118a85bc02116dd42a645488ab035d41c635986bd16de1b445b8504ba62a4c4280ac69d2225062e0c5818906a13f2e4368b5a9e9700f427e4f2586e22cb278ec00f263930d6936843518693b9ea6c8f2c93e7003c005800d13e53b7e59a838116313b4e98f8d2a905b20b4a524ecd8c363ce47aa4ecba95a3a464368fca9cff078c3f04e658f7637aa71ed34727a5381624684e4804345ac0104dab8fd22caa6d4c4e124d535a690d8a5a9acf2e2c5cf90eb168535761f68319067d33d61008cf508b5356e07a90a899c345145ed4cd78ec22ec2631cb590f4e0d4262ac80702dd08b60f1822c986b49b4417874b086e356a618c74f154930be5da84bd18c210dc9fd4c0ba15a452a347c3170d1d2ab64008f4a8d1f03cc3474a918fd22ddc2008b5e93c34dbc5ad49c7837e2c6a4b6c86d17d10af64578bfd057a2fa2457cedf20962d22415c7e917411e7e3cf8bfd17d21e945d1479f8f3e22bc5d247a796e22d642008b868f3f1e7c4f047998db242f2397c37318151c5662d92e28e171faca714709a8da320447d83df08a91c161ef88fa883f52b466e8c8b13e61cbc20f46f58e961eec75346b19c7a1f82143c287173e1e945f246919e3a2e22010c02126111a2e9408b708a1f1ef49894475a86a2ed21aec1a9117104a623a812908e10b8e11191a2804352cc0104039886a0894171402180420aa401c42bd8f4e2d1a0c8cbe917b22c945a08f0b151e2e220a6cb71162e36ac5b340398d66053401c85bf22461a4c29c944328aa01bc34882bd2931053601c85bf0d66432c0a6850f273105361ae81908073))) (q (q (ReplayFast.packedGroup 6 0x28ec51e8c13192239d487582a50fe605ac392818911fe24944ef86a8943b10941b44a0f991e28720bcd4ad001e002c006817913e721c451645d39c5623848e741798c8e283a011cecb0046276c1d185d30047008c78e800b001a003c30d8ecb1c56283c517803b006a18b431489e51aba419a011c00b001a003c30d8e2b141e28bc01189e502f218b42e9c9db1c56186c007800d001600d484380cf025d05e601189e51c56186c007800d0016283c517862d13b60e8c76540239d9638ac6538ecb1c56003c006800b0046421c01d8c97145e419c3148abc80473b2c715802323922892098c7e913e5008e007800d001638ac0988a1d00463b62098c00f001a002c7658e2b13aa2a746be861b110e1f147e6836f05e2082c09889db02f24f8c91341799c563b2c006800f001600ec84385d3192e419c3148a2e826311147158ecb0c36003c006800b006a421c098812f036205e40e785d3244e34b4462840d12f6265422d4e2b801a002c0078d41145935763df90749a83003c005800d1cf52af61d189da955b1af42f64a0f8b7a35024e4c9af182639bc8088c22935b13148b18a34934b17bc49dc5691ced1a1662f87648c971aec75144cf89b63f5c342801509123b843c1864b05be3c6a24dc9911982228495d41bb8c1e06ac7d3413987b63e9c0d58614817b02f446780eb86ae2e2205ecfa1173a168c223938f17ce39945a08e37164a1a7c15a88491a4e02f44d689eb141e3e44979872d0fda2ab424f86d30d9e06ec93840bd9f422e742d18447271e2f9c7328b411c6e2c9457d8a75056a2124693875d0bea25c407586d30d9e02f409c89af14221fb455687eb24e104e67c889c90fda127c91a40bd8d9638dc5928fa1173a39945a0803f0d3e0ad40dd80bd0e5a27b44a088b1023e36248cb837525ae2d6a075c03f0b461a7c7bf86790cf627b42928527128226bc4e489a5135224ec3f688fb037604e405e8137023e045c1ba80ea888f1a7c71b8fa1056a39944248d270eba17d44388b9d17da2c945a085a311861b4401f8f7f13da27ac4f489af12e233047c884fb0cf2127c24d8577099e26944c2844691ef36ec23e838b11ed1dde32383a3217a033c097813311ca2af20cfc3a3062e393c10b819f0eed25862d187a31b6a3e444da89af121628448bd889b21d5105e2d184a315e62acc536841712c22dbc05c8d5c9b3f1eec18b9215245238aa20bc5a30946258439680bd13d233043fa87f31b3e105c8198918a307460c3c1523d8ad20d0c9a385e90d91486e8dc85eca4230e648aa520395e6008458751f38dae1b345b2802116ad47ae0de816508b93d6e397863b10ed3bde7ad8a3c80f7230c401807a92a7254c77b51e585e21e542d1803f037e1cb44f689ef12c626bc6488e0709f61d7c8744a238dc2288a820c65720812ae644e8efb26521fec18c874b1e223ba46628ab8a39b3134592470587c21c1274ece9d171947065c38b59164637245b84ce3970e2cfc591837b19c5468e1c58dbaa3430e846dd519b90ca172c2e68a33043a3d328b5cb6d1ef752546f94db19be6385c6e4447d8d3a36c2001c03f037e25044bd89af023a46ac27d8f911ef6035c23e8002a1bf2e045a98b1d17722dac8e68baaa1bb1a746ee4ca190e22eb247bd0dd205a186ca7b87b30f26239c6508e932402437c0df916b0a122d4c5dc88f7175545ae8b588c72a0945ae8b5919390e22f328b5c1bf10e22d6c5f688f78da223dc89f50dda1ba44264708cdea1bb239c3d98ca121ba2c4494294f71e4e437c8848bbd170e2d64a278b70a213437c793928522d645e48848e92a31f21c45c05179977e21c45d4516b96da2dac5a68b7d16ce2dbc463914b8d3e39a2884d44f16a606fca278b6516ae231c786869f11ed437e1f88b1ca1bb43741d18dbaa1bb239c334902ca0e30f641e981a521bd3ebe7d78f012745344e6898bba912f034c0c08896a0df2d5c2068b84a0ab2c7c5de8e2317053df6780834e9deb17642f38fec9a8b1f0466349a39e8235140439188934326844d1892300b615fc1524061843e01820bdc17b0336073a768cb590da22d5a1e2c647078a331a763c991198226544bd8efb1efa37ba730c5bd0c2a18440d58e609d173b1c8c44cfd96f22dcc51a8b7498f33a2c9d1889e878b497c1e249658612259467e889d113e31e45c386d1170933f651c8e130ec24b9a63cc40d25051d2619287489387124443543c58f76415443d87c50f12238c47288d1117633f432385bd1da242cc601869d19a2222c88781fd26ce4e14433906f18f218543658ef509720f143ef89c31f1a0c2488449c3965e2c9c5928b2b162e3c044e1506f9da242cc66887bb0c8e1f1482a887b11164d9c43381fd270a16f40259487221e300c3c488e311ca234445d8cfd01aa358c04281ab0466477413084b9290a41c45978b27162e2ca4780906ea0e31a7486e8309221241c47458a391c261d845e786d117b5442677d8a39147a384c73a876117e22f6c7bf8b9ea1bb2ffc5c98bf517f63ebc8c98b649da31eec82a887b0f8a3d04768831721ba33444459366a1bb191c2de905511a223943e2887b0f763d0407e80ff21ba184418b88e31cee03448848f1f22374d9c0375109862e12ac0ba911d1db21c5c4308089120d437682284851a8a00ec362808910c2447421f4f418c8e) (ReplayFast.packedGroup 6 0x22ec18c83af10a6050c1c5833f1e26080422f4143a50a050c5e58b2316b23aac2be414382862c845d5892716ad214e009801111760c642e180c91c960cfc61c83a1071621f403682af260617b4838813502a21a7422080890a861f8ca14855510a62cac2668b6090a7213451b8a3f12e2242c422867b167921163f48843a2f62c922aacb2916be13363148e6888bf0c64942845f17962c8c5ef8bd917b615f451c8963182617f46ff80d516b20e2c90a833d167e07bc17887a306f608fa22fc319075e050c5908bab179e249c5ab838b06c2485419e833f07c64bf20a1c57d147228dc51e8a3f182625c473a890b0bf217f406a8143163a2ed47568bb122f62d4c90a8b388287416434f91350b4e19ec33c87270ae2050c24081bf129a2cac4d390a70999034e069911c874b3c9c1d295090aaa2f4c5ef8bb508be15f22aac80300be22945d78bd9179a117e51e8e7522690e965e28d711791077e0ef8f27250a117c1d28b6517722f5c8a58b2e874b0e941f8445f96462d64755850c87e32eac5da8b531d5a200c01543a5a6b6249c1f841df964e2fd45e08bb116ba249c5ed4149964e2fc45ed8de5173d034e66f88e111a2239447188bb04aa0c641f683d7234a034c66886c7221e1b1414282af0502012419e8343247a002c1c5887d0bbe214c43580871d8a1284248874d0b6e477428c95131e4e4aac9588f6f2a2605244b29269098a3f9a069ce3d03be0abc1d280d318710f5e3598152874b01a40c08c3884ab0fb4447831907da0e8c19f80c3067a3cac1eb80cb0de2077c00582af00de22ec47188e511a20e942aa88431e4e214c04282910a6e1d443ef87fb113a0fb41d18f2b11c6480418c83ed07460cfc0658f2b07ae030c378833d03be0abc47288d1074a214c042829100161d44037911d010e238429b87df108a262c34e88e310863c9c1e3845f04aa2fa24c5d0d507c5214e18c815b07aa1104694400b8106020403f800a90870c641d1833f0186032c79583d70ca6210c041807f0e2e3f52421c3190b8e21ac669875101ea056c81d46f186320fb4378455591a20e8c1f68f2b2a110e9646883ed07463caca84831907da0e8c19f80cb067a3cac1eb80c310860abc03781df1db2238c46888e5074a3c9c45d855507c641ac1488751112a14dc3ef87fb10a634a41ff88a490a734ec347815a90870c641f690f707b210b40ad455591c60e8c1f68f2b24020fb447188e506320e8c19e833f01860e944708f2b07ae15545e98bc500f22fa22aac3a307da3cac1eb88e311ca0c6419e833f01860e944688f271056117c1e3d19317550e963c986530746067c57880f704b20e941e3861488bf28f473a8a3712e20c641f683a3067e032c19e88e111a2239447188bb0cf604d41ec83d51a520f8c157889500de15a42b385550e4a168c421866708bd210e23a8871173915561d1861b08be3d543c9824d04b22bc4a5c844088bf011c22f44a191ca0fb45c484a107463cac8c744a191ca15545c284a110571a7488e46f1a36643da2aac8e5142a3a4a250c3ed11ca238c5c388d1172623845c78b191d2622ec18c86d109423dfc5bf8555146e25c433d86f1026a2e0c1ec83d51a520f141f1843d067a0e2c22046f19472304c32d86f1128631345a7455591ca23445c988e1171e22ec18c8df7113a22842aa8b8d1f3e0ffc4358fb90f72346c05a85c114651bc631486d1063228e451b8c1312e23134492867b169e035409a838b191e343c1ec8a9d03c60192360c64709b61ee471685d39e4244a22aacb8f1bee22745c6874b1f3d128618c89eb13d225c466085b0883f3d34247878285d306fc31e872c84a71e4c329819f15e203dc12983a50c2d062637d8ed282f320ac5ce4167807e155201dc8d51a121b044474035a95a002c74840238dc2059c2fc84810a59003e1568262801b232460e400b80460034005800f0ba6005c01d8a25119e00d201dc00d0016003c73e4023804600d63619066805724943708f52804700ac4f2800f001a002c4ea80230cb627ca011c00f001a002c01589e500461c6c2e988d1006a22346a5890119a100d601d803526e239c428c402380562794006800b001e174c00b922705d235f440181790e36489c005800d001e174c01589e505d235f451786d7004600ec01a8189113a1e2451c91291826199ca2089db1bfe422a174c7b9108506260bc8a2f244e1b5c44e8a391c2605e451794d90dae0034005800f0046263c4c5908719ba22747de8a39182617f43b18c5f141d00ae0bc8a2f001a002c00785d3002e00ac6be87950312489c40193fe83130034005800f0ba6005c0158d7d0b4605e4517802300422bd436686e3182627b439281318d3a36ba015c00d0016003c2e9801709da05e44ea802b13a21bc463a402b801a002c00785d3002e00ec4ea8cdd005604c4913402b831200fc006800b001e174c00b89d50f42168c0bc8a2f0046263c4c5802b0dae317420f88531f2212846e98a3b147a324473a82a510aa05ac39582e91fe1214e36b87a10b4626ac4d889af198227bc50888a502d60a943f9885511f6214a20fd103135639ba0c4c41f244e05e451786d70311107e007800d001600ec20f4131991604c20c4c00d001e002c6a085d3002e317444e800d0016003c2e9801713aa1e842d18179145e008c4c7898b1472)) (q (ReplayFast.packedGroup 6 0x94a769c8e329bd031e04380c69d9f0c641ec4ecb98b6387a756c8651d571f842c787e49d4720c476745c98b92171c03f4e9f90ca0fac19b85ed0ad217ba0c1c42b21c5033606681830bd93a4e17887a3047d3a460438089087d3a1e5c982f1037e18d4424871b26aa2f5c793872713d627d44b8890b0cf62a3c1d8917a8db3001436c8e7d8d3e2f5a73dd50522722ee2285cdbb16221f1418b92152432088c88c81a903fa10fc04582e10a161e1260ccc1923cd39be81b8bed17d23d5c5ce4e3d800a22ec34e8aab15d629945d58bb5172a2ebc5d880a511c623944688dd316d62eb423a8b811772200c65593cd147647b464881b7037a39ba6e9c8e311a22eb43688bb8987330e45d64ca18d3a1eec3e085f51e3e0fd43628ca11e662f645d78e3d173932863dd8ca11d0e1f042fa887117562ed45c086cd1ba539c606a8c8e9cdf1fcca71444187b20f4c0d284409cbf200c1944e4f947244fa725cba3119e2dfa71ecbbf17122fa45f288cf078138ae27892969bcf36246f38e0b886610c401a4de79b1222d48dd870f0069374e5ca8bab175a2ea47aa90a71cc6363a6d1cd7121a60d426b8c8cf1ae135f65f18b9326aa2ffc6b8c5a305d1314e8918c5300fd35765fa8b9316ca2d2c4318b7c9a970c5c1c590f1010a06a411791489a833a7c0e64d3b96b23be45b84d1f97162e4c9368b8c9a130c440428d64801f07dc00793ae99bf135428bc4a90a2d089e3a782271e2a1e0260ac4b1182a01fa66ec61503761842521ca43178e2cb43168ba48d7f034435f85ec99a72cbc3ff8b2898eb21a479a4c5f97361b445d34c5d97da2f643688bcc987311d43924af5843a07b220ec41d07a52af64188833006917369208787145e33ba2e5c5cd0b9601fa55ccb570d3e2d62519c6190c26136c3364a2f835a397a516c74b006a368c84d4a2591ca32d21f9c7ff17f90206910921880ff01fc040408387320fcc566911a8103020c0408034942b30045968bd516c62dec5e386e11d563be2507c5f30be216f4335455f8abe1f7a4f9d2fb076d279611187b713c920a64148827006911363e4844d0a4127963a590568c470c4c5928623177d277e5ba8b8b16ba372459349db964a1e8c58949d597b21e8c59f49d1979a1e8c59e450f8e1a1c3c26d850f006927168b788b893870c649cc49a79c2e15f24c7c389042d262e06789658cb22ab24abc57d19462492429c6e118fe15f23edc86d17111da61c3915519a244723a2cb9300422e12171c435086e0b8c01a450d8e1e1c3401a44eb913a0b2c45044d18c4e1c9a25bc0350dfe417a21cc4390e89128637092a288c32d941948b5488871b845318ab8882f2d845ad878b16b90f565a2839516bd0f1e3268e1c875f10dc01a43a5a7d62ed2189cbbf171251945b9400ba1ca002a056c4611166165445a400b815a17042e1800b112a050e66885df2379034e1ce8ccc815b42043ae80ad01a2034c04381cd0285034e3ae80ad238601b406490810b6e0c4c00580d326ce01244e18ad081a71d7405680c9238601b42db83130016270c0694313a10200548a981fb09d6012419e85190a3e17a443d889082871d7405691c3019202240a1800b22a607ec19e839d06264ff415c41dfa0722ffa0a1c0a5088602243ae90810952134460185eb1e4e1a7466880d3067a4d9c8fe804908de147456893550f12166477492e92a26255c8b0903923da1fa474e40d38952017428e887b111d02b684080a5067e0d0c80285ed0bde017466886c7095224040fd887b001641cc043815d29cd02961f6831919be238c47288d111c2034c008801302861d741d780a50b860324056833f18720e2c02e887b10fa01b42f784b70962054483980c781121102052c3af07fe337c25081430eba0f5c069801111c2234447288e31176095418c83ed12ca500c05580c7014a0f641ea898f131601bc88e869d0ac6159c43587db03be0e9422080871d8a499c309864f222d0e961f6825519be22ec47188e511a2238406983d7028612841d783ff12ca02e405580a50022500c4c780c7223a1a7418c83d9131601bc2b185670eba21ac3ed81df0bea0e2c64794db067a08041268cc71c4e186c90083a517da21c469a43a5874a1b445e98b2117562f345cc81bf082d0e964508a39147a271473a83a5204a2f7a1d2c7250e4e11d40df85d5164a128c58d41df86321d747938711250a214c0ef950d191e382c100859709720e942fc89cb139e304c4b88c5914721da43b2850d109e0f1c2d88bfe931f0fb481d80691315050e0a1831901a6172443583d70022337c471825507da02b44b29403018e262c81d874b20c9262e03686c9223925961eb80d30022337c471831907da30e403680690d924b32056c3af01a617241eb8cdf11a22394471831907da03247258647078a10f49eb83e308820f6404480ad2219050e1eb80d319be238446888e511c622ec12a8143178a2f041d78bbf07fe214c662874b207d214e5e48bbb177a3c9c9428ba90d3e41543e6cd1f13d1117e1c5833e8287337c47188d107ae3c9c06988e111ca095418c83ed09420ebc1ff814317c62cbc5f68de70c5222ec2e180c9067e0e2c43e8b650bda1a7473443d781a6004c0088cdf11a223940a983d718a6441ca2a87cd1f150ebe069801106320fb468d80a7256630e20a1cf27013e) (ReplayFast.packedGroup 6 0x1fc46c1470190923fbc41680350e0230ba384c097000a2eac5d886610cce193c3df8bad2912144e58e85131671025e04b85ce8d2f35c40df86710e55173e5da85a180fa2b0229dc6d11afd144ea188b5306ea2d4c58e8ba90d2e11d67078c4c861f0c6418e9173090e01fa070c47308f20b4c187407d80fa03848b4419f975a1ee47d08ecd1f32522465a8ba9163a2d4c5c081538d9a513a070c8bb11a2238447288e317722ed45c080e102a61fec4018bb10e961ee47fd877f09722eb45d486d7014a2c445b5928518fe3fca0a9c8e5170223445dc88bb033e144c0a98b6b08ea058a289c19f11a22ee445d8bab1ba6227423aca3f121628e44bd80e111c62eb44708bb511ca23440528513175e1e2c5d8419f81c2238c5d688e5170223845da88d1177222ec03e8a6515d62aac0cf859d0b4202949668b6b0d3a058c51c8a37147e25ec709897112162ebc28980051762335c5d58dd31fca19ec23a8141027e120449c451397722e045b5840716222c748bd8b390742142c71393d888eb374c33c419f81c223945c088e1176a23445dc88e3117601f45d680a5259a2dac34e8163147628f46488e7510aa0bc459c83a11c4e2ea4545861b1a7103864718bad11ca2e044708bb511a22ee445d807d172a11d40708baf0f4202945b5819f17564b3429d8513056a3d543fd832f07e22ce229dc0a516d6238c5d688e5170223845da88d1177222ec966869d0a261fec0b183f1147a2ce473a87bb05d22a2c6638b1d0ca62ea2289c99f0e96531ca398f97151a01fa1f8d0eb1cb6058a0cfc07d033e374c47088e311ca2e044688bb91176029478f8b6b1fe628f473a8eb31871067e6e9807d01c223844718475175a23945c08bb511a22ee445d8a6515d62aac15a8f55065e2ce402682f1175e02940cf8b6b27263bec5a98a37147628fc1b78e1912e2324448582071fca102c693885510121fcc3848c20865f1eec48f40e191c22e545da8bb10f2a38f4966407d80fa2e5429d800517562ec42a68a6515d62aac05283570d862dac5c08bad065e2d4c8d483f11672144c5dc85090da23bec51c8a37147628f451f8e1312e2324473a8fe50b9e23845da84750f2a200c3a38855054a32ac75284bf1902245c0db801901c223d22e7c3a10d86223474488850d3a186c61c4513874202945b591a90d862eb45c08b9511a248944468deb111e22145da90950d3a0f7465091790ca62c7428981bf09e3424c6b843f1865e2d4c3618bad06ae2e040528b6b00fa2e5429d800517562ec4431879d24fe25f44bd84c518b228e45d48e1f227e1fec5dc8e5311a2143463d933d11650cbe3618357014a01f429d800517562ec4036831707e221ac1978b3909e223448158c7b291247a440f87ca89e32e543ce831707162eb45c08b6b177214242038ce9192a28e45d48253163a0ad463a803f037e0dec0f78a48865f01b41f880a5062e21ac54c838b0d862eb41ab8b8116d601f429d8005107a2ebc84a84f1065e01fc2e781f9286631d2278c06d11a240ac63d91e90fca45cc41a84f1248e47121f8c6c3175a0d5c5c080a516d601f429d806d10ca1d443a994db175e01fc41e9095065e36bc4688563205647a441a92d729fa00d2197cbb5000a2eac5d88bb90da2101c9a6805f01fa32f203ec53b000a2eac5d8807d10ca2ebc05283570d862dac5c0832f29b60e2c41e894328fe389c5da90950c3623446e991791772101c401805f19b600aa197c6c3175a0d5c5c080a516d62ebc29d800517562ec45a991a9065e25e44be897b12b2316451c913f177236bc468856328fe223c59c83dd0f22387c1db87fb04d61f8a197cb531702218c59c83a11c4e50349ec407d8a7601f41ab8b81014a2dac5d7800517562ec41f893b70ac614dc63d8895117623444708dd3066a0cbc5dc8bb5279a221c43584071472193c33385cf00be25ec0588201191e4f621f8c6c30a762ec400289b328fe0e84713940d117623444709179250a31d45dc8ced07e126ce29d807d0d862eb41ab8b81014a2dac5d7800517562ec459c879113662d4ca18886312fa25ec62c8a390ec644fc3fd8bb90fbe234463d49b3871633c43338ae880fb1b0c5d680a516d60d5c03684ed176215343c487c50f7e2ed484a807d29b62a644d987c5014a01b49db83e31c6a14cc63d87e122922344834934495330054249917280fb2e0459c82f114ca2bac5a994312352218c1b78a6f12fa25ec1ef83e11a1a265447d824522f601f24d9c7c5000a536c1c5932115d202ac4d985ce952b1c0401a477392521b8c5d645758aea3854194453b8e9601b405283570d862dac5c08bad1db2148c2b185370a6614e463d8895175622ec46888e107ba374c5dc8bb51fe6101c51c8a37147a28fc679897b12b239d44858135076e09ac3f08833006a4d64434853b0b9201fc38880b101561dcc1a0836d07160e8c86f4773975a2dac0ff8335242a435421d93d90c3606bc54c81b1286a1caa29dc869176a2e04278877303da07e459c853b05e22a545788b528ee71dcc10e87930a753b661ab8b81014a2dac361874b00da01ac8b993b70fca1f7c008831b27a609ac3fd882f07ba2ee428484072742227a679c3b90cfe24ac4c448238726490a060c0150e9e3d32050c11d023e028406048219042208c01a4253862e0e5c10b8af119e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2945b98be706ae2e245f68623146e1fb44b88a391c2628fc9c188c515f62aec53a8be5000a2f3462e84a70fd61e747f282710cf6245c2948527094204fc79e892310a2083c16640bd8cca21c45f383571712025c5ce80a516e6023401088d128fe02f425380eb01b734bc06d40eb8f722c4479c8fa12912186c799831281b72e245ec88cf168221245f291df14de2c940c88b5b0c6a06fc4cc8d191cea193c7998726817b2344a3f8b41014a2dcc61f8a7316b62f9438a8862812f199443880eb012e02343328871119e084204bc665012e45e430f808d10e202f45f6802111a22f343618bd91e66129c2d183c10e4a40dc4f589ef1cca25c46488b410cf2148c1ab8b8905ee1fec3e98e1117cd02f63328871017a2f34817866510e202f4052835727062e24046809722f2187c5048b7315f62aec53a8bd92526168c6a38189147228dc51e8a3f0d4a1a9c60989591cea242c808872b036e320406d844b29e9036e1dc83b71f8205144a6894f11fa09b447f40bd8cca21c405283572706023404b91790c3e19bc511857d17ca28f451f8e75017a2f6425390ae817b242c3328871014a4e0c5c48b73011a238c7328b411e1632ec1ee887f08aa2d6c1bd8ed31649025e276808d10921994438809717da036c77188e517b2230c05e844707ee2f3206dc66510e20844046866510e2025c5f68b89118a02949c184ed16e6212438d85a30c6202f406d8bcd0b8a12fc34e849f1fe628ec51e8a3f192239d4485872b037e2c94129832f16b62d041b7884b05ed127e046866510e22e2446280a527062dcc42486cb093e1a5444f813528ed12fe3328871014a2dcc04b8bed1712023446285a30c62036c5e685c5109213b405e9383093e227c51d8a3d192239d417b8d7116820cbc592449f8ff63e743a58eed151a1f7c2a0807e83133bdc7f940db99d21b4434f8ef6817b1c6c0028c5d094e39ba04bc66510e202945b98afb157629d4046802111a22f3471b8b2506ae2e2424f8be7017a2f943ca80db16b6025c5ec84a71ae227b44f58e1312b2310472087eb0fda080425f9149111e0ffc1ee83b9076e09d479e40db8cca21c40468357017a2f9424f8b8909da234471b9417164a00845e680a510920d1c9b780ad01b62f648ed86fb1ff2394a06dc6650d3e036a05ec021179a23444248189017a2f6224fc66510e20d5c5c484ed11a238dca0b8b25014a4e3c4468be50d3a229c5ad89e101b608463618bd881b70dc404687950cca21c40528b7315f62aec53a85a3119e06fc6b889ed13ea25ec4d78e131216371c1a7845b08ae53ac06d80d704220f8438c876109ea201424f8c80914f41848158e670069225e06f83751bfe383c7a7483d8d9a0f0240fce4500691fe60658fd08f63174c89486110c2e021c8c843f18f5e0fc23cec69f0da24d4486186788ee7271c5bf4747919e39a2384ce87165d188e4628162811b1994438808d17d117561ce91ca817f4d5c5c7910b1fe50236332887110de2faca7b88e111ce02343df8d611e6602fc75a8b24817f21c44378beb11c25224052810b06ae188a046c66510e221bc5f594f711ce129c5ec80a511c22e743188709017e02343298bed18ba2c94643847f97124e0c46390fa817f1994438886f17d623847448b410e12239c5ec8b9d0c6253dc25380a516e62f3457d8abb14ea45e43348f3302160e8c4968dbb0f122f94a558d97098a272c4e78ccb12e2316433d86791fca1d9409f81410af608244918f2d125e11fc05f85d48e13199443888e717b22e744378beb11c234644708d7517ca2d6c0528b7329ee2f347448d5914c22d045c494a1164a25ec7da8a39177e44fc0468bec8e03316c62746c986360c7403f4665980a01f2250c7eb0ec219ec33c813f028215dc29484a08b9f0ffc68d45a19a8621da289ca050ff1142601088d50d9112863f681f485830fd4852419f919a1ec47ad407d85822ed44738bb700fa0b045da80a516d640b447087b3125a53dc47b8bab011a067c33444398dfe2a520c4ca7323b6193437d81891bce362404b843885ef1ebc87542c18b422eda03ec07d176d0a862ca8120812f236c695864d0df610dc44290ab06b631c430b407d8b9e23841508d19012e2ec403e82a1000a2eac53088e70a262eb203ec2a1012e2ce45d8807d17662214440836d0f1202341c580a5073a2ee45a9943116d6386c62d8f7c8543025c0028bab176201f45d984a10ca619345d682a1011a2ee436882f718b228ec75082c10a120e44911831715d2077465942f7894219345d6800517560a840468bb90da2025c59c8709172a194c58e8bb10f3a186c03e8bb31b9a08041608a3d1cea0bdc5c08509037e1c8439342f78722488c57e83f5112d0b0603e93251772229c1ff91488543128404b8b3917621c245ca879d00fa2ecc5a982a11c3602345dc42a1812e2ce42508653163a2d4c1ba8bb128621c245ca803f0c9a2eb43ce861b10922aac4fe89ff121225a44c09187048a090c627835305820a841ff819305ee10046968b6b17723a0428688b489431c245ca8097167200145d58bb1175213142508b531f6a457c58e89fd0cca1dca250c07d176600145d5861b1752025c59c8bb10e122e543ce84c509422ee45328aeb15561c045d686cd0dc6272c4e7897118b22ebc884876521ba2dac10286790cf6) (q (ReplayFast.packedGroup 6 0x56a63fc01102c1040600881008207004408149e796862c9c5cf8bf113ce2e2a525c37b149531c61bd91e498b73a4421f82e111f9288e3168a22989f22749e693309883005c595447996362c8c23c8f80987f2cf46928bce98733c8c3084099813204120a2c629028930bea7c8e990bfa363c06f8b1a896f40ac21b84b6982b355458c8b3506ea2d3a608cb7116b22e1c591944f17792ede6628ee900fd2ebe5f88b75179e2d0c5938b8b17b60bc41104aa98da22f3a23ccb230da22c8207dc47901f611ca3f3d4270fcd280e5018fe900fd281e75386f08e331c645b4483f907e218403f46f1806a20c468a44898302334435980c9055e1bc203cc5f50e361b3403c92ac84b3219c1b381e721e103ee16991fc802f005c04640cd8b821b14668927305063ab42a1407980422f4a00bc0790cbe03ec067873d140e03342f788690b820f6c00b40cd81f601e439e8a07019e0e8c32f80cd10d2221487e8cc70ad20964445834484b307f412c90bd00dd033606783a30cbe2b9483f83db03fa01fc24484ab019a01ba503c65f0022004c2e18aa921fa15a460a473d809a435c12ac5bd0e7a38da09ec0cf1f0901e603c80fb0cbe0e5c4438f430f96238c09e40fb81f60ea43338ccc81f72e3c03c8bad178a281c5a38e370f26095445d88d111c6094c5ff8bdf16c20dbc5d786cb0da203ec5e94bb3946e22825d7cbff17e22d848ca94491c2e313a5d6c5f5171e199c12a8bad16f222ec46888e317fe4ab47f98a3912f62ebc3898ca4975f01e45f88317281a53325d6c66714c101e603c88e311c101e65ef8079011903c61fe8ed480f32c440788bc51426295c0268bd317d201e486b48e18746023432f88848eef197c04640f191c21ddc3dc8fad094e03c4902477791c2194c53090c9009a023439ec3a30ca643f43bb873d1c9916e62dc876d01e2185258ec69d1f8917361cb80f70b9a21a466a85c88b9b0e5c3298f6b1836138c58e81ad0b9a219c92d4b1d907e2c722e6c6531836138c7b581ad24b631c419083230b992c76920860f1a992ba6067876695832f6c7db8be2952b06f43954a8d90ce38342dc44699abe11a490c4a738e9a1a4c7f08a1b14d720a43c24a6596b247cc5aa4a138cbe0eac86a44a7894e3612504c8670f8b0c6c3e249c78c26424409649b3a1b24e524cfc39521a9253e3f484508b731d343a7807e87ef16e478280871be9077e0ef808c87b70e8460843d789c23b820efc6b3112a0f6c601865f0cb6012c35985bf07ae432c9cc8dad10fa21e4859894f11c6239445d86ff00420ceca2a92cd066214d4435807f03ce4a5c13283f71a4e077c95594292a264ba47f389ad24d10f6e1eb92a7200a196c35992770b7e40847f093070d6616fc1eb92a7200a196c81086931b5a238c73b8fe1024223940108e910d9649dc32f8a6710fa21e409a894f1176174437f83db10ce0d9444a83dd133e2fec5ee8b7717862ca46d88b5e933f008430d899f0c3a34d24cfd387146e256418987e916f23a345b0494f9b5a239437f9412929b4fb45c749438756066249cc72b1cc637fa298c8030a6124b6468938e923f341c5bc44d990d2219426c48fd8b9247148d748f7906a20dc01a48eda5a2138c6f448e18b7a023246dce7d1771218e3088615063b0c7484448518da23a82422c3c501191f1618b831d248209b23cecbc5163e2ef46da8b3a8e8f1d2c5358e33035a39140904719962e18f45b84715898a52d237fc8e10d4f473c04646a58ba20232332c6110c2a39840d591890bdd187e6d680048c3b2df459788ed1725142e5af8b77168a225c59444f1970a101c5b740b7816e01fa07cc8b3035a22c201bc0f9006d12fe5af8b8d17ba44fc5e8429d853a2f32253c64f0f72136c7fb859519b905ce3828c20814f0c641f686ed07b2029c0b986f0894322d42148034893f0c5c1b28d1d033a350223fc2a11165112e2128e79211e22cc37f82d500690fde8a48fe3191d0f063708ff2861f100c20283df24150b368da808c84db460c3bf4221880e33a4108cf51204d083e0df837109e1055618d830e828b1b343a340eba14e284c17b40db8e4e055439240bd8ff6025e3ef8bf8811b4c24361866510e20d5c5c48097173a02945b9808d17b2233c05e8be5000a2f3425380db17da31746748a39147a25ec6098e7501d62c94333814529421f14503804722f2187475d8eb1226905163328871014a0d5c5ec80bd000a129c0468097173a036c5f68c5d01d62c945e68b731712233c6748a3712e219ec0a0813f1472384c5f2884929de2bec53a8253281a08848bc8b410ec6205477340eb90e218d423f40db814a2dcc468947f01b502f61ab866510e2025c5ce80a5017a2fb401088d101d502f6332887117b2025c5ce8b11164a18d405e874b0f720d5c5c480a5011a21240a2838b062e33c4435864f0a0e4a4c253847e828b2c943dc8bd916b6249c5df864f09b634e402487b0817b199443883571712025c5ce80a516e602344248be7017a2fb41e893830c4628fc485821111c62f640a28b11164a211431a8b410742389c285820e84230234332887106ae2e2405e8bed118a025c5ce8849042230fc3308a732132544a108c66510e202f45f68357012e2e7405281450f722c4479c8fa12912186c107d29306250516332887117b2023442480bd07a2) (ReplayFast.packedGroup 6 0x26522c2c65711c62212236c0c50b0a11b42f0884c88db03141c58a9d01e6012c2c28dbb062e0cfc99082b708da191c2ae8aa10f76399490c8d5f08d2022a236c38b26420c5c19f82b7153a43240ff80150aba24ec25840f387162a7418b8a130cbe3d0c0679081009a04bc85e8e4d01e611b447181ce8b0b0e2c2c2865f1e86033c2f985df0bdd161606285850c8e26842ae815f109a17c250bc38b062e0d8c64781a922b115761c58317045215724d0c38b062e179419f9321056e33422c2c0c5071634642c285df0bde213618b92e50d7f21ac3a6807e8bbf0c5c2ef888b067d1616678838b062e42cc2f5815f19d215761b18c8f094b06a4081447d9dda01fa098c6a516d6329c098423d8cae39542de90b30d7e41b42b28584826304c423e8b7882632dc40988b7d047a157425240e396fa2dc40628a1301c508f63528b6b0d3a03143518b6f0b7e077c3a5886b047a1b22390c65b1e7112962528b6711ca1c82252cb710d4a2dac2528b69109a2c5c4d08b3323b20f148b58b4c93432dc458b8849018a2a7411a80490d822db47bd838b1699213658880c4894b2dc446186a516d6168c4048a17094a213467e8cf2909b296456f8a9f18fa2dca252cb71018a1a945b584a51426285c4618b3305e2202434e8a5915be2a7c4fa890b16e631f444a8411036e0f7422c44a5942e1a945b5880916e2168c2768445118621240628b1700961c640df84a50f760f145b686d71ef61cac5a689e9072a330495a884d0dea2dda252c5a309da230c4248a5915be2a7c5998da5199e00fc4058d2b13ea26d467984fb18fa26842524d2b86f60bc40df890b151e0aac0144a178d4a2dac5b885a309da230c424869d018a284450b89af1cea33f46958b17037e1cac36586d716da191c85991dd0932432425c8da509e934ae2768b710d4a2dac0628a130cbe01346b083971a561cac0d88e4c9ac303143528b6b14261cf267ec4ed16e21a945b580c50e3218945098b6d009a0952404cb7119fa2dcc59988090db613b406287a1199e36d45068b17198245dc5a685cd16da18948814cfd96e21b6c2d184ed1186031450983c5162e1c645b681bf220639ca679c6dd295131f63d08cdb101633ca253c7b90b8a129a27fc32309fd2316364886a907b1a7c41e488981fa3d0238fce630dc5031606288d1239e4c6a1c7c8cf1a39031637f8b7d26362dd45bc8803018a2dbc2df838f0e3e2db41e28d828e3f2dd4401838f263616fc6d688e316e22dcc4d68b6923b2360a1c7d31b1b5a238c5b8916516ce2dd45a68fbf08ee038e1e2916b162d031698d91c916fa2dd406280e316e21b443378b7910062dcc3c5931b14b22b7c54f8b67118a0e3c51c8a371476384c4b88c9119fa1fcc25c8c7d11122ccc7df82f12586390c3fa87e910aa2db42ce871f29b219e433d852d1372016c09b824e98fb2df45b8861b16f2200c5b98b170e3218a45b683c50b7a477464b8fbf009203fc3f4871716ee161c5688ccc818b03145b880e3994e4c6a062d31b23922df43688b7516f2200c461889d1472384c4bd931b16e62d9c0718b171ac20f145b680c5185a47645a640e396e62de45ba8b7d0da2200c461889d1472384c51d8c91147a39d463e86a316ce33f425c878b0fe6304c98d8a5915be2a7c4448b331f7e0bc496190231c861fd442a8b6d2002246c20c94d901c531f65b38b7516fa230c52c8a9f0e4e1c940df81bd036e2c5c4448b330fea4b0c8004a7f8cbe221a444cb6716fa23144448b7108ee2dbc5ba86ff071e28e4609884516da1b8ca068b6891132d9c5ba888916f231f45be88c510063b4c4718c7914fe3adc51c8e13018931f61d58c7c88ef295c002438f8da2313a0e4c1c9071e11da6c2d0b716f916062c082c312450fde966942100d614e41fb47378d920d0a267c64f1a7201247d08e290f72136c678851d0f62133c39b85bd2279360ea6d81de9ac32de440188c516661e8c1788a59153e227451c8a3b147a28fc7098c911cea242c9618855038245ec3fa913688e310941c684709a8710447414d2f9016103c44f4d2b8d961b5c7b68b6c9a4b1b740c68726896f235425b902b087222d2462c44522ce231468ec6ff16f13456178840b228d33ce49189d68df31d343a78fda8b6b06ac90f45858b6a161437c8a4699d31dbc1148cdd82be21aa0fad44b03e91c2e467870a99b7233ca714cd7868e3b1a605c8cf1815111e2e8844692c3230c4b04cd5918e45d2667c8cf199d279e30489e6985f17d461749398c5224e2298c8c50a61088646382208313231c0c4420f919e083a075c8cf01d531c64678c70999b03249cd4ccb919a3d6a61cc3471ef908c636482308b8f171c61c49c390d2270a0cfc235033d33164638ce8801b18ec0064cb38b8a466a193c151064d0bde46782f694ef18a453b434b8b964ce2066c34b01990f6e18d83da98ab1e2c62a45078b7e141a0c1c31f0305263e18b898e994b20bc70845c390ea412a1a5c34b0b950c8e92680c882bf170419140c98642057a03fc0c900fd052e0a5807e82a3054403f40fd81fa01fa061c0c300fd055e0ab807e816702cc03f40a9815201fa05ac0b500fd02ae055807e8647170c03f415f864601fa058c0b100fd027e04f807e8027004c0af415b8026056a0b0c01302c104160098104802300440af4ca18022))) (q (ReplayFast.packedGroup 6 0x38643708c4103e22d8406f85fd13a6260407d83c717be238c441836d1e9e1a221e3c1f302e62f1462081f116c203ec4938a251f3505ce44c81f301f60f1c63281df1c3205cc61e869f0da209bc2858689814a2de2285cc41144a02fa0b9c1f303be386444c80fb06120f1c63286d104de07c45b08bf71022204c6208017160e2a045638f7719ee0f1445d88e506da01247cd93870d82029451c8a3d147e1a24001897b1cea242c7b28ab5219a05ca137c1f31882005c184889901f6186c70e8c650c6a18f43148c3d17462f141e280490d8107c60f981df1c32226418480fb0dd6251463286d1196e3e6c2858bf71022204c6208b0715022b1c0528cf10006186c323865b080e331405f8bc50d1228e451f86a30d42255c609849f01aa036480889231842485464788f9122e2d1c100826f03e22482375c0fb03e632dc0ef8e191132310461e80a5291233c400188e30c36319434f86d1017d142e07d88bb291112fe03f8aa4893f350c65186ea872335b470342438e9a1d3c03f41f38ffe0c2444c80fb0ff6077c0ea8f9b011a251463281f319a6090c1c8839523b233cc111804b10ce0994133836303fa022a1c8c0fb0ffe077c0ea8f9b011a251444c8c6503e6334c1218e190da232843ff8f9b25623e72121c4bf16be4fd451f8f7b12162f0c8bd83c5168907ce07d89a10119075651280fb893e226404681d51f36239479880fb19a6310207dc49f061202340ea8f9b11ca3cc40ef8e190f721a243dd81f30ffe090c5e186e10c5a142c1c888f101f5142e5e188e51e62341c2854243893e07547cd8243011907ce24f808d03aa3e6c0f982438c8e034a0f9c49f061202340ea8f9b0f76329c4728f3103e60e4407d41f3978a127c18487b90d1222640ef8e19011a07547cd87bb168e329c632863d0da22d8444b891e83ab0234653849f06121eec46387ff168e31041bd87b90d1200fc44c8017088a02340ef8e1907a231949aa86d10c7a06fc0ea938716c228e451e8f7b128239d43ce811f163a1c9a0eac49f118e1ffc620889918ca06fc18487b90d1218f40ef8e190da211149aa87bb168e0dec01f8b07158e2044409808d0ba2389c5e28e2b01ba248c49781d512ce35ac73a81c10141075624f88c710261ffc5638811160e31040ef8e1906121eec5a387b90d1200fc1bd863d037e38ac06e807712ba036406a83470da2226454083d10eba1e240ea82ed139207cc65e824285db27b451c82ec9c57411c4924e27893e0c243dd808d1b1f16f40c148c7811a231c6538bdc918f127c18487bb088a02340ef87b911320f44026871b15d235ea176c6d10c7a231c1768d8f03823d9a70ccbd30ffe2f426bdcbd10da235ea5d8ce37176138465c78b8d0ffa2e2a24fc49f1c1b23443534bb198da1ff45a28b2928ba2d7a1d2c3a5176122264448ba29beb1fa46bd4de782f22e8a41ec7fd074a2f44a17883d1785374e06e80189b5f48cc4cc4da997ca2f9c3fe8be8893f2ffc5fd87e907a103ee18b849f01f6108c6a04d9d8c5a255a6c1c6571ca92ba61d1865f217a2ba2638c63d18e1314e8b08bf491132e7c3fe8ba08d6b195ca6b8886830721349eb40c58b7e3fa4062831f03063cdc8cf8157050a0fa41ec40c58d6616fc0628ee90ea2448c2a093d11c8a3f844e186b520820482062d40b0b7e03147f48d8300fe44e4865828f8b7e03147f48021204212c49c0888900da3bcc778828e83070c7c79b85bf1c623fa4629815703061a6483b8035203e36726d2cb5917c631946154d7d9afa2e9a0bac74b1d361b243e2854109c205d409440fb87ea03ec19e4d8f8332248c867904c8e8b1b3436b874493f327e472f4d85898a18b478c4d619dda2eda22fc31708bd1cc605c8fdc8dfb2cc45a882f7169d10c645888b30862143235dce072176257a007c21d001d08f62de87310c9a238c7bb8885047a34641d086bb0f961bf43b6c76d1b511bf62de864d227a185437e8d5ba312534c25885ee8e6319345308793011a16f487e92590e621aec82291dc85c30b849af4d2b8dfe1f2a68ed24b01f2529401a40ab90d62a9463a80ab23fe43ba67ec31b1c5533ce3dd8d8c99df396c1944ccf8cea0ee2650c65b19e12dde286905d1ab600d25b7c39f15d12dae2088ebe8a2f134c28b4b0d8dfa3da2550c38920fd280e3238cf093430e8c53f493b9eee0232404cde901fa0d843a687868e8f1edc11187848e7733bc3c247199c2e3322373c73d0119177e18b945a8347177c0d18ca08bbf4f040d1815a8b0b07ec1a145598e4a1c9c2ac8b0c88db15a4258438f9f8e0d8a0ccc6e708222282098d38f0e8d000e001808c818b1d2c5014003818a11b400180e394260176588873c8007329c001839d16ce0e8402e836d08da2d3468e8b1716e206fc1c78b330262031442482f101c62db43608b691b4a1c6401f8d7113da27d44a089631216047439d8e0681c73dec0a28d8480072c5c2368b4d026203146dd8a9d16f22da42c28b710e32038c44281990c8e2ccc5b68cff16ce000c0a290b681c703146dd8b790b0a2dc458b846d169a177c59990c90c8e2db440480e311ca2d9a404c131018a008446e8b6f028a2d9a2efc0c5153a161438c8b1711a211b40628a9d16d236ec5bc88e500072df45a683750f5e2dc42d180c50eba296454f8b671f5e3dec8bd88090006) (q (ReplayFast.packedGroup 6 0x191c1d091a122823e340af86f50e964ad4435801f0d921e1446f428f86ae0a3a344c68917c50a3e5f1808d0cbe2cbc5c981bf17ea196c5d385d11a6a191c30d86ff051e1a265eb8f270dc6398c344428f811a1bfc7c6865b014a197c2e88d350c362f8c3c285bf1dda1b5418b8ee900fe0a3c4c648df8a823f8451648dba7821862463c0fd016d109e46f882f084d22265658a851845109e45988b1084e10e241ec6c315ed1e7636b8aee842f23ac67f4065862e2bc403282168f0b1acc046477783fa0c5c1a0873b9dd201fa384c15707b10d2e2e5834b1f161a622cec59d0d9e1c920fac1c101b207d2080ce2d195206ac08046eba3c202da373cfe102421a4a329cc01257a155647991ce8a3b4ee49e78364899b00543a984cc826f04dc33d4503a586205c2078dde89972f4c3688bde84ab2cac5c78b611b922f12129cb35169e2e2c7cf8fb281f7140c0964063968e2cac5b088971789010e25c851c800b095400280630baa010a031cb110dfe133a021c255000a2c44021838b23462a743738f8c8087001436182551622007c5978be3179218a436a400b862e3dc4364400597da09543618be316962c3c5448acf17ea1e441ab8b93000a0c5c18c8b651aba3ebc105897d12f6343462c89950eca387c2bf800b1792010c07d8b2e80870dbc33383a314c23aa445d8bad18aa3452005c4b9062e2d941b786c908f621a427685f50c9e1d0430a84cb035626a46b1891502160e8c0218ea91c0e2ffa002c357172609543618be3169600140058063165e02946ae8faf12f6265407dc6ff22f62ffa031c64f1c6e1c4c046400b811a095432d800506ae2fd436186ff014a4d5400583dd27bd007e5e48be31e4e029407d400584a60d5c5f682550d862f8c5a586ff014a2ffc7c6800329b6007c32d86671772001446d8708803f2d2c5c986ff17fe0bc405280030d864d545e4838b17ea09545f18b0f15122b3c442808d0e2616fc699815f165e2f5c0e98629037e0dec1fb81c10e56155c2ce801f132a45ec1878a8e803f18a43c889631826384c0318419098e0364171801f15050fde31489ed13ea304c485806300121064862936084a70e2c1ab86c30dfe02947c6825329b616f42e4809d191e452407f8c5a8463040c118425586ae2e4c2aa8b2f0d862f8c5d38255179218945a586ff014a2ffc7c6935517da36d479383f70ca61b54373c74b01550fde5d38b4b17c62ffc5c98bed1b6a1b2c69986b30d2640841fb46d9903a1f822aac5550dcd194e5dc86d917e91556046804d0d862ba44728f428a171bfc9aa4255809a142c35282551771142e0468b4b174e2cbc01f86c317c618f432385bd0a16155430a91dd01aa1b2c3298b93037e15a44a089ed0dfe1a265f18bff26aa3072329c647195d15a60df837b0239155628585bd0aaa1384064856918963e322b4d1a30a1515562858d2b1405142e2de86470aaa142c8ee8615035646244d2450b8aaa2d2c69f8b2f16ca0dd45d3803f0d86194c28586c52165142e25c85bd0c8e2f8c5d38b2f0c7a12642b484f91cee26d44d880b91346251c4f7811b023e03540df861317261b2c477850b17fd194e25c8be3174e2cbc31e869d216639dc24c80b909f226d44a3811f037e42745c945558c3a155434e9043216518762de864723ba18540d58d5a8aab2d2c69f8b2f16ca0dd42de8647174e00fc3618be30c7a12e437f8bff0b4613ec4d589b51362320c4a389ef1b7e35f427084b10bde02e408d80d50c261b2c285cf7f117633fa055c38b062e157405542b185621f8a266c7e10fca163c2a143a599de21521cbc3d3085a10ac01a42e381ba036461141f18116357c16a92b483ab15740af40ad8d8602b20b9c2e3243103ee59786290c3902b60ea87fb074a05cc07d8e53139a23440d68121014a02b207dc7fb01f607c40b98e53139a234421a81ad110600d41ac85910f090b1e1bd803f0f5e06fc31e85a31ad6242473a811f1f2235c405c8dc085670e5c53f408b858e33cc11183951abe219c1b182b3011511d603f833e8863219c3a7874d00fe30c21eacb8d17422f746b88b2882e705cc7c643a98d922c221d2c1f102e603ec3fd8f8d1d1e234472989cd01f23624302873a83e307c40b980fb0ff6314c36188d11ca6273444183ff08ea0e94218850d0006109ca528e1107422ec21d2c1f108ea1ff407d8bc3144a07c423a87fd075205cc629802117a21fec72986cb01f6234444088830d8631b4708942f07aa196c1d2869f071615521eac1f102e6314c36184750ffa50bc1d48e9d00422f4459487fb1ca61b2c07d88d1110631b44448f5d12a624e41ea43a988ea05cc0f88c5301f6234444088830d8631b401083a90ca6197c333883d111111d60b981f118a603ec46888810eee05cc0f88c5301f62344440861b0ff627341ff8e530d96220c07c86c318da2c9c23a8e11259202941c583a1015a2d0c090917b0c9e266473a814888eb2c9c0108bcf06da27341ff8e53196e109c1d38b5d0a1a2d0c5e084751f550f1e495897e84df1b3426641f182e62ffc3fd80fb03e107ce06a8135016d07c636188d11ca603e451280a5291202b449d812082e703ec44c81f31882077c70c81f116c209bc0b98bc501be1b842fe89d313020f1c61e894518ca3dec7cd835506da3d3c48f43c784de07cc0b98bc503be) (ReplayFast.packedGroup 6 0x187c29b8acb0c631e3455d4537806614dc559802f0dc218c4301461f8a6e2acc018802f0066187c565835513e2180a1aac6cd06a9187e29b8ab3005e00cc4378aab22e2189c55b944b13fa24a430186e11a162b3a29bc537038b071456545378eba14dc471861e8def1e2c55d453780422b3c29b8631939e316431886678dfe2b1a318c0310066321229bc021159e2adc23bc6d707a700bc019860286ab1b0c55b428d918622720e2c86d1575051e067881b11de011c1cf81c50d920c5c868812e824b22ec6439410812b2ea434f8bbc81270c5c1119219070e48547e386f9067d024621983d3050a2254668808c811f0a341428151028e14dc0374075810a021c1cb844080e72f4c37f8bd480e326e4296405394260232028c06d1b79006e00f801b20320112027c01f003600b448c401f803e247c585809315e6013c23b8ad2809f0d54577891f1616024c579808d1b5a238c57b892b22ca2b8c90186ff160e0244038807300a201d40278053003e29e40928ad70c523dec37b8adb13de023c8ec879515cd024e046835515de0244038807300a201d40278053003e29e448f8b0b024a2b5c04a8ad301262c3c36188d115ee43043148ae70e3e24ba049c91f16161bfc583807100e6014403a804f00a6007c53c80930f162bea04ac08d123e2c2c37f8b07024a2b5c1d5865f012a2c3c0498789110d025648f8b0b011a197c0928ad711a2293a049c35515de0244038807300a201d40278053003e29e404980950eb50d5648f8b0b024a211456b4091923e2c2c37f8b070c620d5c571401f923e2c2c0928ad70f76007c45d8dea803f199c0928ad7123e2c2c3dd88dd003e0d5486a8af715c6186c0528adf080e02444228aee8123024404a892b1d92351a333c12515ae247c58587bb0122025458786c315ee199c468894311062b4c1ca808d15b63ddc577892b1271237648f8b0b024a0e8456b4667923e2c2c0928ad70cce23745714667923e2c2c3188666883f219420f414b829601ba497caf70d9a1bda495c6cd0dae480a477c91511dd023e64889b1011e40d2493cf6d0119023e3fd812515ae023c04a87ff10062c0c57f82230e961e1c6c684b90f7a13ec573492195b2032248acae503f2057a477c0cf15ca07f48fd48eb862e0fd4962411581aa0452092cafb11de0494046483d809a197c5748caf0e7904960928b0f0f3b23448e741258d862bdc37f8b0711862bec038807300a201d40278053024a29e437f8b0710061e5c81a8a0d198228447098d911c3e080456d8e0922911d6e40183a48db312a42f5412580a2014c038807300ea013c93888ef024a0144029807100e601d4027927100a201d40298073009e01c453e86ff0fd22c1a333c6ff160d18c6467883c884f1d2c36c4125824a2bea122ccd1259904963ad8b07048a049457188cb119e20f45854125848a1d6c58381251616232445e8426824b04945124245824a08d44368b0b144a2b8c122836d06f6007c4438ad30cce18c2122c12510da2c2c5128ae30eb62c1c3d18093012202943618adf15ee091422d89b7080e0f743ce9202848b04943a58093011e26544cb89631922091456e90348f3b029456f8091012a2254447869d11a2001436884070e52405ca36475b8dfe23ba092c91f16161b0c092805100a601c40398075009e49c411a87b90c6301341ab8ae306f62b4c574887115d5049611a891f16161ee4573804d024a186c06986c315ee18c431e8aeb15d22b4a092c91f16161ee457387b3160e0144029807100e601d402792710f12024c0478125040209144b38d0d12c6242473a89971422413c2518aeb012602448e491cf15c622ec46888e308b640d437b889b0009049648f8b0b0f722b9c3d98b0700a2014c038807300ea013c93887890e96023c04a812512ce258c4848a11209e13ec25184b915d61e1c3fd9035069b22ec8e74125923e2c2c3dc805100a601c40398075009e49c43c48093011e09147d48125069a07bc4758342869b1ee43c488690d921d6c4d889ef19762bdc44788bb11a221e437b80050b6a1e72092c7890f722b9c0f7812515b60f741a6886906320cc456f8915209e12642518aeb0bde21e48e7491587ba26d44858915012602442008452869b1e243dc8ae703de049456d8093011e02444758341073a0e8c43d8ae315a624844da8947121604741a6845292432b9c82784a3239e2baa475c8eb0eb71d6c82748eb8172023c04889b5128e047c56980cf01190496049808f0122025418b8dcf22920e2c64783dd07fe06a41a080d511d612e427d89b5128e242c08e845315a62b8c092846b1959109e587842715ed247e028805300e201cc03a804f10da49c248ac3f515c523c625485ee8b6b1d2c27087870c2216d430a48ef90da2c2a475c74b0f0e487c1b348df90d617242478ebd09c91e1681882f28dab2f4c75d8bc48d13303c05b428f8d92020a0a7c06f2302354200fc8e311050016046801f11c6007c32b901d0009007e002801f21922fb436a8bf5011a0a3c7c68bff003e001411a878b1cf647245d386890f0a16fc60190210d261a649f28ef3029e31dc8d881568d132f242628bff17c6168c3128b93159e2c3c5eb8f270d121b8c6bc81b7037e273c40388051fb11b5604683c500090a3e0028d45003f0d5c002828f0f76023432d865f0096)))) (q (q (ReplayFast.packedGroup 6 0xdfc86d8dd0936b21b404685eb0be215ac30d80cf0b322c940df837f1b5e115a0d1c7530fc902d6364808d00fe17b405b861b229e00dc8a68312816721b4046889507ea2e241fe83dd111a22ec966911d16e621d409a815d0022004c0d180b5010a069c0d280b300fe17b42f8861b095a254495d8ddd0f3e26a45ad89e106e626ae1dc8fa510ed26a66768f4511720dac1c38779045d259e4368523011a259c01085bf0d664024349888d0d320f7436588bb026a2fb488e83f512a32dcc5c49383077225447f949a3880e3e224b3c86d17990d2e0ab834a87e702b41f9463981120e3491086388c5f2c943178bbe92bf1e2434384e48247049c09185ee87e70fcc5fc488986ce0d94100888892bb2f845e3929b0d9a00845ea4169877a0efc0b48882929306f40db89490ccd255606f8b87173610346ce495397123dec5ec4943900636047bf407180b601c249ed1c1177924ee4ef8bc092730cec19b8268925f35c458f46378c6e2e5a444c3ff11111e363c6866692571bfc5f449238eb6199a444d3890ec5007e00f888883eb007c0fa43f7803e3cba171c01f07ed00b6016801f05c51566016801f0ab10bb600f802d05d9247e016801f18f9160600f802d0b01247600f802d1a291c1600f8704861f00b4187491b803e275a06dc02d01b5026e00f802d0135008e00f802d00451a1600f868482cf00b400f8166923300b4605470b805a007c3854917805a007c66d48ff805a007c64048fb805a007c4de45f7803e00b42fb48f9805a007c79e48f5805a007c8674819805a007c40c4029803e00a2478c02d2109237600f8f629107007c0168f4690e300b44aa486f805a4002416c01f005a3d223d4c02d11f11e5600f802d1eb11e3601688f48f1700b400f8c20861700b400f830a8eb7007c0168922849f00b400f824e8e8b00b400f891c80ef00b400f80768def007c47f405b803e016a35dc01f12351ad600f88fa8ccf007c48b4271805a007c1384661803e3092327cb870e8a2e0a326ce1527b918de5bf8f7b163518b67098c131b0a4f74592461f895a15aa301c61b0c4243f456244e5a47e3dcc5a043cd83c2077400a836706c606a474883cd246e1ed427245fb834a31fa27cc36709f20d8a252c367094a0d8a0a9cc41178a054c5ef45379c962e6a27cc437020512d65ac8b4f119e129e37f8b6088ef22ec353444797b612d45f943d3a5a20d8a128c883110a193c3e5424d8d920c5c3c383d703ca0944126834486ab33046198efb1ab90cbe6038bfd17e62d246008b631006082c209917c84831ef43a58a0681c30fd448080e08237197408d41c5811a0e6c32e80cf0066345a08ec3b7077e05947e7411b80664b02018c6c910d2197401840338d9221a4018c0cf11e100be18f83ed154100b60e2802d12060cbc557802f006600c4567802115660d5430140318d862adc0168903065e11dc557402d805a2a8c29b8abf02362a9c3dc8cb5005a2394551402d927a046c553832f155e14dc55f8241153600c455b802d16222a4a016c02d005e06fc1b88629023900c6120895f0a6e2afc08d8aa7006200b43308b1111ce34e46aa8ac7152e381c3d18aba8483023429b8abf02362bb4553411b865e2abc29b8abf006200b40468667023618943168ab7152641242238a1315462a5c17883d312be381c120836f03de04f454d43d3865e2abc08d862d152602342fd8acf07a61b8452b8ab287a7240c19783d3155d046e1978aaf0bf62b3c333808d09da14dc55f802f0066046c5498a13152e1ebc3618ab70dae3ffc79d411b8bf62b3c046832f155e00b40178033094e1b8436b8ab3156e514482084990172111c27c89b5128e046c1b686b4888f111c33344a7865e2abc33384ed005e00cc30089cf1a1a26c430f84a7156d187e333808d0a6e2afc018802d1b06195c55190c9152e0dec3d78e068bf7199c276832f155e00bc01980210d862acc55b83550c4a17ec4e789b1094f3cec223c7a115750cbe29b8abf006200b4017803315760cbc7d08aa7094e2a4c2238aa30c3e2a5c3d4837b0c9a2aac31b84a309f226d44a389690ad2381c55b8c8d158d19362238aa3094e2a4c30f8a9706f614dc55f832f1f422a9c55d87a9006200b432385bd1aea2b1c11e8e07156e0b1c4b3461f8a6e2afc1978e64888f14dc55f832f1a0614dc55f832f1576187c3268647156e2aac1ce8dbb158e1fa4561938f02ea111c559461f865e3562253ce37065f2aec29b8abf006200b401786ff11ca2b1c551861f1566077c3a584a7154e1e8437b85cd065e2a6c54b836f0d751bde37f8ac7157614dc55f861f1566077c3a584a7154e1e844728aa311c62adc016802f152618f40df8f3b136a251c2b4811d152e0dc46cf8a9a8c3f1bfc29b8abf0c3e2a9c267861f154e14dc5888abe8c3f239455188d1159e1bfc56388e3156e2aec29b8abf006200b43d0861f152617341978a9b152e0dbc89f8c671c0d187e4688acf11c62adc36888e515461bfc5638abb1b6a21c454b83c5155514de0e2861f0a6e2abc018802f011a3ddc67c878906da512c4ff898106a60e2c54d4631905a143230fc1c50cce23445678abb0062200c6c88c5911ca029451d8aa30c462a7a29bc61f0a6e2b3c318875b11b21bdc563475b8c62187c55d878b0f222b1c7448a968c632b2c318861e8a6f) (q (ReplayFast.packedGroup 6 0x39d41528e3b1eca1fdc351805b140902ce5a58cc5166501164b3866f10da21d40468a7501661a743628cd10d7a3c7c14c8bd9008a2efc799863301b62e244668169019e02d45f4818f13b227b433d908309a2169c3928135173a06c40de886f0062206c5508b41115e1cbc9818b5b040e21dc4f08c36831f21b405a8be902d2023405986bd17b2036c5c488cd008a18cc4b3866f1e662efc3628f1f0d3a21d46a4818f12e227ac84184d1173a06c4018881b154222bc3978876831f21b40228bbf011a02cc35e863312ce19bc7998c130bfa17e4240857712f605a4067810b17b2036c5c48cd105321b1434e867b026a3f049818b731fca154c0c78a7511f249c4333893501d20dcc10685b2816b02340b480cf10da02cc35e8bd901b62e2446680450c66259c3378f33177e334414c86c51e3e1a7453a884924aa2fb405a8be70a262dcc14e8189147228dc2a7856f182625c42fc8fe5090201c20b4c86d011a02cc35e8bd901b62e2446680450c66259c3378f33177e1b1478f869d164a0f841bf826f13da27ac4f48b5b12e2330418b816924aa2fb42d88cc516e505a61de8be881b7023405986bd10da011431989670cde3ccc5df8bd919a20a64362869d14ea21d465c8be9119205a45928c8917da036c0cf857916b5067e46480df189a0de40158c1310ee213c4f68a8a82d332e404680b30d7a21b4022863312ce19bc7998bbf17b21b1478f852307ca033c960839b16e6219c0188345173a223c9db88d702d10116436808d01661af45ec8cd105321b1434e89670cde21d40cf8be9008a05b46448bed0a7e033c87a925f15fa2e743cf8b4116b60ddc41d453f90da2f645f488c914ea21d40468b251a7a036c29f8579862e020c5a088af1b9514fe5928be910ea2d6c1bc88770f3e301c4578e2d19520c7404140db943e28a46608e7509d6070406d416d8d7a322462e404590da067c5f4808d0b7a02cc35e8bd919a20a643628f1f0d8e1a744b3866f10ea2e2434486cb0af23174369853f008a05b40678fd30c921844309848523c21b242c2416d90da2e245a0837d17d2023443a853f17b223242de8a75164a34f40df900310ee28a45158d6b1cea0b1c485872d173a06442a98645061e00a40b686eba8ce184a022c86d17b2232404685bd046a497c0fe8b251a7a4e141bf81bf10ee2d6c5148a2b1ad639d44858d7129d62e743ad86450e82243c3098343008a1cc2344c86d17122fa45ec866f10ea023434492bb0dd62c94580853f8a7e22ba375c08d0b7a21b443a80cf1fa6497c5a088af06fa20ec5ce8b77006212a404281b516120d0c0ae81e10dd520ee4648e3b0c7635da344c875011a22642aa419f90da023405986bd17b21b1478f8cd10d3a259c3378523109249545f68c5d117e32e45c480b517ce144c5b98ff3147228f44bd8d491cea0f84324868924be0c5c0198b41033e2e72344c08d019e2dcc95f8689131e11941a194a1055e31cc5f243e187c22f62344c08d0b7a10fc21d8e91120e03fc62586130c3221ac32291168a2721b45ec88bf0632144c87f8ec2816b21b45c48bd9117e0a644b3808d0a4e149405a83190a26501c27585b103322a844b89271164a34f44f581c08a2721b45ec808d146e28f44b88e750cf604d498180cf07c32c9469e8e22816b259c292886d171229d45b980b507c2016c289453f8f121e7c603925709b620ec98944f98062119214fc1b711fd0a765b988a11df24e0c57e8b5a82d321b45f688bf12ce2f9c292852714ea2fa46fb85a3146e28f44ac8e750fda2a2c00687d50cea05a205ac86d16e62e244608ff3146e25c44ac938314ea259c4a883b70cea09c2059d11d12ce19bc4368875011a223444a92cd11760f741fa8b89016619c433b80b5201a416c5928b9d0c820dfc14e8bd918ba37745f4879f1aee35c214ec86d16e621d40468d0b11ce2fb43cf9383135502d6046829d1e66342c95d40b390da023444a83f517120fec44688bb259a44745b9896710ea148c05983ff13c24e0c18b92bb11aa37745ec8be9016a2efc14f8633136a0ef44f684f9173a00340df8b25122a04f41c4914289f312b42b585990e5606fc59280cf089319742f943bd90ea304c6a4841910ee03546039215115d0a7e4368bbf17b20ffc2a683dd10ea148c0468ced0c060a7ca3d84ad164a17c42b581bf066e16643958dfd1e890a7e43a860310da2efc5f48bd9080a100c1ff8967011a2e743cf941f0b46126427c898713b227b45088fe5214e1cac33a8449077a215414f857b24e113e64d78d49187621dc5f2836d243210c205acbe917b221d48068b251a7a06fc1bf905b173a1e7c6bb800c8167259c33780b310da023444a83f517120f7444688bb259a44745b98a7510ea148c27c8bed1fe6254451c8a370cea384c4ac8971076e09ac1388be70fca1f8c3a581a310ca219c3a887fb00fe02dc05a85f124ea12b44798c290a7d13e64b3866f016621b4046889507ea2e241ee888d11764b3488e8b7311aa37745ec8be90d1221a40af85bd0c6626d42d0891506260e1c10d84f88b4321d45a088af0b4126d6434837f06fa2c9448a8b408d1321b45f488750a4602344da84ab095a1b245ce879f0c7626dc59280cf137221dc1b6837d06e60d045a08b5b03f21a224dcc967144228a44ac8e75077219d471d49b7837e) (ReplayFast.packedGroup 6 0x10046e4897912fe256449483b907ba0d4c4ae8ac51bfd07ce003874f011a1d3403f874b10ce219429180451bf22f840898b91044e17c42f686490c8a2cb425881bf00d6473c44a911d11760f745bd824516c610041b88457132a264c4bd895903e6371a122c74d0e9e219c43280fd016e09140ae80211dd629cc4794227811a1d3c3a6807f1bf2219c43286c50d661b1c6688f1f12022a341a182af03fa089c1d680fd016e09140ae90f7072e370c1ac84e314d623ca122c74f0e9a03f44338865034a069c1b5877b0c31089e3a6874f10ca02347e991e11f5a4402089c04517f22fac0468c491f1d001e022808d000e114c0898227178e1f140fe8244844f001c22992cd011a1774624800710d20c5c2298f1f06a617d4089833306561b2402285230d8e33448a282af001646143f28c890972121460083f3044d17762fa8045000e21a418b84531e3e0d4c4ae811316c61b2423d831916f6148c0468b9108024b343598cd117aa0abc0fe87e51692002c8c28bf906de302425c85270bf2383c00f4353808a0d4c0464453862e1b2443480450a46023436284ab0be217ac09486f3019e0cc42708b2d0cd62f1c473911108a5044e00383170d9221a4022808d1e3e044c3c087830ff612e424284d509c22f1c1a98227808a2f1c5d2831716c621a40468be112ba507c60485f90d3a304c4f68227172231245fe8dc51176321a113c5f9182627b40468cd52106300492a8bfc82273c7c0228007062e1b244348523011a089c1a28113178e13843e28129073e12a433285c18bc64b32089c007062e21a4022808d02260d4e35e88e7278a4444160881b1659044e100835317220e6c1cc811286a717d44ae8be106da0c5c5b1831916f61b2404685b312fe25ec4948a391e1a30040108bd5189a2cb4018839f1812324c8c24227808a001c18b8b6306322dec3648523011a02e40678b2d06a62f1c2e08be1044e29dc5c845c1862e21a404686bd11ce141668584538582206a1a9c869011a138409484a90bce1992113c08d01a201bc003832d019e1b2443480450a46044c18292cd04d217a4379804a82272cb418b8b6306322dec5a4800b0f8a07945218bc712ba423444b8c00800f21ac28280071e3e0b341a140078a0a1774022808d10d616f45e385bf17aa057c5f581f10a9a1b141138201043a078c1148b49014e2d8c5bd80070be6033c59680df06ea0d4c4bc897d12fe25ec4ac8d0d125226546268be111ce0b045fe8b91235a0bc4703840107ba114c08983b90cee37fa003c04516c62d2404685bd178e16fc5ea815f03a62a140f8861b0bb642d41a1834117220f741b683ad0b66100432c865d12f225f44bf895d174a256468689290772001c80888f8844f0234435815f0a0a089c2ee85bd0b82148c0f68f4d0eae1b148e78895223a15ac1fa82930b5a329447945058bba023443585bd0b82057c0ee81fb0f063d3466885050be60cec1664505811a057c0fd8cd10a4614142b592cc8bc3091404645dd811a21ac2de85c102be17742f081dd26323d322f0c08d0bc201142df8bd502be074c2de852317d62a1485a83430dda0d045c883dd1e3e2dec1b6854d095a0ebc0608b630402078c20085b3034625e45fc89590fe214a447c83b88adf0dbc0228ba5178e2f844ae91511be615bc51c897b18261eba40dc04516c630042918b91266e30b44bd8a39243a24fc2be86cb0d262f522c2c08d19a2222c2c247f7811a473c45d8b631802225488e83f51df62e4499b8a3906de25ec60986e90f5f404400f437986f2388a3d1d36b28e91e860908035263e22d2097c0cf073e1974023947b233a04ba3c9c74d0de51d5e36284ad28c51cde2568a868e6321a448a41f383e60ee2348c1fd238518ce022808d04f22f847bd8b630b4f0c5c1c39367238513e604680cf09f115e6382878a83e307c4022875717d514fe5f086cb0da237c45ea4165811a19140b2905b25990596022808d24be2cb45fe88e9172206fc45d92550b7a2a1434e86b319a2222c5ea829903fa4e145b1933706e2339c49f820d12e228f451f82130cf639d4485829d02ca115a20bc08d0bda17bc668888b095207f439b41f18f12023437f80a5128a289400181f11eee0f143238cf70f2622ec4688d270d2233c41b68005099e101c20b8cd7077a24ac5ec884316810ef61de87a315610ef65a3879117e107c63c48a25011a251437f83bd0a7e196c32f90a11a4e012c1d08deb11a200142bc85a70f422f7c5c78bc517e23dec0f88b608b4f2e6c5bf8b97173e3dec0f88b508af32c6c3d08c408a7f0ef405280030f12289404689450dfe3a3c4438cc719e200141d186910af214fc4ed8c408af32cec3d18bc48a7f14fc5ef80790c52018a29fc7a313aa3dec59843bd8f122894046894512562efc1de8e8f110e331c6788bed0746276c289c95316b50ef63c48a25171202344a28bd91256233c05280030dfe186c32d865f173a349c59285a31bd606fc4688bed0dae3b247f943af82be16f4114841e86f327b44f58c1312e217f40f9867a803f0d3c1a88203040e0394073801e853b06fc78187270a9e15bc31e86b511f509be5cd8b3f0f5e2f7a106d13f1c2e34b20cfc21d018105be760816e831f24c435d4169886a0eba06dd45910ee25dc3d58b46816b1af444a405b8b461eac51d8a3d1922))) (q (ReplayFast.packedGroup 6 0x76a0b5c16b243248540d4829682d7039c2918317000e0234674816106d60d8c14b808502d60c6c432815f1b6607b218dc08d10d61be42f64297811a040c8ac824582be01fc2f64161808a039c29182d9062e001c0468ce902c209141ad81a90862040c66e4245862e001c0468ce906ce0a5c1224161862e299c90a836b06ce05841c28b9085b3023435993e4859b17d402280e7165a001c04680d501be2d8c18b8ce9242a0dac1b3838517220a5c1668245034a05849699004848b0234122886502be07b419a81fb23850916046886b0e9e1d3403f80b682c302340d285fb02ba05840af806b04890b3602280e7062e0fb4767842d0572023483d91cf112a1b14363858502b6057c12242b9811a16fc3598c031c62312c3a7874d06950a5e0738523000e02341f182d902d60fb437691c305030fb40468281059a01fc3a68e3082d70f8c18b808d02d60d0c1668c4b10d61d3c14b416b866e3c7c14986c5239e1d2c2f98e21237d039e15c88851176001c3dd808d08621ee402687b3008a148c05280d311a2238c0018ae9000a0c6c0ea8c151f5e07941938f271df6154c51c8a3b147a25ec6098c911cea09541a8872306b23f0c06f91c101ce2c9458c8b1b02d61894374891e86b3001c3dc87bb009a023415c888511c6034c5748431063607542918327014a23447d787b303ca305445d80051e4e3bec51c897b06a2344c0228723000630e41008255147a39d451b89710aa6174443586c906b21dc409484ab1e3e4b3434e8cd10bd219ec14c834502761aec9db88730fd252721acc08d0f0e1f7c242924902f217ac8e0869d215d0c9e04685bf0b8107560ea8182863702342de818310d6499433242b9800e023443d91ce85672c8c58c88cf188107961ac8b58820f22ec44e4063912a0ae46684007800e02344d08007014a000c51282b3064e02344a286ff0a460f1c02480630cb6133c390800b1d1e170445d886b252e001479381070e9a1d2c9c3912900fe28e451e84b90bda25ec6098e750d3a09540f292492382024c314949283cb17e482a4063878e0c9c00381e510d61f141938007078e079443586c905660c6c1368485011a018c6db85f080c70c9c00383c703ca21ac0468063065a17944434063811a1b1478f8523000e251419385c1078e079443586c905660c6c1368485014a000c51286ff0bde186c35388d110fa001479383451822018c18993b70fd235ea03cc07917890796046874f0e9a10c403f81e50d8a3344258890110fa17ba0f2c08d214617b2083c08d010e041c0f288670e9e1d3403f80b702ba1b1ca4041e5811221ac0f293268b83023435981df0d2617741f943c7800e0c9c291808d0b820f1c35981df0d2617763a58e44878f001c37f808d227228942e080a5056637ac46880051176331c30d83c50006251479383c71df60c4c4188a39147a25ec73a894f04a917060038deb11a222ec04691390096331c1d083c5144a02941598327128a1bfc29183f3078e34243bc877d10d6107e3648129095617021f9c6b30dcd0f1e002861b00063c9c77d8c11062628e451e897b182639d412a83910bf212e43bf874b129d0e4658f8b831bca2e5a159c327000e1bfc04682b3196e02940c191391bd6486490a804b11a23a44170808a864f0234003815f0b7a0c9c159855c864f02342de8007064e196c0af841f03ba176c2eb886921460d021bccc1517be2e6c9408b23170e2cfc01f839086b32d6c5a78b61162a2cc45328db516a10c9e04685bd0b7e219400389450dfe07c47478881110e001469988bb11ca0db466380a50746000c7d78efb1f8628e451f897b1216470412a81f325be2d3a0f9d3cb069e293458c8b2116260804103887f05e21e041ef87fb12320e92049cbcd239a2d6a003c0070e96044c0f98045000e1d2c5fc874f011a1d3403f886710ca2fac5c8801f024e024c113c227048b2cb45e3808d00fe3c7c1a181ff12024b3480488bb0d3a1af45ea8be112ba2b141bc422790ca023436285f10bda12b433588e71f1d024e0468523000e049c02281f3178e1d3c3a6807f10ca4d040499219242a07f478f83ff01aa299c6688fb10be217b48e78bd5095a186c45d866b12ae235460041278e9a1d3c4338389181e479c218401f808a2e445e3874b17f21d3c046874d00fe219c4328b63044e262c4ae812716f60fb479586ed08ca0db45a481ff07c64acc1ec8709112a0ffc09a801e824f01140468865131625745b18bc70e962fe43a7874d00fe219c2008127026a0914546846506da2d2444a9009003f1a745ea85290a4e19ec1e3801e848b01145b18401011a21944c58be1178e2fac1ee83b912b228dc7868c0124aa3e3a093c401008a0234432898b12ba2f1c3a58bf90e9e1d3403f88670a462a1405b80d5024e0f7478f86c51f62180c5ea85fd1396304c4ac8ccf0f29049e06a80450e962fe43a7808d0e9a01fc433886517d62a14546834308ca0db40938b4903fe371c2f690051b320a644bc869d17aa25c4294852511f219ea113c04516c62e445e3874b17f21d3c046874d00fe219c4328a850a462cb412280b7020e3c1c0d4869b064e2f545bd84011b92089c4bf897b0cee19d449487951bfe0f741a98ac4848b01145c8874f011a1d3403f8865026a089c5bd83ed0dda2a3434883ac844f01145968b63178e) (q (ReplayFast.packedGroup 6 0x1ec66880bd17fa49544738c4918022f840898b91182a083205ec08d00f63344022800717e62d245b18523017a30046588b9101de025e3fd87fd012d03be178804516c62fac0038bf303e21d6463540bd808a001c5f9820b17d6200c6c889ff18b2260451d80bd1d5e2e4205ec0450a4602341608d6f0a7e041a03dc04516c62d245f5803317aa001c5f9808d024a2f8405e8127172231245fe80ef18b228ec644807b1801049e022800717e62fac5b1812517c2082c0198bd5011a0dbc1068c0124aa2ff407789ff12d2260474994af03de1bb45bd40ef808a001c5f9820b03e2148c07740bd808a001c5f98beb16922d8c0928be100da082c0f88523011a033c5968375017a300492a8bfd19122e441d6812713fe03be70f8de301dd049e5f98b63041625a44c08a4b295e07bc8768b7a817b01140038bf3041600cc5ea81f10a46023436880bd041a31645c88a3b18922ff4401828c824b023435e88e70582342c5fe8b9127c6300205ece1f1c3602f2089c1f1008a0234a3d90fd174a186c3248bc712ba1c52073c5bd200d00ce04686b3223a02340228dad1176148c2df86b30d261b2c34c8135004230045bd889507ba0fd45c889a31fe5007e6448c00800f007c003803310f21a9a00fc033000e148c04680e70b7a1db420f808d01ce16f49828045006619145d2864317c2001c3b6801f165a2a1430d81f10ba221ac3a6874b0ede1dac1218113172206fc11381611282258c12b80fd024e48541b58367147a28fc5a487cf07fe0db473a890b007e495408f8125201e155c153818f0141095e5f08b2d172206fc5b1835f06e21edc5fe81db0b461cac4fa890b04ae0f741f6845708022dea113c04517c202342de85230d9614fc30c8c0101aa03f4010925511722d8c5ea8bfd07fe0dc43388da282c328e44f68be1165a2e440df808d0b7a21ac1219305174a049c1af87b717fa076c60e4127811a16f4435876f0e9a4c1407e921506d61f3c1ff92551802049445040e7808a007c5968a850066186c003875d03e202345e38beb01ce2194434815f0b7e176c0e98bd502c233a457e8b9102d62d2409384ed0f6a19545fe8ac917c225740ed82f10ff6089c4e789d31826324448589ed10aa1fcc8bd8a8f03821fd41878028844f17f42fc80d91ca105ae0fc934082c300cc04680e70bb6175c0af886910ca01145e3801f165a001c5b1816111ce195416087cf172207e410e86ed068607b45bd83dd04d6372420089f282c3007c04680e70066176c0af91bd0bae176429180070cd614542b585e081cf01145e3801f0066148c04680e70bce090c43586c9062e0cc437983530cd5039e0228beb003e039c18b8afd189621ac5c88bf90e9e1d3411380e7008a2f1c00f80330c36001c291808d0f7a486490a866b07fe035453386bd0d322f548e78d0b1176255c60040e7808a2f1c00f8b2d0066001c04680e70f7a1edc33586bd0a09039e00f8033000e1a9c07381278cd6239c3e740e7808a2f1c00f8b2d16c600cc30d8007011a1ed4288865517fa17c48658be10d3a334418d888b17aa051418c92b3067e119c5c8401f8066023432c865f0c92197430d800701ce444c00380450066186c046865f0c92197432c895d01ce058400f812708a64b32093c08d122a21aa00fc08d0066192432f8127003d05865d28bc7011a2d243e79255189222543fb83fb07da0e2418b813d079a07fa073c08d019e011434e86c519a23c7c15c8b490f9e49546248c0128222e440738b6302030c5c55040e7881a15ba019c007008a02340738101019e40145ea816116c605ac4b290fd0bde2f843628cd11e3e411414b886700660ae45a487cf24aa473c624885718022e443c3836f0402083215cc39f24b90a5e046810102d643f43628f1f000e039c0b092c110d616e400f416b800e039c0808161008a0234067900510d2057c2de8915237a33442f9931916922f1c0468ba50f9e49544738f2718121fda0b0c08d019e049c1c4831715422bf44358f1f07fa245436285f3095a01343e788e70ecd04060738007008a02340b08bc70b7a1db430a8101062e48a44354101800e039c0228161178e02342de876d0cca023400380e7008a05845e385bd020238b465487bd035646246b18aa510d60eb43a5811282c301140738b2d000e148c04685f502c22b1452186bd11ce0b043de8bfd17222d241bd82f102d62d8c14b8b7b05b210046e48bd512f6265451c82b907ba3c7c1fe84550b5a22ec83642b9808a039c4738bfd011a1af41608893222222ec2218c00852f0234140c6bd223905ae07385f502c2023456286bd223a05aa0b0c2cd01ce01140b0831907da0a5c15c8bd5112a0fb418c85f5011a1a743628cd10d7a2f844ae8419139625c433d813507b20a04981429782c20fb418c85f5008a039c596808d16c60a5c34e86c50d66334435e8bd517c2257462689cb12e219ec09a87492606057c35f4297a23a05862fa804501ce2cb4291808d16f60b645ea816116c60c6c14b8b91289e25743708d0b18010a5e6b78cb1052d0c6e0228b6316f617d4596808d0d7a2574a278b91190e322414bc8bb1429058602280e70a460b645ea8b7b059a17d45968007011a0c5c674816b0d3a1b1466886bd1e3e2f844ae8419182627b451c94c302c20d8c1c28b91037e33143938c0124aa) (ReplayFast.packedGroup 6 0x5945e340bd808a00cc5ea808d012e2ff492a8c0111ce2f843688c491722473c45d801f01ba0f741f6888b16f602f42038ff324be28dc51e8b2d1dca256473a81bf077219d439340dd811a011404b8bfd239e22ec62488e724aa007c0038bf301ba033c92f84651c5e0c5c99b40dd83e201140198bd5011a025c5fe92551802239c5f086d1239e22ec0038bf3174a32ac6248b91003e2cb477280ef16c6037472740ef8b4e023206ece1312f601145c881bf18021b4454281f116c64cdc89f837102de28f451f90cd1cea242c3c585570382115c22d82a30d69025e00f804500662f540038523011a212423b809701ba2f848e78c891722044c59681bf01de1a74668888b03fa530c5b18371028a2f1c0928ba50f8e012c7728d7113da27d44a0897b1216046418c8b7b080233d42d94119811a01ec1a18b090172179408c866501aa445c3868612824b023466881fd239e222c03d86c50c8a063c20b85b70bd204949b38b09028601fc0f5806304ba096c29041438c8a124428b825f15a1049636484d3025103be022809719122e4406e8be102262cb40df84771092007c0198bd50a46023444a92cd223a0f740778ba5095a416c2b58bc712ba2b148e885990b520c5c1c381690e560d944f680d518261062077c895008a044c596809719122e4406e8be108ee212400f803317aa001c5f981f109da18f43e3804b01de27b44f78e13192204943b190e904020b94131833504cd0496022809700662f5406e8be1000e2fcc23b8c891722044c596863d01de27ac4ac911d16f622541fd83dd003e148c3fd87fd17f247a43f1916f240e09ac8e38b62822702348e7804501ba2f8400f8beb00662f540038bf303e2148c92f8bc712ba041c0978ba518121b8c6cb87e9139e1fec5fc89b10fbe30ec4328500820f033c668888b057103be2d1869681bb00ec04bc4771092007c022803317aa001c5f981f1011a300440180970d7a294c06e84ed0aea1f1c5e38df924be012c44a8337067624e413282d11ddd03760228097011a148c5d286bd0e6e4b3204bc849011a15540228be11802007c5f5800717e602341fa809709f2497c5d289ad178d025e1fa8045000e2fcc6008beb100611dc0198bd517c21b4444e8a391c2628d425c801f165a22540228523011a1a743628943051e020c5d284a90251007e046834d008a0234083925517fa007c2de8bc710ca2fac0198bd5000e2fcc29180ef01ba2e9404b93dd13fa24a43718d0b17c103be046801f00f64b3206ec045011a041c92a8bfd003e21940038bf30a46025c0228b49011a041c92a8bfd003e01ec06e8b9101de12b4178815f10d2001c5f981f10a462254685856b07ba2f842cc85a910aa284450c8e1312161d8c7af8201165a0e241e94107808a03745c8808d003e01ec2de8bc7169200cc5ea800717e607c42918c01020e3c7c0898bfd243a0bc440183a50aea166430f8ba48227011406e8b911802041c1f68b7b080e3c7c046801f0b7a001c5f9852311ce1d5ca088e2e820f023400f807b11290376046801f00f601142de8bc702be074c4348b4917d600cc5ea800717e62a140f88c4907ea4b045298bfd165a2b144ae8d6f196222ec600880313f200ac6bc820901ba036446e407b8286057a00fc0451692023403d83f514a6041c34e8cd10532007c0228be1011a31245fe8beb00662f540038bf3150a07c429188030a7e230c44e8a39146e384c4b88e1f146a408c33d87f316c6120409a88f9245a2dea083d11300f701ec0228b49024a044c44a804518022e44433803317aa001c5f98a850a4602341ee83ed16f6101c0b08be10a7e331451c8a3712f625644b894af07720edc09a867504e22fe48e78fe90ea223cc03f88c7020d05865c88c0107da2dec20383dd011a239c4c58bfd243a2cb440182f10c460dec8794113811a342c022808d24aa2ff40928b9100f62fac5f081db02263fac4338b49011a3fa43a8807f0be22a941c48b2d112a0f7478f8f5f095a26641638ba4822704940228b9100f6219c5a4800717e602345b180ef04161ff40898bf9075a1d4c3a884be824b01145c8807b10ce2d240038bf303e2148c04686c50d7a3c7c092925517fa076c178816116c646b40f783e318d61fec3fe87e317f10586022808d24aa2ff435e8be10d8a3c7c34e807b10ce2d240198bd5000e2fcc2918aa1165a06fc6388ba5040a05844ae872713d627d44b8890b0cf63d7c8bd81350762362c5bd4161811a1b1478f88671542012492a86bd0c8a0582102c08d0d8a3c7c4338aa10092495435e861b158a05860b085e9089a063e386905c82c302343628f1f19a2219c1a189010bde07ec1f184a901fa1d5430988a90fc50496022808d0d7a2f8466882990d8a3c7c34e8b9100f6219c5a4803317aa001c5f98a8503e2148c60094110a7e04940b08b2d009206fc1bd8f030e4e16642a7861b158a3b940938b63031e2fe4294880d10a2241451c8a37040a384c4b887610cf612e409a88f920a24c0c5bd418f90ce02347f4875100fe03f466680b70c26135c0d3871682c30234550907f16c60db4093c20b041901ee676807a824b27ac4f48971198216c47f98b7a820f01145c888e7282202f647380451802001c5f98523011a4b3488e875716f6101c717407b808a2d240198bd5000e2fcc0468b630416))))) (q (q (q (ReplayFast.packedGroup 6 0x28fc648890b10aa1fd448c425b800a230c8c98bab0e36095c0798b2104b634cc0c14239970a001446191931756095c59e834706de103411c80a500ba000c5908d4f22f6335c5dd42678eb6246a132cb6b1ea2102a12ec6350946258212dcb8504ae2cf400184f125523fca12bc08d04ae2c84895825b11c62f2a12dc257164209743e08bd314262f3c1d5825b179a099400289ad078a2eea132c25716422344895425784ae1a74446810b074244e4025826504ce46843dd921908d2357c16992b484cf2f3c1e282671775099689c810b04ae1a7413282711776049685981251ced09c61328267179d09965ab83a104ca1eec67b8bbb014a23444728003000a36c45c242678dfe2f4c13388d10009099e1328bcd135a2e6412d91d9074e2d5c7bd8b8484cb2f2c4718657203909761d58a7e84b721d45cc8e571d2d095e8c98bab078a1bfc12b88e317a62eec12b9193175644e45cc8bcb0c4a168c05288d111ca000c0028f2703122e1212bd193239e2eaa11ccb5720de30fa11bce1318dd08c60528002844f168c10ad17f15f1083618c90b084130224042812083e34c442e193528377111c96486ff17e106060c083fd067d05be185895b042905967dd8e2d19521ed441381ba82c306fc1bd8569241a047a0a0c16f185e189458d41259d163d0208ac5912315034e38f90ae817b3bb439d4097822a20d40b440598642129200fc0c901fa43c200cc07f1a964562003c01f000e006402ac08d0cbe298408c86c3019e20f4022c3db020e057c87e4019803e023405e91c90dfe001c0f88523194e01545ef8b8f17e202948e7800311762344002840700321fec0228059168e025c4be897b18b228e43b292db041616f4a6d8b60812f48ec8f194da80b31bfc04683c522722f1464a8ba2808b007c04680bd0dfe01548e788d1000a001c5f88019102e15ec8e48b8f014a000c20388bb194e2f7c62081bf15021f4402284b909021d7c0388b4706f6025c7f98a39146e28f451f897b12e239d46138059018a536c0398dd31f85025e36591dd2559006600f808d017a1bfc02a91cf11a2001445d80a50006001c5f891c9171e31045408ca717be1f440f8804502c628e451b8a3d147e384c4b88e750ec61d841008577090201c45a380d304120314647807301aa132c0df801900b101c637f83c522724f8202cc78b130a14bc2968fe500b2154414e4055811a007c65380bd000e01541ff808d239202948e78003117623440028f01277a4e0c2038803229208046c88c5914762274699864f078a536a02ac08d003e329c05e91c9000e07c429180a5239e22ec46880050282200c44f8a3912f6384c3b1820100aa01c41e285bd29b653ea038c08d177a025c8e09139071604946474055803e023405e91cf11a200142918007239222ec0a0880303e2227c51c8e130ec212e43b18201147e242c51e8e75182625ec0b0807100aa2e145c18b190c5231340158e71169d01c6052808d194e16fc35982d907e61a4c30d865b1d221b2c1c89149185d0156003801f017a02348e788d1000a22ec29191c90282200c44f8a3912f628fc48581f11c261d8425c8161090215dc51b8971014a000c65387d11e4e05945908b25149a01547f287f307be01c20b2c08d003e329c05e91cf11a2001c00288bb0a4647240a08803113e28e44bd8a3f121607c47098761097205847938763040228f473a8c13014a000c3e881652272083464a862902de2e6466c802a841b2e5c102c63d072105be3148c2e82cb200c44f8a3f121645ec0df81f11472384c3b084810aee28f473a8b4114a22cf459d87f300aa18a46e983df03ea00aa0b0c08d239e234400288bb014a000c8e486ff078a16f4323861529b6035460a82531bde4b74a004141814a000c0468ca70dfe2e2c5ed814125b6331432382d9179d05065938bdb0dfe28f451f8e75121645ec5a183c522722f049578629029101560f88a39146e384c4ac87630ec20edc1dc857709020b140ec8141027e1e2c4c287a900aa14b20a1c2b122dd04569d6843e81bb1c0497140bd817a02343ce801e81a72fc45b08b471d96533205ec01f0d86001c04680bd078a034c08c883c81a7007c37f86c3011a02f432380d326aa029400185bd078a00140ef80ad000e07c40228baf01ba2f7c6208bf7171e01cc97484cb168e06fc110837b120a058c1c5831727ae08e451c88890172250408a40dda6aa000c00280ad01ba316451d889d113e188c27886d1170d03760029355175e000c04686470b7a02b43b087630972080452386150d9606ac9e6871714723a444bd914902c2532205ec01f000a077c37f80ad000e07c4022808d1e4e02f406e935527ee28e44bd8e13014a44e40018119175e1d8c0a18bdf18822f145c7807324762d1c0df82210c520e2c18b837b046e08e45244143800600140a18bd1171a2ca45a282f104422f720a1c201000a050c0b0c7e925d5050e1c594e9024b452450b81a90461046689c865b0dfe477c089c0310e250376046865b01a502f600f8357003e077c79380050dfe02b400381f126aa4fdc51c8e131bae025c05e87e9079502f66208ba30c7a4a92004c00903e9025e9ba8bbc806706f40db870a803f01140198bd5000e2fcc291808d003e025c5fe925511ce473c6248c0117c22e4436880bd0eae3c7c27c8b2d0c66) (q (ReplayFast.packedGroup 6 0x113e20388f1089e1ad414d83b688d310045108a1f14562564619890b1b8e0edc1dc845708aa0a6c0518948848f1eb41234465819e1192233c8cd0c7e06fc8018f5f07ba0c3c759872c88a7225427b828519a11136846850c888f235c8468d870941110e3a582231d4648848938a7b019203fc90f923085e70a94179443d8ea61d443ee858d0b16236c767408f811e1f7a216c317070a263c672846f01fe3502214c4e31011107e1c2831706c5102e06a8d4c85471b1c151440991a634021f5c0d50bf90ec621288d7143a06ac1f5439d8c8234da163c15f0db20912145c903202213148638601100a1a120a5c3891a36500c37640d79e9e433406b8660811f0a2c142808f006a14cc505814a80e72f34039886d17a906761c28317244211bc6a0819d0bbd0aa60af8d050489011e076865d008e04ba12ec4bd18c205a211ecbf500422f3a118c7e50fc24eb42c78f74842320043c541e5a37610e2070c6c9176d01765ad804510da2d8a022c0451c1a2d92022c6ff16c21b0c5ac8899008a3b444618357014a1022022c08d0d66011432d82a91805011637f8b610d86023402e8045024a097202ec05d1662011458a80e106ae2d3c0f28b510dfe2d845ad821116a61b0c1188b5884232d6c0f28b5100ba2cc437f8b6106ae2d3c0708211008a2c5432385bd087a08f45ac82c71b6a266494186cb0cca45ec3a5926d09c24d947d741e58dfe011426780e18d8601740228a6501c2129c424839d00420d5c5a788d107622d4c39081e487632d5c5ac805d1662011458a8ab91c4a27ac4fa80a512e2242c5a6867b22f60ec47af439d873a0232204cb4f16ca01745988045162a2d347d792a91d090e765b284a701c229945ac805d1662011458a80a504ba17545a78faf25523bea12ec84900ba01148e481e481c3129c20588bb16b2084402e884911862d9421488b503420e7407042118dfe2d8410888bb0d8609745ac88c316ca1e846c3858d194a4a0a12ec21108161bfc5b086c3212e2d644618b64842302348e48210844f270c20442118d861bfc5b0805d16622d3c178804500922c545ac822716a609743dc832f0cb63a3c5aa8b65014a2d347d782111e1909761138b530dfe2d8402e8b3116b62d645a78045162a2d440f28db50c8e16f436586132506358c625422796b61bfc5ac8b4f16c201745988045162a089c5a881e504631fa412e8b5f125a2d92113c6ff0f724a0c3a586f110661ac202ec05d044e08c45a88417a2720232118c05d1cca017442286c314ca011458a8b5916aa18a420b85a309662d3c0df872b13d233044688b651e1a08c220bc6c300ba22ec68184b4844f46845b0405d80ba1b0c5ac405d808a2c5402e83c516aa18a438d8a650dfe2d845ae8417169e102c0df9139044e2d4220bd1c900bb4d6c5a94045811a011402e81190e79011604680cf11c2197c022440b8d8612d2204c5410e96448c4c68e45090a1f9c01a43f3862e312a1f5c47f1a450f7e42f8c6087b727dc4128d010e8e16440b443d9a8b23b7a109c21308120d3a1e9c59f0e3a1c1422b43cd8d9a13421e5c07712e90f1e5148e75143e330469243aba67638121d3c74f0e9a030c618409381262efa1d2d15b0a190e4e47684e30b92202430c4359905e312c93688ed0b9103765c68b8f169e2e2c06e8b3486a71fec45b80ac869743bc6ec42079016081c6a943398ae61d6ca34432f8d8238b471487b90e650cae3ad81b912350c9e982807e86431c647a7422d85ae08b218dc1dd045d0bf601f856885ab236468042cd925e2e5a03cc07917bd0b165ed825717810b0659f8b3b04af1b5c3668005004201ca0b0c03f218a095c0b042b190da2e720b6cb8f06e62d8202dc0a707ea33fc45d82c10d06085c8e48c490fa2402444a829d19a205b4157827f11d608cc0bb8ee5009616bc95d805b273a28e46a482d91e2e21da02dc2b100b505de1cd817682db0fd444a807b19a21a748048cff11761a0c8e48217189205b443386c90fc21f943fd93ad090e163c01a906905fa0b54199832b0bde11bc30d81b11c92192479382c5113a4aea162ca39147a384c73a8727039b2e6c3558bda82db0fd444a86c519a21b1c34180a720120a7467f88bb0582085c8e48c490fa24b040418ee5058a07349968afd1a2e07bc1b6816d059a0ac49ce8a391a9221dc16cc32f16f50ac67c182b109950b366008ba717ea2cbc5a58b65041631a20b6d2bb00b7016c12d8be080b73b9434e805b17fa2e945f98b2d17aa1b444a1405b90da2fa40b68bcd14ea2e7402d94ec839b01fc3a887e10fca4eb42c781cd006a0bf416a833908dd0b161fa8895053a1a0c67f8c4908ce345c03f87510fc21f948349482814f0fd4341821719fe4724624831920124a5466882851d86029c23384891a2d0b068e48c490f3d0ac64018aa8854f137474a42a38d8a334435983eb234e1d2214ec6c519a21acc14184cc852f21942f6428d8726303c1b34271a36e189c12dc86d17b1011e023839f0ff22dba12bc937061508e6856891a82273464a448f430cb6191c0ea87ca80e7383403986c3179501ce43a807323262eac8e4919317561c6c5c2823916ae044c052825a8227095c59e837b1642197c7a181131079096e00284f1000608e45ab8257167a2e1417888c313a22f34536825b179e200c28181631476) (ReplayFast.packedGroup 6 0x16f43238cf91a3205f2045c6ff0126014c36180a5000621d45c18bc501162cec04a84a311a204c4056808d013a1c840898b1f05ee011450c840125c10256049808b16762e0c02986ff178a233c36180a500062264203811d07160c5c0718b1f0aba02648bd80731e4e26444cc8cc11cea228c056874b19ba2ea404a8e2481c7014c0498b83011604740cf8a11135e2c44052809d17521bfc59d8b97178a233c0018bbf25162c1425c83f301c637a43fd83f0833f1bfc588809d05ee1fec056874b0fc20fcc1f180e31b9e33f493d8f1e823b024c0458b3b023a2c7c04e808c823b2e0c02986ff178a233c0528003008a0dbc203820705e2099444c917b044226544c9899100e6258c4bd89591982077c61c8f4f18564364698874b04021fec3c58781129625ac3dc811d172e075c89241538fe60dc40df88cf29d615e4787408b812645e473288d1000a432430d87bb0dfe024c029809d2272067c04586cb1e52077c359874b176e448c364408b80961eec5c18053178a233c0528003072227a46608ef9114601143fd808a8127024c04640f390ce0e9a071c4d910ca0c5c1d180a5154a030c2498a99276e0fec6e740998a0e0fcc0ef4093812616fc0ef874b10d61b2435985410b7e3f8411340938dfe02643618093117604c4285409381c6011403980a5013a014c12b85f50006473c46880051f5e332451c8a37147628f44bd8c1312e2324473a8255012631347f28b19149a03cc31b86251eca1ba43cc891e81e701cc071804500a602940018cc91472304c6268a3f121625ec04c874b013a44e43dc8c1513b607ca071c0990e9602742fa83170aba2eda04cc099013b03cc071409980a602643148b290dfe4a1c62040998bea026406a809d242a075204ec09900e6014c12b85f50d860294001804501be2c6459486ff02a61fa4189409980e6014c43a8419182628e404c8e65234222ec056832911a2128a04cc5f503aa01cc029841913a62604052800310ea011460a8f4f1b8e0d442518b8d07fe0b544a640539c1a02741c580450d861bfc5ef80a50006014c0858099177a47044bd8a3912fe24a406f87a7000a142c77c8c2b13664b6c79387fb0e964d3c93d887b28de0d4c9428da6813321d404c8e0d094505f625e832d0233090c4354099813a0e2c02286c301322cfc5c386ff17be014c1bd817d023202320becbdb1cd614c208cc09d07161b0c05286ff17be014c08580990092000c197826f06f2080494780ab8b7a191c3a585b511890276361809d0dfe2f7a04ec6c317b23834002809d177a02940018b87080e142c0298099167e0dec53882f1023234bc6988d430eb602ac4ca8238815702743618e0d0a1600140528003170e101c5de811911423c9c04c8bd90fd22f7442492db0e961b2c0b187fb00a6042c4bd91c11db602aa08cc0990d8627545c38b3f014a000c706800505e202745de84070a16014c1bd810b147228fc4b1897b1216470422a83dd08be373c0f7823f0402323c50b80591fb5027605280030d862e1c7068005080e142c0298099167e0dec5388bd9013a2f6c3c885030dfe2f7c7c182f10c4628e451d8a3f1c2632444858a3510aa116c856891b0ae206cc3ad409d8d862f6405280030132014c0858dbb099e2f7c137809d06f21fa41008bdd011a191c2de84bd0b6a11f204ec6c31b762f7c029810b17b2026418b81190fd22f743a583f30b9231d404e83e31d46452464782e10fc1046604c8d8e80330c5c552801921e1026642286ff0d86014c0858119072a026446890f9110a1e7433440998132029400180050d862e1c203850b25b628e47098f83023221d40be80730a8a47640e6417d8132029400180050d862e1c203850b25b628e4709811917be2f6c5de80530216288c5cd91d9250a255c06a8c8f040236445ec411981321b0c5de8053021602943d391c112f628e470680050a164b6a04cc09911a2399204cc6c3177a00140528003170e101c28587bb00a6042c37f8bdf0132077c4d98073147225ec8e08395133e186c4ab885301aa12e460c40998dfe1b0c5de8005014a000c5c384070a161eec029810b0e96046427f82410876470404c897b147215f40b18ff300e61fec1a986cb0f02135410e93a90b9606bc34a817d03a1046637a874b0dfe1b0c5de80050a161eec029810b170e0294001804b0a2a01148e0895512f601cc51c8cb302c6046443545158f760e5495a41198e961bfc3fd8353075639b2029c6c31646046402986c30a4a2c8c08c940d0dfe2e1c052800317b61454002850b080e3e0c96d8a391c260732292c845023302343618b23107a2c4408c45158d862c8c46885152256023228ac8d10dfe1d748ef425187162344128450590060fc217ecb41164a0bf45ce4501898a214a27cc0a5000601147d58f4f1f2a3bf2057cb830c9e2e345c58b8f163202bc5bf44f7946e25c425944f19706313458c44bd8c8e16f425e85ef0962121430e44dd8e4a1c9c2d1877289a316542c48742899b2e245df90a71739132e14b85f10cb644b225fc5230cf112f632389a485ef2cec5cb82f7178912d637f92e6877b1bfc1de892b17ca1e5c5a044b3800e19e2253c6250c7a2c7a17ec63d05f9123e247877501620daa252c00316f5128e0028c00894314a4292878c890f02cc59a447f8d6a376a237c2011915))) (q (ReplayFast.packedGroup 6 0xc9415143ad91aa3472066c0cd02bd0eae8c684a4874f483c0cf43a3a3ee08721d0d1d503cd0e4669e81508457219c3a7822b0e9a0e421cac0f7249d0e4607e836a8007000c7e442bd80060af21c5c00312b90de6001853e86e3000c507435f80060d7a16cc00305b10d5e001865286ab000c519435380064872199c0030f3d0cbe0018a42863b000c24d41db8006076a170c0030a350b5600194ae858b000c99b42c18006507a15ac00325310ace001932a83e3000c0f8429f80064aea13ec00325e909be00191ac84cb000c604425780064a52129c0031a21094600190528483000c772423980062b1211bc0031c7d089e00183ac8443000c5a4421d80062f82103c003150908160018b9083e7000c47941e780062fe20efc00316c5075e0018bfc83ab000c5d241bb800619aa0cfc003178d060e001862082fb000c336417980062cb20bac00317e5054e00187c682a3000c5f5412780061f3a092c0030f9104760018c0682271d2c88b410380062b140238c0881c7057c03f80e281e32f6402f872c81c7091423685ee81bb135c3288610818b0eac3bf40bb8a1a172405d88b8817f148c33e40af8006475c5b18f25172102b621c94bc811f023c3f040ab8f3601b45978b93259a1a7435e8b0117c5029600185bd0bde0cfc1a1848b03c207f48f080fd0759025e1f4827d1d9d025600187db1721024e2de8e31063e024c05b815702a200d4215836506d608ac16b8397012a42e430940958e2e190c74f4093863e079ca23836a80070d5c00140558f1e1c52029c1c11105011664484a2806f1134223401991625294286401791f219fa002c8cf1ebd000e02a8019108a1bfc0228037002e024c0528005012a4d4451e8e751472384c609800300a61b0c99181df00e6379c253928b2266052204ac05303be3ca2049c0190d86000c1d088d1110a473c33440458032000c01b801700a61b0c45d8e891bd602b429b82b30f1202bc0dd88cf178a01e485f4021804201ca00cce0d014a00640228c15006e077c0398003002e1bfc30480ad00a61b0c002850b1f5e4ba43688d5301ba024c5d780ab06aa082c09289e916262cdc34e8d70803300dc0ef86ff002e1b0c0528097117623440028baf006e077c039809711a222ec04a8003002e1bfc3048018812f000c00b86ff0f96522204ac0370dfe02b40ef8003002e1b0c04b8d190cd2094404a40978dfe22ec46880930009000e001801717ca005c01b84b48007025c0018072812f00dc0ef40038006105c046865b1a3233c445d87890f7e234400cc037015a0e2c337801700a61b0c05280050da2313c51c8e130ec61d8410084b9191e452474881a90e2e477408180188007105c01b800316822d1437f8f7880071bfc0228017006e025c01b8017014a000c4ff8981299248ec3f494a0812f1bfc05683bd1c3d00de01b808c80bf4be45c4403780aa005c05280372272196c02f80bf0716346467880c500321efc432805903c608943f080971a1e040c46893ac817f015401b9139182a017c00b86c3014a1bfc8e788bb11a200147d780bf25b5017e2de80c50dfe017a062c0372272005ca6d405f80aa00dc32d805f00e31b243a084d3063a325a02fc0370cb616f477682c722723ba423e8aa5014a011402a803722723054024865b002e014c36191cf0d6622ec468887b00e600147d787b10da22ebc12984b9189e049c51c8b471682384c51a403780aa005c37f8037078a16f477687cb29b612f467b949700fd00de05291cf11a2001445d86ff00aa005c02986c301e20c5c774811d189e28f473a803717162e7c5e08625029100de029801701c6015437f91cf1176234407880a5000a1b0c1d083171dd204746278a39182601c451e8e750096200c0898b1b278e2e5c5ce862900be428444484dd04021a7402c9149048a057c3bb8bb700fe00dc748916d10f235942654071a39e234400286ff188201c45e280c50c521b5208ec6cb1e5234cc9c0847d2195044e4018c4f147228f411b8e75022503c60528003000a005c02986c3008a3ebc31b92db147228f451f897b1cea242c12a893b100603c43168113840a2c7a078c0530d86029400182570db61b74327929314d2054c58f40e3814a000c8e788d1000a22ec37f8055002e014c36180e3008a30547d780ab0c6e094c16080790a0a0b12071c6ff07161f2ca6d8019110e176c02c81dd264102ae00280a51f5e305405540bf9c2e13e2055d15d09f10276199873a813342a447b408b837a0a7a02ac055002f014c05286ff0116005c3fd80ad0e9602ac3dd809d074638dc2e688bb11a202647d7800500e61b4477d8a3712b202fc3f040cb80d2032c07840bf814a000c135822d07c60edc91883dd0d920cf204ec09d011502ae3fd86ff015a1d2c7fd835307ae1e043648e7f11bd0256002850b0127014c03986d1056a1b0c0528003113a28f473a80930d3e11e426e80be812702545da401781161bfc0498017013b02342de8647078a1bfc2679305030612f433284e100fd02660ba81de8127024c046409597022e541f88b388127022c37f83c50c8e16f404e84cf012602ac3a583f310d619943ba87c48127024c46880051176022c1e286ff013a133c2de80530d86077c03986d1012a28346608183270d025669381790b4621546fa8f0a8127022c37f809d099e) (q (ReplayFast.packedGroup 6 0x28a45158c591cea242c04488950d3a0f840a3872702110226a0988bb07ba3c7c44584b5032215ac3f481470b321cac5ef401f886a481c0428089062e008441b92b711fa21ac3a880fd003e0dac16b90f70fc614bc035856302ba225419b80b680330974014850d062e39e4019941303da006442085930b12163c493803b03b602342de8b0920ba291c30c82411bce035405d8cd1259a22542b583dd0956179c3aa816b01b628ac485817d90da064205dcde70482076c0f6941307f6060406d8a291ad621b417e8bd8811f1a949464019806607b428680191eda301200cc50d117205a400c83ad006639e418b808f070e060478f888b07fa3bbc0be8b0920ba054c025893906220fa41b880bb090a1d520bec50d117205a418b817d188a05aa0bec50d0b9221ac3aa8491092a171c2cb85a902f906061c38317112a4e1419f818103f207f42e48cd10695052e1d0837f1b55051e74e87e902872cac0df8bde811f22e40b4856d23e239e41d681db07fe07b4a0985f5068e0084047905d0119023e6f38241023a516406d8a27145232444d88d6b1cea007404780651b522f940208bd8811f036c515890b145239d46b5945916f22d1c5958bdf007e05842369029032901963f48bdd1652400c5a240338a1a0c5c01088a7006616f47748fe908fa03f405b89a90c3206940b4842f1156162c0ae8069138900ce25b88a70a1a39e418b8021006620d447b88ab14b61a3c07f8365070e0c6c117814b002a1d4c0f187e50a5e01ac0e88011013100ce25b850d062e22e48f881690066219475685c90fbe36e4141853300de4d1c9664033917205a48f883171fd221ac3a880fd0c32184c26b858b02fa050c4e2806501860ae2014c08f005210940b48435028e0a244b68029011e00cc144886d17cd07960b48839074a0e4a019c08f00520a2421281691072492c21a814703b615b401087e903ca05cc90a83331bce03545c48a7517b218ec0198429177d00ce2d186cd0832273c6098c9113da00ca0f2c7e9011e00a4144842502d220e49258435028e076c1ff8b8916822f641be9003164a03cc0f282710b420f74155c101011900ce39581b700650a262128169086a07b40a3c3db11a60f7c480830c8053023c2048147005207b60f381d70fd205420a3c8d5028d00a620480291176321c0ed4029862e04c4047808d00521d3c114930506c64bdc03d9157112a447419a80a1852607b2014c08f011a1a0c2e88317026209c490c8409057a00840af886b0e9a03cc218824306da21dc50f8a29120635ac73a80a124924a3c15e8877145235ac00e8a2b121639d450f8903144225c40af86cd0832035405b813505123a745a28b8d165212d42ab82ab08ce070401442898fd21fb43f5867b17122c945a081910d46119c01440a184e200745fb8bc517be2fa45c78079165649bc3f887ef037e070437b872b13f624cc23f84f301410846260803281630164058836683cb10d40b484e311da02ec3c340f38e9e1d3418b8389181e479c0794131874a418c45c91571ad200d2047c3170e9620bc3f0808f227610d47ef8289091e312a047c82f0e960794028842f011e346a028c74b105e1f846528317004204c44358359092608440b48c350a5e014497b42118e9620bc3f08ca5062e163490485331c7245b49668bb700d214220f2c74b105e329492980350a7a38e4070808c828f079445a40338fda1fac0de80330d6a084204dc63b119a1eac43b8a291cea00340db81470d3a168c54a80211eca28ac4858a1f1206289c648889924de130448b809b0596212a12ec8d30c620972185c405027e0ee2027c80f197d01062d1863b11963c2442a82eb009e130c2a086d30616244c27a808b037e156c02044f58e5a267435188fe809f168c465885505d60a94784863b09f613d42ad90e1001a1cb436986cf0d46013a2a0c5a30e563d94045436f8e5e077c1b782208a7f1d3c114838e85bb2bc416e898e85db233c17642f98f0a0be229cc5bd0cc90ad605782b488a3076c22844b5874212d21d3c239074d01c63228070811f3c4404743db91a60f6a087c10f008d14de3378716802719bc00940118cde00420adc66f02b514d633785488a6319bc2a3452f8cde150a296c66f0a950576337815c8a5319bc38840738d3201ca292c69300e5146e34a80728a2f4ea4039415782ae01ca28ac6b900e5142e35980728a0f14d403945058d6e01ca281c70700e513fe357807289f31c0c03944d98a8201ca267c53900e5132e2e28072897b16fc03942ed86de2472173c2e705d90936433824c829309040a442b5856a528a228c24108a112d60ed9120842b189410a43e187c20542253c96d03ad0c4e1de8312874f0e9c82a449b8482338a1d5c2b50d1905361d5814c8323076c0c843a387464cba23cc1db267d0d4e1a993de80e300c403843df91a60f7a236c8cd136d117e0f88da4883b514c0ef414f8caa053a1cec38107390d661d28358851b032414641478f5620ea087c663028d01961c4806480eb107403a402d821e00b2226c8651531112e036930281bb1c3406e42a78ea20a9a0b9c7bd02e510e63a69230872f0c7c1cb44178b7a2dda1f8c6450a2d0fa61c390e682ab219c0aa43d791aa112a1e2c6550c95060e1cc91448207040c0c143bd8c5e05420b6c16d03ad0c96362905a8547) (ReplayFast.packedGroup 6 0x3c7c76e40a9864a19140548f1f03fa01c41f884d315a2097c19e413b80d20c9446a88d30c8a16f471686130c22134c7ed813b03ee011c78f9385231652fc1ae413b8c8a16f4309861109a63f6c19288d70e823c7c0fd801904dd02a6454850d0b7a0bec287813b04f602a209dc5bd0a1a22b445482190a1e02a60548dd880f34c5467584bd0a16025c1128acd07ce0fe4450889f1a8e1b2c292851b0ac2133c88f85f1061204ec03c422599d60892117c4a90f2501e603c90d917850896285889483eb40842f840978a16226404b41ed8d3a142c36887cd1efd07ae2b18534827304e430841e58d92474c03f41db90ce1d4c3a88474835b21a48e9815e835701cc29281a71b3506562d182f321d1064e36e86db11362154152903107960be20bfc4cf0a4905be322900b24b2136c71680490a32159c2c385b682b300543a684e10b92125a0abc22314f5052e27f911c82930ab417f8440800702340018c9d03d9000e0018150828f1cac33983b8827f19e47fa872682630794098412188261292061c1d5043a081c0cf826520223d9447c409783e62232047c0850d0201d2000c78b130a1f5c2958001090237546ab879102dd0196265911d06324c1443585150a0a1d3403781570896025c06186f900720d52001c6a5000500e628184f90069000e0f6807d1892000a00bc1a702b9000e03e81e70072128c0f6820508ee005c25e850b112a0f7404484a5080e023c0ba8c9f146e256400185f1078601cc09a82b28007128c10284a5080e11dc0f38175193e28fc4858a3712b2000c1ee84bd043a04dc08485eb0242146c365858d00ca1924322860702f20754787878f06da02bc198888880cb1b2c30d84a3080e079c0ba8c9f147e242c10e819f0412019442381d50cba05e40df8f0f08b235fc1bd82e50b3208843e1885c824312941ee81350771023e2518205094a101c285889507ba12f423b821d01b605fc09b81090bd6048428d8135223e04ec0cf808f1a8d04ee30c84e1064d048625283dd08ee0814251821d0d96163409d8829024200d4324860502f204fc77d80af272104fe1218fde8277128c10284a5080e11dc10e8503035606b40cf8d47147e242c06783dd040a05e4787836d015e0cc41b241378a4a4e3403941099f1639749ed851a81b7128c102850b112a0f7425e84770be20f0c28584bd00e604d41bc84a5080e2284047ca3712b20aca044c50b223901960f38175000619340ac401788ee01f401c821d002e019404484a30da2081420788a5146e25c4259882b09490226032807d002e129410e8039094611dc044882b03ce1b4444e8a3712e2149c33c408980ca01f400b84a5043a00e425186d108ee08140f387f10fde1fa4103808902ea3a8451c8a37147a384c4b88e751056156405d91ed011e11fc2d289bb026e1d6a05dc1bd036e248a047c78f09de1d82044c017094a087401c84a30da211dc10281e70fe21fbc3f48207105602ec0de808f07fe1044162824f137e02246c085588113087430d80db0b7a0224718922b0481036e251819f0c4a16948f64089863e0222047c21d09461b4423b808e817720ac3688205040e1ad43c58411011f13dc452406580fa005c252821d0072128c36881e70fe21fbc3f480030fa6019404780bb105619f205dc21d0da211dc4b88bb2811f1f4c2518813102208743688477040a081c1ff8411058a23d418f86670d4606f433e897113d628dc2ac87290c360ce42768265048202262de8c1b01ee305c718406583ce1f4c01c807d002e129409a85cf043a128c3688477114228dc4b88c992239005e10e80390946081400b806480db0edc1df87050111005e003803909460814203821d0da211dc10381e70fde1fc404788a5147228044b8895903da1f5c33c827304ea1a7435180170cfe225435a847b027e0ecc3c5806d0ada3c7c0ea852d0ead023e4b886d11022204c3e9808f0d461ad43c5813f0cfd023e40888130fa619f409f813b1245022609f878a80db1fbc3f886b5076e0ee43ea827304ea04fc47c878b093a12ec2414065946e331201cc1ed11a61a948e7807c805300a400c8317004204740f6803b04e250a464481db282600e492486cd0112023c5138a1f145201b462c89031ad639d41b6838715aa49bc00e80090fd21fd43f98065028e2fbc594819313f6131c0fa400983da49bc56a86cd023a36a45f38be5164a53643f687eb09920022047d41303da21dc8cc814b1649022664494130076076ca1481ed023a0c5c1c4806d10ee023443691cf136a040409e80cf10d63c7c44581e10be212ac3aa406d83da04740108a27143e31644818ad501aa0d9c100886d1b52532a01cc96d03d90066014825d023a0c5c00c843505ba481c01d801f03da00e43fd82df05b6107c8fc90f706da25b4a14941303b607b4436839114ea2c945b98b4110ee400c5138a2b1922242c784830f000900e600f81ed00760b7421a92070092049415d811d062e22e445986cb1176235ca09945901120dac06a86070c16183c2e9886b0482379c43b8a27145231646b58e75003a11440478149009e02ec24591010eaa01b40f58315007102ee12085eb0bde1a7466880b90532156424d40898d960b740248125062e080411285c910d61d5424884950916022430d85d3048102260f6941328b222ec08e8877144e)))) (q (q (ReplayFast.packedGroup 6 0x133c03940a58c8a0294654410d8632046437641038e62262a052c2430149036e2de926080d7043c035831702d617c425580fd107e02dc7f6815c819720843f14027862e0cec0b6823700fe12542b5885910b624e200dc01b004e036c01740af8d8a06ec02c82a8804f009c36280cb015e0c5c1b6813d019e0404081810f03f217c42558c0f016e05ec095824b0519040e00d809506fa21b45a040e9895a1122065c01b0196262c43689b51711032e00d80cb01b70dfc3ed40cb803600be4368b24804f006c057831706da3c7c080833f067a034403781fd07b1006e23b80af062e0db400d80d5004e04f408082b7005e38d41b3402f804e033c0578101027a0adc66880e7033e0ff478f802f0216006c06a8317068e0db411a812f021e07e41c185f1130612ac49a809f016e03a40c2815d0042036a013c205015e0c5c1b6817906f6088412780271e3e01bc068833e804f0db4057820502f20dec110810f049e334418b8103067e032c2f683ed094a009c0108d0b029606ea081c10302f202bc102837b0b4e0882081c0af040a05e41bd8221049e334400d80d5062e0db408185e719f60aa2081c0af040a05e41bd8221049e33441b6810f0bd60fb400d80d5242a05d40868111062e040c7a28367111a087c10d807f1dd2124424a81e7026e15ac2cc873f043a14ec251816923ea16a4160410386da02bc102817906f6088407fc317021e21aa013c20506f608840a884a3080e009c0cf80ff04c1009e25181d5015e081400d80d506f6088490a81750222140406d401b840a02bc013801b04420dec0bc813d019e040432e82b71e3e334430640f7912231ec1f6813680370db40578205004e006c251824f19a204bc18b810f019603440a7806f064a067c02c823900fe040c2838757026e07cc965401b849e334418b810f019603440378325062e093c668810f019602e492a81d7004204bc0bc823509da067c02c8d0b043a0e2c11c8419037e274c609894713da07042ab807f022e3ba400d87ed03cd032e19f93a50be1009e057831706da075407b92550666075c0658221049e3344087886b004e033c92f88ef01e617c40cf821d04ca05d424c9012804f02bc07b80cb044249540108205062e0db402580270262052c0a986ad00fe3ba40014027815e032c1109255066607540cf832f03520804013825283530db4057805900960c5c087886b049e334492a836706c647e40d4831122b2054c3b58245075a06ea087c5bd02be1cc402cc21b00b1032e92a81d7066600840ea8205015e0c5c1b6823506f601340938179027a033c08080cb056e07fc0a58cd103c214fc0cf886b02ea131408785f30c36196483e85ff043a08ec4e785a31d71043e2ec8d0b0ecd03de0a88205015e0c5c1b6810f033e16f407f886b04c20884218825906f603dc0bc42618a1616f4057831706da497c025889507da3c7c13085f102d6408425580fd0a4a0d9c10f803884c30c5c19d813702da141c03f40ff815e0754102814b019e05e4025837b0442093c668876901fd0976047815a849f0feca6140ff912a0814057814b019e05e41bd82210b7a128c18b836d1e3e0cec11b85eb0c860874368816d00fe03fc90a836702ea08043c789051dd2079a07fc22109460c5c07f824f06c6481c1008253006a1e3c48282a703cd093e1b0934b087d05b610d816d10c108de18b85e709560aa441f821b02db0d9c13081a905a610fa0a5c5bd062e0db4990833f056e0fb478f83fd19a2039c2f685f102f212ac1bd822102d620fc07e8ef502ba02da087c4a302a20814057831706da17d406d81030c36099419786bd11de04f406785f3154a0f8c81088e70346075c3f4827c82070c5c4ab8407094a0fb419f833d0912225206dc5f502a2142c25e80db0206239c0eb814b026e1fa40f38895099e3c7a081c4bd0a160b04810911d026d036e25e850b015e0c5c1b6833f0bda17c41f690210a4a223439a80da815f0db405780cf046e497c08787311316097408182b319a217c4810834d049e08140ef819f094a09cc200816d094609d44ab927900e505b61278273015e08dc92f810f03aa067c398898b043a0d3406782b319a217c424c810304f649542fe816d139e304c4d889ed188e0a240ba4273815e08dc39880cf056633442f882731e3e12ac36480d506da0d040fc80b7026a0f7492f898b020609ec12e810f03be08740cf81d5094a11dc1a482750946008492a816d06660ee4141898884e702bc11b80cf04e50ace1fd82b88513075401090af0d3a17c4001902119490a0e2d189091cea42bc395869d036217c409584991e95093e127809484f70e2c327837314c909d61b680af04ba08dc398898b24be033c04a824f03be0e2c49f8a3712b2129412f82738572470a12fc3dd1e3e3a3436281350be212ac364834103f202da12ec3ed1e5507d6398925f021e033c40e91cf0e961f7c08381f4849f0dcc7e5423786de30341024225897a262c10cc1f3239d07de4028cbe832f065c897418f837223fa09dc4bd0bda17c439a85610a49045608a8d0b2855045601094291bce25b494e8241023a21dc51389b1145235ac00e8e75192201044368da880d307f4034925f009614e408a911709ce2c2400a832d1b2904560438114815304ec37d818f064a16dc46b85bd0152049411b83f100fe) (q (ReplayFast.packedGroup 6 0x1545c3420786320f3c102c1fd06bd079e00d8005112a1a7435e850b028206ec03d85ef017207840f341418482002c5138a1f145231644818e75039a07fc0a083a683ff1b343688bc8839b2b040e641e790da0eaa0f0c319048601ec43541a986ae051c04a4187973a2efc3718be482db056c3aa41678da24d420b1ca291ad6287c660816326a222841ff93c7243205a20b1ca1f198206645148d6b144e26c442482410d961b4462f86e517ba2c8c5b881630ff62b044098a5f167e126c701816682d70404120800500360ccc43b8a1f198202540b58079198a4e0c986937c82d72dc46328162817f4c3c0b58a391a9202fa0b5cff31f3622720b4c40716e22ccc58b81bf0739052e0a58b8d1706298c5c7414b82962f0c5e28e4716d9052e370857d1fe64df45318b78828f0ccc43b8a1f1982052c0a3415584aa2de20a5c6e1270d051e5e18b55178a103486c411f90ee043e50f8cc101d34ae4069cceb0afa2ef205fc87710da2c943208b9c80ab090412d8faf19d61b4451c8a37147a0c744a0897b12e239d400e886d09662c945ce8b5b00be2dcc35089110b66433422b845b0e0a0afc3c540338482002c50f8cc1053e3ebc6758ac118f1002e1438876800b006c102800b062e000c8e7803307ba0fb478f888b094a015419284ad033e030c069802124aa12dc774821d071608e402880db02be074c05f817502f206fc0eb82070442001417189950e56304c2cc85f909720b8206dc47d0be1034e78f91cf1116030c0bc8325033e12b41f684a507fa0fec1ee83170946033410e8c9d0caa053c16385f310ca113419b80b11b7a08a411840cd880e4e446a340c3819e03a202ac151040e0754061802124aa12dc0eb8333043a168c00f819f07160994028817501a6131402a82150d4635e416481b7100a099a00fc31706b2007a061c4a5239e128c20380cd193a02f4061813d019e19642f9829720424eda061c19f03ae07540bc832f01b612f44ab8a2301aa05d490a80c281b70fcc0ba8a23099e04dc09d40bd862e16f405e8df8819b12942518407062e0874066819f071609946a38a39147e304c4858f0f02f204f41c480db02be17f40ee945e81b707541f98c9502e9033610e84a3062e16f406d8ee908fa17c40bc90211e1e0de4a384033816a002c080817900060c5c102821d037e043c01088950d3a0334625801f0716047a00fc01f0065043e005810102f2081410e81bf021e000c2518895053a1a7428586c7019a1b44049811f8472001c09f4093862e1914774847d199a03f426b8093016e005c309410f8016000c102801b021e02d40eb81d5020205e418b8205043a225434e8cd1019a530c625822118e205d2087c1d5020205e464e9255043a09042518895037e1a742858cd10da2530c393822113da27a401f89411982047c66288a1017212941ff92b281cf07e49c240c3824e0eba05fc387021d002e102801b239e002c0eb80bf0d7a235425182c50186033c4c5810301ce12f4110819f0afa0bc451f890b1bd9030e8e780bf11aa0b1425186bd03be08140bc80c3112a0fb41fd83fd094a053c7e184bd134e30b20a2c343067e07e411340c382f2000c8e780bf11aa0b1425186bd03be0754061889507da3c7c062819f04a2037c4ab84bd01d7133c09b40c58b7a190c77682a88187075446a84a30d7a37e40cf825101be255c25e8aad0be21cd48108524817f002c0eb8003239e05440ef8205040e006c10e81f3004202fc06780c30d3a334436280cd1116041c11082bd05e20314018865d121a312c2f781ef055e05d42548c6b04161fec4038805047e1f8c686852f132e163490483ff05d90316110802103ae07540938131033e034c07581750ff61d2c0628ca4826349643249021096212149d885c68187033c10e81d703be039c0cf889507ba0fb478f83fb094a03a40ea81310be20554061413183ae21943988221024e29bc0ba812f994a20bc06240c3804217c4625849902ea1b8c7fe8c46817f002c00191cf03e6008410e81d703be081400d8179017e1a7466880cd111605140cf80c300e22c2407281db03fa089a061c1df004205e40eb8145033e030c2528401037e07540258d7113ea242c8bd845b04420b940fe806304fe143407286c9022249b452084e1145d04460a9948d04c50396774847d0685030e18c8091036a0a146f088f7006a10f43f140bf8016000c8e781f303be081400d911d094a02fc06185bd0c8a3bb416340c382f2067c11c838b289d02fe01084a503be100410e8179037e075c0ea82410b4622541ee8457041e264c4cc89591cea051a005c003239e1f440ef82050036327492a821d09460b1408880cf01ca1a742858cd11116041c89f86d10532088451c8a37147a25ec609895912e239d48d580bf094a0b543a5881d0fc21f7c13582af077e09bc06187b50015030e8109259018502fe18c8285089641c409a80bf0fc50396067821d03be4474966889501ce129407483dd033e0e2c7868321147228dc51e8a3f01ca25ec60989591cea242c1a78e8d076e115c22a81d9037a0a6c06181868223495416284a30006327410e81df040a006c0bc81110d3a142c89f86d109ed045e14e91cf1116334418c830704de12241af411183be3dec0cf85bd223a4b3444a84a507ba3c3c4c9899112b233041dc913f026a) (ReplayFast.packedGroup 6 0x2e3c8748d1e81af28a473a8a1f1866371c6b88b78818f219c6b188f727564912047c6c910ce20bc27087e104fe093203ac68b18c6080406a80990fc210e416782af02223382031c1bb020a17bc04c8c1e80a7001400d8895001e495419986bd048221dc5148e75143e30cc5138c591922012c019829d00f61a742f2807f0ea233b402980631612027429c832d0972123427087df02a61fec6ca84a7285a33842d18d6720f203c2007c89519a200cc8e7807b0d8a1b1c28586bd000a006c0f9800f019e040415984e5009a01a403a92590c9212c404780f5138d01d67d78265023d01a618c8ec3050a112c03a80c702b614bc065400f8066473c44a86bd03e6334414e807b0d8e142c007806901ae0c5c1a18bb71dd20abc07e80b701d2043600b815d0c32021c08940e9862e01d41cb843d0195035e44a8033001e01a435e8241239e07cc668850b0d3a001400d8149040a3ebc364808f010a061412d80d70016287c5148a2b198230cc6b58e75121633ac00e8ba717262fb45978b6517ea2df43d28b0105d2084c36783d30f15035e364881d09c20932034ccd1053a01ec36286bd037617bc0719101204202ec9b493b725b1003e0198895053a01ec03f875119da2254019806919a20a7403f847b0bca1af412091cf03e6142c34e80050036045c0078faf0016287c5148cc1186635ac73a801d01ae079c675948f0e4d035e7d78be316462d645b8868b17b634c406b406999a2473c35e81f3053a01fc04780870ea212bc12088490fa201ec285869d000a006c03481ff01760c5c625800b09d2288424b8971097d02ee35e850b0a52334436391cf03e6023c0e88117020a10ec00981ae811f1d4441087df0fc214f413f803480d309045f18b9b170e2ef45918bd90f4a4664370849f143e240c89988188067225403d86c50d8e334428586bd0d3a0014019925500d2023c92c86490962121430886cb0d11023e44a803324aa01a40678cd10566049c08086c50d7a16ec199807b0d8e142c34e80050036099443b8a21144e287c51489711922316461989031cea50a405d810d260a03a4433808f04d903a698280cf24aa03a483f410da64648ec77e90a7285903a643591010e9a048c05b8135002e05740d288b90ff6270417b8b828177112c95989011c1610cc45588ad02b607ac2cb808f897249bc9454069806649540148069112a1af4019925519a2142c34e80050036052410286c9011e02ec08a941281771b1428581e109c2178c29c408f8666090443b8a291cea287c6198155127a0f543f484cc80d300cc92a80290066023c44a85e5095e001400d925506661af41208877145239d450f8c33144e316402586c519a2142c34e80530a7212e405d815300d20e8c91d942d07aa39042d18b2705d22e2a05dc24303c20ea2047c03324aa00a4031c0050036225492a83330d7a090443b8a291cea287c619804b0a161a740298155127a137436682cd0c9d014e92a807b0d8e33442858319054606d4244807f021a09bc0a9823304c60ab476790f70866056a019c8950d8a1b1c668850b0d7a1a74002801b0066033c08082b309ca014c92c84b100c6096c047809519960ac2047cfaf143e3304675829e80c70c641e7825d0895014e272826510ee288450f89711982014c7d780e880a7112c959813507fe034c5f181ff0cf500ce44a8cd1053201ec362850b0d7a1a74002801b048200cc1a394c309ca21dc5148d6b1cea0074029910104b6018c1e68e310175018e031825a80a7006c44a86bd0482001466880332986139443b8a291ad6007450f8cc1062e0d1c14c807b0d8e142c34e80530bde0d0c0dd81fb0bea02ec718844b011e05a40b640bb9456242c5148d6b143e3304272824104b6121c05d8ba717262cbc5be8b010da61b3c0b040bb945239d450f8cc119d61b447d183c727064f1c9be84eb113a3d94393882d0176070458c4169862e0d0c0fd8e3108964acc047874d27820ffc21592170c321b2c0a08ceb041d05064508be280a7001400d88950d7a090466880332986139443b8a291ad6287c660807b0a1602e40a080530486058c0b48167257105a65f18b9b170e2b040b4889e82c7179418b807b0d8e142c151848900fe0cf42488a470c2a49441ad815b1a51014e019801b112a1af4120800519a2530c2728877145235ac00e829900f6142c34e8e3102d64ae40c38a291cea287c660824119d61b447d18163278e2c645b38f6500a5061e5f18163170d05ae44a850b0d7a05ac1ab41418036090400284e510ee287c4818a2718b221340e6886d030d018e436805e8067225436281410066178c25884850a7100ce0a088950d7a1b14668850b000a006c0318149040a1b240f08032840b0d0c0fd820483c3056429880870b1a29020a4c6c519a20a8c10340638036001444a86bd0a1609040d4814119a217940318033001f012c121853909c21b2403f81fb04de1edc0074063912a006c00286bd0a1609040d4804b19a21a7418c814909120784031800b291a287c4af8cc104b6079c1f7820f97262c0459741e78da24ae20d4c33306ae21dc50f8cc1270e1b44a144141912a1af436381d104821b14668850b0d3a001400d8529035205040f385e9096200540828485040e10ec00981af1052082c0ff8ee10f1200bc5808094840b08141a1420b97c6))) (q (q (ReplayFast.packedGroup 6 0x473a009c4bd1e3e1b141f6833b008204dc07b87350a0e146c03f92d300a60214149400f865e0ccc0474007800a006c00780070026033c080865d00620d0c23281ef07c6005c01092552222225434e8cd10d8e1b1403d81fb0bde312c254801f01ba105c29793b0803f0af4010827110ee288450f89711866240c00f8ce11dfa2b5406a80b7026a270200fc2bd04e221dc5138d0d01223b3c0e79279025a21b401e8be916823c2c12340178026003c0188465000e033c1a183e30cba04048e78005003600cc44a86bd0a16334436386c500f607cc0fd85ef00d212a4213879b003e478405b801702ba185c0cd80fa803f09c443b8a1f198230cc0698d5c8027001c00788950d7a3344362807b00260c5ca618c4b009200d492a801f10d6049407282af0126019c17085e30a3d019e88a858b00cd024e2db858300cf20d43f140358036001444a86bd000e004c18b807b18963344a6180e3145239d450f8cc1144225c414e86c70a161a74007809301e2042437080ab0cf21fec29187e3055e0392009c007112a473c14e86bd0d8e07443628cd10a161a7400780050036019c103820510ce1b24038847b002602ec11c810524aa026402e87e10fbe09ac157827f0a7a12341a28035044e06146d0811d10ee288450f8a2912b230cc4818d6b1cea24f40aa893b003a13c42ce809f0b6610046e3866101460efa04fcb17189a2db2033c007112a0a7435e86c5001e001400d80b90bca01fc3a8806724aa524404f80a500e22c22052c11d047202d204fc751105e135466f87e10f0e1ef41164067800e22548e7850b0d7a1a7400281f3022e3ebc4368bd917da0454675404797162fc45ed8b751686119c5934007801e001400d8007004249548888067019e040432e8031008e24340f788950d3a334403d829903f617bc254809f01522c240528754815350a415e827110ee21b45108a27145629d45c48be7177e2d6c5f48b411e1625c4686890b13821b3411f91eb0cf2080c2504067800e49540148067000e444492a8021001e001400d80a9112a33443628149040a1b2425480d102521e4c25c811d00e208e443b8a27143e31646198903127a055406b893a81a3034401040d7a4de39045e140a990d205140af4067800e4954007889519a21b1403d85e90bca019c06b80e90152473a033d11124aa0c5ca61886b0092090c03340e9800e444411c889500f61b1405c9255001e001400d80d7023a02d643b8a291ad602d206bc02104864c14435807f063208bc068c5310b1a163ca7040b590da0ad2003c00f000a001c06781010cba00c405a8465121a0f8c44a869d0a16334403d81fb0bde12a401980d123c232a414f879b27d1034695c811501a500ce1ff90f71f5d001e0078033016a22542858cd100f6001c32285ef09521b241a1820503f603f464b8613016e135c0d38536800f2254668850b0d3a02d400280d72986042411c800710da2f64949805f027d02ae194889d0da22ef2037c0731f16146a019c01b000a02d400780d100660c9403780f5298622542f4804901d2044c0718a291ad6287c66083170a1619142de80b910d6058c0218be317262cbc05581bf0c7e1b2c37540e98c8a03a4033c12500cd03d600780b50066225434e850b01ea0014088829f0226010c08aca3712e221b425986d117b1044e121816482230344192806f0c8a0c6415184890f4609bc03f87c309a60fc42d580351d8a291a07ac00f01a20c94037800506ae096c368868881d319142de84db02de090c3de813881c71e6c43b807590da0e42021c16726fe2f72019c00f000a006c019823901c6225434e850b19a21b1403d85e90bca530c02480e9021201d402188770f1221b404a852117b24a4c5b985990311010e11c8a1f145233044818e7501ce03c43da80431d7501d60028033001e225434e850b01c63344a61810904721b1403d85e90bca0124074801b054601fc07a88770f1201d43cd40f59442287c5148971198239d407a80f082132f8c5c98bed165e2d2c0ff8d9281eb034c37083ff0cf604d469440f1977a07fc1d340e9862e019c08c812481cf4d44069938b0c9d038e01980d7800a031e436829f164a144c5df407599be08bc2d585308067003c002801b0d7a19541638281008200cc03a827901ce0af4047c877143e33040a58f8c80eb09e400786bd0caa001414080411f1a4a2c031c6e110da0c4a029c0150d92090c57a4041897a04dc08485ea806721b41de400f800a006c44a869d0d7a142c66886c50066003c92a83330082033c08082b30262049c1328877143e28a46198e7500a6219c18c8063025e50b491d90af1df9018e3458ce1040220bc3c04053912a3344020807b001e00cc62580050036495419986bd0d8a04c41328877144e316406782b3020221b47c94041801e00cc44a829d0d7a010418b801f1dd206ec071404180a6006c44a86bd048200140079255066621dc5148d6b003a39d450f8c33144e31644d88d0d19221b1c0e8804b0066334414e91cf00f6142c34e8149040a219c364801300c601d40478153018e02140c2870f0466035c343822724760d140f782af13ce1f843fd942d0dfa16742d180f118aa1d6c0208e1f12e6065206bca1f186622643e882e5055a1f843fd88ab0132035402e83512666035c5bf8dc716d1035e5138c9101ae) (ReplayFast.packedGroup 6 0x3c000803b0472495478f83dd000a006c19988771456242c009817c802b2c8c5ef8479004a0caa009c387015d000600a80071e3e000419283ed07ba001400d809510da0a7c5928bd9177e03345b94001812a001c0078023000200d400d80150482001478f85bd009228a46b5801d1456242c50f8cc1144e31644d88a2112b2352400f804b0a9a0fb41ee803307fe00e45978b7d174e2fec5f1830b000a001c78f86c517da1e941f68b7d0b7a17d418b8347239e21ac0098bf5009e05840598387004e01aa009c3472432004c24385f1007e058424c859b09f900e61ff8043278e4df4203921916e22c5c0a682e7090d00d62de831707fa0fb47f48ee908fa21ac07e810d016d00ce1208a1f145228ac6608d6b1216007422a84571d3a00d40cc8ceb1142227c5918bd90b0206e43f886668003025400383ed1e3e0fec0078317003e008c029801b000a005412085bd009228ac4858a291cea35ac50f8cc1144e31645108a010bea21241a3854d07ba174401983ff007200045f68b2f16fa2e9c5fd8be3047a1e940df84050806013c22e875b0e8a05844b989dd13c60bd437780570d522c02000c2410822103c20393c727064df45b88b17029a1e940df8d7300ee25bc9cb93bd1b9a00040ec827680733c7c18b85bd10d61b14009822b0be200e41e1852480a716f443586c5099e1d4c774852501fa140c01c80cb267a4dea024c31710d6002c43b93050e9a139407e92128067288450f8a29145625646608d6b1216007422a8457006600d691c8b2e8067228444f8d31031a0b0c2fb81bf037a113c58b4023802a090400780071e3e1b142a683ed07ba001400d81bb0552074c0178041143e330448180490fa2008c5bf8b9316322e1c5b38b830c9e034c20a8ad51a4240440164023943e240c6608a2112e2090401a803300a602ac20380230afe3aec5b64049943e240c660804917262e1c5c180d301ce2b541ff840a8093287c4818cc103a6090401a80330092014e5be8ba717922f8c20186cd24de2b5480884c1005901261ff80ab01ce101c44d8d4d07d62db2020c00b10ee08a43c480c0806b287c5158cc1121600cc069923908ad00be36284bd006a03ac2f6401f843200560078317000e3c7c36283fd07f6007c19284ad0caa053c00a82a90be6219477488e7066e02c411481e30461007e473800707da00140178739003d00ce58f8b1707822cba011c411081e101c3c58b6d130a249406c8022805f001c78f86c50666003c1fe83ed000a006c2de8643017a17ac586856503963e343a186cb017d007e0038f1f066615341ee800500360cbc43b8a1f145228ac6608d6b1216007400f802f008201240198b930afa2e0a019c4550066115a024c877143e3304698829e80832c7c2be8b2e806706cc0c7402f97fe15f45e2401f9e3e1b141f684bd002e00bc09b850700fe4c14a04829e801f001c78f83ed000a003c010801f00660c940204033800e3c7c019801f001e49541f683dd000a006c02983330a9a01740248095048221dc5148d6b003a28ac4858a1f1866289c62c89b108aa115c7b082eb05de096c0df81b7037a022c8708b1b10de07dc27d834f164e12e4237404997be2e8c5c7846d165500ce00f800f24aa001c78f83ed000a006c01983250091014e43689e080930084020c25b10da2efc3668312806328ac485803080670f7401989e1007a2a44a09403da5de2de2019d41304820ccc43b8a2b1216115c0a194290063115c74e87e900bd007e01d800f800e3c7c002801f0066007c00383ed000a006c0078041053d003e00f8241001e473c0f980071e3e0fb47d786c507fa0f74002801b097a133c09b81ab0a4a01cc2f885ed0d96069c09a856503762084065913100721f7c135835f23de1d2c3c4800b144228ac4ac890b076a012404a83bb24fa115a00fc00f000e0fb478f83fd07f60014017801f064a053c8dc8063053d007e003800f005e327478f86c50a9a0fb4002801b066603147d7832f10ee288450f8a2912b233046198d6b02aa007400f857d148a00c43a58bc0803f2e4c597801f16c900c644f8d310afa1fec4058b8316da1f84135806c805f3c7c36283ed097a133c09b8016801f001c78f8005001e00cc007800707da3ebc1ee8005003600c4105802f007a010602a8094805f090443b802f143e33046758ba708da2e4a018c01b000a001c1f68f1f0d8a003c06385bd006210ec2a683fd07f60f740209305052a004c2f883c300de12ac0d585250a2e0d7c01c88290606310a020c2870482002c5148d6b003a28ac4858a1f198228844ac8faf04b60104024cba7172611b45974041913e4c04a2b845508ae06f4227403d974e1e945f64035897a01042f64031806200ce19280c680630d5c12081a9012d003e003801511ce003a00fcb7d1b922f2200acf1f0d8a0ff41fd84ad0caa053c2d682a9097a00542b5852d0b1a021c0e583c4801f001c1f68faf1e3e1b141ee800500360ccc007801f0b7a190c2f585651f1a02fca0486cb147e1d0c48581b108ae504a00fc333065e21dc50f8cc110da071a007c007001e16f46fc801386620462007c0071e3e1b1419983ed1f5e0f74002801b065e21dc50f8a2b1866242c00784bd002e010409b80f706760cc412180130e6a141c20e851b00fe0d3c9698201010a028200bc6c50276)) (q (ReplayFast.packedGroup 6 0x2342f38610805f003400088eb07ea003c0f8802f10da0e445928031057a2d04011802707022f9494988771006330a018c00d00020fd407740218042488428e402f80020fd40068101180900a60088000804f0234012c00111d62bf402d832525aa0272011c385062e0084910819d277247f2010c74b07c63aaa00fc001224e088c0ab8823243e001200ec001071a0f9c20d8a31063e05c48588639296e21841484013897a142c25484d9026e17c2002c8690e960012006c013001a003c0f8800110da2f645ad801d038e28e46a483f5038a0ccc5ce8c050c7621dc1bb8c87112a041c5a0401d801a00040e2808d003700041cd83f5258205dc0ed805b00321b241f18127230a1f94504903c8033000467f81072225004e000800d07ca3012006c00f001a0af478b8013003221b40f883911bf6071a00cc96d0026003478b82bd001e07c44368bd916b60e445b988770826287c5228cc117ca3be4675929309961d2c43586c914121364270812702b21444431401392da004c94183190026003478b82bd001e07c4000886d07a22f9c5ec8391168221dc5138a1f18b23304971889f1bee2f941ff86d12526083403283e3216a16f408c4013811a029c000400d980a003c03a8001001a00462859112801b0044009800f002e00644b6800d10da28e49498b5b164a2efc6098ed68033003c00c801b0d3a045200dd1130001006600083f50732076c00b800f03e202ac06987fb11364e743de91130fbe1b1c362858303060a3c2f28cde802f00041928071010500460078010802b00041f3845280270004009805b00960ccc00781f107ea0e6405391130d3a142c66886c70d8a0c142d781fd030609a42f287750a72005450f8a29198239d405580d307fe226ca5b909f1a75004e199800f03e225b4009801590da4d0c43b4013866608d400781f1000211145138a1f192233040088eff038e004c03c81930fd23d72009c45f16e10046000921119a2095a006c8bd1dfe1b845e18b6d117a1ffc006400f94a60002006cf8708c10006000808c80171b2c1c584cb0a0a05fa003c74b0f7a088c191838e800b118c490886a80030d3400d8005000e3c7c1fd83fd0d8a000406780c3201a002c92a803b001a0c5c09e8389001e03548db833304ca21dc50f890300422b5412d400f86ca0d9c21b8e35039e092c095400d800a006c0038f1f0d8a0004061800b24aa0ccc806803b04ca21dc5148e75143e240c6198a27192228844b88021021615341f6800f14ba2d9c5c18b7f171e2e1c3278b4f24de168c7f2800d0316130443883f71d820a92007c0050036001c78f86c50002030c00592550666403401d826510ee289c62c8a1f07da0f7400787d100261e9c01e801116aa10045b64011920600843668011080229545a886e30135004e00280071e3e1b14000900d236e006c00383dd000a3c7c36280010186002c92a8333201a00ec13288771456242c22b845507da003c50f8903186600842a6825b037a06dc937801305d60bbc436927109822e72009c4b9184e11bc94f401180421b3452c8b79169a2da4145809a801f003c4f08a910079003e806928b01860ccc806826510ee28ac4858457143e240c5138c910042096c93781b710da29d45ce8be904222f9a005c095000e3c7c36280050002403406180cf07f60fb41ee801b001e099400883170712002c50f8a2b1982240c4858015239e07cc009801907fe005c0ff836501aa2b5400e401984ca034c22b8ba717922f8c0d886e308322fd406a89e50791005600d8005000e3c7c36280010186403400782650022002c50f890319820e2418b83ed002a043c1ff801703fe006400ecbc91fe62db200ccf3f0831005e5f1840716e1002e18b800b008203cc66e4015800200441c4813d001e001c78f86c5000a403406180cf07fa0fb425e85f1078601bc292817b223e0824483812b06d2092c0264011800e3c7c362800101860014806800f04ca0fec1f6801b1f5e00448e781f30026043c005887703ea1392009c6c5097a133c29280730412069c41091e88023001c1f68faf1e3e1b1400080c3000a40340078265019e006c008829f01a628e451b8c131a92256443b84e510da0e7c3988bd9177e2d6c5b9841901aa097a008c0071e3e1b1400080c3000a40340078265019e15341fe83ed07ba006c25e8225005e17c41e1806f095615940d58525034e1b2c50d82a10022002c43b878909ca2174535824915c100467d78a1f1982050477d8a8916ca11a45be400f800e3c7c36280050002403406180cf07f60fb41ee801b0cb2262c0818017055217cc90d829710d2326c0269021001e04f41c481dd276e04cc1b18f8d03620ffc4cd814a801f049c7d7800f0fbe068c3fd8dbd018239641a984d118f206c44cd400f9f1a051c31582b08003003c0008019012a001c0078001007608e41fe81d124aa008418b8f1f0d8a0fb41ee80050036004c256802510ee289c50f8a291456007c62c89031ad639d4485801d004e473c77480db00a221940af91b9004600440cb8191008e1b7c00a926f15aa12e406a82e10132157a013c00f000249540144025857a05cc08e401f800a001c1ee8f1f0d8a000492a800f007625b400984ad062e006c515890b003e3ba406d886502fa008e1c380fe803f28ac48584570062315c74e4013800e) (ReplayFast.packedGroup 5 0x3c0008007011a00540018c4900120874251800d02f20014368800b0a164b32006c00118920fd408d801a800b023400a80010006312400484a303e2029c252800703be3be451c897b000a0b64209822106ea31447a7819f1f860354654801d024e2822001c003011a00046248008800f005c00a8009000600242518317000a000447583f503e2054415e81d7004205d44018007004e067a003c00107ea087400282210bea1b5c44e8a391826384c961902329b2205404692c1005208e40bc802d12490016046800518920002002c009001a000400880050946235c017842507ae00c405640058012000c046800903ae00140ba8803002204740a8800d0002001c67f821711760e2c00c889d1472384c3b182010112004c064850b000233fc2358894803300340048001011a085c1c58cff117600140eb8175033e397c51b8971202a12ca008c0090022000a00acc89000100460048001008a00340048151000a001c0ba81d70002200c04680ed001a000410b8cff1176077c0cf823902f2037c0158028800f00240ba819f03ae00040ea805b00fa003c10e838b203500160048003001e004401781f10012128c000838d001a067c0038265011a0054002801f10d212f41ff922f01aa255a00ac00d00020e3402c815f07e500460048003003200240ef800f0002008c25181f1011a03b4006819f000208e40bc80df002200340cf802b12ae1fec1ff8413002a129200cc0090006009400c808c804b003c01181f10012128c0ea81df043a05e4046800903ae000488980a7024207b2006c00d002f32e4000400d8012000c000808d001a009400b805a801b497c0008443001900260008c89001100c684780611c020724a26402f800239e446b8425116616540178031297e21041508395060210843ec84708063000446b838d084a39e44598595114e40ac47b888d038606841b2910508e607a43f28563159900be000838d1cf200dc11183b080470004223908d11ae20bc3a580f9103d0026004829e80430e1418b8021004500763a58d60801b00041fa8399151a06b4776911310d6038436286c709c2060c2f28862800b000400f8c4b08462af4002400992da00041fa800d055600bc0068001070a23ac18b83f5001e07c400482bd10da0e445928be716820e0443b8a1f198237dc86c929307fe10b41b182d123f90026017800d00020e144758afd062e0fd400781f1298607e44368a7517b20e445f3803100664a4c5df8df7147228f40468c131c2639d40d6808303ca3344004801d0a0e04da019c00107ea0602018d219242a020411184230df23f6c26f878727de45642c785c902b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2175752 : (runProg 6 (evenMask 217) (s2175752,get4 s2175752 0) p2175752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1600 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h54 h58 h59 h90 h114 h123 h125 h126
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2175752 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z2810,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3803,Z898,Z898⟩,⟨Z1535,Z4166,Z1535,Z1535⟩,(R Z2195 u59 59)⟩,⟨⟨(R u71 Z309 71),(R (R Z3099 u122 122) u123 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3931,Z1035,Z1035⟩,(R u1 Z1653 1),Z2303⟩,⟨⟨Z521,Z3328,Z521,Z521⟩,⟨Z1194,Z4004,Z1194,Z1194⟩,Z1828,Z2418⟩,⟨⟨(R u70 Z677 70),Z3579,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1395,Z4091,Z1395,Z1395⟩,(R u7 Z1978 7),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2835,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z3859,Z931,Z931⟩,Z1565,Z2226⟩,⟨⟨(R u1 Z370 1),(R (R Z3234 u59 59) u61 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3952,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,Z2331⟩,⟨⟨Z554,Z3380,Z554,Z554⟩,⟨(R u121 Z1257 121),Z4023,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1851,Z2449⟩,⟨⟨(R u71 Z721 71),Z3632,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1416 90),Z4108,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2025,Z2659⟩⟩,⟨⟨⟨Z162,Z2855,Z162,Z162⟩,⟨Z974,Z3896,Z974,Z974⟩,Z1585,Z2243⟩,⟨⟨(R Z446 u26 26),Z3271,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u7 Z1118 7),Z3968,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,(R u126 Z2369 126)⟩,⟨⟨Z599,Z3434,Z599,Z599⟩,⟨(R (R u90 Z1319 90) u122 122),(R Z4041 u114 114),(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1895,Z2482⟩,⟨⟨Z760,Z3707,Z760,Z760⟩,⟨Z1455,Z4126,Z1455,Z1455⟩,(R u121 Z2098 121),Z2691⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2910,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z3915,Z998,Z998⟩,Z1615,Z2266⟩,⟨⟨Z486,(R u126 Z3301 126),Z486,Z486⟩,⟨(R u71 Z1156 71),Z3988,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1786,Z2394⟩,⟨⟨(R Z632 u69 69),Z3509,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1365,Z4073,Z1365,Z1365⟩,(R u70 Z1938 70),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z828 65),Z3749,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1484,Z4144,Z1484,Z1484⟩,Z2152,(R (R Z2748 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2814,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3824,Z905,Z905⟩,Z1539,Z2205⟩,⟨⟨(R u71 Z313 71),(R Z3104 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3937,Z1043,Z1043⟩,(R u65 Z1675 65),Z2309⟩,⟨⟨Z526,Z3337,Z526,Z526⟩,⟨Z1204,Z4008,Z1204,Z1204⟩,Z1833,Z2422⟩,⟨⟨(R u7 Z691 7),Z3595,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u90 Z1404 90),(R Z4095 u114 114),(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u71 Z1994 71),Z2647⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2839,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z3863,Z939,Z939⟩,Z1570,Z2230⟩,⟨⟨(R u65 Z402 65),Z3245,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3956,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1721,(R Z2354 u62 62)⟩,⟨⟨Z565,Z3386,Z565,Z565⟩,⟨(R u90 Z1296 90),Z4027,(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1869,Z2459⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1420,Z4113,Z1420,Z1420⟩,Z2038,Z2663⟩⟩,⟨⟨⟨Z188,Z2859,Z188,Z188⟩,⟨Z978,Z3901,Z978,Z978⟩,Z1595,Z2253⟩,⟨⟨(R u90 Z457 90),Z3281,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u7 Z1129 7),Z3972,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,Z2377⟩,⟨⟨Z610,Z3441,Z610,Z610⟩,⟨Z1328,Z4045,Z1328,Z1328⟩,(R Z1903 u69 69),Z2487⟩,⟨⟨Z784,Z3716,Z784,Z784⟩,⟨Z1462,Z4131,Z1462,Z1462⟩,(R u121 Z2106 121),(R Z2695 u114 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2944 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3919,Z1003,Z1003⟩,Z1622,Z2271⟩,⟨⟨Z495,(R u126 Z3305 126),Z495,Z495⟩,⟨Z1170,Z3992,Z1170,Z1170⟩,Z1797,Z2399⟩,⟨⟨(R u6 Z647 6),Z3515,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1373 u123 123),Z4078,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z835 65),Z3758,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u90 Z1512 90),(R Z4149 u114 114),(R u90 Z1512 90),(R u90 Z1512 90)⟩,Z2161,(R u54 Z2754 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2820,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z3828,Z913,Z913⟩,Z1544,(R Z2217 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z3942,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1682 65),Z2320⟩,⟨⟨Z537,Z3352,Z537,Z537⟩,⟨Z1213,Z4014,Z1213,Z1213⟩,Z1839,Z2429⟩,⟨⟨(R u7 Z700 7),Z3614,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1408,Z4099,Z1408,Z1408⟩,(R u71 Z2002 71),Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2844,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z948,Z3875,Z948,Z948⟩,Z1575,Z2234⟩,⟨⟨(R u65 Z409 65),(R (R Z3258 u123 123) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1091 70),Z3960,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1742 u114 114),Z2360⟩,⟨⟨Z578,Z3415,Z578,Z578⟩,⟨(R u90 Z1301 90),Z4033,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1880,Z2464⟩,⟨⟨Z739,Z3656,Z739,Z739⟩,⟨Z1431,Z4117,Z1431,Z1431⟩,Z2054,Z2667⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u54 Z2872 54),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z3905,Z986,Z986⟩,Z1604,Z2258⟩,⟨⟨(R u90 Z466 90),(R u126 Z3291 126),(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u71 Z1142 71),Z3978,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1773,Z2385⟩,⟨⟨Z618,Z3467,Z618,Z618⟩,⟨(R (R Z1345 u25 25) u59 59),Z4065,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1914 6),(R u121 Z2531 121)⟩,⟨⟨Z791,Z3722,Z791,Z791⟩,⟨Z1471,Z4135,Z1471,Z1471⟩,Z2117,Z2700⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u58 (R u57 Z2954 57) 58),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z3923,Z1013,Z1013⟩,Z1635,Z2278⟩,⟨⟨Z504,Z3309,Z504,Z504⟩,⟨Z1181,Z3996,Z1181,Z1181⟩,Z1805,Z2409⟩,⟨⟨(R u70 Z661 70),Z3543,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1381,Z4082,Z1381,Z1381⟩,(R u7 Z1965 7),Z2626⟩,⟨⟨Z846,Z3762,Z846,Z846⟩,⟨(R u126 Z1517 126),Z4154,(R u126 Z1517 126),(R u126 Z1517 126)⟩,(R Z2168 u122 122),(R u54 Z2760 54)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2829,Z35,Z35⟩,⟨Z925,Z3832,Z925,Z925⟩,Z1553,(R Z2222 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3211,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z3946,Z1057,Z1057⟩,Z1693,(R Z2327 u125 125)⟩,⟨⟨Z550,Z3373,Z550,Z550⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4019,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1847,Z2433⟩,⟨⟨Z709,Z3618,Z709,Z709⟩,⟨(R u90 Z1412 90),Z4104,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2011,Z2655⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2849,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z3883,Z957,Z957⟩,Z1581,Z2239⟩,⟨⟨Z421,(R (R Z3263 u123 123) u125 125),Z421,Z421⟩,⟨(R Z1105 u118 118),Z3964,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1746,(R u126 Z2365 126)⟩,⟨⟨Z587,Z3427,Z587,Z587⟩,⟨(R u90 Z1309 90),Z4037,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1886,Z2471⟩,⟨⟨Z751,Z3670,Z751,Z751⟩,⟨(R (R Z1451 u25 25) u61 61),Z4122,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2062,Z2681⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2902,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z993,Z3911,Z993,Z993⟩,Z1611,Z2262⟩,⟨⟨Z478,Z3295,Z478,Z478⟩,⟨(R u71 Z1150 71),Z3982,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1778,Z2389⟩,⟨⟨(R Z627 u69 69),Z3486,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1353,Z4069,Z1353,Z1353⟩,(R u54 (R u6 Z1921 6) 54),(R u58 (R u54 Z2559 54) 58)⟩,⟨⟨(R u1 Z804 1),Z3737,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1479 u125 125),(R Z4140 u114 114),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2145,Z2738⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3095,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z3927,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1639,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z512,Z3319,Z512,Z512⟩,⟨Z1189,Z4000,Z1189,Z1189⟩,Z1823,Z2413⟩,⟨⟨(R u70 Z670 70),Z3574,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1385,Z4086,Z1385,Z1385⟩,(R u7 Z1973 7),Z2633⟩,⟨⟨(R u90 Z873 90),Z3787,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R u126 Z1523 126),Z4159,(R u126 Z1523 126),(R u126 Z1523 126)⟩,(R (R Z2191 u41 41) u59 59),(R (R u54 Z2779 54) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2811,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z3816,Z900,Z900⟩,Z1536,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u71 Z310 71),(R (R Z3100 u122 122) u123 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3932,Z1037,Z1037⟩,(R (R Z1661 u41 41) u49 49),Z2304⟩,⟨⟨Z522,Z3331,Z522,Z522⟩,⟨Z1196,Z4005,Z1196,Z1196⟩,Z1829,Z2419⟩,⟨⟨(R u70 Z679 70),Z3581,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1399 u26 26),Z4092,(R Z1399 u26 26),(R Z1399 u26 26)⟩,(R u71 Z1988 71),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2836,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z3860,Z933,Z933⟩,Z1566,Z2227⟩,⟨⟨(R u1 Z379 1),(R Z3235 u61 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3953,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1707,Z2333⟩,⟨⟨Z556,Z3382,Z556,Z556⟩,⟨(R u121 Z1258 121),Z4024,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1852,Z2455⟩,⟨⟨(R u71 Z723 71),Z3641,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u90 Z1417 90),Z4109,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2028,Z2660⟩⟩,⟨⟨⟨Z163,Z2856,Z163,Z163⟩,⟨Z975,Z3897,Z975,Z975⟩,Z1586,Z2250⟩,⟨⟨(R u90 Z450 90),Z3272,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u7 Z1120 7),Z3969,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,(R u126 Z2371 126)⟩,⟨⟨(R Z601 u5 5),Z3436,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u90 Z1320 90) u122 122),Z4042,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R Z1900 u69 69),Z2483⟩,⟨⟨Z771,Z3708,Z771,Z771⟩,⟨Z1457,Z4127,Z1457,Z1457⟩,(R u121 Z2100 121),Z2692⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2911 u118 118),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z3916,Z1000,Z1000⟩,Z1617,Z2267⟩,⟨⟨Z487,(R u126 Z3302 126),Z487,Z487⟩,⟨Z1158,Z3989,Z1158,Z1158⟩,Z1789,Z2395⟩,⟨⟨(R u6 Z635 6),Z3510,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1370 u123 123),Z4074,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1940 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u65 Z830 65),Z3754,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1506 u26 26) u62 62),Z4146,(R (R Z1506 u26 26) u62 62),(R (R Z1506 u26 26) u62 62)⟩,Z2154,(R (R Z2750 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2815,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3825,Z907,Z907⟩,Z1540,Z2209⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u126 Z3200 126),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3938,Z1045,Z1045⟩,(R u65 Z1676 65),Z2311⟩,⟨⟨Z527,Z3339,Z527,Z527⟩,⟨Z1207,Z4009,Z1207,Z1207⟩,Z1834,Z2424⟩,⟨⟨(R u7 Z694 7),Z3596,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u90 Z1405 90),Z4096,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u71 Z1997 71),Z2648⟩⟩,⟨⟨⟨Z88,Z2840,Z88,Z88⟩,⟨Z942,Z3864,Z942,Z942⟩,Z1571,Z2231⟩,⟨⟨(R u65 Z403 65),Z3246,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3957,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1724,Z2356⟩,⟨⟨Z574,Z3388,Z574,Z574⟩,⟨(R u90 Z1297 90),Z4028,(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R Z1874 u5 5),Z2460⟩,⟨⟨(R u71 Z730 71),Z3652,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1421,Z4114,Z1421,Z1421⟩,Z2043,Z2664⟩⟩,⟨⟨⟨Z189,(R u54 Z2861 54),Z189,Z189⟩,⟨Z980,Z3902,Z980,Z980⟩,Z1599,Z2254⟩,⟨⟨(R u90 Z459 90),Z3282,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u7 Z1130 7),Z3973,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1768,Z2382⟩,⟨⟨Z612,Z3443,Z612,Z612⟩,⟨Z1330,Z4047,Z1330,Z1330⟩,(R Z1904 u69 69),(R u121 Z2525 121)⟩,⟨⟨Z786,Z3718,Z786,Z786⟩,⟨Z1465,Z4132,Z1465,Z1465⟩,(R u121 Z2107 121),(R Z2696 u114 114)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3920,Z1004,Z1004⟩,Z1626,Z2274⟩,⟨⟨Z500,(R u126 Z3306 126),Z500,Z500⟩,⟨Z1172,Z3993,Z1172,Z1172⟩,Z1798,Z2401⟩,⟨⟨(R u6 Z648 6),Z3519,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1374 u123 123),Z4079,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z1952 u118 118),Z2621⟩,⟨⟨(R u65 Z837 65),Z3759,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u90 Z1513 90),(R Z4150 u114 114),(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R Z2164 u122 122),(R u54 Z2756 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2821,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z3829,Z916,Z916⟩,Z1547,(R Z2219 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u126 (R (R Z3208 u118 118) u125 125) 126),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z3943,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1684 65),(R Z2323 u125 125)⟩,⟨⟨Z545,Z3353,Z545,Z545⟩,⟨Z1214,Z4015,Z1214,Z1214⟩,Z1841,Z2430⟩,⟨⟨(R u7 Z703 7),Z3615,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1409,Z4101,Z1409,Z1409⟩,(R u71 Z2003 71),Z2652⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2845,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z3880,Z950,Z950⟩,Z1576,Z2235⟩,⟨⟨(R u65 Z411 65),(R (R Z3259 u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z3961,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1743 u114 114),(R u126 Z2361 126)⟩,⟨⟨Z579,Z3417,Z579,Z579⟩,⟨(R u90 Z1303 90),Z4034,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1881,Z2466⟩,⟨⟨Z745,Z3658,Z745,Z745⟩,⟨Z1436,Z4118,Z1436,Z1436⟩,Z2059,Z2678⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u54 Z2875 54),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z987,Z3906,Z987,Z987⟩,Z1608,Z2259⟩,⟨⟨Z469,(R u126 Z3292 126),Z469,Z469⟩,⟨(R u71 Z1144 71),Z3979,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1774,Z2386⟩,⟨⟨Z619,Z3470,Z619,Z619⟩,⟨(R (R Z1346 u25 25) u59 59),Z4066,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u54 (R u6 Z1915 6) 54),(R u121 Z2532 121)⟩,⟨⟨Z792,Z3724,Z792,Z792⟩,⟨(R Z1476 u125 125),Z4136,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2135,(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R u58 (R Z2972 u26 26) 58) u62 62),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z3924,Z1019,Z1019⟩,Z1636,Z2280⟩,⟨⟨Z506,Z3315,Z506,Z506⟩,⟨Z1184,Z3997,Z1184,Z1184⟩,Z1806,Z2410⟩,⟨⟨(R u70 Z664 70),Z3545,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1382,(R Z4083 u114 114),Z1382,Z1382⟩,(R u7 Z1967 7),Z2627⟩,⟨⟨Z849,Z3763,Z849,Z849⟩,⟨(R u90 Z1519 90),Z4155,(R u90 Z1519 90),(R u90 Z1519 90)⟩,(R Z2169 u122 122),(R u54 Z2765 54)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2832,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z3845,Z926,Z926⟩,Z1561,Z2223⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3231,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z3949,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1695,(R Z2328 u125 125)⟩,⟨⟨Z551,Z3375,Z551,Z551⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4020,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1848,Z2435⟩,⟨⟨(R u71 Z714 71),Z3619,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u90 Z1413 90),Z4105,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2016,Z2656⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2850,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z959,Z3884,Z959,Z959⟩,Z1582,Z2240⟩,⟨⟨Z425,Z3264,Z425,Z425⟩,⟨Z1110,(R Z3965 u114 114),Z1110,Z1110⟩,Z1747,Z2366⟩,⟨⟨Z590,Z3430,Z590,Z590⟩,⟨(R u90 Z1312 90),Z4038,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1889,Z2474⟩,⟨⟨Z752,Z3689,Z752,Z752⟩,⟨(R Z1452 u61 61),Z4123,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2063,Z2682⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2905,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z994,Z3912,Z994,Z994⟩,Z1612,Z2263⟩,⟨⟨Z480,Z3296,Z480,Z480⟩,⟨(R u71 Z1152 71),Z3985,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1780,Z2390⟩,⟨⟨(R Z628 u69 69),Z3501,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1354,(R Z4070 u114 114),Z1354,Z1354⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2560 54)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3739,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1480 u125 125),Z4141,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2147,Z2739⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3096,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1031,Z3928,Z1031,Z1031⟩,Z1640,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z513,Z3320,Z513,Z513⟩,⟨Z1190,(R Z4001 u114 114),Z1190,Z1190⟩,Z1824,Z2414⟩,⟨⟨(R u70 Z673 70),Z3575,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1392,Z4087,Z1392,Z1392⟩,(R u7 Z1974 7),Z2636⟩,⟨⟨(R u90 Z876 90),Z3789,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨(R u126 (R u90 Z1525 90) 126),Z4161,(R u126 (R u90 Z1525 90) 126),(R u126 (R u90 Z1525 90) 126)⟩,(R Z2192 u41 41),Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2812,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z3817,Z902,Z902⟩,Z1537,Z2201⟩,⟨⟨(R u71 Z311 71),(R (R Z3101 u122 122) u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3933,Z1039,Z1039⟩,(R u65 Z1670 65),Z2306⟩,⟨⟨Z524,Z3333,Z524,Z524⟩,⟨Z1200,Z4006,Z1200,Z1200⟩,Z1830,Z2420⟩,⟨⟨Z686,Z3591,Z686,Z686⟩,⟨(R u90 Z1402 90),Z4093,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z1991 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2837,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,Z3861,Z935,Z935⟩,Z1567,Z2228⟩,⟨⟨(R u65 Z396 65),(R Z3236 u59 59),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3954,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1718,Z2340⟩,⟨⟨Z557,Z3384,Z557,Z557⟩,⟨(R u121 Z1260 121),(R Z4025 u114 114),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1860,Z2456⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1418,Z4110,Z1418,Z1418⟩,Z2034,Z2661⟩⟩,⟨⟨⟨Z164,Z2857,Z164,Z164⟩,⟨Z976,Z3898,Z976,Z976⟩,Z1587,Z2251⟩,⟨⟨Z451,Z3273,Z451,Z451⟩,⟨(R u7 Z1122 7),Z3970,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,(R u126 Z2372 126)⟩,⟨⟨(R Z602 u5 5),Z3437,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u90 Z1321 90) u122 122),Z4043,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R Z1901 u69 69),Z2484⟩,⟨⟨Z772,Z3710,Z772,Z772⟩,⟨Z1459,Z4128,Z1459,Z1459⟩,(R u121 Z2102 121),Z2693⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2942 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z3917,Z1001,Z1001⟩,Z1619,Z2268⟩,⟨⟨Z490,(R u126 Z3303 126),Z490,Z490⟩,⟨Z1163,Z3990,Z1163,Z1163⟩,Z1794,Z2396⟩,⟨⟨(R u6 Z641 6),Z3512,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1371 u123 123),Z4076,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1944 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u65 Z832 65),Z3756,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u90 Z1508 90),(R Z4147 u114 114),(R u90 Z1508 90),(R u90 Z1508 90)⟩,Z2156,(R (R Z2751 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z3826,Z909,Z909⟩,Z1541,Z2211⟩,⟨⟨Z315,(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126),Z315,Z315⟩,⟨Z1048,Z3940,Z1048,Z1048⟩,(R u65 Z1679 65),Z2315⟩,⟨⟨Z533,Z3341,Z533,Z533⟩,⟨Z1210,Z4010,Z1210,Z1210⟩,Z1835,Z2425⟩,⟨⟨(R u7 Z695 7),Z3602,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1406,Z4097,Z1406,Z1406⟩,(R u71 Z1999 71),Z2649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z3866,Z945,Z945⟩,Z1572,Z2232⟩,⟨⟨(R u65 Z405 65),Z3247,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z3958,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,Z2357⟩,⟨⟨Z575,Z3390,Z575,Z575⟩,⟨(R u90 Z1298 90),Z4029,(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R Z1875 u5 5),Z2461⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1426,Z4115,Z1426,Z1426⟩,Z2048,Z2665⟩⟩,⟨⟨⟨Z190,(R u54 Z2863 54),Z190,Z190⟩,⟨Z981,Z3903,Z981,Z981⟩,Z1600,Z2255⟩,⟨⟨Z460,Z3283,Z460,Z460⟩,⟨Z1132,Z3974,Z1132,Z1132⟩,Z1769,Z2383⟩,⟨⟨Z613,Z3445,Z613,Z613⟩,⟨Z1339,Z4063,Z1339,Z1339⟩,Z1905,(R u121 Z2528 121)⟩,⟨⟨Z787,Z3719,Z787,Z787⟩,⟨Z1466,(R Z4133 u114 114),Z1466,Z1466⟩,(R u121 Z2109 121),(R Z2697 u114 114)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u58 (R u57 Z2948 57) 58),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1009,Z3921,Z1009,Z1009⟩,Z1629,Z2275⟩,⟨⟨Z501,Z3307,Z501,Z501⟩,⟨Z1174,Z3994,Z1174,Z1174⟩,Z1799,Z2404⟩,⟨⟨(R u6 Z650 6),Z3522,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4080,Z1375,Z1375⟩,Z1958,Z2623⟩,⟨⟨Z840,Z3760,Z840,Z840⟩,⟨(R u126 (R u90 Z1514 90) 126),(R Z4152 u114 114),(R u126 (R u90 Z1514 90) 126),(R u126 (R u90 Z1514 90) 126)⟩,(R Z2166 u122 122),(R u54 Z2757 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,Z3830,Z919,Z919⟩,Z1549,(R Z2220 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z3944,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1685 65),(R Z2325 u125 125)⟩,⟨⟨Z548,Z3359,Z548,Z548⟩,⟨Z1215,Z4017,Z1215,Z1215⟩,Z1842,Z2431⟩,⟨⟨(R u7 Z704 7),Z3616,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1410,Z4102,Z1410,Z1410⟩,(R u71 Z2004 71),Z2653⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2846,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3881,Z951,Z951⟩,Z1578,Z2236⟩,⟨⟨(R u65 Z412 65),(R (R Z3260 u123 123) u125 125),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z3962,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1744 u114 114),Z2362⟩,⟨⟨Z580,Z3422,Z580,Z580⟩,⟨(R u90 Z1306 90),Z4035,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1883,Z2467⟩,⟨⟨Z746,Z3660,Z746,Z746⟩,⟨(R Z1449 u25 25),Z4119,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2060,Z2679⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2884,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z990,Z3909,Z990,Z990⟩,Z1609,Z2260⟩,⟨⟨Z474,(R u126 Z3293 126),Z474,Z474⟩,⟨(R u71 Z1146 71),Z3980,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1775,Z2387⟩,⟨⟨Z622,Z3472,Z622,Z622⟩,⟨(R Z1347 u59 59),Z4067,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1918 6),(R Z2537 u114 114)⟩,⟨⟨(R u1 Z795 1),Z3733,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1477 u125 125),Z4137,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2139 u41 41),(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3052,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,(R Z3925 u114 114),Z1022,Z1022⟩,Z1637,Z2285⟩,⟨⟨Z507,Z3317,Z507,Z507⟩,⟨Z1186,Z3998,Z1186,Z1186⟩,Z1820,Z2411⟩,⟨⟨(R u70 Z667 70),Z3550,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1383,Z4084,Z1383,Z1383⟩,(R u7 Z1968 7),Z2630⟩,⟨⟨Z858,Z3764,Z858,Z858⟩,⟨(R u126 (R u90 Z1520 90) 126),Z4157,(R u126 (R u90 Z1520 90) 126),(R u126 (R u90 Z1520 90) 126)⟩,Z2170,(R u54 Z2766 54)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2833,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z3854,Z928,Z928⟩,Z1563,Z2224⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3232 u59 59) u61 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z3950,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,Z2329⟩,⟨⟨Z552,Z3376,Z552,Z552⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4021,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1849,Z2444⟩,⟨⟨(R u71 Z717 71),Z3620,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u90 Z1414 90),(R Z4106 u114 114),(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2019,Z2657⟩⟩,⟨⟨⟨Z141,Z2853,Z141,Z141⟩,⟨Z970,Z3885,Z970,Z970⟩,Z1583,Z2241⟩,⟨⟨Z434,Z3269,Z434,Z434⟩,⟨(R u7 Z1113 7),(R Z3966 u114 114),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,(R u126 Z2367 126)⟩,⟨⟨Z593,Z3432,Z593,Z593⟩,⟨(R (R u90 Z1317 90) u122 122),Z4039,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1890,Z2477⟩,⟨⟨Z755,Z3690,Z755,Z755⟩,⟨(R (R Z1453 u25 25) u61 61),Z4124,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u121 Z2093 121),Z2683⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2908 u118 118),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z995,Z3913,Z995,Z995⟩,Z1613,Z2264⟩,⟨⟨Z481,Z3297,Z481,Z481⟩,⟨(R u71 Z1153 71),Z3986,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1783,Z2392⟩,⟨⟨(R Z630 u69 69),Z3505,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1356,Z4071,Z1356,Z1356⟩,(R u54 (R u6 Z1925 6) 54),Z2594⟩,⟨⟨(R u65 Z821 65),Z3742,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4142,Z1481,Z1481⟩,Z2148,Z2745⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3097,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3929,Z1032,Z1032⟩,(R u1 Z1644 1),(R Z2300 u61 61)⟩,⟨⟨Z516,Z3321,Z516,Z516⟩,⟨Z1191,(R Z4002 u114 114),Z1191,Z1191⟩,Z1825,Z2415⟩,⟨⟨(R u70 Z674 70),Z3577,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1393,Z4089,Z1393,Z1393⟩,(R u7 Z1976 7),Z2639⟩,⟨⟨(R u90 Z882 90),Z3791,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨(R u126 (R u90 Z1526 90) 126),Z4162,(R u126 (R u90 Z1526 90) 126),(R u126 (R u90 Z1526 90) 126)⟩,(R (R Z2193 u41 41) u59 59),Z2807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z3823,Z903,Z903⟩,Z1538,Z2203⟩,⟨⟨(R u71 Z312 71),(R (R Z3102 u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3934,Z1041,Z1041⟩,(R u65 Z1673 65),Z2307⟩,⟨⟨Z525,Z3335,Z525,Z525⟩,⟨Z1202,Z4007,Z1202,Z1202⟩,Z1831,Z2421⟩,⟨⟨(R u7 Z688 7),Z3593,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u90 Z1403 90),Z4094,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u71 Z1993 71),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2838,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3862,Z937,Z937⟩,Z1569,Z2229⟩,⟨⟨(R u65 Z399 65),(R (R Z3237 u59 59) u61 61),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3955,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,Z2342⟩,⟨⟨Z563,Z3385,Z563,Z563⟩,⟨(R u121 Z1261 121),Z4026,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1866,Z2458⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1419,Z4112,Z1419,Z1419⟩,Z2035,Z2662⟩⟩,⟨⟨⟨Z187,Z2858,Z187,Z187⟩,⟨Z977,Z3900,Z977,Z977⟩,Z1593,Z2252⟩,⟨⟨(R u90 Z453 90),Z3274,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u7 Z1127 7),Z3971,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,(R u126 Z2374 126)⟩,⟨⟨Z609,Z3439,Z609,Z609⟩,⟨Z1322,Z4044,Z1322,Z1322⟩,(R Z1902 u69 69),Z2486⟩,⟨⟨Z777,Z3712,Z777,Z777⟩,⟨Z1460,Z4129,Z1460,Z1460⟩,(R u121 Z2104 121),(R Z2694 u114 114)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z2943 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z3918,Z1002,Z1002⟩,Z1620,Z2269⟩,⟨⟨Z493,(R u126 Z3304 126),Z493,Z493⟩,⟨Z1168,Z3991,Z1168,Z1168⟩,Z1795,Z2398⟩,⟨⟨(R u6 Z642 6),Z3514,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1372 u123 123),Z4077,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1946 70),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z834 65),Z3757,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u126 Z1511 126),(R Z4148 u114 114),(R u126 Z1511 126),(R u126 Z1511 126)⟩,Z2158,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3827,Z911,Z911⟩,Z1543,Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z3941,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1681 65),Z2317⟩,⟨⟨Z534,Z3351,Z534,Z534⟩,⟨Z1212,Z4013,Z1212,Z1212⟩,Z1837,Z2427⟩,⟨⟨(R u7 Z697 7),Z3613,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1407,Z4098,Z1407,Z1407⟩,(R u71 Z2000 71),Z2650⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2843,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3868,Z947,Z947⟩,Z1573,Z2233⟩,⟨⟨(R u65 Z408 65),Z3257,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),Z3959,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1741,(R u126 Z2358 126)⟩,⟨⟨Z577,Z3412,Z577,Z577⟩,⟨(R u90 Z1300 90),Z4031,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R Z1878 u5 5),Z2462⟩,⟨⟨Z735,Z3654,Z735,Z735⟩,⟨Z1428,(R Z4116 u114 114),Z1428,Z1428⟩,Z2049,Z2666⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2865,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z3904,Z984,Z984⟩,Z1601,Z2257⟩,⟨⟨(R u90 Z463 90),Z3284,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u71 Z1139 71),Z3977,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1772,Z2384⟩,⟨⟨Z616,Z3446,Z616,Z616⟩,⟨(R (R Z1344 u25 25) u59 59),Z4064,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1909 6),(R u121 Z2529 121)⟩,⟨⟨Z789,Z3721,Z789,Z789⟩,⟨Z1468,Z4134,Z1468,Z1468⟩,Z2112,(R Z2699 u114 114)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u58 (R u57 Z2949 57) 58),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1011,Z3922,Z1011,Z1011⟩,Z1634,Z2276⟩,⟨⟨Z503,Z3308,Z503,Z503⟩,⟨Z1178,Z3995,Z1178,Z1178⟩,Z1804,Z2408⟩,⟨⟨(R u6 Z651 6),Z3524,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1380,Z4081,Z1380,Z1380⟩,(R u7 Z1962 7),Z2624⟩,⟨⟨Z845,Z3761,Z845,Z845⟩,⟨(R u126 Z1516 126),Z4153,(R u126 Z1516 126),(R u126 Z1516 126)⟩,(R Z2167 u122 122),(R u54 Z2759 54)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2824,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3831,Z924,Z924⟩,Z1550,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u126 (R (R Z3210 u118 118) u122 122) 126),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z3945,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1687,(R Z2326 u125 125)⟩,⟨⟨Z549,Z3372,Z549,Z549⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4018,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1846,Z2432⟩,⟨⟨(R u7 Z706 7),Z3617,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1411,Z4103,Z1411,Z1411⟩,Z2005,Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2847,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z3882,Z952,Z952⟩,Z1579,Z2238⟩,⟨⟨Z417,(R Z3262 u123 123),Z417,Z417⟩,⟨(R u70 Z1100 70),Z3963,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1745 u114 114),(R u126 Z2363 126)⟩,⟨⟨Z584,Z3425,Z584,Z584⟩,⟨(R u90 Z1307 90),Z4036,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1884,Z2469⟩,⟨⟨Z749,Z3663,Z749,Z749⟩,⟨(R (R Z1450 u25 25) u61 61),Z4120,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2061,Z2680⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2890,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z3910,Z992,Z992⟩,Z1610,Z2261⟩,⟨⟨Z477,(R u126 Z3294 126),Z477,Z477⟩,⟨(R u71 Z1148 71),Z3981,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,Z2388⟩,⟨⟨Z625,Z3483,Z625,Z625⟩,⟨Z1350,Z4068,Z1350,Z1350⟩,(R u6 Z1920 6),(R u58 (R u54 Z2552 54) 58)⟩,⟨⟨(R u1 Z798 1),Z3735,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1478 u125 125),Z4139,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2144,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3077 u59 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),(R Z3926 u114 114),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1638,Z2291⟩,⟨⟨Z510,Z3318,Z510,Z510⟩,⟨Z1187,Z3999,Z1187,Z1187⟩,Z1821,Z2412⟩,⟨⟨(R u70 Z668 70),Z3572,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1384,Z4085,Z1384,Z1384⟩,(R u7 Z1971 7),Z2632⟩,⟨⟨Z872,Z3784,Z872,Z872⟩,⟨(R u126 Z1522 126),Z4158,(R u126 Z1522 126),(R u126 Z1522 126)⟩,Z2177,(R (R u54 Z2778 54) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2834,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z3858,Z929,Z929⟩,Z1564,Z2225⟩,⟨⟨Z368,(R (R Z3233 u59 59) u61 61),Z368,Z368⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3951,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1704,Z2330⟩,⟨⟨Z553,Z3378,Z553,Z553⟩,⟨(R u121 Z1255 121),Z4022,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1850,Z2446⟩,⟨⟨(R u71 Z720 71),Z3625,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u90 Z1415 90),Z4107,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2022,Z2658⟩⟩,⟨⟨⟨Z161,Z2854,Z161,Z161⟩,⟨Z973,Z3886,Z973,Z973⟩,Z1584,Z2242⟩,⟨⟨(R Z442 u26 26),Z3270,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u7 Z1116 7),Z3967,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2368⟩,⟨⟨Z596,Z3433,Z596,Z596⟩,⟨(R (R u90 Z1318 90) u122 122),Z4040,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z1892,Z2478⟩,⟨⟨Z758,Z3696,Z758,Z758⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z4125 u114 114),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u121 Z2096 121),Z2690⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2909 u118 118),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z997,Z3914,Z997,Z997⟩,Z1614,Z2265⟩,⟨⟨Z484,Z3300,Z484,Z484⟩,⟨(R u71 Z1155 71),Z3987,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,Z2393⟩,⟨⟨(R Z631 u69 69),Z3508,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1360,Z4072,Z1360,Z1360⟩,(R u70 Z1935 70),Z2613⟩,⟨⟨(R u65 Z824 65),Z3746,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1483,Z4143,Z1483,Z1483⟩,Z2150,(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3098,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3930,Z1034,Z1034⟩,(R u1 Z1647 1),(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z519,Z3327,Z519,Z519⟩,⟨Z1193,Z4003,Z1193,Z1193⟩,Z1827,Z2416⟩,⟨⟨(R u70 Z676 70),Z3578,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1394,Z4090,Z1394,Z1394⟩,(R u7 Z1977 7),(R Z2641 u123 123)⟩,⟨⟨(R Z894 u114 114),Z3792,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1534,Z4164,Z1534,Z1534⟩,(R (R Z2194 u41 41) u59 59),Z2808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2175752 ok2175752)
