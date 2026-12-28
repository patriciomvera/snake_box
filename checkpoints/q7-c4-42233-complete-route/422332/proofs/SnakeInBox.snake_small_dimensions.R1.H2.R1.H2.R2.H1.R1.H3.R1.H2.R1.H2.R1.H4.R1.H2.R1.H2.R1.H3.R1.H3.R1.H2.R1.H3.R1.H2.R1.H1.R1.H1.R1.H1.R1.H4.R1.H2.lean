import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2475342 : Store4 := (node (node (node (node (node (lf 155655) (lf 3691405331) (lf 1826911) (lf 3490125)) (node (lf 1812127763) (lf 4094074925) (lf 131957301805228) (lf 3473791)) (node (lf 4093911069) (lf 14295867589) (lf 140754468700348) (lf 16644243480)) (node (lf 11745435815) (lf 12470404363979179180050) (lf 3227927) (lf 139654083887216))) (node (node (lf 188423) (lf 11437512784544503578662) (lf 6241853473) (lf 3490139)) (node (lf 83418980732527781374738436) (lf 139100905971869) (lf 1974385) (lf 2031621)) (node (lf 6375612447) (lf 12175256455500821782594) (lf 140754602934462) (lf 119858847760436)) (node (lf 7181033515) (lf 14899937430) (lf 3277089) (lf 7181033515))) (node (node (lf 1679505) (lf 136902151184567) (lf 2040041) (lf 3441003)) (node (lf 10268893331) (lf 69823216672815) (lf 974899) (lf 2031623)) (node (lf 2214830105) (lf 14832738507) (lf 3195139) (lf 116561118134336)) (node (lf 15906218149) (lf 50033349713947) (lf 3309873) (lf 15906218149))) (node (node (lf 1695903) (lf 4228358187) (lf 68727060930667) (lf 3539315)) (node (lf 101715094462601) (lf 141300197744801) (lf 8523833451) (lf 868369)) (node (lf 55528088969251) (lf 14966972619) (lf 3195149) (lf 14630600794)) (node (lf 35737416605737) (lf 51133398294557) (lf 3506491) (lf 35737416605737)))) (node (node (node (lf 1204357) (lf 1387141674136125476) (lf 8523604047) (lf 3342673)) (node (lf 10403111059) (lf 8389107741) (lf 62129856929839) (lf 11274616837)) (node (lf 10537361557) (lf 127557846040772) (lf 69826975227999) (lf 100066832859176)) (node (lf 26940786647049) (lf 46734814781461) (lf 3424537) (lf 26940786647049))) (node (node (lf 1368199) (lf 105015642742935) (lf 1585318751787155488) (lf 3440993)) (node (lf 117110136283283) (lf 4362592311) (lf 13577312605488510795824) (lf 17046741118)) (node (lf 6375596055) (lf 1679437) (lf 141304359002305) (lf 16644472884)) (node (lf 3288703019) (lf 5973385241) (lf 3227943) (lf 3288703019))) (node (node (lf 918828892453732484) (lf 106115288703145) (lf 136905372803241) (lf 3309933)) (node (lf 12282159251) (lf 140200686117047) (lf 1666398940255895602) (lf 10200743953)) (node (lf 106113677910169) (lf 15906513101) (lf 3293443) (lf 131954281152576)) (node (lf 3288719403) (lf 104576584825607806998102042) (lf 3473717) (lf 3288719403))) (node (node (lf 270353) (lf 4093992987) (lf 59930565189677) (lf 3219847)) (node (lf 1269787) (lf 9445602264933595480224) (lf 1007723) (lf 16912449553)) (node (lf 55528894308389) (lf 5436465229) (lf 3326221) (lf 139652607492186)) (node (lf 91882494582086001678942224) (lf 8389369933) (lf 3408193) (lf 91882494582086001678942224)))) (node (node (node (lf 172037) (lf 1387141674136010772) (lf 14967070879) (lf 3391829)) (node (lf 46730922074131) (lf 68723570810925) (lf 69826438324271) (lf 12885426181)) (node (lf 12684894365) (lf 127557846040712) (lf 14093884496544902529086) (lf 11275157544)) (node (lf 1333091880732491784) (lf 12544200349672429617172) (lf 3195163) (lf 1333091880732491784))) (node (node (lf 11342651529) (lf 855785096552431766) (lf 195720318328868) (lf 3539297)) (node (lf 6641530511650192507012) (lf 35738356211759) (lf 141303419363537) (lf 12080701492)) (node (lf 10671579287) (lf 7315497035) (lf 141304224751857) (lf 116560447045686)) (node (lf 7315267629) (lf 2040025) (lf 3457321) (lf 7315267629))) (node (node (lf 385055) (lf 136901614280857) (lf 61030211084331) (lf 3441009)) (node (lf 18143619768341) (lf 140200551833759) (lf 140754200363192) (lf 12214255633)) (node (lf 864779649745617040) (lf 8707854109071898132676) (lf 3482023) (lf 119860995244116)) (node (lf 7449468967) (lf 122060489179290) (lf 3408183) (lf 7449468967))) (node (node (lf 1319057) (lf 11585104751533024952346) (lf 62129722662989) (lf 3441021)) (node (lf 6107127827) (lf 5570601027) (lf 1711436586065690716) (lf 98966247473176)) (node (lf 99517413531813) (lf 16174948559) (lf 3260687) (lf 16912449636)) (node (lf 132504104607913) (lf 121510733455565) (lf 3547567) (lf 132504104607913)))) (node (node (node (lf 1220741) (lf 101167217803412) (lf 6376104025) (lf 3539285)) (node (lf 46731190542357) (lf 139101174472885) (lf 140203907735759) (lf 14630469637)) (node (lf 14832607389) (lf 58829979623499) (lf 115457101795695841518534718) (lf 139649252048936)) (node (lf 8560118009301034123400) (lf 118761551593620) (lf 3490077) (lf 8560118009301034123400))) (node (node (lf 630801) (lf 101717107974297) (lf 15973810342) (lf 3457381)) (node (lf 30238650343447) (lf 69823350956063) (lf 9445818464106941382832) (lf 14630469639)) (node (lf 14966841503) (lf 7315628109) (lf 1157564759124345024) (lf 131953610063926)) (node (lf 11879686309) (lf 136903762026649) (lf 3457325) (lf 11879686309))) (node (node (lf 1302673) (lf 136901614182553) (lf 13355992207901063725098) (lf 3359091)) (node (lf 10330573015638421454868) (lf 1441187619047702576) (lf 8523849851) (lf 14227767313)) (node (lf 2886000675) (lf 7449747535) (lf 3178761) (lf 16644735060)) (node (lf 1450033) (lf 8389369947) (lf 3359035) (lf 1450033))) (node (node (lf 1543675923) (lf 4362575925) (lf 68726792429613) (lf 3359103)) (node (lf 1286173) (lf 55530505150531) (lf 1711436585126035516) (lf 119856968712216)) (node (lf 30239321546787) (lf 5704933443) (lf 3227925) (lf 16912449642)) (node (lf 3557187619) (lf 139103053717709) (lf 3195211) (lf 3557187619))))) (node (node (node (node (lf 548871) (lf 417827) (lf 6376087631) (lf 3178833)) (node (lf 5570256915) (lf 4094074909) (lf 1957999) (lf 3506559)) (node (lf 6241394717) (lf 116561924366468) (lf 139104060407996) (lf 138548666662936)) (node (lf 12282306727) (lf 1744981) (lf 3277079) (lf 16913465468))) (node (node (lf 319495) (lf 11437512784544503578646) (lf 1585318752055656528) (lf 3318163)) (node (lf 99516071190675) (lf 864795044384964764) (lf 62129856716849) (lf 2031749)) (node (lf 2080595991) (lf 120410416455883) (lf 140203706269886) (lf 12080414772)) (node (lf 7181000739) (lf 1769622) (lf 3457315) (lf 7181000739))) (node (node (lf 1417373) (lf 101717107875993) (lf 16712016041) (lf 3457387)) (node (lf 10671562903) (lf 69823216672799) (lf 1007699) (lf 2031751)) (node (lf 4362346525) (lf 15906480331) (lf 3219847) (lf 119859653066816)) (node (lf 15906349229) (lf 104576584825608357357961290) (lf 3375413) (lf 15906349229))) (node (node (lf 1695919) (lf 4228358171) (lf 62129722712109) (lf 3252619)) (node (lf 7969822186296669536392) (lf 7121298999747529801888) (lf 8523833435) (lf 16107044881)) (node (lf 55528894275619) (lf 16040714443) (lf 3244301) (lf 131956025983066)) (node (lf 62125695672361) (lf 6241820749) (lf 3522875) (lf 62125695672361)))) (node (node (node (lf 1204359) (lf 1387141674136125460) (lf 8523603999) (lf 3227987)) (node (lf 84672462880915) (lf 35738221977645) (lf 69826572574799) (lf 12080021509)) (node (lf 12684861595) (lf 118761216049288) (lf 69826975227967) (lf 105564391079976)) (node (lf 1333091880732508196) (lf 12544200349672429731908) (lf 3490073) (lf 1333091880732508196))) (node (node (lf 1122313) (lf 104465954168998) (lf 1585317652275527712) (lf 3473761)) (node (lf 117108525703317) (lf 4362592303) (lf 13577312605488510795824) (lf 10200743943)) (node (lf 10805829783) (lf 5436448843) (lf 141304358969585) (lf 138550545711156)) (node (lf 3020251173) (lf 1777877) (lf 3309863) (lf 3020251173))) (node (node (lf 253969) (lf 106115288703129) (lf 16175145129) (lf 3285391)) (node (lf 12282224791) (lf 140200686117039) (lf 8523800631) (lf 11274616849)) (node (lf 106113677893785) (lf 14832738501) (lf 3326211) (lf 16644571200)) (node (lf 4228259887) (lf 122060556427466) (lf 3506485) (lf 4228259887))) (node (node (lf 401425) (lf 3422904347) (lf 68726792478797) (lf 3375485)) (node (lf 2080612379) (lf 9445602264933327044768) (lf 1007707) (lf 17046683665)) (node (lf 55528894341157) (lf 7583965263) (lf 3162383) (lf 868452)) (node (lf 91882494649641645491191824) (lf 8389369885) (lf 3440961) (lf 91882494649641645491191824)))) (node (node (node (lf 303109) (lf 103916265447573) (lf 17114587343) (lf 3424597)) (node (lf 46731190509587) (lf 68723570810909) (lf 17114734831) (lf 12885991488)) (node (lf 14832378013) (lf 1663051) (lf 14093884496544902398014) (lf 131952670539816)) (node (lf 101716168335525) (lf 121510330671253) (lf 3244315) (lf 101716168335525))) (node (node (lf 6198790635083801870468) (lf 104465886920854) (lf 195719848296484) (lf 3375461)) (node (lf 7822122132367603810436) (lf 35738356211743) (lf 9445818464107210014928) (lf 12214255623)) (node (lf 14966579355) (lf 6241787981) (lf 141304224751809) (lf 119858981978166)) (node (lf 4094009381) (lf 1777817) (lf 3162411) (lf 4094009381))) (node (node (lf 647199) (lf 106115288604825) (lf 59930564976683) (lf 3457393)) (node (lf 18143619751945) (lf 864796144030826654) (lf 140754200232120) (lf 12215001142)) (node (lf 2617548835) (lf 1695823) (lf 3514795) (lf 14227898452)) (node (lf 7449600047) (lf 1810525) (lf 3424567) (lf 7449600047))) (node (node (lf 1450129) (lf 11585104750432842235930) (lf 62129722662957) (lf 3473789)) (node (lf 10404368998033204142098) (lf 5570650179) (lf 1711436586065690684) (lf 100065759117336)) (node (lf 94569275629700) (lf 16174948557) (lf 3293455) (lf 17046683748)) (node (lf 8855234388183685070992) (lf 139103053766869) (lf 3178821) (lf 8855234388183685070992)))) (node (node (node (lf 1351813) (lf 103366241058964) (lf 6376104017) (lf 3359067)) (node (lf 46732801155093) (lf 139101174472877) (lf 140203907735727) (lf 819205)) (node (lf 1302559) (lf 58829174300739) (lf 141304358887647) (lf 100067638165556)) (node (lf 8560118009301034107016) (lf 120960574849172) (lf 3178785) (lf 8560118009301034107016))) (node (node (lf 368669) (lf 136901614297269) (lf 16712081641) (lf 3539301)) (node (lf 10256524826167014998022) (lf 8523341879) (lf 9445818463007429755056) (lf 819207)) (node (lf 1318945) (lf 100344827939109294114947140) (lf 1157563659344281792) (lf 16644489270)) (node (lf 12685025453) (lf 16711884953) (lf 3178801) (lf 12685025453))) (node (node (lf 1302663) (lf 7084382990303170461848) (lf 13355992209000575352874) (lf 3391859)) (node (lf 10330573011789929414664) (lf 1441187619047702560) (lf 8389615723) (lf 14228267092)) (node (lf 10699336765825203077155) (lf 7449862223) (lf 3211529) (lf 138552693194836)) (node (lf 35737416622121) (lf 6241869853) (lf 3391803) (lf 35737416622121))) (node (node (lf 1812111379) (lf 4362575917) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 2214830107) (lf 55531042021443) (lf 141304224653533) (lf 10201366552)) (node (lf 30239724216359) (lf 5704933395) (lf 3277077) (lf 17046683754)) (node (lf 3557187603) (lf 139103053717661) (lf 3244363) (lf 3557187603))))) (node (node (node (node (lf 286739) (lf 417811) (lf 8523604059) (lf 3211601)) (node (lf 10134659219) (lf 8389107765) (lf 69826572574827) (lf 3539327)) (node (lf 6241361941) (lf 14564335813) (lf 1153060608667254972) (lf 139648178307096)) (node (lf 12282355879) (lf 51132995625029) (lf 3375385) (lf 17047683198))) (node (node (lf 1122439) (lf 93696104730988573316399126) (lf 1585318752055656480) (lf 3375457)) (node (lf 117108257235091) (lf 1135012671898615964) (lf 1657386792662171728) (lf 16912449541)) (node (lf 4228112411) (lf 13826097355) (lf 141304359002361) (lf 12080463924)) (node (lf 10994736874783114616866) (lf 1818774) (lf 3227941) (lf 10994736874783114616866))) (node (node (lf 1679517) (lf 136901614297257) (lf 1908905) (lf 3506539)) (node (lf 12282175639) (lf 106115691372719) (lf 1007667) (lf 16912449543)) (node (lf 4362346521) (lf 14027432133) (lf 3227907) (lf 12885721152)) (node (lf 8707709976289488486564) (lf 104576584825608357357961242) (lf 3391797) (lf 8707709976289488486564))) (node (node (lf 927837191354318982) (lf 4094058539) (lf 68726792478821) (lf 3449251)) (node (lf 7969822190145161576584) (lf 9445602264933595545776) (lf 1040507) (lf 2031633)) (node (lf 29140078370853) (lf 16040845519) (lf 3260685) (lf 16644784218)) (node (lf 62126769446957) (lf 8389369941) (lf 3350935) (lf 62126769446957)))) (node (node (node (lf 9798992004) (lf 1387137825643986964) (lf 14967070927) (lf 3342675)) (node (lf 1220629) (lf 35738221977629) (lf 69826572574767) (lf 12080685108)) (node (lf 14832345243) (lf 127557309071496) (lf 69826438225983) (lf 116559507521576)) (node (lf 1333088032240467976) (lf 12544200349672429731860) (lf 3522841) (lf 1333088032240467976))) (node (node (lf 9739988966106397196292) (lf 104465954168982) (lf 59930162274341) (lf 3490145)) (node (lf 117110136316053) (lf 4362592287) (lf 1657386792661942320) (lf 11274616839)) (node (lf 12819112095) (lf 5167996997) (lf 141304358969537) (lf 139650057355316)) (node (lf 7315234859) (lf 16711885013) (lf 3408169) (lf 7315234859))) (node (node (lf 385041) (lf 136902151184565) (lf 16712016041) (lf 3375473)) (node (lf 6715326495144419672198) (lf 140200686117023) (lf 141303956185273) (lf 12080021521)) (node (lf 725166411895472272) (lf 15906480325) (lf 3416479) (lf 138551351017536)) (node (lf 7449485359) (lf 122060556427418) (lf 3522869) (lf 7449485359))) (node (node (lf 663569) (lf 11585104751533025017898) (lf 68726792478765) (lf 3391869)) (node (lf 6107144219) (lf 9445602263833815416992) (lf 2072701) (lf 17046839422)) (node (lf 88253503491431971867082756) (lf 7583965261) (lf 3211535) (lf 16107044964)) (node (lf 106114751783081) (lf 68725718556749) (lf 3473729) (lf 106114751783081)))) (node (node (node (lf 565253) (lf 103366442524836) (lf 17114587295) (lf 3473749)) (node (lf 46732801122323) (lf 106115557138605) (lf 16175194319) (lf 14227767301)) (node (lf 12684861589) (lf 43435877294147) (lf 14093884496544365527102) (lf 16644374568)) (node (lf 101716168335497) (lf 120960776315076) (lf 3277083) (lf 101716168335497))) (node (node (lf 237585) (lf 106115288719541) (lf 1603340847750348836) (lf 3391845)) (node (lf 1237015) (lf 69823350956087) (lf 9445818464107210014896) (lf 12885426183)) (node (lf 12819095703) (lf 7315529805) (lf 141304224686273) (lf 12214632502)) (node (lf 90673421238059478307651620) (lf 16711884953) (lf 3195179) (lf 90673421238059478307651620))) (node (node (lf 647215) (lf 136902151184553) (lf 13355992209000642732106) (lf 3482023)) (node (lf 48930482233365) (lf 1144019871287591070) (lf 136904768684216) (lf 12885426193)) (node (lf 2885984291) (lf 5436465227) (lf 3547567) (lf 14227947604)) (node (lf 11879702695) (lf 6241869909) (lf 3473719) (lf 11879702695))) (node (node (lf 1712273) (lf 11585104751532353863706) (lf 68727060930605) (lf 3506557)) (node (lf 120407194820755) (lf 1613893) (lf 1711436586065559612) (lf 105563317338136)) (node (lf 98967590576260) (lf 1080978823360118928) (lf 3178773) (lf 16107044970)) (node (lf 3691421747) (lf 139103053766861) (lf 3342661) (lf 3691421747)))) (node (node (node (lf 1613957) (lf 846777897163456660) (lf 6376103969) (lf 3391835)) (node (lf 46732801187861) (lf 139101174472861) (lf 17114718415) (lf 868357)) (node (lf 2214846491) (lf 58829979639883) (lf 140754603065566) (lf 105565196386356)) (node (lf 3020251171) (lf 14967054487) (lf 3211553) (lf 3020251171))) (node (node (lf 630813) (lf 106115288719529) (lf 1974505) (lf 3359083)) (node (lf 10256632915856606773254) (lf 8523341871) (lf 1007735) (lf 868359)) (node (lf 2214846489) (lf 14027432139) (lf 3162371) (lf 138550679928886)) (node (lf 15906250925) (lf 1794139) (lf 3211569) (lf 15906250925))) (node (node (lf 1433735) (lf 9150449853405433495704) (lf 1941613) (lf 3424627)) (node (lf 10330573015638421454856) (lf 1441187619047604256) (lf 8389615707) (lf 14630469649)) (node (lf 1351717) (lf 14027448523) (lf 3227913) (lf 139652204838996)) (node (lf 62125695688745) (lf 51133398294605) (lf 3440955) (lf 62125695688745))) (node (node (lf 3422724115) (lf 4362575901) (lf 139104396091597) (lf 3408255)) (node (lf 1946378261) (lf 55531042086981) (lf 140754468831452) (lf 10201415704)) (node (lf 10846892702916925472774) (lf 6107586627) (lf 3326229) (lf 16644964464)) (node (lf 450611) (lf 995415378645057692) (lf 3342667) (lf 450611))))) (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 6376087583) (lf 3244369)) (node (lf 10403094675) (lf 8389107757) (lf 62129856929871) (lf 10200743941)) (node (lf 85837127663781805736280084) (lf 15638143173) (lf 2089087) (lf 98967321215016)) (node (lf 1384489) (lf 51132995624981) (lf 3408153) (lf 139654889193596))) (node (node (lf 1237127) (lf 101717107859607) (lf 1585318752055590944) (lf 3408225)) (node (lf 99516339626131) (lf 1564735) (lf 1657386792662171696) (lf 17046683653)) (node (lf 6375596059) (lf 14631420107) (lf 141304359002353) (lf 131953475846196)) (node (lf 1417261) (lf 1777753) (lf 3211559) (lf 1417261))) (node (node (lf 1679533) (lf 136901614297241) (lf 16712081641) (lf 3539307)) (node (lf 10671546515) (lf 106115691372703) (lf 679987) (lf 17046683655)) (node (lf 87045020344130017658339344) (lf 14832771277) (lf 3260675) (lf 12885770304)) (node (lf 1433647) (lf 104576584825608357357895706) (lf 3424565) (lf 1433647))) (node (node (lf 139273) (lf 4094058523) (lf 59930565189709) (lf 3187075)) (node (lf 7969822190145161560200) (lf 9445602264933595545760) (lf 8255266907) (lf 2031761)) (node (lf 55528357437477) (lf 1712209) (lf 3293453) (lf 138553095848026)) (node (lf 62126769446953) (lf 6241820701) (lf 3375425) (lf 62126769446953)))) (node (node (node (lf 73733) (lf 11363464594523139899412) (lf 17114587355) (lf 3375445)) (node (lf 29138736029715) (lf 68723839311925) (lf 69826438324303) (lf 12214255621)) (node (lf 10805813397) (lf 127557845942408) (lf 14093884496544902529118) (lf 119858042454056)) (node (lf 1333091880732508168) (lf 12544200348022960848916) (lf 3162395) (lf 1333091880732508168))) (node (node (lf 9740061023700435124228) (lf 101167352037526) (lf 195720318328900) (lf 3514795)) (node (lf 117110136348821) (lf 8523358271) (lf 1657386792527724592) (lf 12080021511)) (node (lf 14966595743) (lf 6241755211) (lf 141304358904001) (lf 105565330604086)) (node (lf 3288703013) (lf 14564368537) (lf 3424553) (lf 3288703013))) (node (node (lf 647185) (lf 136901614280873) (lf 61030211084363) (lf 3408241)) (node (lf 1253401) (lf 140200551833775) (lf 140754200363224) (lf 12080783412)) (node (lf 864779649745649808) (lf 15906611405) (lf 3449251) (lf 139650862661696)) (node (lf 7449468971) (lf 120960977551514) (lf 3359031) (lf 7449468971))) (node (node (lf 1187977) (lf 11585104751533025017882) (lf 68727060930661) (lf 3416479)) (node (lf 6107160603) (lf 5033730115) (lf 68726792364093) (lf 92369177608216)) (node (lf 88255274378863047984037892) (lf 12396716465226540220432) (lf 3244303) (lf 2031716)) (node (lf 106114751766697) (lf 68725718556701) (lf 3522881) (lf 106114751766697)))) (node (node (node (lf 1122437) (lf 103366442524820) (lf 1144036915530023070) (lf 3490133)) (node (lf 29139004497941) (lf 106115557138589) (lf 16175194287) (lf 14228168788)) (node (lf 14832345237) (lf 58829040083011) (lf 14093884494345342271550) (lf 138549740404776)) (node (lf 8560118009301034123428) (lf 120960776315028) (lf 3440925) (lf 8560118009301034123428))) (node (node (lf 368657) (lf 101717107974313) (lf 1603340847750348836) (lf 3424613)) (node (lf 30238247673875) (lf 69823350956079) (lf 8892402629997261095088) (lf 14227767303)) (node (lf 14966579351) (lf 7315497029) (lf 141303956250817) (lf 12214681654)) (node (lf 11611234469) (lf 16711885013) (lf 3309867) (lf 11611234469))) (node (node (lf 9961593105864873607174) (lf 136902151184537) (lf 13355992209000642732074) (lf 3539313)) (node (lf 10330320810210796666888) (lf 1581121) (lf 1153058409375531192) (lf 12886089792)) (node (lf 3422855203) (lf 6376005711) (lf 3383707) (lf 131955623329876)) (node (lf 12819226791) (lf 6241869901) (lf 3522871) (lf 12819226791))) (node (node (lf 1204243) (lf 1548349) (lf 68726792429645) (lf 3539325)) (node (lf 86871888846994) (lf 46734412128323) (lf 14020088513050138345532) (lf 116558433779736)) (node (lf 1368103) (lf 6107603027) (lf 3195157) (lf 2031722)) (node (lf 434227) (lf 139103053766813) (lf 3162443) (lf 434227)))) (node (node (node (lf 73735) (lf 1499191) (lf 6376005665) (lf 3440987)) (node (lf 83417800140907063963435012) (lf 139100905971885) (lf 17114718383) (lf 16107044869)) (node (lf 4228128799) (lf 58829979607107) (lf 140754603065534) (lf 116560312827956)) (node (lf 7181017131) (lf 1818840) (lf 3244321) (lf 7181017131))) (node (node (lf 9887797121271134814212) (lf 106115288719513) (lf 16175145129) (lf 3391851)) (node (lf 100615582834835) (lf 8523341855) (lf 974931) (lf 16107044871)) (node (lf 4362346527) (lf 13758980293) (lf 3187075) (lf 139650191573046)) (node (lf 12684992677) (lf 51133398212635) (lf 3260721) (lf 12684992677))) (node (node (lf 1695879) (lf 9150449853405299277976) (lf 62129722712165) (lf 3473779)) (node (lf 10330573015638421438472) (lf 1441187618913386528) (lf 1024123) (lf 819217)) (node (lf 29139809902627) (lf 14966989007) (lf 3178765) (lf 14630551642)) (node (lf 62126769446959) (lf 68725718605909) (lf 3473723) (lf 62126769446959))) (node (node (lf 5570207763) (lf 8389140541) (lf 139104396091565) (lf 3441023)) (node (lf 2214830101) (lf 11953868503918561476612) (lf 140754468831420) (lf 131951596797976)) (node (lf 10846928735012479320070) (lf 6107586579) (lf 3211543) (lf 138554572243056)) (node (lf 3691405347) (lf 1135028616360984732) (lf 3391821) (lf 3691405347))))))
set_option maxRecDepth 524288 in
private def p2475342 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ce00c80b280e301cc0f9403380e20542012c02500650536038814c819b009c066414f80e2053a0bac01d0605006e00d817482e7006c0b94911867e0c9242bc01d10ad190e32a864292171f4428740e78062039a31fc2090b8f19942e3456d8cde18fa2b0c4d9121a123c02b856d0cd21584485846d08d600fa487c08f01b115ae2b58056921b0fac14984f4921713cc278829305220fa401f41d383a6074411042c3858624262058512920f025c149820a8acf00fc3118566920b1184279490387b21d42480c4d909e515062a0800691ff023410548fd89ba0f6427848fb8762135a47cc40f0a4523de25384f30fea193a47ac177016a08c2479c4db0f6523c60c1822a91df07f415d826e91db0abc39748eb808a010c24048e987e61404473c3cd0796070c08587ab009119e633c879691cb051406c43fb87f60fe402448e3808a011c15142d582720b52470c52b099d237e10c8215022a02ca46ec27f0e8d196e32d84c8901f00a440748db803200741cc41bb83760a8a408c811041523661d683968ad7199c2b548d7803200741cd48d583ee0822469c4db08ca13c2468c4d909e1233e0f384ae8c27199430946378cca18da2c4c6650b11233629684d291970aec11148c98a6e2012336c14503ce0b722a6c54d0cd9231e1d5839e8baf17c42eb48c5816a0e92461c4e10a21230625182dc917f149c249851c8da701cc03882a705761b4c17548bd816a1ed245dc66f0cda16c2329c6550ca522e61578510916f117c218456f8ade015a45ac815084918b6317862c9167136c23084f090d7137c43545b189be16c233cc4a50cf219ec32648b18fea189a457c1f5041122ae04688aa9093031442448ad875a2012455c2f50731210e1da8842915314c4453c43b0fd9224e270889280df1b9c03a806f114b11041d8831091470ec426a48a187520514212489f8136083244ec2b51072088433f85d38cca174a44dc0c501c922661578512912f079c0c7489583ce129a3f3c7e70445224e242850e91230fcc1e5482d88be121441684308da70904369488f84ee140a446c24f09a1222e09e84288aaf19e42ab863308611f9615787e491130abc443c14505b517be29384fc8aab15542f74885903613da3c5c78b0c6d220e11d82149103136c23283e509e121fe26d846509e521f61bc837b0f3521ee23382fd085d21e621d853109a11f3e3e7858890ef117c21745418cd2150243ac14101b11e763ce8056836706cc0d782de90e707d4111433188b6115c198832090e304fc15982dc90df025c105486d88020f322afc55f007d21ae14284f490d3026c1c6453f850a13ca29ec53f0a79219e14784f490cb026c105478d885e1e3431b4863833e068c1e283c301da03c418f83190f3521860b4885b10bf1f4c218485d855e145242dc4c1013621660b4820c90af0cfc18147f78a6a215c14e847d0fed215e28084ff07f6202231cc4d909ea19ac2ab86790f2d0a7614e863886970d2c1814855853611fc23e87a10092214e14e8500853713f427f829b0f4121461d6875c909f10143b2484d87a20f2c1d2808907ee03da095c12b026a0ba23d0c3f70f41212e14c821690930ebc1d1484783e20b92422c4e31071210e12884d290830944268483f89e220f63e8866a90770ed426a483989960ad4289483784a220d61da883388821352418c8270d410d661ab835890570054008882a905f0aec289482d9042143a308c6110cde189a2a7c5c704de153c2ee482b87ca0e42413c3b1104d20a611d84d4904f02d41d14825816a1efa411c2990a0116be33285ae90431f44319481f903a13d225dc47d0975202623e8808903b1e2c2e3481b8f16184a40cc49d0a39205e0c18616902b1f4431248138026004400780df042220462e28586901f075c032454d8a9a17a416d480d8476134a405c5c50bd10d661ac850e8b8b19bc2e247fd8ffa170a31ac66f0c69202623f80488b1718bc2c548078882133a402c447099d163e333858e900711343ea48018a260d6c28847ff80ae03cc2b685918cd216423fec5570cf2144a2d8c27f09e915462a885b08ff714b43fcc44304aa13423fbc3f909f91fd6337866c8fe70eb426a47f1875a134a3f7c24d09a11fb61d884ce8fd7110c3f4c3b10fa91f9e2e785c28fcb101428947e388020e823f0c23504591f7e0fe82208fbb10441d245cd8aaa173231cc29b0091185e11b822e8aa7154c30b46158c72195430a47db841a1f6630b862f0b951f5e33786108fab093c26a47d38f4e17223e8c67b0cf11f3e33286508f9b103c1d247cb87b213d22d4c6630b511f2612084d08f8f09b42ecc5570bb11f16009801104191f0e12084d28f83093429b84d08f7f0eac1d147bd887a10e23ddc29909fd1ee61d883a28f6f07dc14282088f570d043d547b5875a0e822fbc5f70cce17ca3d9c45f08ad1ec623284548f5f19ac31ec67b0c791eb6295851c8f570d0c27e47a98932149c28e47918f22001a3d3c5510c711e961d3839e8f4715342e2820a8f33001c0b587988f430fd4024479f87660e8a3cec56d0a8700fc2a185608a7b14f4003479b800e1e6601f853d0cce157a2e7c67b0b9d1e5e26582bb0a211e562378793851e13ca3c8c0570a8219a42b6478f8ada015a3c6c4f10f17153c3384789818a0e8a02cc019010e042407b80590091) (ReplayFast.packedGroup 6 0x1664aa875a8083010437682a30eb90106020870d00b21d4a0e1c1cf0ffd016636d869700b2100436187a107ee0fd413585eb0ca219fc369845d038620240de87550eae12142888303112a0a9c398874104820b92369c6970db613fc13b829d0e820abc16c81e7114e1d5a361c50111ce13f2135c1690c6e171c46a827709fe117421840598ea61a5c36d8169122a1d041b787570f2e1d52020c1f707e6140427e81c30546010446c826b00b221b2332c36112210a8e1f9850109fa070c46b88e90546045402487ab079e021c33242a387e62362135c1c304ee235c1d688d9072a023408a834d0546012410586d30ff9099e49388db0d861cb4383872904d61c7c39082670e4509ae1d3880684cf101436686af0d16260c0fe871b04ce144c157898084cf081410183d506ee19fc33e86810d06184c2ff862d07160f141e1842305f60bf413580ed04ce0d5429e86030abe07cc0b3847303c606d24c1c40512fe144c32f82af0e3626064b5871c92ff0ddc490497d890a0c0a4bcc5e30d091b0e46d86c30ed21e143ae83d506ee1c644bc877292f721a42cc860e92f307dc0b487db0e0a0ed426784d3048e095c39f874f0552186c13c85c50bd20b644aec1e708761e02361c8db124e1b0c4ae497787ce0f8c2a1494783ee251a4bac20d12d30e2421946c3924e25a4361840512be1d924b9c40112e30ec41cf46c3924e144c32f82af0d861d94399896b0e8525be10687d907211b0e4938513055e0a9c3618759105a1d2c131870112db031411f822c8d87249c28982af03ee25b41bb83d50d86098c4b083b50df5098e1ea837703ee026c434860f0c3217c42e683c504c6082a361c1690762134c3ed89290d86095c47647db81361f6c434496d8a260abc32f87410e6225ae12083b109a525a633f81f712be1d644b3c76512cb0ddc2d1496386f20dec29e492d876a24b24b0c4d30e8a095c37d495f8762201a4aec7150e1e1014386837712ba1c42434c3a910d125760fb89211126144c32f8713055e1c2421d87c90e1522f620088bc91b7236c4aa872892b30dfc2a248db91b625543bb48db91b6255438a48db92b2236c3b38771080a05a43cb877f115a1e0a46dc94f11b5256e1d684ce91b7249c4ad8169122a1e5c1d588070756236c373874b0fee1df24adc9550edd25664aa878492af17943058705048e1cfa4aac3ad100d254e1d78951818a0e824a7c401118d25361be8600929709e41054949818a08b24a3c28102ca08224a2c5130cbe0abc38d87c90e39250e157874292831554342493f83ce0b6207dc20b04de221c16d80fb00f6047407980a10af2164a49ec67d0a1d24ee15f82bd0f3924e621d84d09253134c12082470de907860b3827b03c2067c4944937877224d612384d2926703c43cd4931877224b2497c06d00d210a2496c25709a524ae2f8863d0f62115a494c4690369249e27284eb0ed124962c0856e9247197c490c6010cf9247e0a3854b0b4124760fb860092370f8c17e838a9233166c0a349178c26187a48ac2af0ffa186a489c5910f1d186e13c861a91db1394337489d86be0c42431c6a10d821b943be8701084a108c0a0813d10bb0db41b5879c860b0c1418384b6815f02bc14b82168d871b0c38248558e6e119439a482f87b21da2416c73b0cbe1e12361c65f0de51ac60a284268d1b0f643b0467b855e0aec397466f8a26197c47646638cc619a63bd84650ee5199e32f873911261cda332c13301ed198e21787728cc31dec3b9874f04fe21fa32ec65d0eea11943b6465f899620ba2eac15b0ba91976230846f0ed5196e35186e70091196626f886b09e2195623787228c970a1426f846f0c462074279462f8de2091c38d462382d21eda310c219042e06fc0b9461d876e20ca30dc1f70c1b05a4104460b85520b622f2c14505bd0036351800c80cb1a342f24025802e0092016c067005900be033802e805b007c016402f803e00ba005c00b00c90036361800c8bcb1ac4006405d80ba003202dc05b001900a6014800c80bf017c0064027804e003201fc5e5007d001e2f280068afb17942be40578c46015a2a4c6230a91159632585648a97192c2a545478c96151a2dfc64b0b7d15ce33185728a8b198c2a245a58cc616922c0c6630b0115e633185788abb198c2ae45f98cd217e22dac6690b6915de33485768b67199c2d945a38cca168a300c66f0cb50cee337833a8bff19bc30e45db8cde176a2ccc67b0b3117c633d861a8bc717c42f1458d8be216322b8c62f0ae1041e31781068b7318bc31041b58caa06d20adc65502b5132633084c88b47197426445998cb213222cbc65f09910e0630683808ae7182c1c0433b8bfe0cea2b8c601067506d62dc81b482b7168c0ad41078b32041a2b4c597020d015e2b980568acb15c402b403f8ad200fa2b1c563007d152e2b2803e800f152c00345498a92001a2a3c547000d15162a280068f6313a4431479789c220b21bac4cb11390dbe29a88548587132c161434b89ca217205dc021017507ae03581ea83d301ac0f4414780d2051a050c01101410c0e272879682db004c0b6416f802605ba05ec021017905f6011817c82ff008c0bf42ff802a0bfa016c00f005907ce036836e805f003c017409f8022027a0a8c4d90f2502ce26d87b0816300741a5407580ea0dd200cc0190161)) (q (ReplayFast.packedGroup 6 0x171c1de81f711aa0a8c4a3820b130a057c04d859312ba0ed435483a10d8603143598544931f102420583e510d619c42e383bd050a1b04372898b8f1e16444c2c1f70546082c04a80f292eb083c1c6896b82be249a4b0c37b012a0e320d4c03d09be06a414283e510d619c42e38961055e1c2c0fb820b013624b4377496187ca21ac33a862d0cd61f4433885c70c260abc15e82bb057e07dc14287c511aa0a8c4a3820b02be025404d8961074e1ff64b5892d0ffa19ea4b5c9290de525864b086d50d6a0bda4b0c92d12bb1b2435582f6835306a438a46ed880226120d4c3e510d619d4316866b0fa219c42e38613057a0aec15f81f7050a235415189470f8a082c0af809501361b04372873b0e0206a417bc04104cf10244b040418ad601043c7403d807a257c39441d38e4a121439340418abe0bdc2a0403d83ee099c020803d0e2e1e1c376870303a61d3415785be83a7217c0e9493592ee21a4493c37906f615020e9c09b03ee0ef43c181d30416172c2c585c30fa217641d484e50dd21b14493826f04da144c2888127039e1004204878f0b2224d406c80b507620e8249ac12702821074079837b0fb502f604080bc924f0aec4b5873c83a7074c42fc1690ee1074e04d81f7041a172c2c585530b861f442e785c90aa20a0414182770752139435286e90d8a217c2898511081610244b5873d044608840e980b702f223d62b5878f0ade15142af897705ed217e15382bb0e7a090417282e703b204ec0c588f501b11bb6272871703ee1e0c376874d055e1f8c30d87708fc7170c2e287d10a2610041da83a10d52031439e46ed925a1e0a354c5d10cfa088c2898603816a1f8a01ec04104ce00f41b7c4e509d21dea01ec03d0e321e140fb86030d521c141b7874f0b7f09e42df46a98e321e14496874f04f20ed4267877309a6186c2e285e912ba255a32dc74f05521cfa301c7190f0a07dc1b7874f04f20aa439f86030e0a026c10585c50bd217940f388a70f01180e1da893486df1bb4354892d05361dcc382845d02d2026c42f820c865303143cf41d1874a103401441a9874e1e2201ec95f124e00f438a405980ce01ac0c8403d83a20a9c15f82bb057a1cec01e83a707521e24380403d8dce1a8c02c89750352143c01e848b06de1df201ec05912ea06a4287876f0dca1b041de856b065217242e185cb0aa2154c2c5862d0bb21b94360878f0b2215ac2cd856f0d4207dc4c7803d00760a042cc837906f603cc2a284a3833a09ca01ec56b0c0615643c789771316196c211803d005a07cc2518190931f0b5c04e809b028e10941c3859886530ca439d41a98e761dbc37286c10dce1a8c35081f7080210242b580570b560ca42e485c30b9615442ec85530b162614380865b034e0a043d083cd01d209cc0d48969833a05fc0c5465b813615bc2c0878f12ee262c3ed814106f602f406c43298dca1b9c35186a103ee0a8c4a388d5041a157c13b809b06521c0411f82e705ca052c32d81bd053507460fb81d1074e0ea438089691313144c200839e92d30e9c33f85d3074602d4062887584461cea0e8c05912ea144c28884010812102c37386a303ee263c4b485c30bb207440d382810f4209bc2a3c0e9079907463b789690b92172c2a9858b0b8617642e786e50d821a840fb83bd13120e7c1d2838d076602d41bc837b0e0221d44c581cf03a2056c2a349898dca1b0404a809b13121c024b4c6e50d8207dc106809501361c044b485d1131324944c449698ede18d44b4891c931f1b9436086a103ee0f4c1f383e3079a03a44c785c30bb209bc13a8281039e1e724c7c6e50d821a844a389770f1e12443bb49758ede07dc33f867d0c6e171c4ba891c8a8f151c2a285950ade03cc0e78274931715ac3c7855f12ee0bf41c8492792be249c3a5498387660e8217bc37905ee0e2a493c3bd12be260c2058409055e249c288898f0802262a4c7c1f704f216fc4c3c1f70d821b944c385c30b9e1764111898d924a0204137498783ee0a8c10580950d821b9449289870ba1249611181d3124a02ea4c5c1f7055e09e42df87011313261439d49878bb609bc0e1826c930b03141d24983877a249c2898981855e1d2a4b0c3590845249e3a5867f0b8e0a8c0fb87c50d0a155433e85db055e09e418a826f04da23541058155012a03cc36089138b261b0c2a248e98d262024473476b8eda12143b548e78e8e12143a448db84ae090437947ff8246088a3fec6f5076a24a23d5c3a712c11b6e1dd880683bb129c25281dd10b91b4e0b484308d870de42d145bf8136221c405820a80ab0abc02a8512862b09e409f82da80ab19fc2e382a30d0a155433e85db03ee0abc13c826b05b209bc13688d50416015403d815501e6164c2ca85a50a8a16fc2a5816f05f607a41f1831508e20db419d42a383ee0a0c04e820a84d71a142aa867d0bb619fc2e381f7055e09e4137826d04160b6403d80f30392244a020c2670082139437687870eba0a8c3c2404184ce0104135878285d304bc1744029801600a234bc20b01fa09ba2dac5910b6a0694139807b01e509ae3c287590e2a0fcc27e88d704d61a5c20086e711d11a5e28982af0e960fcc46b86e70eee0dbc449877c84d70fcc28082770cfe171c46a805982d21dba020c2670082016207dc6850aaa19f42ed867f0b8e07dc157827901f5) (ReplayFast.packedGroup 6 0x176c31687c511aa082c137826d02be02341cb83a7125e150c2b3899b0c0a16dc0288053023a06942308812800321ac1e981f7050a107434780010da20eb446c86a9011a1e8a347c8310f8a1f9c347400188160a14279854710d60fa434b81f708f6152c00080210d66165411180f30ba21a1e2ed826e883b21ac20e841908020f4c0fb82850d0e1ff4033895311b21ed4364808d016a204406e47fd90d6107420c840b08020a14279854707d21a5c0fb847b0a960004010801f0b2a254c07986ab04de03742c485dc8d2f07dc14286968f870ef40fb82850ffa241c1de81f7050a21ac1f486e50f86144c33f867d0b8e174c2ed87c504de266c09188748f871a843e147fd877a07dc14287fd120f19c433585c70bb21f443e2820b04de144c03d840b01e6164c2bc80a10b4615cc00186e50ab91ff61de86e50ffa144c4d1867e902707cc21447fd90d60a142008419083a1f0c343c81312a61a1a3e1c6c108f510863ac81f7050a108439887a70d2f2434338866b0b8e176434b47a78db21a541de81f7050a1e9c289867f0cfa171c2e987f50bb6088c435826f02460fa44cd47a78d6e1b6434a83bd03ee11ec2ae87f50dee19261da86a888431adc36c8695077a07dc210857b0aba144c33f85a18b8e188c3a9457b921a2074483455d8812102c0fb828508f619c433585c70bb21f44105826f04da144404781c288f7102420581f7050a21ac27983e90a8e150c2b3878f0c9211ec288867f0cfa171c2ed899b04dd11ee0fb82850922073c246826d08f617742e386228a8f07dc4ca44218dee087c1de89af080224b428980fb0e81003e0d482bb055e003c38687090e1610cc38a400f835200f426f800e81a7023410740838802254a007c2af0576268406983a7001e1b543e186d0801f268406983a7055e0af415d82bf077a07dc142800f0b8e1f1446a89470416188c0af808d0106241c06a808f0ea60e5c1e9886b0ce619ac33a86430bb218b435d8317084e035e42e854681070e9c15782bb0ff9003e1d383bd0bba19c433f899f10d6170c2e583d3083210842c5855d001e020c010801f0d6e22b406b400f8022003c41880d68107143c15782bb077a020c24585478a8e134c12088a70e911576157855d13661a522aec2bb055e167428783bd0106122c4948547900a1ce2069c2af0576034c36a86d90da210ce12087f081a70abc15d82a7077a10cc2c485af0a8e015c010801f00461ad435980dd048204ec17581d9031d015e14281f70b8e082c047890711aa057c4a387c50b5e0af415f855d0ce619ac33a86430bb21f4431683170a1e015c4cd855f04e616cc4d5856a80af0abc15e82bb057e0fa413384250846015c069885d0b5617044d34317857a0afc0fb8285081214342b7878f0a8a150c2da831708d611522aec28503ee171c105808d0c4621ac1e988d90ea5151e2e3828503ee082c15782bb0a8e19d4316859d0aba0fac07f8425080226bc1d687fc8abb151c33a862d0cd61f442e3894703ee1f1415782bd05760afc2ae840904ce0d641f4891f0851157614285c711aa057c0fb89470f8a16bc2b280570ade1e3c2d085ab0b8215742a1814707d210ac42e81eb005a26922a3c2850b8e07dc10589470f8a21ac48683e90a9615ea219c3bd0bba19c433f886b07a6267c2e485c30b961e9c2c585470866008400f86b701b622b604688d8886722b443583e9050a13cc48683bd0b0610ca456c011001e20c406d44338a1e0a14279886b07d20f4c48682bd05760afc1de85610106122c3aa8433115a1ce2219c2af086611e4487c3ad09a609043a244338ace192423d8169075a0e5417a843281070af415f85650f1e16540414583857a0aec15f81f7081210742b2878f102616542c18543035a09cc07980bd121d151e15785470b3b1ad435b89310d55151e1de899f0b8619c443583e907a60a14279890d0bba0abc15e82bf133a151c2ce89b1010626ce34389310d21020e43583e9050a13cc48682bf03ee150c0d6827301e6020c2cc49b1855e1d0449686f68a8f0abc15e82bf03ee0a1420084090f1e26c42a181ad0a8e09ca4d8c687125a1a424d7c73113221bda4cfc67110d60f4c14281f70f8a082c4cf808d11b21ada4d0c9a1135b268c33849ab891e06924d4c5650af715ec050807f0b45269e0f589a582fe063a4d0c6e51342268e2e386230edd268635086c10cfe0a14279886b07d2243415e82bf1342143c2b0877693430af415f84090f1e150c2368776933f19fc2ee886b07d2243415e82bf03ee0a1446a89471336057c2a1856704e61e3c2db8409034a1584287499b83ee251c105854b00f61654079459d8cfe18a42ce899b0f1d267633f86290b2a163c2b2859b0812266e1ac8147085106a601e81a90e320f94415c86b0ce2171c3118772835300f426f81a9105526660fb89978b4619c24aec1f7050a15942b5859512ba21ac27983ed07de157c4cac947035a1f1e3e385c292bb07dc338866b0b8e17644c2826e905707dc14283e510d619ac2ec87d104de09b42888513039e10044c787a507ca21ac33587d10a2610242058511050a07dc2ec826d039e09bc33a862d0ce2171c30987f5077a20ac4b0895d0d961ab42b2878f0b2a03cc04e820f071a05544934993813a083a4c8c3b512a1257630989610a26102c2008511039e))) (q (q (ReplayFast.packedGroup 6 0x1024272850d08ee26044bb85350502251c3be85c90b86172c0f186530bb2162c2c184aa807b1d641de803d0dca102420584e50f061a84360873b05760c0c4c3827905021d2c4bb85350f1e12343be403b89ca000c01d882d01021d643c1873b057608c418140818eb21b94204840b08020ef427281f70f061a84360873b05760c0c4c3827905060a043a585350efa12342b5885d0b36051c3d2842b0c52184c2e98961124900ee1de8003010202dc38a875909ca144c15782bd057e143c0fb83a9013602e43c186a10d821d2c29a877d091611dc2c880cf050205944a387db0b860dec49385d9033a09cc01d80f2819f1b0435083a9013602e406788630c52184c2e3893502be083205bc715016e1d6211fc1f7050621ba05bc4e50752026c05c80b70a221e0c118c1b50e9614d405ec0bd0ef906d60fb85be817b12143bb40b980da01a4033842b01be162431440b7855e026c20481f70f061a84360874b08ee14d43be80b70c26171c434896b041902de204840b057a1b042b7858101360ea410f80b70506050415185690b9602f42c580d8816f1394200840b08120af435086a30dce1b0423b85dd036a1944314850d01360ea40fb80b70b0e02e20dac1f7034e0a040b287a10fb60f3449380e9094502e636086a101360ea42a1885d074a02d406d84ad03ba062419b896e816f13940fb87d70b8a25844a3820d02be0bda040c03d09ca144c15782a70d461b9c380874b047e01060628231030a1f740e8403d8dda1c02001c03d09be000c39680410e3e020439083d90e5202dc19a867c816f1c8420282ea8103000c01e84df0e5a010438f86cd0d5e1a2c38383bd036a0cac33f867d0d0a174c3fa85db0ada0cd41f483eb08661c6c0fe82bb035a150c2af858f0b66111c11187df017202dc040817902f609bc13a853d0f1e13bc0d2848f06361152223c3eb07d2111c37841ad850e13cc0d6826c888f0aec0fe86cd0d1624b4223871d0abe09fc111858f010223ba219c5550e3e24dc37884330fe111de15f82bd0f1d111e14384f308f21c8a219c24103b21c7219ac7f5075a201432c87268657000c01e84df0e5a010438f81b501ae0bae32f85130e360abc219871c85cf07f446541d9855e03420dac0030e51015e200899080831ca402b80410cd61f44091c9730a25034613f888680cb26441da871b03fa1aa2020c7070e52015c1f286cd0d5e1a2c27a84f104ee0a1c144812307520104289867f0d06184c2e9862d084a108c19a855f00ca1c6c0fe82230fbe03440bc89630719019634586cd07ca108c19a85430c0a109409d85b10e3a090417382c5058e01941a9865903e50196367800b00c90106383872902460ea41f284f505120a1c27880570d9a1abc345840b0812076438d81fd036a144433f86130ba6088c3ef80b702f205ec02041b58812102c36686af0d1606d43c7832b0a8507661f285b10e3a090432c89390e4d06d6248872482471bc41f285b1125a1c7202bc3e50d9a1abc38382a7057e0aec15e82af0e361c7412081230ce219cc33586750b5e1f4431680570752099c2b785a912e6109409d82e705d609dc0ec84470e46059c23c89690369111e1f283a9084a050421186af0d9a1a2c42e8727088e2512091c2af0e3a0aec38d8241057a0afc15383e50d9a1abc34584f509e209dc143828905ce04ec09183a90656150c3c78409084a18943e8850f091e1c92195c4770e45048e15780578e3a24b43784003807a000c02b8719105e20aa06bc401083903561f2890280af000c0fb803d09be015c38783d90af221ac15d82af0ce21c243858715048225943f8870c80af000c01e84df00ae1a5c2bc86990d721b7406a85c30b9a1f4433b847b0a2503562bc86230ebd015e09182bb055e164c02b85cd0cee21ac1ec873308661d0a02bc1230b260abc15e82bb057e07dc14287c511aa251c105862302be015c1ec840510d619ac33a85f10fa218b42ce857b011e0cac1d380d50d76109c03680d686571014497832b121e1aca2cec86b0cea18b433587d10c460e0c2ce87ab01ff24bc13384250ad603fc48c4057855e0aec1c186b90dba1ccc3a1899f126e090437c84d3074e015a2c9c76507b226b4435432b880a099c211878f0a861504195837d0785048e0fb8285024615e434c86b90dba1d441f2886b0cd617643e8826d0a22144c40081cf081625722bcc3d9080a21ac41e85128ae70f94435866b0fa2213c2894123824615cc3a883d910d61684338457383ee0a141f2886b0ce2171c3e288d50546251c105862302be259404d809507ca21ac33a862d0cd61f443388613055e0af415f86b90dba1eac17b41238eb207dc1f2886b12ce19c2040c123010203ca210c28503ee06a6105808d10d60f4c46c40038352000c3c28851100d0496456820a801f04944cd400383520ef401e84df001e000c38686890d9607dc14286970842144c33f867d0b8e1fd42ed88d5041621ac137826d0356055403d83e90ac6159c2a585a50b6e16540b780f310fe151e02881a48843100438a841d875a0e7a001c4df0005020e39d80830e01000e21083bd03ee0a1434b87c3000219c433585c70bb21f443e2820b0c4609bc289807b081603cc2c985790142168c2b980030dbe1572000c69703ee0a1443584f307a60fa42a380010a2619fc33e86830b8e) (ReplayFast.packedGroup 6 0x8fc2bc85130cfa1fd4000423f855e08fc3118744847f13942e1890b055e1ad436a8691057a0afc2e686770ac21d1a01ec03b01ae00f20f1c5c7041506a60f18475094d00460088013041d056603584ac824b11dc49d823f03c611d42e486530955048e047815f062d02ae0368069084d02961ec886a80ab01b442e404184e6057c0d2403d8076006414281f7007a19fc33e85c70fea06a201ec03b0032000c29b84e50cbe00f4325847b0e6900f6272865f08f61ce200cc03b09ca07dc00180410e2e1b2c35685330e160abc13c80190e1a01542008405081206d437783b513220e8438480b50d52088c2e285db0bae0a8c01e86850a210156299870b055e13940fb85130cfe01544b2870e80ab1c2c35686890d960ef40fb827909ca0abc289867d0bb609b434285550cfe171c46a83150356015200cc03b00821c5c0528401080a1c3c1f983ad0f6a0f341cb81310112006405580f6814b0e0c020800300761c5c299870b055e1ab434484e50a2619fc33e86850b8e155419b86ef0772029438781230f121c22091c1f709ca09e415785db04de03c4076826d06ea082c0ac84a2814b13941c183bd01f5010601d84e503ee000c05280410d8a1ba43ad81230e9a0abc13c81b50e060494202840b08121f8c02b83b505461cf413583030d52176c01e412589ca24543b8412382460494381826384ae20d2092c67f0b8e07dc04d885f0419048e4b98338808313940fb85330a6201040918125055e09e40f382d90bd617a42f385c70bb61f4410588d5128e09bc2898511100203f40af8127080a123424286b90dba16d43c7412589ca07dc3a0874306ee248420284e50a2619bc1318418824713940fb87570ec625fc1404041877a048c092867f0cfa1a142ed855505ee153c0208432827704ec06283b501c910ce33f85d303ee10643978429904e088a020c6f5054e19ec123804088331bd4199c24710690bde2e384e503ee1d5c35f869f0e920abc13c831504162354137807b02be244c4c2412592e61394289866f054e0abc34986d708521bd2091c1f7024a048c33f86850aaa0cdc3a0809b0b8e10ca091c4e502460abc4b98418824b1d5c3a482af0369029627281f70706029409286c50d4a1d9c20282f70e9a0abc13c85130cfe19f434285c70bb6155446a820b04de0cdc0af80ed01e2128a17bc03b014a049400182f70ecd0c6e2f8862485ef0bdc33f85d303ee0c6c19942f7880a139432f8332847f08fc4a38542824b0e0c01d80030a6614c409284470cfe19f434285c70aaa13bc17b854f855e09e449f42f78a6619fc2e981f70dea153c33d82f70e5d153e123861c89df176c27281f70ec61afc34f8749055e09e416d820b11aa09bc0a1807b02be128e0508575129a14f2223c125000600ec298853309ca07dc1408447055e09e40f3851305b2100420285eb0df21ed42e98953016a088c3994447800600ec299812509ca1d0c37a8405109219ba140c4e50ec61f943a44125800600ec2988533024a1a142aa83370e921a142aa83370e8610143a281690f2e1d1a092c5310a66049427281f70a261444400840508161ae436e87430ec609e419b8281091a17ac2b285c70b2a08fc105808f01e504962988533055e1d0c3a484050831029601d8383077a049405284470cfe0cac2e9874d03ee11ec17b873c88f7090430e444789ca0f8e1d68988814b04941de803b070613940018533014a144433f832b0b8e07dc1d683f3088d02961f98003007614cc1de838309ca07dc1f180a50cfe0cac2e386d70dea0ee41cb808d0156082c474888e814b0fcc46b851308020eb41e68397003202ac052805b01ed0f8e001803b0a6214cc47383f3077a0e0c272832b0502144c074886c80831bd436b869300810496001803b07c61a04329867f0b8e0abc15d81250e9a0cce199861c824b0abc15f81f70a6614c41f98749024a1bd41dc8447872e0234219c20d02d21d12092c3f30d6a1b544a381f70f8a08fc21981dd08ba140c13b8124886712143a34429848e01021f1c2af01ae0f8a19cc53706710f8e1f1874d0a621d2420cc8930e8d0f8e29b853306731dfc449877886670904299873c807700ec38a828509ca07dc19983390eb215cc1f2886b0cd617643e8826f04da14441f1851286671c54199859287c7073c4c7433989ca2682199c4e513421a5c1c184e513421f0a01dc03b06721c543ac81f707c619fc2e3809b06650ce619c803a87c71c0433f85d303ee1e7c19483e2819f0f6c06743398cfe174c0fb87bf06720f8e05a88cb0e750ce63df80c900190cde157833584f2221a199c8590edd0cae27280fa86370aec17bc8250445033e07683c4807700ec3c184e50006144c15780ce85d710a41998424803304240438018850307dc13c888704de08c62ed85e88387042404380f7033b0cfc03083248077253c01d403d83ee082c137826d012a049c0e1403b8076213c01e875909ca144c131876482cb0f543b2403d89ca144c15782a70cbe1cec380896d0e9500ee001803b007a139428982af0f06033e3a585350efa224c3bb403d807a1c52040c9770f1d00f601e80810eb102de19c854281031b94204840b08020f4c1de84e503ee1e0c35086c1079a03a40408511036a1d2c29a877d091a1e3c4bb82810a9e251a040c6c10d420f8c1f384190836)) (q (ReplayFast.packedGroup 6 0x1fda14ec0090539151e00487a08093002402445318136051428684d301be24d42ad802e82270a64089850089f30a3c27c419185fa0bec0c8450f82ce05843cd450d82c607e410644d78892135a055c0ab0f6d13be26f879289a70a2c0b58210895f14b447d44ad87ca0e8426388688947149c29044998a661342090c183045d047e08f81210a2511ee27984778fea17a223ac52f0592147a223c20106f618021abc42b06ae07ca219c52b1009106e1bb83df071906be1458209035e0b6220cc3e510d50fae2f487f510cd0fa62d4817c87c70a3c16c43a1851e026c1f283a90416172c2e385530ce20e34261886686eb02e42794339891e15aa195c535108d0c5e1778320831b0ddc04d818c862b0ab418a430389ca0afc48442ff86ee0e32080c2dd02020b6217bc4e50a250a7e26f84f08523139445c428189b2219a00bc49908261472004c009002e003200ec3b504b2134a00bc441003a005c1d8830e84e7079c305426b8c221092133c44d09a9090617e82fb0f3508961b083ce83d705ac21841dd853e0a8402441cf82d206a20d6c8950c6a193a0d4c6370861069619682fe8323058c3cc418f852211e4279418d850a0f7c0c5c20b0fb20e320bfc131019905ee180801882df0ddc1e2415f82fe07ac0c5413b89ca177433f813a82b311bc252413b84da114428841258cd617c41e141238bc619da07fc169116d03ee43b8821112501ee0b4818c80cb01b40ac405789ca0af401ec48d0a2100ee0fb8283132500b61ee838a8007000c01d872d09ca00b401e80570a6e1c74157807b080203ec2d886770fea15540ec806481f70f9420e871e80f714dc38e82af09ca144c29b871d0cfa1fd413f872310fe1c9202bc03d12e6015a032c0650de1015e001802d09da14e401d8727007a1cb438384e500ae144c33f85d300f61c6c069c1fd085101ee02b84e50a2619f43fa82410c3a1c7c1f2865880af139436686af0d160afc02b850f0cfa1a043fa8653035219641f5865503b9015e2428724805b00ec39680030e5600f429985310e4e25cc38e82af09ca144c34285550e0e079c16e813f05b209ec13e80410de21a04329867f0b5e1b34357868b00ae12b41b6885d0a86156c016818f02f618bc41a40578d9a1abc345848d09161e3c02a87230a8611c42574041828a0b7201ec7290077000c000803b0e321e143b9864b0c461e042e685370cee198201dc0010e32000c3c3803b0a6614c43a7878104f2079c3b981690c3617242e285510bd2064430585e505be255c015873f02761c1201dc0010f0900661d5839480230fcc1cb400f87560e5a000c03b09ca07dc0018019050a000436586ad001e1c341f2886b0ce219ac2e385d90fa200442bc826f04da144c4008511024e073c4c5401183ee0aec15787090e1614dc38980110802264443286ee8023224c388400f8002006401d84e50006003c2bc80110e260f8c29b870b07060caa008c4e50af20f8c34486cb050a07dc33f867d0b8e1fd42ed886b121a13cc137826d035a0f4c1f4846108de158c2a585670b4a16542db801101e6001403d816f041d004602881a511b20554069400f800200ec157870b057611ec384400180320a1401d84e503ee000c000800f0af200f429b804100ae0f9443586710cd619dc2e985d90fa215541378513100214440938401024a004403586d50c1609ca02bc04109ca15e43a0875101f61a5c28987a7080226ba020c28503ee048c27285790e82015c07d8512807b13942bc828503ee010401e84010816102407f83e510d619c433587f50ba61f44288812500221b243248272824b008401186ab044a0a02008c1f70cd6176413681cf04de19c42e380110aca1e3c2ca899906f6249c079815f132503fe020803d080213942bc8751135e1a5c3d3403d850a1394289867d0fea00f2020c4e50af20a140fb80410a26048c02b40ab903a21aa02bc0ab09ca07dc2bd85790d2a1adc2ae4041815607dc2bd82850cfe19f42e387f50bb6004443287b7128e21ac279826f04da1d5c0af83e908c2159c4cd85b70a8d003e14284ed09ca07dc15f82bd055e003c29c87410cf61a4436a86b507ca21ac338866b0cea184c2e387d10c5a219437a804104ce11dc4ba805701fd010612383a7047d003e15d8537001e10040208125135e09cc13586ab0503264435942738d922644368426b90d619c42e3866b0bb219cc32181f7050a004420284e50f6e082c4a382a302be025418b412587ca26ba020c28503ee02ac02086b702470f9404d886b0173207410540ab8db20f9404d83a90171010627281f70af61014142804110d619c4339866b0b8e190c2ec80110f6e082c4a38122808313940fb857b0a1a10241f483e508361a540928756801f0aec00788db008219d431680ab0cd61f4433885c70c461edc0af826b106a1aaa055c6d907ca02aa135c28503ee171c105826b013a1d4a135c4e50a1e07dc14285c7002209ac04a827308ee1b0c2a0427389161db2135c2bd057e13943ab848b1351010614284e5007b21ac27983e50eae11bc3a9400f850a07dc00786710b8e188c105809b0ea5003e27281f70af60af4142886b09e60fa41f283d90d2a1b6435b875708c211d449d8567091616dc287867f0cfa171c2ed87b7001e0102000c019007600f406b8000847f10ec26a400189ca) (q (ReplayFast.packedGroup 6 0x11e604a81908223139448e410f821e044410b42e982720ba2195c1f70b3107ae15382af05761d2c39d829d047a0caa0c7c1eb0f16063a1c8c3910716027443e428788f20a1c480490b80be0c92445c03f0a8618243c781f31115241e034806b05b90d461b98350920b002428148fb851a0b6a3d6c67d0f5a23ea481c6430d010ce613f8338817f02fc013483f907e144247dc7f5120919ee33d865a91ef1dec39282810e8d0a6e299829a91e71e2c2d448ef839e19c2476c24d042923a63a388390e6d239639b82b50e8d235e46b875691bf0a3c48248dd8e8a11943a348db87ca1d52112c1850455070e45681c3044903de03080f6833b11040ce48d787ca1dfa383c7070b61232e26f88b990de13d22d2c461094d0006000872682db16940b64835906a1cc2423c1fd0e7521160428026906b0aa43a0425d84ba18820cec835108e067441a8847108922de237853e860f1e2c29f419d860e0672431c171042920d6416843d05ea0c1c41a819d07a6218a0cec19d044a04cc1cb436386c6244241ac307016220d245ac67b11da13944bc8270916725e413648ad879604cc1e746f583ee1bd244dc941111104ce09980f683a306140e848998e020ea43ac488f855e1d3243fc2af0e8d211e1f980b0833b0f2c0ce884690db21b427a88d311b921de3a6872b066a1c0a43ac237043121be142827f0e3921b62d8874490c71dbc3c1859d0ef9211e42383cc90b31e1c39688590a7d217e415878483a7074c396485d8e5207dc13748598ef611843c0485781120e92428c1f704f209ba118c06305a50036260874b0e0209bc11888888017002c006484f8d1e1c9a423c0f7060e0e5a07bc08701ed2116183883590ae0f3c1d188318112009a416c4df09d21de23f3c1f70fcd13ce32e84f2808f011402382a4904b197441287709057132c39d48258ef2117c3bf48099012203c3c340f7821203da410c7490e4e06d437f4813846a0852408c3e50ea5203e26c84e10ef1202626c84db0ef5037609e842502520372403c1f1087e0662112c22512220f3a10ec171043920160c082948bf317e416e47fd81da24ca3d0c0ad0f410c3642b830c8fef231c3df841508260cf23f8c4930f7906b607f845f035908ce0c282328fcf0a1429f8123824609ba373c3d510d108ce11986e7004d1f9611e81208fc71efc064c0c9004d1f7606483a48b4b16942b1455d813201521f1c23711e10ce60f388f6852f09fc06885e90fea160208bc11700e5010e2ae8073008605ca0dcc7f511f901c60dc8070852b111421c41cd893a127c19e41b189220ce2081c297052a012205bc28f09b217ac338867f07c60b6c0a888670362073408180b68fb30b6440582088fa714dc45347cb848e091401247c5889a1f0e1db87b7848a1352219c3b708651ed623e80088f5b19fc33e856d0b46099422b47ab86321e7234fc67d0bb61a7a2c0c4df0f9501be0378580801301bc004429b80de0a6a0e8c06f03a1002e037800a87f701bc1fd455b80de156a2a7c06f0a9d0a76037829c8a8f01bc2a3402580de0092024c06f00911e9e21e849508711e8e121889a8f430ebc1cc40eb8ac603ac2b7460d8982183208cc1bf02320a923cdc1d908ee16d2066c39f074a0ecc066479986c61e5e1e887cd0796043608681308e131c24068478d8f1a1e1c26e87688f1b136427187668aff1dfc26c87808aef15dc2bf478989d61d8a26bc2550a6e135a373c0c9046504c609886e68e6b0f7c468470b818e016a384c4770b6117e609f8054883f124c3d641c9852220f42da41ab8576041e300867d0a31024e1f288d30ce6190c47980b30cd617c432986710c6e19d423284db0b3a21ec21884a5094e0bec0aa81ab06d6072402a878f0bf2249c2a0832101e2024c0678289083e041a383c83d0d451bd60fe871a86830d0419246ef932e13c2376c3d10796043407b46e7811203da36bc71d0e361bc41aec2a901a10cf6037800b004d09ae1ae833d00e9053e1d4814504d621a2071c09b11c900ce0a78033021e00c40714175861e0c441a281748d9f00c40cd402980de00a235bc0d509e1143e0c3850e8003081c00041eb88d207aa287c5070005004e009850e8323004c0c8457989be15e2000c5070001199e2728666831b07dc0c646a389ca2262067c4eb019d14fe26f853e8cbf139432f469f89ca23ba0d2c2ef034905fe044817e8d2f01bc407458d8b1a186234ac2bb0fbd1a4e299895a8d23031411c822e8d1f137c14283748d17094441d46898996000a330c25904cd19663e988d48cab137c3ca41cb85b60b7c0e581e882a7054c218464987ca2342239c4730abd18be00d819a8c1710144224605851e16fe0fa820a8b6f206c20d45b589be09fc27945b3827a10922d4c4650861168630281f28b3b11bc3c6459b828a22d22c9c3e5116512d60f884b48b23112412284d08b17117c22a45878aaa0b622c1c2a903fa182c118826c8b03093c12880248af70eb41ca457586fa25622b9c5290ad3127c165c2cb0a3d1596273892a8ac3231c3df8137019907362888801023e07343c74437802a004c21b4225844a0f320eec14307ce1092004c00903b90a6e004829a8053002401441d18012074202ec00900b9016e004805a804f0024013405f8012017a1fdc00907f5157600488de8ab70024404454f8012) (ReplayFast.packedGroup 6 0xeb408441298cfe174c170410981a60f4c022852b0bde01ca069c8a9008102061b388a4808310ec3e0868b0082202404086710cfe1e5c3a6873d0f0e25cc41c40818ba6020415585d30cf6042439784cb01a5042626f867b04fe16c410e84770c7219ac26581fd05c21aac36487d10bb21c1c09488011319010621d87c10d16202402085d301020f9408487410eba17a413f87f51021020639e8787104e0b82020c8090cf617ac33f81090e7a1d6c3c387030e2e1d3402086c50d4a1ba416484cb058609ec400808082130f9408486f68647215439e430f8cd21e1a186c75f0ece11943b042d98e660ad43a142c98e0622243a642ab8e9e1c1432d8708843b1cbc39f873d08ee1bca0f6c58d01bd06fe22487d4824f20e415a893f0cfd035e06b84d9075a06fc046839707a622e40938677099615540c941b78f0e1c0c39e872b0e9a06dc19b41bf8dea13940df85eb036e171c38d894b0e5d06fe2728193099619bc33f85c7037e223c43b41bf8dea1b5c142820a80230eb40638525088613544978245002106de2f387d10bd6174c265866f033322f417041938e361bcc19b872e82cb218c02440c78886256a008c5610f7e231c04280c70022105c44e8365032a0a520a5c47108e505260b4846f035105061ed814081cb05943ac407381aa1d9c1ea875a80530a3c039401b8062094c0a581f1100e1b3c0148149003607040db81bf03260ecc072401b81ce07c400d86ce81cf0ecc07383a283030d3c1fe40e78766111442280e6829706040f6819881cf094c01880e706220c3c0a5834503b7040c10e80488083076c1558040838b0ddc3b441a7853214cc27f416d84ce04f612c8255048a093c46d41278cde20f4465410d851e079c1f582d881f314fc39040d98d1e1ca2066c46110f61bb421740c3893620b2059c5c7115d0116186810d0eb2030c3c18777081e0114373832300c207142fc877d0b2619d431686730c8619c4309863708c21e6447c82c906260e7c1d387cd054e0d4c1f284df0dca1b04350876f0b1603341d98459091201dc04487010346067c1e683ff01f223d409e842b084a0db409385a90f161f9c376816c808b103c022800b11c623e4241810d0eb2030c37383130eee1e0c29d85f90efa164c339864301661dba061c40f01861e6428e85291099030e022800b0186032c3e640c3881e011400588e30a4214a43a588f909461df424187770ede1cec08d84e9021a1d6436086a101861c043e686e70752051405a817f06260f342c583d30a8e19043228647034e1624316855501b210ac0ef855c909b01840e283231099030e061898291c704d43e647dd8e821c7c19a86f68bf3124c297851c8a77148c29084930a75118e08085f883cb079423184a68c9b117c27484890342225432687b28c2b246c30a887a861b103c4b8406382e2086a022c063081e01143e6426b84d60c323d7c27b0a851bb617d80130b51136e26d84550f5e13ca2fbc77f050a1c9a1a0c13d00a90c5e0d285f7062d07be471850283c7131c13741c5881e078c3ee86ec81eb03d41a0419383de0b8c0c981c492171ddc3b784650f05043620788c6808b04341928341008a04c224ec14305b5078e24e81e28ddb242c376494582d209e40fb87d8926b0a3c49a430980ea0c22021c0430c41250629b87c882eb0ec40ba83a309aa03860708024927f174c439492b92561dc249bc9370ead24ee3b5877292071214270845f08aa240c46149398a661fe249bc4850ea920fe26c883e90cb07d4432493583ea02e2107c09b041d1e7634e86bd0dc21e7234dc69b0d761b7c3ce44d184aa14dc22484d092030ec413348f7889224ba3a2c3e50e8912b61f284ac8e4b1194392487d81960cf2408c4f5120221f423288108e8b23dc44089350e8912b62568280926b234414088f708ca1c8a499c311061e0d1403a48db8cb6236c3ae492f84b220ea496c24504cd0d061e88341079914c61d4853092571de4395874d0efe06b438b44c588be225205cc0b909e90e863c38705051e0f941d084c509e9077e15881df05b924a61f3814182821092298c6130b12171c298492383be129a490c3bb0cc11ed627281fd124517be3da85ee89770dcc25d48df813a0f9c1c647ad88c21eb2445c2cf046521b6497888a8f5b13a43d646a989961aa2006c4bd00190ce626f83388f2f137c436467989ca19e2287c4db11bd0e4e103850e831f136c0c741c38726070a071c3a901c51b9e20787968d1f07dc34742e786ee1b9a170c4cb05cd044e1708112923f08d44254317865a0c5a367c2530d9d2476034806b05bd12061a1848090430abc41048db8e0a1cb40da874e8b1f163c07944778b62076623b81d884631d743a7872d0f0e247438241e38462148a084c741106a0342043c1fd0e5e0344379407383c602da023c073042e086402388da80e7021c0848072923b07dc1d044ad903612b2410c8210ead24664a083368f6b1ed428049158eb61e1c381874d0e56244e44781b4919b0934466478b91021e2c217490f8ce22402086c3cb021a0f4223cc09d08f1193631e864c824707f426f827f0b6a0aa4091490d828a1bf2118c0610461236e0df810b00910396096813501c91f9e26f87e6865713a4195487d91b61de2416c2cf0a3d0306416886d1022236c23285b511021d02013c0c1004d))))) (q (q (q (ReplayFast.packedGroup 6 0xaae32e88a90876229c2958003061e132c19180c90f7e05d211dc23b055516ae04d81ec8b23011405480b10005090e12180c5024111b623684650d350b1e3aa84650ea50b1616282c7001515fe392872289671bf423286fa887b10f41b884b28af70ec420f802504aa099a280c23b0c39118e295859081af0eb445488f7037e134406b43b9877213520a3c8ef0f25047e08f81468767102c2d9403384860ecc019417d8b5605f20a5c431085e058c17c410183ce21c408084630ad6052c46741ed83da0e32274c5070e8913364078810847f132c11f448189961ed20f5c8a903d50876265848082db01140b640d3875224a2054c21d01a5016e054805a8147028c02d407780ee016a24bc3250dfd0dfe3a183770e810d263a681450e050a5e154829686871d6c3a886f7052e1d02131c6db04c614e205bc1f502d202da192c0270f3d0a6e40f8208816f02dc147863e81c31df4070878109961ce41d887e3053508c625e828f10ce207430640e18a0e1df407083b105fe200c3bf8727104a08c2070c77d064a187422c80e10f7d0a6e3be84cb053624b439c43258efa0c941a185250cba1dfa1a1c95f0ef90c963be895f0efa149429683250efe1d2433885c706861c4c1a4828f0c1a1db21a4c77d07621c9c1a4806f099a107a1a4c1d10ef90d0e3be82310fd61c9a192c77d097a14943bf88d709e10a6e27d877c84b324842218259040e1d5c37f809b053612643bf857f11ae17dc0fb80b88537081c14d4259840e096412a829b061300440bb4231808a1d8c47e86770aaa08c412c8255048a1bfc3a4835d0e7108c6022876311fa19c4309826707760edc37f82e70ead07be2f985f50ad614f401f840706fe033a0e1c3ad037d05de1d6895b09aa095429c406181620eb42218089008a099c267825502ee14e424b849500c1064e3a7872d061e1e4a0bbc26704aa022422184cf008a20140308439032a0c441b8853880c3016c030800a81830ee433040b1924202c426880b1018225c414a84110a75030602287eb01ea19ec37a808902ee08c448a80c10ce219dc2e985550326132c11040f5848a2402058c0b1011201141b340b184aa2402030c41100c203d2044c1ef011222a40e183f5088625c41d880b1081a0c2214dc74910421e02044c089124207ba044c0890fd607be0e184fa8113016c0f783cf01121ee20f7c29b00b607bc192836110ae0f320f7c34303dd0a6e14d85330ff21404012829d069222920e1c3f309d2070c46c44e987e615ea093c4cb024d0dbe274804506dd15e60fa82b50fb105263ca81490ce10e86382874f0742206c4344481857615e217fc2ff0a4a120232dc31d0f55191648b83c28c73186c40583368c071c841bb871e8bdf05a41fe408b8116016a28ec1930e7d04e628f81390a3913a627484eb0ec107160e2875c8b6f1cdc3a3860b0ec116c62428678868310941a084228b3711041d888030b1b009420f434f8a4a257a0c0c501030213fa150c2a1069d107e20f839e8b031d242cd86a28ac316e42f0454188921f0a17cc54105f2150a2aec383090213ee220817489031204008875c89030e0c20ac13d12010d3e47584fe869b105400542ff889a1fb210ac1f5113d065e2db8734821f043c0a64125824a23f20b9c705090a1bf208bc1c102e503963bf87630eae1e2420d83df1109029e07380a701ca0a6408182491046045c10b40a781ca0a64124884b042a029c0e08049069e208a072c299049213ec29a8529032e040c4258215011a07042408845115a1f941d28401069a19fc309870101ca1d943ac83a905fd0d3642f86670f09065e22181658a661fba081c05f069a0d3c02ec05d00b502be21f81f1032d0176054839a80b7016c02e405f849202bc081816480bb017c02e800a8a8f16043b4453b892e1254005451788261054402800a8a2b08e44a442e18cbe0b8420088c488ef180c170412f86ee1bba019c03112a203143d1812f00650b46168800a88e718441c644718a2e12f428a4459875a1104463841f913a24ca207c46f11f90ffe20286a287fb0f541bb87da867b0edc464423f856a07d4014400b80160cf43dc41d18882228a020c21d008106de0db8915100606dc48a804106cd06de0db8367087608fc0e883fd072d0d9e29c895e836f099c2218259099e06dc29c41d1875a135438183d30f0e1d3439e81b7004a231c452840106ce20240e886b0836f10ec12784d1075a23843c384e5036d0ff62b080a904b614dc4ad42c98eba0f943c3409981320e32069c2ab0476034a068c0c9102d021e36e80450dd502060d4890e808f011c200841f008e100427682ab049e08ec4638040808f021c155806f008e10ec3e083fd01a21d3c0a282c90102109a1fec0870556094438280d18a56229a043c2ab049e08ec27685070082094421d87c1010e011c21d87c10f2d021e283867b09b219dc3fa8555010e03441d686a90de50346283867b09b2034439783ad0d510d1613e87ae859322ec31342ab876208fa0e8c8151071042640a860a808f10ec0848829075a011a042c82f0f0d011e084843b10520ed4084823b10f201cc21d8829008e0e7420881d1045d011e21d83d3021208ec43c80730f82011c1e640438c42021402141098212087621d87e883fb1f44305410987a604240fe823f04a22364054856083fb) (ReplayFast.packedGroup 6 0x1ba445486e301be1b3401b804f0072013401a804b0f3a0194328863701fe1b7a007c36f01be1b3401b804f0072013401a804b0f3a04b409e86d50fa601ac03686e30002003c255413d851e11ec48e412d809e01340258039006a11b206fc6e501be086410d824d04ee1b5448e812d0bda1ba4329804700ca1b8a06fc6e501be0e9c096813d049a20ca09ec6e9008e1b8c03286570aaa04f436a412d8dca22a40c186e30daa019432b8555120e05b40964183853223b206fc6e501be019437188a9008e1ba2032c4a10002019206fc1830d920234033806901bd060e41b86e482db09dc14c891d0da904f613f891c801f003c327412d8552220c36840df8f9e037a042c357084901be037812d076201bc45484d7010a1d740b682c9038a04f41d081bf0e5904f6042806f089204f441d408580de030403783b110061cb40d2806f0e0a150439f81f511521e1c1d884d70e9e0a3c0a2877b101212840c386a70d8e1bac3b480850386060c0c982ab0536025c33a867705620acc2aa82df03660e640f4865b05ea16ec2de856b0a860da42358570838702340c1c8a9010a1e3403783b109ae1d3c3c381830e5a150449a873e8307070c03740a58fea0294276890b0a7d02be42f823d030602ba123c0c9011508c636086a10f21029611887f50a7e095c1088433048e11bc052875e8463095c11887f5050a151a108c21104af08c40d24247814a1d8a118c2310b8a1fd421041298252197a118c7f5050a13b426642118fea13b4039886a82a31fd40208150801f171414281f711fe003a0f7c43f0969003e0f786d90fea137c14284f507a6003a0f7c7f508310696022806100dd06761b584030845064e3c6808509ea1e1a0b3c70f07261c820a6c2a1030101be38c8773029a1cb40b3874f00de22a43c38193059208c40014193829a1cb40b3874f00de22a43c3828f0e321dcc0b483b706de0c3c0c986710c6e171c21a88ab0421059e220895f076214dc29982630b19053641b859b1152011c3c3406f80de1c64096c44d061201bc20a871880df01bc396877b0f0204b4338863701fe1dca037c12d0cea18b433585f10ce6190c32986710b1218dc37586a70d8e1dec3c0800106de1fac38c877308be1ecc2c5806f0f0e05342d48663049a05840b382ef065a06842d284a503120dac0ce8383062e07bc0d2419d8f0e1bac35386c70eba0b240498833074e0eec06e870480df1574037414d8f0222543a7412d8ef61e04123806f0f0e11843ae80010ee6103c469876907a6018438c83b7072a0bd40ce842f0c6a193c44a874f10b2093426a406f8eba110403741138a66093414c82e505da04b4089814c80df1a4c184806f03a612c2037c7f304a201bc22c42518fe60c9412d42478ef615743c085930f0d074e12383b883a3016c3104001800205960e88257088215ea000c001090605940b9c51712e10596192844102c900061b383250002110417f8165896205d209dc8670a1e1a32070c517118d0346074808a800305cc06880010efe0224209850701c2125c2208405027624dc1ea825104b2074c0b2858084a313ec09dc50708820c9409d417381a2125c192850708820ea449b813b861212c2072c91907fd00060b9893701a2141c12881d30eea000439c849703ea026c27680e10bee213c19182bb0b8e04ea000c173126e034424b850704a2074c04d84ed01c200042fb892d074e209403080e484a30c942cd4173888205cc47383250af505ce276850708820b5c1d68539099d0346192848501a21de42838173087224dc12881d30136010434744398a0e09440e9848501a21de421c87110c9624ea21cc50705171104184425188820944473824d11450946068850705ae0d9a068c4850a0e1104044843911ce0344128817305161f1406882510963009422c428b8a0e16dc47286850aaa19b4184871084a30224283844101a210e4473848b091a12141dc80c1048e094438881d305161daa068c3250112104c49b83770872239c242850706de05cc486840507aa0ea4212814f0c4a18c40e987d10aaa23a443f80d10cda1c4221cc0890826121428384410a6612640b287c90ff2095c0e987370e2205cc0fa8439126e17bc3b5443988821a4a145c16903ce1b8434e86bd05ae16dc39b88e50d021a142bc86530aaa0a2c08044138ec612143b0434d875a2332191c28510c90c4627084850b15089e3df8311044e12c421c430d88de16d2163c2b912110aae2a684f48163104c1a6404189da242c1b782ab06461974259830f008214dc46e80b1061a0f64305867d0fea219c023857e81631974276890b087602c4020853705560b1c1d684d500c2011c12d42c789da242c058865d09660c3c1558323099610ec06083b904a2000a058c4ed12161974020853711ba0aac19184b3061e132c16380a90b2213a418681fd0cd5010625984ed0cba242c21d82ab016215fc4ad804089671974276890b08760114295830d016215fc42084b30cba13b4485843b05560c8c058857f0f820a5c46e45f3887e060c21c42ab819213b41d183b1121504d60c187a711e2048409a800b0a762012058c0b1040e0aaa058c65d09da11242fa830f0be60c3405883ad0f6e035a2fac4ed008a0c342f9c3d9050a07dc1b783b1017217cc163809b0cc212ca2f9c65d09da10cc3e280d7061d)) (q (ReplayFast.packedGroup 6 0x24aa017c187008a0044039875b07520ddc0a7809b05ce100c20381ed0c3224040178555048a156439e81df00f500d609e817c803b0a64053850280231d7c008870f003a02ac3b180b70ece149401a874303ce1d84000845f035a129c390865705421554026818104ee179442186f8809b02dc3b3876101561d8c3af80110e1e00d43a1801d000206b4390845f03ce129c32b85550a4a013439982a90cda20dc37c404d875a203201ac01d016e1d9c29280350ad202c420e4035803a02dc3b38525015600d413b84ff11d6060201ac75f01561d8c008801d016e1d9c01a8721009a1c3a01ac1a7022600d205bc0ab0ec61d7c23780110e1e000405b83390e8502de05b8721015600043b0836f0ec61d7c237801d09da00443878699119a0e9c06a875100e61adc04986710ce619d431b85890ca618b41dd85a90b4a1be40c480dc81ab007405b834d0e4102de05587610ec61d7c23780110e1e0c1c07f40ab80221c3c05b87210ebe22a43b3801d02d202ac21980d4816f22a40238766809b1d840b4865901fd007603780110e1e1d7c07c801d0ece059c39081370e8602dc31c804c82cf03e400e8767008e1d8a09bc0590ea203e419e8762816f1d0c3af80110e1e1a6439982d9099602da07cc0590ea2128409b80f90a72255207cc75f026e1d9c23780110e1e059c39088ef01f1059e02c8751049a187209dc48b01bd04de09b853300b225543a84137826e1ccc037894300221c3c3a181e70ebe04ec4a28720827701642808750826f0044037870f0e86132c15a80590ea204dc33686f9106e059a09bc5eb0bce174c3e88198818f1f4c0b2405980220e0c27d404d86661be2008c04d0022110c45483b112020e8c20f839f026e065420b836505290136008850705fd0046008807300990046063801100b21c82008c04d07a600441d688d90ece023434c892d04ce1ccc12a8743047e181403785c70a5619c43b1836f0275013622182570ea2256c127872104ae1d4402688a9089214dc29587670e8601bc14782810cee155449786f9110e1f0c16c404d84ae1d4402680110ecd013612b8751088601343a182550fe5013612b8751049e1c84221804d0cee155406086f90f8a0d74399424f84ae1d4402cc24f00b1095e12b89210df1095e17683a9089a0b043b3825704aa126212bc2c10ece026c3af874304ae18643eb85cd0aaa189c2698743003a1a6417f8901076609140a2873305b2077c21582b300a9095e3a182c10ece007404d875f030e1a641c684c3097e0bfc480824504ae051416c85eb0c5219fc21588c10a210b06226809b05820e3426184c71202095405c828f0e850b0630c86130b9a19c402684d10e860a04147806f10ca118c399404d8ebe1d8c23788d109f201bc0268742807b0b0401e42ed8fd61c820a0c0cf063605020dec1a1033e007a0ccc1990cbd044e29989310226208c0de83fa85cb016c1cb42df87f211f4180835085a3100420288910ec906de47081b6859f0b3c16842dd911602c205ec00101790646067801e80d30f241e3819107b601a2164c58f00c90ace146849c856304a4032423180f60192007c00f0461007e007801f0cb5052e007801f02950406007801f020102de007801f016d0aae007834484c7003c00f82f884b3007c1a04241803e003c120423f803e003c11f4029803e003c01440cd803e003c0664257803e003c29841c5801e007c23c41c3803e21b20dfc00f003e0e420d8c01f001e1ff20d2c01f001e06c2075c00f003e03aa049c00f003e024a0c9c01f001e15920c8c01f0ae9004e00f800f0025060e00f800f032105ce00f892682db007c4b14151801e25da02ac01f00a9053600f800f124904f600f8548800f007c003412d803e1512094c01f0a79037e00f800f0f1d021e00f800f0add01ee007801f0ad501b6007854a80d7003c2b3403f801e00fa034c00f0ac5019e007854280cb003c2af404f803e003c3d84037808213c201ac045053214a40a64023816a04a200fc01f0d81008611e80c90241007e4af801f0042022435c4021803e14cc35a85250d8e22a401084e3080a0ec422088a30046166c35781270d6624b43e5845902e9008e00f85250d8e101427185330d6a00841998837006a1aca00fc3b10d8a00dc35f852b0a6e011c36386b50d5e013c35c801f00c21ab200fc52b0d8e14dc35a86bb008e1abc011801f00f605442d6404f89b21aec011801f00420f642028281024e19c435985af125a01ec3564037894200dc356844311460e8c12a870b0a7207340b94037894200dc0b286b4806f1aec362846f0942008c00f82d70a72011435c88fd0ce216bc44b4035824e1aba00ec76311521d92007c00f0d961b94480801d001e1b2c372806b00d2093c12a82450d9a1b5436882b503ea132c16e85eb0ba610a200ec00f0d961b9422186eb010e00d43748525003a223436486cd12b600da01ac04f0daa021c26e83d900ca1b9400786cb049e1b341f5803480cb1b9400789010d95016622187f2809f1bac372800f0ff61b2a026c255095d012e270851280730a64409403780ce01a436c837707aa0ea42d54035851e2472007c6e5006e00e4025804d009e00d434d800f02ba00dc0278039009a00d4025879d00d601b402c85ad0b5e18d432885a90dd222a4371800108be12a2007c6e5001e) (q (ReplayFast.packedGroup 6 0x19f434285db0aaa05d405181e28377199419f8363049e2414182810b0375050e1208011000203a434f804a827f02242df80c680d301a405840d7828604fc11840698272060420280f501aa1384234846702120abc034867d07fe11c425f84c1091e1244228844f047201ae1368275055607a2034c139030203d41578405036e0354270846908ba176c2ff806908a6096c24080c700d60f14074820304da09e4044805b048d01ae1e983bf0a0609dc13840698272060407a82af080a042406a846708d2014c2b685ff036e1384090845d08b6035c0d081a307a60f6c034850300ce03bc13480df00d60d4c004825505bd014e2ff85db080a1384247849108a2113c12b83db00ce037c0778053098e09d212dc4c7078209d206bc45b0786068c1be80d684af13842478491089e0f1c07780ed046108e62f085b9019e014c03381e981de037a0f1c88900dd06c62ff85db019e03b40f1406b830203d415784e108d2119c22f8109011207dc0d883db00d6170411c85c50bb6186c13681a108a207a423885870d0908e60c080f509c217a433e83370442212403741b183ee0abc27081b10cfa0ffc23884bf08a2113c1368561078506c60fb85db0bfe09b4428804f03460df40d84139836e048400bc4930a4e147c09c8527002e1a5c3f8420384060132090c0d50182117c02c40bf8c222282051c239017e048405141d78d22075c28a40ff89ce03fa12ac3bd064d00461e7801084a30f2c008424f879a0042126c3f1002109161fb801084830fcc008423f87ea004211dc411002108ae2068010834f139c0d3414b886e052a092c4dd0249089e0cc88b4832b13740ca40a786ee029a111c4650f1508860cc866e81ff0ddc07f4015802a098a00dc4450035085600a82408423132c34a41fb892a10f20edc24903b505ee1fc817a83db0f4400841df84f222ca000c00105a1074e000825c815f000405741bd8002211a007c001001d06e6000889881b3000406c41b78002242a0ccc001105505f6000885e82eb000442e400d80020032041c0010105043e000825e821b000438a410980021a8207ac0010e9503560008776818f000439d40c180021df205bc0010f0502c6000875881130004394406f80021c0202cc0010edd014e27183c8809b0004350877701e203b40be40478162043a000c0c70001011602980f2800301bc000804d12a9000603780450e8201640004045811201bc0228011008e00061a78000808f03d408482a909d60304023805907b21d5c38f810d0e19022606a806f8882011c07a808904a201ba044c06f01820a2a037c0f5008e0304084806f0996139433d83b10dea0e8c1cf86a90c0202d42008175011202da0bac37f024e180a07ac17501820ccc3e284b081af06c403440c188760304295895b087603044708045115205d41da81988183011c060800300de22a40008059008e132c08480d70e3e1d0405282af066617a43ee40d780de132c08480c10876074c012895b075a089c3f940c180de030426580f50211030603788a90002016426f804701ae1c7c3a080a5055e17a433e87dd066e1a8c20089af076a030206bc7c500de22a406b8000835b0114008406980d20f5c1e341a788ae06f422a41998002016441a8342808f20dc2cd88a9008e0002026c3250099065620281b9127902ee2bb80ba82eb110407a8174831304fc15c82da830301bc3c2417d863e0c6415841778912248a082c2eb084a0194082828d0415059e03385a081f301f407c40fd81fa0c820b2c1fb025902c62b980b0821f14a42b9810e82a714bc2fc80b109360b2a087c521059a206400540cb846a14543f082e30196043a09ec235045504de1f480868227054c0ff82208187149c06180b109461ea4167401180221d92084c0c702120c9422088a304b6044c45480470e79044e19280c702121104451859b04b5042608480d50e7d0426084873911521cf402c80d70e610426283844309420c2439880590e7a042449c872e8213141c25083250212166c38d4109864a1bcc16b844309420c24398867b036903fe18c83dd078503f609685fa8147028c31040f980f2088a06ec169042903060fa82b50d51016602c80c101ab257c1d8839f0a36145a060c059064a0094220895f076214ac20f40a985ba018606483a480b301640308383087605d2039c7d108e1018627680b680b303d42208059070605d202cc073040e01bc2768383042217a433e80a9080a018402c40a9876201bc32f80b709ae0c9428e407380c211340398255114501ce0088921089a01bc1f284ed01522234039853881531014378871b0e3a04244504073870602a2017c31f0632067c158400180020c94381400181aa0004060802f015201cc39540d58fa6030600080b782ca0d9a053c67d0bfe19fc30983e1071a03f41e2402f814e00bc38b40ab834a0192053c0a709a21f1405b402f814e10ec01787030ee200043c380ab0e7a250411d874d0c721caa055c21f015602de053843b005e0eb40db40ab867a029e00080a7088605da053c4b1005f0304199873d106e00ba03dc4e50d5101ce3a680010f0e244c3ad402f80021a243c34001805e20dc4af852d0a562484000402f92be14ac2cd895f0a5a0d24381874d0a561dfc220872b009a00bc0ba404d8a5610743fb84590a36201401240018002) (ReplayFast.packedGroup 6 0x406a804d034200bc02a848701be005403383d7067500ce2128423033a0db406b4027830200241c180f501120164272800d080a01e433f86850b8e155430d8337021a01bc019802680f31f8c110400d875609040064027880a03d4157808904f2138c0be8221018e009c072867f0cfa1a1409385d30362155403c80a1062a02ea013c0f5027e031c0fe85c2802304540858011073500260048026801b00341cb402781ee009c3df40f780b604bc1fd87e3026500460088665049d003607b800d072904ce10d817103a500260bd8008825f0eac172412185ea10ba050c0f9014103ce20380de805f139c000810908aa00bc22b40eb818e141c0be81bd0355038e020818100b20354479864880eb0f7c0974031891a04ea012c031089618bc0e0819a8037006c22581f1004a12da00dc495003500961b8801a80330eac00c87a1118e0094185834706be01d2068c22510fa08b205fc15302f902ae45080f481470f0c18d84248003000402c408b836a090c0374073909205f2034c0bf07150126122823f0091019607a808909c20424288880100d2124406b88fb00c901b6194817c80d3138416381a50a21018e2e3817d0b460e1c286816c80770e0c0dd400580de0e9405a80e28003000406a81390302138409081b708d2119c084845d014600142008405081610240318089037e022c2e380730156037c0d0803b0b46080c0be403b86f60de401d803f00da17f42ca833101e601a4323403b86f20dec141803b04da058c2ef80070c8617f419840ab8b8e054403380eb0076058c0b940738b8e138424885090b461b0c1bd80728117022406a84e10212177432080d104da022c14180aa81a3022406a81090342068c06f817302a2019c04e82830f4a062a045c27508b603a418981ec80e7042406f800f00ce058c01d40638262014e0c084050802050c00fc3a5004e20c4422824f03a6091411f800900c60122002c45d01aa119c23481b7024204e400080a3000a007c044813101ea0e0c0c0804509c2042422e8107037201bc02980c9074a04740c2822f00e60f4c28182770426222404585e901d21a1a039c4e1114218a431386250c26176c3e882f708e212fc228838d04ea0234068405387aa2284313862500a601ca08ec23b0456002a08dc37707aa11cc45040b3830a08a405941078a2a075c06280b385aa0e92022c2a7055e0f8c28a80f5046a010c3f0401f800a060409980450922123c241846908ce117c084845d003e02cc0f4853503de04340b4803b00ce037c08d81fb058a08cc00540b38922123c27081090b86172c2ec862d04da09d413b8279050603d4033853501be141408e83d302ce109a022c133000a0604270846908ce042400f815f020e12fc1bd8379016614640b1867f0cfa171c2ed856d007609d401f806d0bfa16540228330820f0604270810700e6170c101c1e9065207ae037885b03bf0084086415f865201bc17380730c1d007e27084690212117415e82bf037e0ddc1ea832900de057c173801f0c89057e1ea837701d6187c0674133830211a4084845103be057c099845d037f0abc07a8535032313fc27e823f0539057e0c081df055e03d413081a30342001425f80af06520abc07a821f08d2117c084845d00de083c2e481bf0aa20f540a881910b4e16f40af810c83bf068c228800503021384234846708ba02cc25f81df04ee09e407a8535015e14141e981bf0652227c03741df8302077c0f480af11a907a607a81b50c3601bc121810c83bf01cc2e141bf8b96154c4348129865201ba057c15d02d202bc08640eb813a184c2e3838f085a00ea059c3830212041c28c816d0cfe019430985c707ce00ec2168169037e043412181b8800b0604270846908ce042422e817d018e0aec0758089000a02cc22881070a3205b433f80650b8e0a8a059c0050112031c15d84e1021202cc09485190906123c24881ef021a05a40ef82830f8e00ea0efc06700ca037c0b685a3099217742eb87ff04e904a633f867d0d86176c223812904da0a0c03240b3818e0aec07a81df0441001604480c70576138408480050346058c240837703d207ac0f780f5044209e4059867e83df14d40f741eb818e04340bc85d50fbd07a6241853b0a32046c33f867d0b8e176c01d82c904e903ae06384e108d2119c22e80eb03460aec098865f01ea19f434185db0c5a09b413b850307a622840f1c32500dd03ae06382bb08ba078c247849108a21204084837b06f205b40968065026203ac07a827d044d078e1c184e10212041c28c816d0d0604c4032862d01ea07740ddc3250371064629a81eb047e13f2099c4e106ee0f542d181070c3e0af415f8191078502661f38098814707dc04481bd0982060409980f503761a0c342862d0aaa050c051818101ea01bc45083d30a0609dc44441bb8d46050e2008060826707dc04481318a6a1eea000c121036e0004087c54f016101a62f18274800306dc05881390242117403481810482140c06a84e10002045407b800d072a043c12781310749043e13b80f5030210041b0823b0a76002c1d7839d00de043c44d8220821f06142f9822f00b6043a07bc25102660042006c665122203dc1274001830203d415782410a0609dc06a839b072e06ec00880e900020ebc0064001848200440748001055e13840a1804b018e)))) (q (q (ReplayFast.packedGroup 6 0x22402c800b10de03540fb80b905360714111400b816200ec002836f016e0f940448059002606b40008285031a13dc03786710016171c311810c8027001405b80890026043400a817d018e07d400480168017002c00d4017800a0dbc05b83e500b2000406a80e304461bbc1bd8182802b08f409a4013800a0dbc05b83e500b205a400980c7006e19c42e3832501ba01ba009c00506de060416b80b707ca016408484a1000200dc338866b0cea18dc30985c70fa218b421a82fb05fa004c03681ea80270dbc1f28013041a0e24377401386de131c013886911be167c303811f010900361b7820b103a13da005c1f104a60092004c36f05260fbc04e80b8800b0024002800b005e05f448f805b00160024017817d03020114009800d001601640048005005e05f401c815d0302000405e855708e1004e005802f028605f2004c005008e002c029800b002602c4044805900120434017818102d2003426084bd017a000406a86d30aae18cc31d88c70c7a1734200845704120984238401380160224004810d00b20004430400d8016001405f8023000a002c05f832900de0164002810f00160224004810d02d213041fe80148017002c017800d01aa0164004800b003a06042028013018203ec17a80188027002c2a78004801700bc06a800100b202c4004810d0016031c084818109c2004c06080bd002e06f415d85b112fa240c1b5836d0cfe19f42ab86c3088e058407e401789c202c40058377080a03aa009c4e101620024086800b018e042400a83d506ee10140de80eb0b46165c248848f0c3e03fc067804f07860f1418f80f101de003c009817902b5002e00b800b0047001401c8009022e04c2005c0170186002a00ec005008e002a00bc005008e016400480050302002c14c803902ba02f400080d50aae230c15380cb002e04f2005c00300130024002802f004205f2004c009087e00140f8853509760a7400e853b097220141b8800a803b04ac17483a4802b001429a819108fe156c0248852801300540048022802b00140118047018201640c080bd0162039c0dc806f01aa13840848021018e06f44be867f0cfa1a0c2d1856d0c5a0ddc3d980150342067c00e840107a6034c12c4023800a011c0c080050066001401080d50046022406381f5016201640c3818109c203040848325088a01bc04d804d0056100408e8893038e19fc03b85c70ba61b0c2868035042100ae0dc83a5016a05fc0f6831304d60c4401586410b12036a026c37707aa25ea019c0210331008e0028021001a031c0c0840500461efa017c0470009007e16280d0802f07540384015800a00741d28245047e21140ed4009800a05ec02f4005800a00240dd4005800a02a4002801701aa00040638005035a002405883d500b20ddc07a8109018206f4154801f021a193430a801504f60aac01780330c5618943188653032615542438100805f100c079401583ce0aa406a84e704e6160c2f481a3033e0054343401f818e03d415481bd035a139c1ea837702120c940378145003e01a40a088a101460bf4313831d0bb617fc2b6804f009a01aa00fc401074a1c2c0e68523100a0b4a002c009000a00bc0dc83290012007c058402f801202c400283d506ee060420280d509c203d400f802f00a202240a7805380da01ba028c181080a0024025810700dd012e05883d501ea046c055808d0c4e17fc0b780e9048d00be00480b1003e0f541bb8181080a03d40178089029e04a2017c00901620f541bb8181080a138402c80f5005e128410386a30cfe19f434180a70c26168c2ff862d12360e341e180ab00f1007e1bb8181080a12040634005801202c401d80d5001202c407a8053097e007c002808903020abc0458002800b022405884c7097e0604270805901ea19ec002804b0cfe1a0c34285c70c5a15540d781e30b8e03d408481450156018c0824005818e19ec25f80f508020c940588005074a161405a85cf10e5007e00480b100a612fc02c802f0002060407a8051003e1a8c33f86830c6e18b4192806f01560e14217401f8802007a029c02f0302014c0cc805180c20144115823b0d2e14ec3de405380a6060407a80650112044433e86a280cb00bc004800101aa014c0c084e100b202c407a810909421a8c33f867d0d021a0c34286130b4615b43168555123606f40ee806100a20c9408e80b300de03240e38617021a22240f082650386123c22b40538302100402980610331014e02c80d5001202c40c080f500a6022403282af0656170c0f440658112060427080f50cf6031c0fa86010b3217a433e860f0b8606bc48d806480fb10ac0b38469036610c203cc42300fa0c740f9809f0afa1822028c06104660472017c18101aa02f40008009018203d402c802f0cfe19f434086830c6e194c31684e10ada115422b80b1085e10c40f28177094a0bec0aa8355064a01dc0dc800f042a102c0ee402f81aa060405e80f5005e050c1a5402f82fa19ec461402d86ee0bf4016402783f20592004c0270152002404480f5005e17a413c80c70552221c0f1402f804e02a4017404d80a212240d3402f8012009c044805903ee03d413c85c50412058c0b5861b021a013401780c0809b22fc2498516805f176c0048027011203d413c81ad09d607dc06382a904da05d402c801581da03c4077856d0212) (ReplayFast.packedGroup 5 0x2600d87e30012004407a80c7001a06b414b806e8023054c006c01b0302002403780110302003406382bb037a006c06383ab006a01ec1e987f5006d003600680210065003600d8181001201bc006801181ea00043cd400d8036060400a817d0019002600d8009000206b402c88fd0ce218dc09080248013006c008801702fa031c0c080f5008216d4004866a802f010c008c153008a005c0088028808b006c039800d0301006600d827f055a03bc00e40038032000a021c107000500d617280028067074400140318086000a014c6210005009e10c8002804b1e840014021846a000a00bc0ad0005004e12480028023092c001400d800607c421f81030082017c0018373060212dc2418195049a0172002c003046e016c43a821702e2001400880168017124c23a4009875e004a003c1a30259000e00d8003035a0f6402c8009006e19c431b8001085e0bd400d808903ee0a141d5800c8007022402c801b0212060400180f510de002c060846f0caa00cc33886730cee04342e386530aaa062400384c102fa009c104824302d601bc44380970a160adc02a8158800f0164001800b001203d404480c10036060432a866b0fa2001a005c4a10006006c43780f50112016401085e90cfa002c260817d004a061c121800101aa01bc2778027031e05140478671012e072c31b814b0b79009607a80590036043402080308043029400d400b800603d40c080890012001e01a801b021207dc0528291055e1a8c2e885e906b60cd4014808301f20532001c0590006022400d80c1116e029432586710ba219f408686370042060400d846f02fa031c18180570015000e00081810112016400d810900120e0c06c81f7050a14fc0408671015e058c31b8025000610bc03f82f1002a001c1c0821d018d00f61b7804a80770dbc03a403986de01aa01bc36f006d00160028118806b0dbc163403386de0522018c36f028d00be1b784f280570dbc2ce402786de0dd2012c36f0b45008e1b782c2803b0dbc137401b800a02da00bc005054900361ca839907a6023400640138b9e1f4415d847705ed002e1b782bb042220040898136801300141b780b100b202dc00580c108de0f9427886710c26022400481ad05ce078a004c005016202dc0448181001203d425681e2801300141b7818100b202dc00580c108de02c41f284f10cd61f4433986530ce2184c31b80890212005c009817d018e07d4161800880270dbc00280b700b2022400580c108de02c41f284f10ce2073c0ef4009807a0024009806702960fb417e837b012a0e3a00bc16b0351004e1b780df00620d640ac400b800a0dbc05b80b107ca)) (q (ReplayFast.packedGroup 4 0x360d680058012000400d800502fa060405e819500360424000800b01aa002402c800502fa031c0c080bd12fa0aec33e87ad107e240c3fa82f3065e00bc1438289007e17f419083550cf1001606a81090012000400d8005030202f43f180b106ee0f7c39a866b080a064a002c0010036002406a800b030202f402c8005001a03d4157830d04fe072433584db09821f442ec8313003a0d2c074840103d9003605880090212002c06a801b0042007c11583a5018a01bc1cf83a700b2060405e80930b260f9445883b2800b006c06a800b001201640c080bd001a03d418686730ca61314002810c801b008400f822b118d002e06080098036042400680090162002c07a800107be0a7c33886130022016401686770aaa19d4316863701aa0ddc250832500de051404c88a1080601f2005c01b0002002c0638009016200341ef837700b2054c06a818102fa220401d8405032a19ac10081ff024a124424787d1063e008c0074011801206ea005c00b001a0024194806f0372050c01e400b80020034008800b0301004600d800901620ca40dc8197011a008400a8028801b006c00481ad001a03d405883e5006e0c9403781d90301003600d800d001202c41f281ad018e060401b86710cd6174c3e882e0801b00841948009002a007c11580310749) (q (ReplayFast.packedGroup 3 0xa003c00b0002006c006810901aa0024058805907be00dc33886370022031c00784c100560bec43d866b0bb21224243801301ea006409182a9010e03c400380388027003400d800b01aa0024058805907be00dc33886370b5205743098377064a01bc0dc841b0132023404880cd021a004c013401181520012007c00d00360354000800b001202c41ef80370ce218dc02c85a90076055c01582fb0cea18b424484870036003405883df037a0814194800f00de06e420385b28007002c00d800d00b2000c17a83d90055002600080110ce218dc2418059085e0bd4001c0050012038400140118016006c006840f00b1) (ReplayFast.packedGroup 1 0x36003400080d50212016400180b107be00dc003866b06ee064c06a801b0212002c00684070125000e00287f7093e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475342 : (runProg 6 (evenMask 217) (s2475342,get4 s2475342 0) p2475342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h48 h52 h58 h60 h64 h100 h107 h112 h113 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u99 := (R u115 (R u107 (R u100 Z1780 100) 107) 115)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have good : Claims4 f s2475342 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1232 57),Z2382,Z3677⟩,⟨(R u1 Z379 1),(R u29 Z1486 29),(R (R Z2802 u114 114) u117 117),Z3884⟩,⟨(R u6 Z647 6),(R u100 Z1730 100),(R (R Z3207 u122 122) u125 125),(R Z4029 u60 60)⟩,⟨(R u115 Z931 115),(R Z2086 u43 43),Z3425,Z4164⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1344 u28 28),(R u48 Z2448 48),Z3739⟩,⟨Z443,Z1526,Z2859,(R Z3933 u60 60)⟩,⟨(R u7 Z695 7),(R Z1874 u5 5),(R (R Z3260 u123 123) u125 125),Z4054⟩,⟨(R u29 Z1019 29),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3472,(R u29 Z1019 29)⟩⟩,⟨⟨(R u70 Z273 70),Z1408,(R u115 (R u100 Z2681 100) 115),Z3805⟩,⟨(R u107 Z504 107),Z1552,(R u57 Z2922 57),(R Z3973 u60 60)⟩,⟨(R u48 Z752 48),(R u70 Z1940 70),Z3319,Z4091⟩,⟨(R u70 Z1102 70),Z2294,Z3550,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z312 71),(R u29 Z1430 29),Z2755,Z3841⟩,⟨Z561,Z1623,(R u57 Z3116 57),(R Z4005 u117 117)⟩,⟨Z849,(R u71 Z1999 71),Z3373,(R Z4135 u117 117)⟩,⟨Z1174,Z2336,Z3595,Z1174⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1291 u28 28) u58 58),(R u48 Z2390 48),Z3696⟩,⟨(R u65 Z405 65),(R u29 Z1491 29),Z2810,Z3905⟩,⟨(R u70 Z664 70),(R u100 (R Z1846 u99 99) 100),Z3228,Z4033⟩,⟨Z963,Z2126,Z3434,Z963⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1365,(R (R u48 Z2460 48) u64 64),Z3760⟩,⟨Z457,(R u29 Z1535 29),(R Z2882 u52 52),Z3938⟩,⟨(R u7 Z704 7),Z1905,Z3294,(R Z4060 u60 60)⟩,⟨(R u6 Z1060 6),(R u48 Z2236 48),Z3501,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1412,Z2691,Z3816⟩,⟨(R u107 Z516 107),Z1567,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3979⟩,⟨Z771,(R u70 Z1947 70),Z3325,Z4098⟩,⟨(R u7 Z1113 7),Z2302,Z3568,(R u7 Z1113 7)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u29 Z1436 29),Z2760,Z3868⟩,⟨Z580,Z1637,(R u57 (R u29 Z3123 29) 57),Z4011⟩,⟨Z860,(R u48 Z2013 48),Z3380,Z4139⟩,⟨Z1186,(R u48 Z2343 48),Z3615,Z1186⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1295 u28 28) u58 58),(R u107 Z2421 107),Z3708⟩,⟨Z425,Z1499,Z2821,Z3913⟩,⟨(R u70 Z673 70),(R u100 (R Z1850 u99 99) 100),(R Z3233 u64 64),(R Z4043 u117 117)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z2143 u58 58),Z3443,(R (R Z977 u28 28) u52 52)⟩⟩,⟨⟨(R u100 Z187 100),(R Z1373 u123 123),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3764⟩,⟨Z468,Z1539,Z2893,Z3948⟩,⟨(R u71 Z723 71),(R u6 Z1915 6),Z3301,Z4066⟩,⟨(R u6 Z1073 6),(R u107 (R u100 Z2257 100) 107),Z3512,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 Z295 7),Z1417,Z2704,Z3828⟩,⟨Z528,Z1579,(R (R Z3100 u122 122) u123 123),Z3985⟩,⟨(R Z790 u112 112),Z1952,Z3335,Z4114⟩,⟨(R u7 Z1129 7),(R (R Z2328 u105 105) u125 125),Z3574,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u29 Z1452 29),Z2765,Z3876⟩,⟨(R u29 Z599 29),(R u1 Z1649 1),(R (R Z3179 u58 58) u64 64),Z4016⟩,⟨Z882,(R u100 Z2043 100),Z3386,(R Z4151 u114 114)⟩,⟨Z1207,Z2360,Z3620,Z1207⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1319 u89 89) u122 122),(R u48 Z2436 48),Z3715⟩,⟨Z434,Z1520,Z2840,Z3921⟩,⟨(R u70 Z679 70),Z1860,Z3237,Z4047⟩,⟨Z1002,(R (R Z2167 u105 105) u122 122),Z3456,Z1002⟩⟩,⟨⟨(R u6 Z257 6),Z1404,(R (R u115 (R Z2645 u99 99) 115) u123 123),Z3780⟩,⟨Z480,Z1544,Z2910,Z3961⟩,⟨(R u71 Z732 71),(R u6 Z1925 6),(R Z3314 u112 112),Z4073⟩,⟨(R u70 Z1095 70),Z2265,Z3531,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z301 71),Z1421,(R Z2725 u49 49),Z3833⟩,⟨(R Z550 u28 28),(R (R Z1609 u28 28) u64 64),(R u57 Z3106 57),Z3993⟩,⟨(R u1 Z804 1),(R u7 Z1968 7),Z3351,(R Z4120 u60 60)⟩,⟨Z1163,(R u48 Z2332 48),Z3589,Z1163⟩⟩,⟨⟨(R u1 Z370 1),(R u29 Z1482 29),Z2771,Z3880⟩,⟨Z633,Z1699,(R (R Z3184 u58 58) u64 64),Z4023⟩,⟨Z900,(R u57 Z2072 57),Z3415,(R Z4160 u117 117)⟩,⟨(R u57 Z1225 57),Z2372,Z3663,(R u57 Z1225 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 (R u29 Z1234 29) 57),(R u48 Z2384 48),Z3689⟩,⟨(R u1 Z386 1),(R u29 Z1487 29),Z2806,Z3885⟩,⟨(R u6 Z648 6),(R (R Z1744 u97 97) u114 114),(R (R Z3209 u122 122) u125 125),Z4030⟩,⟨(R u115 Z933 115),Z2117,Z3427,(R Z4165 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1345 u28 28),(R (R u48 Z2456 48) u64 64),Z3756⟩,⟨Z450,(R Z1528 u93 93),Z2869,(R Z3934 u60 60)⟩,⟨(R u7 Z697 7),Z1880,(R (R Z3263 u123 123) u125 125),(R Z4056 u114 114)⟩,⟨(R u29 Z1022 29),(R (R u107 (R (R Z2220 u99 99) u105 105) 107) u123 123),Z3483,(R u29 Z1022 29)⟩⟩,⟨⟨(R u70 Z277 70),Z1409,(R u115 Z2682 115),Z3806⟩,⟨(R u107 Z507 107),Z1553,(R u57 Z2924 57),(R Z3974 u60 60)⟩,⟨(R u48 Z755 48),(R u70 Z1941 70),Z3320,Z4093⟩,⟨(R u70 Z1103 70),Z2297,Z3563,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z313 71),(R u29 Z1431 29),Z2757,Z3854⟩,⟨Z577,Z1634,(R u57 Z3117 57),Z4007⟩,⟨Z854,(R u71 Z2000 71),Z3375,Z4136⟩,⟨Z1176,(R u48 Z2340 48),Z3596,Z1176⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1292 u28 28) u58 58),(R u48 Z2392 48),Z3701⟩,⟨(R (R Z417 u89 89) u105 105),Z1492,Z2814,Z3907⟩,⟨(R u70 Z667 70),(R u100 (R Z1847 u99 99) 100),Z3229,Z4035⟩,⟨(R (R Z973 u28 28) u52 52),(R Z2138 u58 58),Z3437,(R (R Z973 u28 28) u52 52)⟩⟩,⟨⟨Z141,(R (R Z1370 u89 89) u123 123),(R (R u48 Z2461 48) u64 64),Z3761⟩,⟨Z460,(R u29 Z1536 29),(R Z2883 u64 64),Z3943⟩,⟨(R u71 Z717 71),(R u6 Z1909 6),Z3295,Z4061⟩,⟨(R u6 Z1063 6),(R u107 (R u100 Z2251 100) 107),Z3505,(R u6 Z1063 6)⟩⟩,⟨⟨(R u7 Z285 7),Z1413,(R u100 Z2692 100),Z3823⟩,⟨(R u107 Z519 107),Z1569,(R u57 Z3012 57),Z3981⟩,⟨Z777,(R u70 Z1949 70),Z3327,(R Z4099 u60 60)⟩,⟨(R u7 Z1118 7),(R (R Z2323 u105 105) u125 125),Z3569,(R u7 Z1118 7)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u29 Z1445 29),Z2761,Z3873⟩,⟨(R u29 Z583 29),Z1638,(R u57 (R u29 Z3124 29) 57),Z4013⟩,⟨Z863,(R u48 Z2019 48),Z3382,(R (R Z4148 u114 114) u117 117)⟩,⟨Z1187,(R u48 Z2345 48),Z3616,Z1187⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1307,(R u107 Z2425 107),Z3710⟩,⟨Z428,Z1500,(R u115 Z2837 115),Z3914⟩,⟨(R u70 Z674 70),Z1852,(R Z3234 u64 64),Z4044⟩,⟨Z979,Z2161,Z3445,Z979⟩⟩,⟨⟨Z188,(R (R Z1374 u89 89) u123 123),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3775⟩,⟨Z469,Z1540,Z2906,Z3949⟩,⟨(R u71 Z727 71),(R u6 Z1920 6),Z3303,Z4068⟩,⟨(R u6 Z1074 6),(R u107 (R u100 Z2258 100) 107),Z3517,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 Z296 7),Z1418,Z2710,Z3829⟩,⟨Z538,(R Z1581 u93 93),(R (R Z3101 u122 122) u123 123),Z3986⟩,⟨(R u1 Z795 1),Z1958,Z3337,(R Z4116 u114 114)⟩,⟨(R u7 Z1130 7),Z2329,Z3575,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u29 Z1453 29),Z2766,Z3877⟩,⟨(R Z602 u5 5),(R u1 Z1658 1),(R (R Z3180 u58 58) u64 64),Z4017⟩,⟨(R (R Z894 u81 81) u114 114),(R u100 Z2049 100),Z3388,(R Z4152 u114 114)⟩,⟨Z1212,Z2361,Z3632,Z1212⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1320 u89 89) u122 122),(R u48 Z2437 48),Z3733⟩,⟨Z437,Z1522,Z2841,(R Z3925 u114 114)⟩,⟨Z686,Z1864,Z3245,Z4048⟩,⟨Z1003,(R (R Z2168 u105 105) u122 122),Z3469,Z1003⟩⟩,⟨⟨(R u6 Z261 6),Z1405,(R u115 Z2678 115),Z3783⟩,⟨(R Z496 u43 43),(R u29 Z1547 29),Z2911,(R Z3965 u114 114)⟩,⟨Z739,Z1926,(R Z3316 u112 112),(R Z4074 u60 60)⟩,⟨(R u70 Z1097 70),(R u100 Z2269 100),Z3545,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z308 71),Z1422,(R Z2726 u49 49),Z3835⟩,⟨(R Z551 u28 28),(R (R Z1610 u28 28) u64 64),(R u57 Z3110 57),Z3994⟩,⟨(R Z814 u49 49),(R u7 Z1978 7),Z3352,Z4121⟩,⟨Z1168,(R u48 Z2333 48),Z3591,Z1168⟩⟩,⟨⟨(R u1 Z373 1),(R u29 Z1483 29),Z2776,Z3881⟩,⟨(R u6 Z635 6),Z1701,Z3198,(R Z4025 u114 114)⟩,⟨Z903,(R u57 Z2074 57),Z3417,(R Z4161 u117 117)⟩,⟨(R u57 Z1226 57),Z2374,Z3665,(R u57 Z1226 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u29 Z1235 29) 57),(R u48 Z2385 48),Z3690⟩,⟨(R u65 Z396 65),(R u29 Z1488 29),Z2808,Z3886⟩,⟨(R u6 Z651 6),(R u100 Z1836 100),(R Z3210 u122 122),Z4031⟩,⟨(R u115 Z942 115),Z2122,Z3432,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1348,(R (R u48 Z2458 48) u64 64),Z3758⟩,⟨Z451,(R Z1531 u93 93),(R (R Z2880 u52 52) u64 64),Z3935⟩,⟨(R u7 Z700 7),(R (R (R Z1901 u69 69) u97 97) u117 117),Z3291,(R Z4058 u117 117)⟩,⟨(R Z1027 u5 5),(R (R u107 (R (R Z2222 u99 99) u105 105) 107) u123 123),Z3491,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z278 70),Z1410,(R u115 (R u100 Z2683 100) 115),Z3808⟩,⟨(R u107 Z510 107),Z1565,(R u57 Z2925 57),Z3975⟩,⟨(R u48 Z758 48),(R u70 Z1944 70),Z3321,(R Z4095 u114 114)⟩,⟨Z1105,Z2299,Z3564,Z1105⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u29 Z1433 29),Z2758,Z3861⟩,⟨Z578,Z1635,(R u57 (R u29 Z3118 29) 57),(R Z4009 u60 60)⟩,⟨Z856,(R u71 Z2004 71),Z3376,(R Z4137 u60 60)⟩,⟨Z1178,(R u48 Z2341 48),Z3613,Z1178⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1293 u28 28) u58 58),(R u107 Z2419 107),Z3706⟩,⟨Z421,Z1493,Z2815,Z3908⟩,⟨(R u70 Z668 70),(R u100 (R Z1848 u99 99) 100),Z3231,Z4037⟩,⟨(R (R Z975 u28 28) u52 52),(R Z2140 u58 58),Z3439,(R (R Z975 u28 28) u52 52)⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z1371 u89 89) u123 123),Z2560,Z3762⟩,⟨Z463,(R u29 Z1537 29),(R (R Z2884 u52 52) u64 64),Z3945⟩,⟨(R u71 Z720 71),(R u6 Z1912 6),Z3297,Z4062⟩,⟨(R u6 Z1067 6),(R u107 Z2252 107),Z3509,(R u6 Z1067 6)⟩⟩,⟨⟨(R u7 Z286 7),Z1414,(R u100 Z2693 100),Z3826⟩,⟨Z521,Z1570,Z3096,Z3983⟩,⟨(R Z787 u112 112),(R u70 Z1950 70),Z3331,Z4100⟩,⟨(R u7 Z1120 7),(R (R Z2325 u105 105) u125 125),Z3570,(R u7 Z1120 7)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u29 Z1450 29),Z2762,Z3874⟩,⟨(R u29 Z590 29),Z1639,Z3158,Z4014⟩,⟨Z866,(R u48 Z2025 48),Z3384,(R Z4149 u114 114)⟩,⟨Z1194,Z2346,Z3617,Z1194⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z1317 u89 89) u122 122),(R u107 Z2427 107),Z3712⟩,⟨Z431,Z1518,(R u115 Z2838 115),Z3917⟩,⟨(R u70 Z676 70),Z1853,(R Z3235 u64 64),(R Z4045 u60 60)⟩,⟨Z985,(R (R Z2164 u105 105) u122 122),Z3446,Z985⟩⟩,⟨⟨(R u6 Z255 6),Z1402,(R (R Z2566 u49 49) u58 58),Z3776⟩,⟨Z474,Z1541,Z2907,Z3953⟩,⟨(R u71 Z729 71),(R u6 Z1921 6),Z3305,(R Z4070 u114 114)⟩,⟨Z1079,(R u107 Z2259 107),Z3519,Z1079⟩⟩,⟨⟨(R u7 Z297 7),Z1419,(R Z2721 u49 49),Z3830⟩,⟨Z540,(R Z1584 u93 93),(R (R Z3102 u122 122) u123 123),Z3989⟩,⟨(R u1 Z798 1),(R u7 Z1962 7),Z3339,(R Z4118 u117 117)⟩,⟨(R u71 Z1142 71),(R u48 Z2330 48),Z3577,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u29 Z1454 29),Z2768,Z3878⟩,⟨Z619,Z1693,(R (R Z3181 u58 58) u64 64),Z4019⟩,⟨(R (R Z896 u81 81) u114 114),(R Z2061 u112 112),Z3412,(R Z4158 u117 117)⟩,⟨(R u57 Z1220 57),Z2363,Z3641,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1321 u122 122),(R u48 Z2439 48),Z3735⟩,⟨Z440,Z1523,(R u115 Z2849 115),(R Z3929 u117 117)⟩,⟨(R u7 Z688 7),Z1866,(R (R Z3258 u123 123) u125 125),Z4050⟩,⟨(R u29 Z1009 29),(R u107 Z2203 107),Z3470,(R u29 Z1009 29)⟩⟩,⟨⟨(R u6 Z262 6),Z1406,(R u115 (R u100 Z2679 100) 115),Z3801⟩,⟨(R Z500 u43 43),(R u29 Z1549 29),(R u57 Z2919 57),(R Z3969 u117 117)⟩,⟨(R u48 Z746 48),(R u70 Z1935 70),Z3317,Z4075⟩,⟨(R u70 Z1099 70),Z2276,Z3546,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z309 71),Z1426,Z2753,Z3837⟩,⟨(R Z552 u28 28),(R (R Z1612 u28 28) u64 64),(R u57 Z3111 57),Z3997⟩,⟨Z845,(R u71 Z1988 71),Z3353,Z4122⟩,⟨Z1170,Z2334,Z3593,Z1170⟩⟩,⟨⟨(R u1 Z376 1),(R u29 Z1484 29),Z2793,Z3882⟩,⟨(R u6 Z638 6),Z1710,(R (R Z3205 u122 122) u125 125),(R Z4027 u117 117)⟩,⟨(R Z921 u51 51),(R u57 Z2081 57),Z3420,(R Z4162 u60 60)⟩,⟨(R u57 (R u29 Z1229 29) 57),(R Z2377 u112 112),Z3670,(R u57 (R u29 Z1229 29) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1269,(R u48 Z2386 48),Z3691⟩,⟨(R u65 Z399 65),(R u29 Z1490 29),Z2809,Z3903⟩,⟨Z656,(R u100 Z1839 100),Z3211,Z4032⟩,⟨Z951,Z2124,Z3433,Z4167⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1356,(R (R u48 Z2459 48) u64 64),Z3759⟩,⟨Z453,Z1534,(R (R Z2881 u52 52) u64 64),Z3937⟩,⟨(R u7 Z701 7),(R (R (R Z1904 u69 69) u97 97) u117 117),Z3292,Z4059⟩,⟨Z1057,Z2223,Z3500,Z1057⟩⟩,⟨⟨(R u70 Z279 70),Z1411,(R u100 Z2690 100),Z3809⟩,⟨(R u107 Z513 107),Z1566,(R u57 Z2928 57),Z3977⟩,⟨Z760,(R u70 Z1946 70),Z3323,(R Z4097 u117 117)⟩,⟨Z1110,Z2300,Z3566,Z1110⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u29 Z1434 29),Z2759,Z3866⟩,⟨Z579,Z1636,(R u57 Z3122 57),(R Z4010 u60 60)⟩,⟨Z858,Z2011,Z3378,Z4138⟩,⟨Z1181,(R u48 Z2342 48),Z3614,Z1181⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1294 u58 58),(R u107 Z2420 107),Z3707⟩,⟨Z424,Z1494,Z2820,Z3909⟩,⟨(R u70 Z670 70),(R u100 (R Z1849 u99 99) 100),(R Z3232 u64 64),Z4039⟩,⟨(R (R Z976 u28 28) u52 52),(R Z2142 u58 58),Z3441,(R (R Z976 u28 28) u52 52)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1372 u89 89) u123 123),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3763⟩,⟨Z466,(R u29 Z1538 29),(R (R Z2885 u52 52) u64 64),Z3947⟩,⟨(R u71 Z721 71),(R u6 Z1914 6),Z3299,Z4064⟩,⟨(R u6 Z1069 6),(R u107 Z2253 107),Z3510,(R u6 Z1069 6)⟩⟩,⟨⟨(R u7 Z287 7),Z1416,Z2703,Z3827⟩,⟨Z527,Z1578,(R (R Z3099 u122 122) u123 123),Z3984⟩,⟨(R Z789 u112 112),(R u70 Z1951 70),Z3333,Z4101⟩,⟨(R u7 Z1126 7),(R (R Z2327 u105 105) u125 125),Z3572,(R u7 Z1126 7)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u29 Z1451 29),Z2764,Z3875⟩,⟨(R u29 Z596 29),(R u1 Z1647 1),Z3178,Z4015⟩,⟨Z868,(R Z2034 u36 36),Z3385,(R (R Z4150 u60 60) u114 114)⟩,⟨Z1200,Z2348,Z3619,Z1200⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z1318 u89 89) u122 122),(R Z2432 u112 112),Z3713⟩,⟨Z433,Z1519,(R u115 Z2839 115),Z3918⟩,⟨(R u70 Z677 70),Z1858,(R Z3236 u64 64),Z4046⟩,⟨Z999,(R (R Z2166 u105 105) u122 122),Z3454,Z999⟩⟩,⟨⟨(R u6 Z256 6),Z1403,(R (R Z2567 u52 52) u58 58),Z3778⟩,⟨Z477,Z1543,Z2908,Z3957⟩,⟨(R u71 Z730 71),(R u6 Z1924 6),Z3308,(R Z4072 u117 117)⟩,⟨(R u70 Z1089 70),(R u100 Z2263 100),Z3524,(R u70 Z1089 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1420,(R Z2722 u49 49),Z3832⟩,⟨(R Z548 u28 28),Z1587,(R Z3103 u123 123),Z3990⟩,⟨(R u1 Z800 1),(R u7 Z1967 7),Z3341,Z4119⟩,⟨(R u71 Z1153 71),(R u48 Z2331 48),Z3579,(R u71 Z1153 71)⟩⟩,⟨⟨Z368,Z1481,Z2770,Z3879⟩,⟨(R (R Z627 u69 69) u93 93),Z1698,(R Z3183 u58 58),Z4021⟩,⟨Z898,(R u57 Z2070 57),Z3413,(R (R Z4159 u60 60) u117 117)⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2365,Z3661,(R u57 (R u29 Z1223 29) 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1322,(R u48 Z2444 48),Z3737⟩,⟨Z442,Z1525,(R u115 Z2850 115),Z3931⟩,⟨(R u7 Z694 7),Z1869,(R (R Z3259 u123 123) u125 125),Z4052⟩,⟨(R u29 Z1013 29),(R (R u107 (R (R Z2217 u99 99) u105 105) 107) u123 123),Z3471,(R u29 Z1013 29)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1407,(R u115 Z2680 115),Z3803⟩,⟨Z503,(R u29 Z1550 29),(R u57 Z2921 57),Z3971⟩,⟨(R u48 Z749 48),(R u70 Z1938 70),Z3318,Z4076⟩,⟨(R u70 Z1100 70),Z2285,Z3548,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z310 71),Z1427,Z2754,Z3839⟩,⟨(R Z553 u28 28),(R (R Z1613 u28 28) u64 64),(R u57 (R u29 Z3112 29) 57),(R Z4001 u114 114)⟩,⟨Z847,(R u71 Z1993 71),Z3372,(R Z4133 u114 114)⟩,⟨Z1172,Z2335,Z3594,Z1172⟩⟩,⟨⟨(R u1 Z377 1),(R u29 Z1485 29),Z2794,Z3883⟩,⟨(R u6 Z644 6),(R Z1715 u36 36),(R (R Z3206 u122 122) u125 125),Z4028⟩,⟨(R Z924 u51 51),(R u57 Z2083 57),Z3424,Z4163⟩,⟨(R u57 Z1231 57),(R Z2381 u112 112),Z3672,(R u57 Z1231 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475342 ok2475342)
