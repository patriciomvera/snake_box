import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2458062 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3424553) (lf 1204357) (lf 1204357)) (node (lf 12953460911) (lf 17047175294) (lf 12953460911) (lf 12953460911)) (lf 1477224663142154248) (lf 195720318328900)) (node (node (lf 12013723795) (lf 3178845) (lf 12013723795) (lf 12013723795)) (lf 66524279136281) (lf 12396576851988690042896) (lf 139104127590573)) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 104576584825608357357961290) (lf 1153058410315055288)) (node (node (lf 87046201075363972919820304) (lf 92369177608216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691323553) (lf 53332690034719) (lf 17249067257))) (node (node (node (lf 1188989885655154697) (lf 3506487) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1387141674337476628) (lf 126457259802696) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 113263389532354) (lf 24025817158)) (node (node (lf 117110136283283) (lf 3506533) (lf 117110136283283) (lf 117110136283283)) (lf 106115288719529) (lf 14698569875) (lf 16040960209)) (node (node (lf 2214830101) (lf 10201653272) (lf 2214830101) (lf 2214830101)) (lf 69823350956087) (lf 9224371956933029675162) (lf 68726792364093)) (node (node (lf 810742502202318980) (lf 100066832859176) (lf 810742502202318980) (lf 810742502202318980)) (lf 13624729795) (lf 123710025195727) (lf 9482770506747171569856))) (node (node (node (lf 1417373) (lf 3178821) (lf 1417373) (lf 1417373)) (node (lf 34638441930775) (lf 16643981398) (lf 34638441930775) (lf 34638441930775)) (lf 14832738507) (lf 1892553)) (node (node (lf 100615582834835) (lf 3473779) (lf 100615582834835) (lf 100615582834835)) (lf 7084382990303170461848) (lf 990910679573217476) (lf 2056439)) (node (node (lf 8117414157133615939732) (lf 10200743953) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911309471) (lf 53332555767837) (lf 1153060609606910140)) (node (node (lf 1333096279248805896) (lf 109963242962996) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 117111747289283) (lf 12986944728738600452128) (lf 3260685))) (node (node (node (lf 1695919) (lf 3375445) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 138553766936676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6375989319) (lf 8255299693)) (node (node (lf 10330428900450345582600) (lf 3441021) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1548349) (lf 136903762026697) (lf 16577781943)) (node (node (lf 10671579287) (lf 704529) (lf 10671579287) (lf 10671579287)) (lf 35738356228129) (lf 139103053766813) (lf 141304358887647)) (node (node (lf 15906349229) (lf 123157516910646) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 141302345474209) (lf 3293463)))) (node (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 12953460905) (lf 119859653066816) (lf 12953460905) (lf 12953460905)) (lf 114912455598217) (lf 15369789637)) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339638497305) (lf 123709085556937) (lf 7449927759)) (node (node (lf 102815008776339) (lf 13422862408) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472877) (lf 104576584825607806998102042) (lf 8389615707)) (node (node (lf 123708011454623) (lf 105563317338136) (lf 123708011454623) (lf 123708011454623)) (lf 106115557171361) (lf 69825498701903) (lf 17249067201))) (node (node (node (lf 7379382255801213173892) (lf 3277117) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103916265447603) (lf 14227783764) (lf 103916265447603) (lf 103916265447603)) (lf 5436448843) (lf 15504007367)) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297257) (lf 51132995624981) (lf 1958065)) (node (node (lf 6241361941) (lf 1523847) (lf 6241361941) (lf 6241361941)) (lf 1432213955031851038) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 100617059377319) (lf 116559507521576) (lf 100617059377319) (lf 100617059377319)) (lf 8338874188302428700867) (lf 140202833862815) (lf 3416479))) (node (node (node (lf 253969) (lf 3162439) (lf 253969) (lf 253969)) (node (lf 1396149973103861782) (lf 125358956118106) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906513101) (lf 15503794345)) (node (node (lf 819738705199775878) (lf 3375481) (lf 819738705199775878) (lf 819738705199775878)) (lf 9150449853405299277976) (lf 990909030104334484) (lf 2056419)) (node (node (lf 4228128799) (lf 12080021521) (lf 4228128799) (lf 4228128799)) (lf 140200551833775) (lf 68725718556701) (lf 2089087)) (node (node (lf 11879653543) (lf 123157382692916) (lf 11879653543) (lf 11879653543)) (lf 125907840344261) (lf 123710025212113) (lf 3211535))) (node (node (node (lf 270353) (lf 3490133) (lf 270353) (lf 270353)) (node (lf 9076653869361651826838) (lf 139653412798566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14027448519) (lf 1630370142700273738)) (node (node (lf 119307817394327) (lf 3359103) (lf 119307817394327) (lf 119307817394327)) (lf 68723570810909) (lf 123709622395033) (lf 25233924152)) (node (node (lf 14966579351) (lf 15033171985) (lf 14966579351) (lf 14966579351)) (lf 11806208975238779568176) (lf 139103322218701) (lf 140204310257855)) (node (node (lf 16040468655) (lf 138550679928886) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 8302034753247350751392) (lf 3473689)))) (node (node (node (node (lf 1351813) (lf 3424565) (lf 1351813) (lf 1351813)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (lf 7969930299079227113608) (lf 15906676933)) (node (node (lf 46732801155093) (lf 3408225) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023593) (lf 1728595) (lf 16040911055)) (node (node (lf 837756402579759250) (lf 15033475168) (lf 837756402579759250) (lf 837756402579759250)) (lf 7084401006900703232156) (lf 122610379350171) (lf 17114833147)) (node (node (lf 123708011454617) (lf 119856968712216) (lf 123708011454617) (lf 123708011454617)) (lf 9445602264933595545760) (lf 52232909938719) (lf 141304224751809))) (node (node (node (lf 630813) (lf 3244351) (lf 630813) (lf 630813)) (node (lf 103915996881045) (lf 126458065109076) (lf 103915996881045) (lf 103915996881045)) (lf 5436448837) (lf 15503777959)) (node (node (lf 7822230220957885309060) (lf 3359083) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136902151184565) (lf 1531274456545771540) (lf 1941681)) (node (node (lf 12684861595) (lf 1106006) (lf 12684861595) (lf 12684861595)) (lf 106115691405471) (lf 53332555816989) (lf 139105067180253)) (node (node (lf 1035923583082487942) (lf 125355600674856) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55531042054213) (lf 1008928926708908190) (lf 3547567))) (node (node (node (lf 1302673) (lf 3375433) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 139652607492186) (lf 105015777091735) (lf 105015777091735)) (lf 8707854109071898132676) (lf 16711983305)) (node (node (lf 18143619768341) (lf 3473785) (lf 18143619768341) (lf 18143619768341)) (lf 103916399648923) (lf 52232641372183) (lf 1859763)) (node (node (lf 6375596059) (lf 1523729) (lf 6375596059) (lf 6375596059)) (lf 9371810785588751548574) (lf 123709890978005) (lf 1720444884832075838)) (node (node (lf 12416524453) (lf 138550545711156) (lf 12416524453) (lf 12416524453)) (lf 8412634141899923931268) (lf 141302345490649) (lf 3326223))) (node (node (node (lf 1319057) (lf 3424599) (lf 1319057) (lf 1319057)) (lf 31339772813353) (lf 14966972619) (lf 8389501005)) (node (node (lf 119307817394325) (lf 3473791) (lf 119307817394325) (lf 119307817394325)) (lf 106115557187765) (lf 1008925627771322520) (lf 25233924152)) (node (node (lf 35736342749209) (lf 15435874321) (lf 35736342749209) (lf 35736342749209)) (lf 11806208974138999439392) (lf 8265136760400524181660) (lf 9445881521099733975230)) (node (node (lf 1071961176731410598) (lf 14228602964) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1035941177349128326) (lf 9445746396616225063072) (lf 3195163)))) (node (node (node (node (lf 1368199) (lf 3359031) (lf 1368199) (lf 1368199)) (node (lf 837769598330101906) (lf 13422477384) (lf 837769598330101906) (lf 837769598330101906)) (lf 113813212455107) (lf 1062975421309026468)) (node (node (lf 1243039680132513813) (lf 3375461) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 106115288719541) (lf 14698586323) (lf 140203773452495)) (node (node (lf 2214830107) (lf 16912523388) (lf 2214830107) (lf 2214830107)) (lf 9298010295745849426076) (lf 122610245001371) (lf 17114816699)) (node (node (lf 8265006124671490523280) (lf 136349643374616) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 13356277955) (lf 69825364418591) (lf 17249018081))) (node (node (node (lf 1679505) (lf 3408193) (lf 1679505) (lf 1679505)) (node (lf 828761849185206420) (lf 14630469718) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315497029) (lf 16711999717)) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (lf 106115288604825) (lf 121510599237829) (lf 1712305)) (node (node (lf 14832378013) (lf 15436144742) (lf 14832378013) (lf 14832378013)) (lf 140200686117047) (lf 68725718605901) (lf 141304224653501)) (node (node (lf 162731479400489) (lf 139649252048936) (lf 162731479400489) (lf 162731479400489)) (lf 1459221260487196741) (lf 1843297) (lf 3227913))) (node (node (node (lf 1433735) (lf 3490121) (lf 1433735) (lf 1433735)) (node (lf 100617327796375) (lf 138553498501216) (lf 100617327796375) (lf 100617327796375)) (lf 6376005711) (lf 2039977)) (node (node (lf 10330320810210796666888) (lf 3219847) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9224227824150620029082) (lf 1540282755446259734) (lf 16712130791)) (node (node (lf 10805829787) (lf 13422362641) (lf 10805829787) (lf 10805829787)) (lf 1581121) (lf 121510733455565) (lf 141304358985951)) (node (node (lf 12685025453) (lf 109963377180726) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 123709890961617) (lf 3277077))) (node (node (node (lf 10403094675) (lf 3359067) (lf 10403094675) (lf 10403094675)) (lf 35737953558553) (lf 8781650092566125297862) (lf 15906676909)) (node (node (lf 7969822190145161576596) (lf 1089553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399665325) (lf 1794139) (lf 17249018073)) (node (node (lf 53330676293661) (lf 16912449553) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744829) (lf 1826911) (lf 141304359002361)) (node (node (lf 97318524526761) (lf 15302344804) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453641) (lf 126459139875010) (lf 3277089))))) (node (node (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 106114751766697) (lf 109964048269376) (lf 106114751766697) (lf 106114751766697)) (lf 1477224663142137864) (lf 23891583044)) (node (node (lf 14161207443) (lf 3195229) (lf 14161207443) (lf 14161207443)) (lf 35737953542185) (lf 12396644407632502292496) (lf 1135037413527748780)) (node (node (lf 155033153011739) (lf 12214902838) (lf 155033153011739) (lf 155033153011739)) (lf 106115557138605) (lf 104576584825608357357961242) (lf 2056315)) (node (node (lf 106113677910173) (lf 98966247473176) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744817) (lf 53332690001999) (lf 141304358969569))) (node (node (node (lf 1188989886728896521) (lf 3522871) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 169328549208084) (lf 136352864600136) (lf 169328549208084) (lf 169328549208084)) (lf 119860459299010) (lf 196819964190790)) (node (node (lf 99516339658901) (lf 3539301) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719513) (lf 981901281160872082) (lf 16040960177)) (node (node (lf 4093911069) (lf 11275395112) (lf 4093911069) (lf 4093911069)) (lf 69823350956063) (lf 9224371956933029609626) (lf 1711436586065690716)) (node (node (lf 1026915284316102788) (lf 12483625000) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 15235342531) (lf 140202833862875) (lf 3187075))) (node (node (node (lf 1679517) (lf 3195205) (lf 1679517) (lf 1679517)) (node (lf 170428463513655) (lf 16912449622) (lf 170428463513655) (lf 170428463513655)) (lf 15906480331) (lf 1892521)) (node (node (lf 100615985504407) (lf 3506547) (lf 100615985504407) (lf 100615985504407)) (lf 9150449853405433594024) (lf 8117540287063797563540) (lf 2023651)) (node (node (lf 1302559) (lf 10201735192) (lf 1302559) (lf 1302559)) (lf 140200551866551) (lf 68725987057741) (lf 1153060609606779068)) (node (node (lf 97318121824421) (lf 116560312827956) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 1585320401457250336) (lf 3293453))) (node (node (node (lf 927837191354318982) (lf 3391829) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 9076653869361651925158) (lf 139653278580836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449731143) (lf 7449976907)) (node (node (lf 88520954929301) (lf 3473789) (lf 88520954929301) (lf 88520954929301)) (lf 35738221977629) (lf 119311307448473) (lf 1144050661371723958)) (node (node (lf 12819095707) (lf 1187926) (lf 12819095707) (lf 12819095707)) (lf 35738356162593) (lf 123709890928845) (lf 141304358887615)) (node (node (lf 1062952877965025444) (lf 125356540198966) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1468220762757857351) (lf 123709622460577) (lf 3375385)))) (node (node (node (node (lf 106662426886276) (lf 3309873) (lf 106662426886276) (lf 106662426886276)) (node (lf 7084346957107568115856) (lf 123158187999296) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14564270277) (lf 15369789605)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (lf 66524279119913) (lf 15101206733) (lf 8523735119)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472861) (lf 122610379350227) (lf 1040507)) (node (node (lf 106113677893785) (lf 109961363914776) (lf 106113677893785) (lf 106113677893785)) (lf 106115557105825) (lf 69825498701855) (lf 141304358772929))) (node (node (node (lf 7379454313395251101828) (lf 3309885) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915996995733) (lf 119860995244116) (lf 103915996995733) (lf 103915996995733)) (lf 5167996997) (lf 15504007335)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614297241) (lf 46734814781461) (lf 16040730801)) (node (node (lf 6241624093) (lf 12886007872) (lf 6241624093) (lf 6241624093)) (lf 1432213954964668446) (lf 53332555817045) (lf 14020088513050138345532)) (node (node (lf 127005875314855) (lf 11274993704) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 140202699612367) (lf 3449251))) (node (node (node (lf 647185) (lf 3211591) (lf 647185) (lf 647185)) (node (lf 105015777091763) (lf 126458467762266) (lf 105015777091763) (lf 105015777091763)) (lf 14832738501) (lf 2040037)) (node (node (lf 819742003801809030) (lf 3408249) (lf 819742003801809030) (lf 819742003801809030)) (lf 105016045559987) (lf 990910679573102740) (lf 2056403)) (node (node (lf 6375612447) (lf 12080783412) (lf 6375612447) (lf 6375612447)) (lf 140200551833759) (lf 105180088500219139439820828) (lf 69827243532351)) (node (node (lf 12416524455) (lf 125356405981236) (lf 12416524455) (lf 12416524455)) (lf 125908377215173) (lf 141302345490653) (lf 3244303))) (node (node (node (lf 401425) (lf 3539285) (lf 401425) (lf 401425)) (node (lf 9076653868811560468630) (lf 138555109113976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14966989007) (lf 1941613)) (node (node (lf 119307280507017) (lf 3383707) (lf 119307280507017) (lf 119307280507017)) (lf 1423172670715232284) (lf 136904298930329) (lf 25233924152)) (node (node (lf 14966841503) (lf 15033573472) (lf 14966841503) (lf 14966841503)) (lf 11806208975238779568160) (lf 139103322218653) (lf 140203773386943)) (node (node (lf 12819226791) (lf 139650191573046) (lf 12819226791) (lf 12819226791)) (lf 927851487757353094) (lf 9445746397716005191840) (lf 3490073)))) (node (node (node (node (lf 1613957) (lf 3473717) (lf 1613957) (lf 1613957)) (node (lf 12550856883) (lf 138551351017536) (lf 12550856883) (lf 12550856883)) (lf 1663051) (lf 15906676901)) (node (node (lf 46732801187861) (lf 3440993) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023577) (lf 5839167571) (lf 16040911023)) (node (node (lf 981871590655615122) (lf 15301910628) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808194401697964) (lf 121510733439131) (lf 16980599003)) (node (node (lf 7084274890716363292816) (lf 123155503644696) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9445602264933595480224) (lf 69825364451407) (lf 17249050849))) (node (node (node (lf 147339658625040) (lf 3277119) (lf 147339658625040) (lf 147339658625040)) (node (lf 6936804533563976614036) (lf 136353669906516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6241787981) (lf 127008828350631)) (node (node (lf 1237015) (lf 3391851) (lf 1237015) (lf 1237015)) (lf 101716973658265) (lf 1531270608053633044) (lf 15906513073)) (node (node (lf 14832345243) (lf 14630838362) (lf 14832345243) (lf 14832345243)) (lf 140200686117051) (lf 51133398294605) (lf 139105067180221)) (node (node (lf 1035927981128999046) (lf 126455112319016) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 55531042086981) (lf 1144037465621479582) (lf 3383707))) (node (node (node (lf 1433745) (lf 3408201) (lf 1433745) (lf 1433745)) (node (lf 135802505339063) (lf 125359358771296) (lf 135802505339063) (lf 135802505339063)) (lf 1695823) (lf 16711983273)) (node (node (lf 13745439023113) (lf 3506553) (lf 13745439023113) (lf 13745439023113)) (lf 105015911276699) (lf 1540282755446358086) (lf 1728691)) (node (node (lf 4228112407) (lf 1523857) (lf 4228112407) (lf 4228112407)) (lf 9371810785588751483038) (lf 123709890977997) (lf 1720444884831944766)) (node (node (lf 11342749833) (lf 139650057355316) (lf 11342749833) (lf 11342749833)) (lf 8412670170696942895236) (lf 123710025179297) (lf 3178773))) (node (node (node (lf 1450129) (lf 3473751) (lf 1450129) (lf 1450129)) (lf 31339772813337) (lf 16040714443) (lf 68726792429645)) (node (node (lf 119309428007061) (lf 3506559) (lf 119309428007061) (lf 119309428007061)) (lf 106115557187757) (lf 1117015867454554264) (lf 17249018103)) (node (node (lf 53328528793625) (lf 15436226662) (lf 53328528793625) (lf 53328528793625)) (lf 106115691421881) (lf 9298167940976811278492) (lf 9445881521099197104318)) (node (node (lf 1450033) (lf 1523798) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 15504023779) (lf 3326235)))) (node (node (node (node (lf 1630343) (lf 3408183) (lf 1630343) (lf 1630343)) (node (lf 1482805) (lf 119860189937736) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 1892455)) (node (node (lf 99516071190675) (lf 3391845) (lf 99516071190675) (lf 99516071190675)) (lf 101717107974313) (lf 14295916739) (lf 140203773452463)) (node (node (lf 1946378261) (lf 17046741118) (lf 1946378261) (lf 1946378261)) (lf 9298023808193998979228) (lf 120410684874907) (lf 16846119099)) (node (node (lf 99517413531813) (lf 138548666662936) (lf 99517413531813) (lf 99517413531813)) (lf 13624713411) (lf 105784551419033653416149022) (lf 17249018049))) (node (node (node (lf 1286277) (lf 3440961) (lf 1286277) (lf 1286277)) (node (lf 846776247694688404) (lf 15033172054) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315628109) (lf 15504023753)) (node (node (lf 47832447049751) (lf 3359091) (lf 47832447049751) (lf 47832447049751)) (lf 136902151184553) (lf 121510599237781) (lf 1153052362329948336)) (node (node (lf 12684861589) (lf 16644104312) (lf 12684861589) (lf 12684861589)) (lf 140200686117039) (lf 68725718605853) (lf 141304224522429)) (node (node (lf 162730942472200) (lf 100067638165556) (lf 162730942472200) (lf 162730942472200)) (lf 112713432342723) (lf 53332690051153) (lf 3178765))) (node (node (node (lf 1695879) (lf 3178833) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 139653010145376) (lf 105015642742935) (lf 105015642742935)) (lf 7449747535) (lf 1646761)) (node (node (lf 10330428900450345598996) (lf 3375485) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1126004373065261210) (lf 123709622493385) (lf 16712130743)) (node (node (lf 10805829783) (lf 13422960712) (lf 10805829783) (lf 10805829783)) (lf 35738356260921) (lf 139103053766869) (lf 141304358953199)) (node (node (lf 15906250925) (lf 116560447045686) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 141302345474265) (lf 3211543))) (node (node (node (lf 12013707411) (lf 3391835) (lf 12013707411) (lf 12013707411)) (lf 66524816023607) (lf 1712209) (lf 16980484301)) (node (node (lf 7969822186296669536392) (lf 1187973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399665309) (lf 52233044189259) (lf 17249018041)) (node (node (lf 53330676293657) (lf 16912621692) (lf 53330676293657) (lf 53330676293657)) (lf 106115691389105) (lf 53332690034775) (lf 17249067261)) (node (node (lf 106114751783085) (lf 15436562534) (lf 106114751783085) (lf 106114751783085)) (lf 44535120437257) (lf 1876069) (lf 3293473))))) (node (node (node (node (node (lf 1204359) (lf 3522857) (lf 1204359) (lf 1204359)) (node (lf 11879686313) (lf 116561118134336) (lf 11879686313) (lf 11879686313)) (lf 13490512069) (lf 195720318328900)) (node (node (lf 12013756563) (lf 3277149) (lf 12013756563) (lf 12013756563)) (lf 35737953542169) (lf 14027448525) (lf 1957999)) (node (node (lf 120407060603027) (lf 1523845) (lf 120407060603027) (lf 120407060603027)) (lf 106115557138589) (lf 104576584825608357357895706) (lf 8523849851)) (node (node (lf 106113677910169) (lf 100065759117336) (lf 106113677910169) (lf 106113677910169)) (lf 141300197744801) (lf 69825498701911) (lf 141304358969537))) (node (node (node (lf 110512261243017) (lf 3211577) (lf 110512261243017) (lf 110512261243017)) (node (lf 169328817643540) (lf 138551887888456) (lf 169328817643540) (lf 169328817643540)) (lf 119860593516738) (lf 196819964190790)) (node (node (lf 117108525703317) (lf 3359079) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184567) (lf 1744981) (lf 2105583)) (node (node (lf 6241394717) (lf 12080701492) (lf 6241394717) (lf 6241394717)) (lf 69823216672799) (lf 9224362949183415074970) (lf 1711436586065690684)) (node (node (lf 1026919682362613892) (lf 105564391079976) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 14161633475) (lf 123710025195679) (lf 3219847))) (node (node (node (lf 1679533) (lf 3227973) (lf 1679533) (lf 1679533)) (node (lf 1396149973103861782) (lf 17046683734) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14027432133) (lf 16711999689)) (node (node (lf 100615985488019) (lf 3539315) (lf 100615985488019) (lf 100615985488019)) (lf 9150418326558640242840) (lf 990910679573217428) (lf 2023635)) (node (node (lf 2214846491) (lf 11274616849) (lf 2214846491) (lf 2214846491)) (lf 140200551866543) (lf 68725987057693) (lf 1139548160517701820)) (node (node (lf 92919941079177) (lf 12080300084) (lf 92919941079177) (lf 92919941079177)) (lf 125908377182403) (lf 1585320401323032608) (lf 3326221))) (node (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 136354877866086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449862223) (lf 893003)) (node (node (lf 119307280507029) (lf 3506557) (lf 119307280507029) (lf 119307280507029)) (lf 68723839311925) (lf 136903762026649) (lf 2039929)) (node (node (lf 14966579355) (lf 14630469649) (lf 14966579355) (lf 14966579355)) (lf 35738222010401) (lf 139103322218709) (lf 141304358756543)) (node (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (lf 1468229558850879559) (lf 141302345441441) (lf 3408153)))) (node (node (node (node (lf 1122437) (lf 3375413) (lf 1122437) (lf 1122437)) (node (lf 12282405043) (lf 125357211287616) (lf 12282405043) (lf 12282405043)) (lf 13490495625) (lf 130307497681093)) (node (node (lf 29139004497941) (lf 3342687) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119897) (lf 15101206729) (lf 69826438291535)) (node (node (lf 120409073901723) (lf 1089622) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 122610379350219) (lf 8523833435)) (node (node (lf 123705863938201) (lf 116558433779736) (lf 123705863938201) (lf 123705863938201)) (lf 7121298999747529801888) (lf 52232909938767) (lf 17249050873))) (node (node (node (lf 237585) (lf 3162431) (lf 237585) (lf 237585)) (node (lf 103916265447589) (lf 123159530176596) (lf 103916265447589) (lf 103916265447589)) (lf 6241755211) (lf 16040911015)) (node (node (lf 7822122132367603810436) (lf 3506535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288703145) (lf 51132995510293) (lf 2105581)) (node (node (lf 10805813403) (lf 13422878792) (lf 10805813403) (lf 10805813403)) (lf 106115691405495) (lf 53332555817037) (lf 1711436585126035516)) (node (node (lf 127005875364007) (lf 119858042454056) (lf 127005875364007) (lf 127005875364007)) (lf 46734412161093) (lf 140202699612319) (lf 3482023))) (node (node (node (lf 647199) (lf 3227975) (lf 647199) (lf 647199)) (node (lf 101717107957927) (lf 136354072559706) (lf 101717107957927) (lf 101717107957927)) (lf 15906480325) (lf 1876169)) (node (node (lf 819742003734659206) (lf 3424633) (lf 819742003734659206) (lf 819742003734659206)) (lf 105016045559963) (lf 52232641470487) (lf 2056371)) (node (node (lf 2080595991) (lf 12214255633) (lf 2080595991) (lf 2080595991)) (lf 7084410014100092207262) (lf 105181121531399715726917660) (lf 69826438225983)) (node (node (lf 11342766217) (lf 126455917625396) (lf 11342766217) (lf 11342766217)) (lf 125908377247941) (lf 123710025212065) (lf 3260687))) (node (node (node (lf 663569) (lf 3359063) (lf 663569) (lf 663569)) (node (lf 1515577) (lf 139654620758136) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 8389501029)) (node (node (lf 119309428007063) (lf 3408255) (lf 119309428007063) (lf 119309428007063)) (lf 1423205656265465884) (lf 136903761928345) (lf 25233924152)) (node (node (lf 8191210140627843104918) (lf 15301640209) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11806208975238779502624) (lf 139103053717709) (lf 9445881521099734106334)) (node (node (lf 16040452263) (lf 12886425664) (lf 16040452263) (lf 16040452263)) (lf 1035937878814244998) (lf 9445746397716005126304) (lf 3522841)))) (node (node (node (node (lf 1122439) (lf 3506485) (lf 1122439) (lf 1122439)) (node (lf 12282388627) (lf 139650862661696) (lf 12282388627) (lf 12282388627)) (lf 6107537483) (lf 15369543845)) (node (node (lf 1243022086335823893) (lf 3490145) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 66524279021593) (lf 6107603027) (lf 17114718415)) (node (node (lf 981886983952629915) (lf 15436128358) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298023808194401697948) (lf 121510733373595) (lf 16980598971)) (node (node (lf 8264866511433774596240) (lf 125354526933016) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9445602264933327044768) (lf 69825364451359) (lf 17249050817))) (node (node (node (lf 1286289) (lf 3309887) (lf 1286289) (lf 1286289)) (node (lf 846777897163571364) (lf 138552693194836) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315529805) (lf 9076870067985174806694)) (node (node (lf 30238650343447) (lf 3457387) (lf 30238650343447) (lf 30238650343447)) (lf 136901614280873) (lf 1531274456545656852) (lf 2105553)) (node (node (lf 10805813397) (lf 15033491552) (lf 10805813397) (lf 10805813397)) (lf 106115691372719) (lf 68725718605909) (lf 139105067049149)) (node (node (lf 1035927981531652230) (lf 136350717116456) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1459212463857270853) (lf 1144037465621381278) (lf 3178761))) (node (node (node (lf 1695889) (lf 3424585) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 126458870415456) (lf 135802102669479) (lf 135802102669479)) (lf 5436465227) (lf 15369576617)) (node (node (lf 18143619768329) (lf 3539321) (lf 18143619768329) (lf 18143619768329)) (lf 855787295844221082) (lf 1540282755446358038) (lf 1126035161941164210)) (node (node (lf 6375596055) (lf 12885426193) (lf 6375596055) (lf 6375596055)) (lf 9371810785588483047582) (lf 139103322218715) (lf 1720444884026638398)) (node (node (lf 6789194545579406164104) (lf 12483739702) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172895966150788) (lf 123710025113761) (lf 3195157))) (node (node (node (lf 1712273) (lf 3490135) (lf 1712273) (lf 1712273)) (lf 66524279136309) (lf 14966972615) (lf 16980484325)) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557187741) (lf 1117012018828214424) (lf 16712130777)) (node (node (lf 53330676293663) (lf 16643981329) (lf 53330676293663) (lf 53330676293663)) (lf 106115691421873) (lf 9298154428528259072156) (lf 9445881518900173848766)) (node (node (lf 167129056083984) (lf 14631256154) (lf 167129056083984) (lf 167129056083984)) (lf 44535120453701) (lf 15369789635) (lf 3178785)))) (node (node (node (node (lf 40134926082057) (lf 3424567) (lf 40134926082057) (lf 40134926082057)) (node (lf 1387141674337476628) (lf 123158724870216) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 120410282221763) (lf 196819964190790)) (node (node (lf 117108257235091) (lf 3424613) (lf 117108257235091) (lf 117108257235091)) (lf 101717107974297) (lf 14295916691) (lf 1144045712428351662)) (node (node (lf 4093878299) (lf 1105937) (lf 4093878299) (lf 4093878299)) (lf 1564735) (lf 9224371956933029675210) (lf 2072701)) (node (node (lf 125906229469349) (lf 139648178307096) (lf 125906229469349) (lf 125906229469349)) (lf 14161584323) (lf 105785658228184424664121374) (lf 141303956119745))) (node (node (node (lf 1417349) (lf 3522881) (lf 1417349) (lf 1417349)) (node (lf 846777897163456660) (lf 15301640278) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 15504023721)) (node (node (lf 1252030385236410391) (lf 3391859) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 136902151184537) (lf 119311307415701) (lf 1007699)) (node (node (lf 14832345237) (lf 16912539772) (lf 14832345237) (lf 14832345237)) (lf 140200686117023) (lf 53332555767885) (lf 139104127525053)) (node (node (lf 162731479343112) (lf 12483723316) (lf 162731479343112) (lf 162731479343112)) (lf 117111478853827) (lf 1585320401457348688) (lf 3195149))) (node (node (node (lf 1433759) (lf 3211601) (lf 1433759) (lf 1433759)) (node (lf 135802505322647) (lf 126459138850916) (lf 135802505322647) (lf 135802505322647)) (lf 5302214727) (lf 16711753897)) (node (node (lf 10330428896601853558792) (lf 3391869) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1126003273486450842) (lf 136904298930389) (lf 17114783975)) (node (node (lf 12819112095) (lf 14227767313) (lf 12819112095) (lf 12819112095)) (lf 35738356260913) (lf 121510733455517) (lf 141304358953183)) (node (node (lf 12684992677) (lf 12214517814) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 123709890961569) (lf 3227927))) (node (node (node (lf 14161191059) (lf 3440987) (lf 14161191059) (lf 14161191059)) (lf 31339772715033) (lf 53331750412361) (lf 16980484269)) (node (node (lf 7969822190145161576584) (lf 10201636888) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100906021045) (lf 51133398278219) (lf 141303956054201)) (node (node (lf 87045020344130017658339344) (lf 17046683665) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691389089) (lf 53332690034767) (lf 141304359002337)) (node (node (lf 11879702701) (lf 16644522104) (lf 11879702701) (lf 11879702701)) (lf 1477224663142154308) (lf 195720318328900) (lf 3375401))))) (node (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 12953460909) (lf 12885606464) (lf 12953460909) (lf 12953460909)) (lf 14027399365) (lf 15906676963)) (node (node (lf 14161240211) (lf 3342685) (lf 14161240211) (lf 14161240211)) (lf 66524816023605) (lf 15101206735) (lf 8523735143)) (node (node (lf 120409073885339) (lf 12885991488) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472885) (lf 104576584816600607743361050) (lf 1024123)) (node (node (lf 123705863954585) (lf 12483493912) (lf 123705863954585) (lf 123705863954585)) (lf 106115557171377) (lf 53332690001951) (lf 17249067233))) (node (node (node (lf 6198790635083801870468) (lf 3178813) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1387141674337476628) (lf 139651399532616) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1679437) (lf 16040911075)) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (lf 101717107875993) (lf 51132995625029) (lf 1958097)) (node (node (lf 4093878293) (lf 12214919222) (lf 4093878293) (lf 4093878293)) (lf 1432179870104207390) (lf 9224371956382669815962) (lf 1711436586065559612)) (node (node (lf 1026919682631049348) (lf 109962437656616) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 15235375299) (lf 140202833862863) (lf 3350935))) (node (node (node (lf 918828892453732484) (lf 3342661) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 170428060852246) (lf 123159932829786) (lf 170428060852246) (lf 170428060852246)) (lf 14832771277) (lf 16711999657)) (node (node (lf 711652314142883974) (lf 3252619) (lf 711652314142883974) (lf 711652314142883974)) (lf 9150449853405433495704) (lf 972894631594852500) (lf 2023603)) (node (node (lf 2214846487) (lf 11275477032) (lf 2214846487) (lf 2214846487)) (lf 140200551866527) (lf 68725718556749) (lf 1153060608667254972)) (node (node (lf 11342766245) (lf 119858847760436) (lf 11342766245) (lf 11342766245)) (lf 117111747322053) (lf 123710025212121) (lf 3162383))) (node (node (node (lf 139273) (lf 3473749) (lf 139273) (lf 139273)) (node (lf 9076626847213796245654) (lf 138553901154406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14027448523) (lf 1007727)) (node (node (lf 88520954929289) (lf 3539325) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311901) (lf 136904298930377) (lf 3080313)) (node (node (lf 12819095703) (lf 14630920282) (lf 12819095703) (lf 12819095703)) (lf 35738221944865) (lf 123709890928797) (lf 140204310388927)) (node (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 9445746397716005191888) (lf 3424537)))) (node (node (node (node (lf 1220741) (lf 3391797) (lf 1220741) (lf 1220741)) (node (lf 12550840499) (lf 126456722931776) (lf 12550840499) (lf 12550840499)) (lf 14564335817) (lf 125909316706469)) (node (node (lf 46731190542357) (lf 3375457) (lf 46731190542357) (lf 46731190542357)) (lf 35737953443865) (lf 8265082710607389065360) (lf 17114718439)) (node (node (lf 120409073868947) (lf 14630821978) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971869) (lf 138003676373211) (lf 1007707)) (node (node (lf 123708011454621) (lf 10201251864) (lf 123708011454621) (lf 123708011454621)) (lf 9445602264933595545776) (lf 69825364451415) (lf 141304224751841))) (node (node (node (lf 630801) (lf 3211583) (lf 630801) (lf 630801)) (node (lf 103916265447573) (lf 125358553464916) (lf 103916265447573) (lf 103916265447573)) (lf 7315497035) (lf 16577781927)) (node (node (lf 7822230220957683957892) (lf 3539303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288703129) (lf 1531274456545771588) (lf 1941713)) (node (node (lf 10537361557) (lf 14228185172) (lf 10537361557) (lf 10537361557)) (lf 106115691405487) (lf 68725987057755) (lf 141304224768237)) (node (node (lf 819750800968704134) (lf 123156577386536) (lf 819750800968704134) (lf 819750800968704134)) (lf 55530505183301) (lf 1144037465621479630) (lf 3514795))) (node (node (node (lf 148439304486928) (lf 3342663) (lf 148439304486928) (lf 148439304486928)) (node (lf 105015777091751) (lf 138553095848026) (lf 105015777091751) (lf 105015777091751)) (lf 15906611405) (lf 1876137)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (lf 138001528627387) (lf 47834326425623) (lf 1859795)) (node (node (lf 4228112411) (lf 12215001142) (lf 4228112411) (lf 4228112411)) (lf 9371810785588751548590) (lf 105181121517887267174711324) (lf 1720444884832075870)) (node (node (lf 11879653541) (lf 136351522422836) (lf 11879653541) (lf 11879653541)) (lf 7822338331541218279556) (lf 123710025179345) (lf 3293455))) (node (node (node (lf 1187977) (lf 3408215) (lf 1187977) (lf 1187977)) (node (lf 35737953558581) (lf 139654889193596) (lf 35737953558581) (lf 35737953558581)) (lf 13893198023) (lf 7315693645)) (node (node (lf 101715631349909) (lf 3441023) (lf 101715631349909) (lf 101715631349909)) (lf 1423205656064065564) (lf 1117015867454554312) (lf 25233924152)) (node (node (lf 1318945) (lf 15302008932) (lf 1318945) (lf 1318945)) (lf 11806208975238511067168) (lf 139103053717661) (lf 9445881521099734106302)) (node (node (lf 16040583343) (lf 13423296584) (lf 16040583343) (lf 16040583343)) (lf 1035941177416278150) (lf 9445746397715736690848) (lf 3162395)))) (node (node (node (node (lf 1237127) (lf 3522869) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 116561655005256) (lf 12550824083) (lf 12550824083)) (lf 6107553867) (lf 130307497435301)) (node (node (lf 1243039678521868309) (lf 3514795) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 94300641436780481776779288) (lf 6107619411) (lf 17114718383)) (node (node (lf 1286173) (lf 16644087928) (lf 1286173) (lf 1286173)) (lf 9298023808194401632412) (lf 122610245066907) (lf 17114816731)) (node (node (lf 8265006124671624773776) (lf 126454038577176) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9445602263833815416992) (lf 69825364418639) (lf 141304224555201))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 846777897163571348) (lf 139652204838996) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241755205) (lf 1892581)) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (lf 136901614280857) (lf 121510599237843) (lf 2105521)) (node (node (lf 12684894365) (lf 15301927012) (lf 12684894365) (lf 12684894365)) (lf 106115691372703) (lf 51133398294557) (lf 141304224653533)) (node (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (lf 1459221259950293061) (lf 1144036915530023070) (lf 3211529))) (node (node (node (lf 1302663) (lf 3457353) (lf 1302663) (lf 1302663)) (node (lf 105015642841239) (lf 136354475212896) (lf 105015642841239) (lf 105015642841239)) (lf 5436465223) (lf 2040009)) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (lf 1126004373065261234) (lf 1540278906820018198) (lf 17114800375)) (node (node (lf 6375858207) (lf 12886089792) (lf 6375858207) (lf 6375858207)) (lf 9371806279240076607646) (lf 123709890977949) (lf 14093884496544365527102)) (node (node (lf 11879686309) (lf 105565330604086) (lf 11879686309) (lf 11879686309)) (lf 8412670172896167501956) (lf 141302345490593) (lf 3227925))) (node (node (node (lf 10134659219) (lf 3539287) (lf 10134659219) (lf 10134659219)) (lf 35737953558569) (lf 16040845519) (lf 15906676941)) (node (node (lf 7969714099905612644488) (lf 1106053) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472891) (lf 1117015867454455960) (lf 16712130745)) (node (node (lf 35736342732825) (lf 16644186232) (lf 35736342732825) (lf 35736342732825)) (lf 106115691421857) (lf 9298167940976408625308) (lf 9408965512754617893054)) (node (node (lf 167130062790672) (lf 15033909344) (lf 167130062790672) (lf 167130062790672)) (lf 40136939708425) (lf 15504007363) (lf 3211553)))) (node (node (node (node (lf 1188972293469110281) (lf 3473719) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 169328817668149) (lf 125357748158536) (lf 169328817668149) (lf 169328817668149)) (lf 120410416439491) (lf 24025874535)) (node (node (lf 117108525670547) (lf 3457381) (lf 117108525670547) (lf 117108525670547)) (lf 136901614297269) (lf 14698569923) (lf 1958125)) (node (node (lf 6241361947) (lf 1187975) (lf 6241361947) (lf 6241361947)) (lf 35738356211743) (lf 8191345281055680184474) (lf 68727732019261)) (node (node (lf 125906229502117) (lf 98967321215016) (lf 125906229502117) (lf 125906229502117)) (lf 15235326147) (lf 105785658223678075989245982) (lf 17248821441))) (node (node (node (lf 1679493) (lf 3547567) (lf 1679493) (lf 1679493)) (node (lf 1499191) (lf 15435874390) (lf 1499191) (lf 1499191)) (lf 13758980293) (lf 2040039)) (node (node (lf 1252047977422454807) (lf 3424627) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 136901614182553) (lf 121510330671253) (lf 24831279186)) (node (node (lf 14832607389) (lf 17046757502) (lf 14832607389) (lf 14832607389)) (lf 105015911309487) (lf 68725987057749) (lf 1153060609606910172)) (node (node (lf 1333096279248805896) (lf 105565196386356) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 125907571876035) (lf 1585320401457348640) (lf 3244301))) (node (node (node (lf 1695903) (lf 3342673) (lf 1695903) (lf 1695903)) (node (lf 135801968320663) (lf 136354743648356) (lf 135801968320663) (lf 135801968320663)) (lf 7449731147) (lf 1117019166727536808)) (node (node (lf 10330428900450345598984) (lf 3416479) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1126004372998078618) (lf 123709622493337) (lf 17114783927)) (node (node (lf 14966595743) (lf 14228267092) (lf 14966595743) (lf 14966595743)) (lf 35738356260897) (lf 139103053766861) (lf 141304358953151)) (node (node (lf 15906218149) (lf 119858981978166) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 123709890896033) (lf 3277079))) (node (node (node (lf 10403111059) (lf 3490139) (lf 10403111059) (lf 10403111059)) (lf 66524279136297) (lf 53331750395977) (lf 139104127590605)) (node (node (lf 7969822190145161560200) (lf 11275378728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100906021037) (lf 52232909905995) (lf 16711884985)) (node (node (lf 87046200935750735069642768) (lf 17046839422) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 141300197744825) (lf 69825498701915) (lf 141304359002305)) (node (node (lf 11879702697) (lf 16912957564) (lf 11879702697) (lf 11879702697)) (lf 1477220814650114056) (lf 23891640421) (lf 3408169))))))
set_option maxRecDepth 524288 in
private def p2458062 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cac46d87b3116222ec33484ff0d7d301e19c87110ee1301627485ee98070c1c11b4a998272113c54c4c0184120e3a5ffc2870dd52ff656a86e697f71c345ef4bf991de2fde5c186e697eb22e442b4bf391921ba25f8c57b0b7d2fbe59388ca97db1ebc4694beb856e1c02586cb0d0c392fa63d988e90ead2f9e3918be59642236a5f1c7b3114a18825f0c58517bf0c843a94bdd8b0a2ea45edcb0909a52f66467887095db2bb40de4bd79572134a5eac8eb10d92f4e579889897a3013c1938bcf8f9a22dc4194aa7954e220a5e6c3df0c392e5e22c8b9697970ab45b84b3f855a2cfa5e4c20f05e208d2446c2ad04120e323e8c88d0f4f013c3d387d0978f22944758850978b125c2bd8502978721ac40b821c9783218c46f8890977f1a343a74bbd821e0b7a5ddc677008d2ee61838742976f23540de88058f622012400c8cf10012ebe5908898844f089c5d78726976b2cbc5774bb38cf62a625d8c6df06722d025d7ca8110212c3658688ac975b0f7c3104b6d865a2db25d5c21306862df25d4c5850ea52e9e5c687fe974b1a643b64ba38e9e2e86590888e973f07ac0314b9d8f56224a557caaf11d12e6e14f8700973316242e18b9788b61d3a5cac82705d92e4e15887009723237c4074b8f90a62e3646f889a97172a6c3fe4b8991a61fae44b87ea8c4b1a1c3124b878ac62e161e384c097071eac46647ef91ae1fba5c0c8cd119e20ea5bfc75308ca1d425bec71905b12dee46c87f096f3084c17b82d896ef2c8c3a94b7589a6118c3a74b738f6623a43a94b7184120e525b7c2fd05b12db6109826496d72b343104b698d2a2d9e24386ba96cb0f340234b63892612ca5b0c6db041a0a7c1324b5f902606f4401c7ad10052d7635f880d11d622ea5adc3c109812d66340804696af08241c94b558d1e1dba5a9c56d0e7d2d464658b4f91be23725a6c7a911ba1c9a5a5cb2110192d2638c8333151d2d1e44d861f168b1ea44534b438afe1d4a5a0c20d0532099258acb1510052cfe1048396967b12642a88520902f1ec440b4b3b8612011a59ccb230dd52cde4658b3591be203c1114b338f5e21a2598c7910e012cbe2598b2d913e22e44334b2b84462ca6434889710292c9e46f8862964b2b0c4094b2391922c8647588e8963f187458ecaf311912c6e56a86ec96330f7430e4b1790ae2c5645c88d096271dfc39f4b1191a21bb2587c8d3161b0ffc42cc7af10b12c2e1f084d308ca1872584c871119e23ba583c7cb109b231c4264b05892e16341f084d296070a645804ad395a6203a580c307072d2bfe10686db053e099a57ec7110efe2bee183874095f30f84344861c95ef09c4111862115eb2034579c8eb11492bbe1d8860295d31b5c3c184eb0e012b9e05084c495cb1c3c24a86be95b711045794ab58cda19a2556c66d151a19a446d8a9591d622c23adc6d70f021db239cc7030e0e296456d8a950e721d6c56d870b14b61c1c52c870f148e1c0c4b5893512220c0417f8047155a148429186c508362ba43bb4aad8e0e2964180896b12220bfc02387390eb62b6c3858a5b0e1e291c3818935059a043c3bb86c50a3a107400547398e1e291c39c810712d62b6c3838a590e06244457282ff008e2b9c33d873e8e7324d43878a4712222ab43838a590e16296c488896b0e061c3c5238adb0eb624d455a834515de149439c874506020bfc023841d15520b7a39cc70714b21c2c52d87030e1e291c49a896b156a0d1439c82da95df2adc3b7873f06020bfc362804708861492576c8a511d61ff23adc70b14b61d6c49a896b0e1e291c34b8ab48eb72b6c3858a5b0e0e29643878a470e0625ac49a875b0ec62ba42398523059a1d0a3adcadb0e16296c3838a590e1e291c381896b12222bb45728301008e2bbc362875b0a3a2bce221873e95e31b4c168852095df1c2c52d870714b21c0c5714aed8e0e296417f8ae595b61c1c52c870315292b6e3858a5b0e0e29643878a470e0625ac49a89110abe158402382ff15b61b1c5728ae915d62b9c3b84aeb8a220b6a574c347068a018a573c70714b21c2c3bd8a5a95cb2b6c10b89351222002c36986c70e1e291c3838a590e16296c38185ab083e149c1698ae38ef61dc256dc70714b21c3c523855f12d624442b0804705fe1c0c56d82d695c312bc1ec8adf87560ea256dc70714b21c3c523855f12d624442b0804705fe1c2c52d8703126a0d1c1a28063156a2b6c3af8add8cfa1d0256dc70714b21c2c52d870315b31dec56bc6950ed92b5644d8ad391be232a568c2430c3e2b3e40f8acd917222aa565c08b04452b2609f82d8958f043c2904ac591a217f4561c7ad113d2b0605c8244957f1af455ec3b1095d2aee26a84b115732abc4364ab785b21b1c3b74ab58b5a16ac0314ab38f52218c2584ab1895e2abe3d98860955b128424f800a9557157c0234aa9842e002a553c8d90fed2a963e487a580661e943de4aa391962a863d4880f043d2a7e1218a9d91922a6e4758818953319f40234a9791921ecc452861e952b1c2c52d877b0e852a4e452861c9523043c0054a8f841e0bc416c4a8d85ca1c92545c3b114392a2620f83a8950f1e94542c7c9009d2a0e3918a818f56238253fc8bb11d6232253ec3d90c4129ee05384c694f30a1c4eb4a7793ae29d614889a094e729c44eb8287137529c613a827b137d) (ReplayFast.packedGroup 6 0x22643d986570c7e256c4b98caf0922124c24b895f1a26259a68dc493095d34662bd85bc9a2f2f544064d158bfe22643d988a51a09344e38b86d709ca250c4ad87a30bf6014401c8037006a23ec3c08d130d06156c264874307a20e6c1cf80090a4a1b5416881109a2701d403986bb0cb218fc342894712e600741ef861d114a1ecc428889907fe17fc1d5866d0992156c4bd4c7998f225fc3858cf51a2317fc687cc43113133d603a807300aa014c33586f90c7e1a7435d4c7989ba25ac03a80730f0218fc4b983df195e1ecc44c85ff0cd619b435d897b0d0a33bc63c855b1156259c3d6857b10e6134a657c3df0f021b5c43688a509a633fc30e85790e221a143b647a3811632bc4a18cf512be1e8c2768d0e8f4732bc4a18cf512be022c3d1896b09d2343e4b1895b1a1b124c685c3b117691e8e4b185b912ee32bc4a18cf50f4613ba684cc2f07293346475880c8f470fcc657894319ea022c668897b12be124c03286e71192232c3d987a910da23a4431889b1a0e17fc65985290a8219ac01987bb19de1e8c4bf88490e1616143a784d30d161a1c1f24cf5811633444bd807500e6139426f80a7097625dc4b1896b12961b9c46488cb0f661ea4474880f113617fc3358cef12fe1c2c2c2874f0d0a1a1c35d89730c861e544a38957052233d410e8cf385c21d12668c7070cda33444af84e519a733e44bb4cd199a625ac274896319a2256a669c53f0e4623843d588651a0e258a657c08b19e632bc67c8cd312ed341e24984b099a7334c4b5897b0e0e17fc44c889d0f661eac45288e10e4614fc4af84e112b6258c37c8cfe9a0705cc2e14cff807200dc2fd868300ea01cc35d863f0d0a33ee5e6897299f32ff42ff4caf99f21dec0678caf19f21c4401a88fb19f61d0a53fc6bf14fe1ba267cccf3195e33e467f8d0319fa33d43a14d058c7e337c4b94cfd807200d467e4d03819e32bc6798cf919fe01540288039006a23ec3898743097602b4004807d00f210842da852699ff33fc4b38d018e2615543a14cff80ea01c402a805109f233fc25d85b70bd933fe27c808b00ea01c402a805112be12542db85ed0a5212c4433889f8f5a227c2ff4cd399a6258a67ec4bb0ae133e667c878d12ed33ee25d80b1015a084403c82dd12a533e65fe85ff19e732bc067866b0cda25ec679878d0f2633d43a284bb09e533de210852699eb1c544a94cf3995e19ac336897b197a033c03a807300aa014c35d87470d3a12ec320863f09e932f6388877b0e8132be65e866d12f632b46574cef8e221dec39f4caf995e25dc170808b19dd33c6388873e997b32bc4bb82e1011632f4677c94b051a338e10e8c73101d32f617085ff113622743d487ab119623846718cbc99db1c1c3954ce3860e255c66ec2930dd932be4b182e1019e17ec01a88fb19ba338c3358caf0dea18fc25d8735016202b4115800900fa33ae2fc86d499d332b44a5483d91ea0dac3d8c7b11079339e210852499cb23a43d988990bfd338e2ff88990f66229432b895b175a338631f897299bf0f7c3124cdd92f6336e3368cb919b3238466bc7ab113a17fa66ac5850e9d334e27384dd12b6257c668c493199f0ec45974ccd8e321dba665c0b912852a06540889c99930a7c1068234998f01cc03781ab03a9331618e8c870725330e14c8396998314a426443af875e17f265fc07500e2015402887930e7e17b438887130b6d32f64bd8cb98e0e32e265bc0f3196d18b6316826a99770eac2644cb98cda1c9265bccad047532d654e8244996719bc1d985fc9963206447587e2995f01d4039805500a61e3439f86bb0e2218fc34e4cad85fa254a655c20f12a532a61a18952994f1c5416b4ca589ae0fdc06e4ca382ee023406d4ca182f22a96552804e993f02e426b4c9d8172091a549c8eb1525326e385868706421d4264cc175063e0dba64bc07300e20a1c13a8c3f12ad2d8e0488b62992b22ac05c87ad103e091a649c5ff0cd61dec64486ba99232bbc32d895a991f1bb4646c8c90f662294645c6870c3d3226342861e990f0bdc4a94c8595461bb2641c7bb00653206577895a98ff15e43ab4c7d928631ee048822298f31a3c30e897298ef1e541c94c75850e30e46164c738f5231c646586ea98df0ccc16b4c6d91c231ae3d5881104412a0e54188cc98d30ccc1c94c678b12013a632c26d0dd5318e2498c61812212c262fc649052a251a62ec3b10bf9316e1728220950f00cc2cb8599150e1ef262cc28d0dd5315e3cf895698ab0c7416b4b2f965e17f2629c6ed119631463d48c4f913617fa626c97318970f7c2694c498cda17fa623c6e7188b2324621c7b3188322ec35f4c3f9862253a61ec6e7012230ee4698b33096130e647087ab119a1baa61bc723186b23743d48c3391961b9a618c339072930be1998952985b0b943934c2b952e1bb2614ca831139309e1d88c258bfa308e59684ae984302441448222862b0e6c21f83d486270c540208312983f12642904b538f2a307459d867b16a530763a187410ade2eca60dc223044a09b4170839696770c2c59d4c198542098a60acc15182f15a433f873e982b2d6439f87410ad62cea609c44b079d303e22583d49817302c33f8681181d3046605867d0cf6303e4588047181b0c2c3a14c0b8e7e1d0418488b098130a24555c01d01c122c62b08aaa89ff)) (q (ReplayFast.packedGroup 6 0xc44161834305bd354648f88fb0bee002a6a7cd4b049e257c4b184930af214a403a807100de171c55d87ad18be25dc4ab8d450dd6232446587b30f5221b443184d31a0e12bc1ec808b075603dc208894312b634c404883df0762253c4a5897312de1b7c6a6c20d0be61b526a5c05500a200e401a850f0aea1c442db4d4580e201bc136829301fa250a62fcd4512be258c3d68977157615e42948c5f12861b9c6a4c49300e601c446488cb0f661ea443688631a62341c4a7809112960a646a3c395065a254a695cd4512be258c3d689771576124c2bc852900aa01444b585b51a56255c62f8943187e1bac46488cb0f661ea443688631a62341c4a780911762252a61fc07300e209b41408c3e98bf01c40378c5e9a5701c40378d2a9a8b257c4b187ad12ee2aec2bc852900e201bc02a8051007200d42e5896b0b6a15dc3bf89571a5730844a18c5f81fa03dc136808b1a6530861498b9d82f61bac2df8b9d11991eb602a8051007200d43d685cb0b6a1de42bb47ad92be01bc55d80710f5a03f44a1870112c6124c2bc852900aa014436386db0dae253c4bf85b50b6e34c42aa886d12f61ecc382886111b6341c68f87af85c21c9a3d6cabb12c6257c2bc852900e201bc1368c5f0b961eb44a587af128603dc045895f1a56258a5ebc4930ca218e44ad897307be21a65eb8d068f5f1eb44a584930122341c43088690f661ebc43688151a62253c1548c21128d350e4b78d3f8756180a3d6c49317360adc4a789430172135443688730f661eb443088ab1a7d350619082489a7f34fc4ad864b157a25ba69fc07500de19144b984af0c420eac1ec841098bf2aec4af8963092615e4294805500a200e401a896b0b6a15dc3bc8c5f12962e6c15b82b1129e250c4ab8d3d817205ec26a8d3b90da1ecc44785be98bf257c136807100de317c4a180f7011634ae5958d0698bf124c0488d0710c2218c3d987a910da224426a80b9129e0a944ab8b2982f616fa55dc96312be15e4294805500a2247c01c803501662aec4b585b50aee2ca44bb87790dae34ac380894b1a7a09b44a180cb01220a94683895710c605ec3d487e501b52ca64b180b3092601c40378b2909aa022c4368c5f0f66252c46480911a76250a55dc0b312be258c24985790a5201c403785cb1a56252c55d897709aa2ca4436808b01221ecc4a188c91a752aee4af85290af2172c695894b0166258c2498d3d1286024455d4d3d80e201bc01a88fb1a7a030415580af01fd34f6059895f12c6124c038806f00a2247c4a780cd00ee03fc136824710421ebc43a84d49a5701c40378051123e34ac62f89771736032c15b80fe98bf02cc4b1849300e201bc028891f09aa21b43d98861119212bc62f80cb1a77319407f4c5f875634d410880090182250c6328c5f12b60ec44b78239033a251c69bc2950dd9317e03a806f00aa247c20883f118be1bb269ac07100de014448f80c7019a0a7407f4d2b8166258c0458b2897371b6c5cd4b2989262aea127c95f12c6124c2bc852900e201bc02a8051123e00e401a850b0aea16dc2b8877d0b8e34d4594824f0166020c0668d2d1a560a7407f808b157534ae4af849300e201bc6938d2b01fd31ce5ea88c8849f257c36286d31a6e09b4038806f049e250c07b808b1a4e341c5f5886318e625da127c95f0d8a1b4c69b86cb0e8234ec683808b0122252c11d8d3d04da1b2c3a08579063a1dac12788750f5e208469f8ac1129d34fe01b88fb053619d40d14d3b92be1b143698d370d9634ec69ec2d912a534ee43087b310da15e43b5824e9a7332a44a7424f8d9e1b144af849300ea01bc01c88fb09aa134c05c83d9129e093c31a897307be256c2088611073a0f5269bc07300e201bc380839701fa25dc4ab89430526347c699cd071a5331cc4314d1f8116024411b894a9653142c01c80350ae2171c2ba805100aa16dc3be86d30d961b144af8963092615e4294807300e2347c69489431a5a2ca438083951a6625dc4ab886d052634be3d98bf296532ca443687b310c232b4631894a96531dbc170849300a6247c594894b09aa02e44a7826b05361a3c0d84b298122341c5948d2e9a6b014401a8087022534ce132894f1a6302e426a4d2f84da0882696c051123e020c0634d2992be258c249807100de014448f8d291a4e03dc07f80b301060334695c26d055625dc26a8bed90ea2fb43764d2992c601c40378051123e34a407b80ff01060a740664d29892601c4037808b1a55347e362895f12c6124c2bc807100de347c4a18d290116349c695cd07045e218407e8d218f6602cc6904d2980e201bc028891f01ee03fc12880830199349e01a88fb00fa02ba68fc037006a347c4bb87011a3a0dcc4a5831101220d0c683894f1a4b218405c8d238f66348643684d49a3f0b8418e8d1f12ae0ce4183894f12960a0468bc0b90122135468b82209a3f0a4c37588c9119623343d987a90f5621b4431883b09aa341c068836a9a3b1c041b9805300a20bf45cd834c9a2b32ac36a4cff9a1e2bba67ac2e1043d31e663c897f0cae33d468a895a98f331e44bd87070cda17fc44e87ab11c233fc4ad84e109ce257c4b5853f0e4533fe63c8cfe9a27168c2f64cff8df225ec33685ff11321ecc4528cfe98f31be43888d1d0bfe19ac39f865712b62bbc4af8c79096e344c24b89669a3b) (ReplayFast.packedGroup 6 0x1b1c36b86df12ee253c4b180cb019a125c2bd80ed00fe13541ca8b6f10da29c469748958166014448f831d06660d0c4ab894f12c6032c24b857b09ca13544bb887504f61eae44b882104891ea644b88948ec700e401a87630f0e15ca3b1c78712f6375c1a1894f0666255c3af831d0e3202c4294891f007200d447d896b0aee12643b186d51552083c169894b0a4e0b94137839b0e0e1c9c46e88e10f521eac41c88cb10220dac110817b0116250c26384e50dd625da3b1cdd70686253c19989570ec61c64058875b12ee09ec375897b0da21c64294891f11f6232c3d488dd0e0e1c8c393866d05c225bc2fa8a9105b933de004810f19ed378e208895a9baf1e046eb89770ef61e244bd89570e3214a416b8213041e253c4a58a711bc30b946dc4ddf846e08ec0ce82c69bbb124c4b14ddb816609126ebc73b006e00d46eb87890635375e3c08dd7129e1cec178895712f60b844bb827b0a5236e26eccc390e4d375e38c80b10dbe1a943bb4dd58426374e1a18dd18e320b5a6e7c07100de0adc2728d989b9b125c6984dcb8f56204410f4dc989ca13744a18d3d12d5332e13682bd199609123d9c7b31032091a6dac5291b7536c63c2807300e20ce46d2c2a5072934d613d82931a8a253c4a180c1014e34d23acc70712f502c66d88da50a5201540288db50b961d943c087890eb216c44bb89570a2202c44a7827b0dd6232c3d488dd1b92254c10782de9b9325ec4ab894b1b7b1c1c61640b18af236c46d28db50f0225dc3c489570a52172c4b58c211286014402a85b10a2202c43b2875d1b7a00dc01a829d1b9136f64bd895712c630844a18037006a1b9c46488cb0f661ea443688dd1b7a372618d8dc79756254a6dec20d014e099411b80b305c2135435e87269b6b14a44b18da51b6225ec03a80731b7a25dc6da86bb0dce19ac6e2c8cb0f5223746e1c7070e4536d64bd86850d1e25cc38386e71192232c3d987a9114a237430e872307be36d26dfcc390e4536f64bd8dbd0d0a1a3c6df89729b8319644a34dbf8e0e192c30f896f114a19b43d988db0e4536f603a8073007200dc35d864b0d0536ee38387269b731bac5a6c8cb0e0e2d326dbc21305bd36d6336895b1b6719344b74db181620154028855b0aca16c26d7c6211b5b369c4534dab89aa36a64378da78f5222f435f4da58162015402885b50aa216da474c70500ea01cc37488c911961ecc3d488e911ba1d3c3918da38d0a19ac35d46239ace188a6d0caf311b520763d5881d048d367e4738817043d367610782d89b370b841c64d99814e03fa6cbc70500e601c41ca8397063a0b843a98d9597ca1c9a6c9cbe50e9d364640281c09b1f16fc3938d8d969e2242627c7a90cd6313a6c5c07300e21dfc6184d89863a090a6c3c21305ad35e60458d789b0b206445282430c3e0c74342876e9b07083c16b4d81852230aa6bfca970dcd35f61af85be9af7044c16f4d798756131a6bbcd610da935d64a9894f04260b626b9c6bb1ae319ac2fe4b07960e013a5a2c6bf0c3e2d1445e4d6f848635b64778d6b919e20726b4c61f1acf23bc6b2c8cf1151358e10f8d4f964a2bba6a5c8f3166612ba632cc4310c1317e69484b098831c346204b0380e601c402980510f5a0d5c1c94ae18dda22ee46487b311762b9255dc07300e209b413d8b0112ad1eb603980711605093e1068b6f12a502c62bc852900aa01446a580b112fe16d42db85c70aaa144455d87ad18be25ec4bb89570e0a351437588c911961ecc3d488e911ba2f7c3a98c2d0e4e253c18e894b05c2254c10682d8816300e401a80b10aee168c2ba40b1849e257c4b184930af214a402a8051123e23ec6a785b10a1a144405886c30d8e1b5c3ae86df0ed225dc4a78ae100e601c4632839512ae34ae13d86ea95c323244658ae10f661ea4436886309aa341c059808b0112002a058c05100aa353c2d8850d12be258c695824f0af214a448f88fb01621b446af897709e6358c10682110016033457086eb041a253c039807100de09b413d80f512ae08ac3bf83969ac725dc36885790a52247c47d894b1ac6253c10a800b15c22ffc375895704da1dfc64b4d63929625dc36885790a52247c47d82750dd62b84554895295c3124c46488cb0f661ea4436886315c2134a6afc9630c96357a684c21312a5324605c8d31048e189e43a8897104102c61278d4b0daa014402a8d4f0b62144469585790a5201cc038891f11f632443bf86271ac617d400580b109e6342407980ed011102c6028891f006a23ec6b282bd05620a9406580b1011135963bf807300e234226b1c9631a9e34ac4b78d6318f225da6b1c95f12c6353c69584930dca13cc4b789730efe01c403787a31ac2358c07a826d0dd6232446587b30f52229445d889b0c3e1afc33085fe9ac701cc0388051123e03b461880cc9ac300242fc46278efe1b543138c2f0edd355643788df1179324636a8963192225dc6aa85f31abf31e44b74d5592be258c24989731aaa19444ad8d5d87be134c6adcb6b10e5356645586209aaf218c3d488910b7d35564b9895f12c625bc6a9ccb70cae256a65bc49307be0ec42698ab9095d32464af89630dca13cc37386e5092601c4037891f006e00d447d88c911961ecc3d4886d10c6226c26a8d070166022c04480f5001617d44b785ff192219ac0d18cbd196e))) (q (q (ReplayFast.packedGroup 6 0x1d40768071006a00e42b985ef12ce25ec384887112de14a43cc89771bdb1ba46f2c8cb11be23746e4c66d0e4536964a38d41803a06f245ecd41129d21c6058807501da01c401a8039117a15cc2f7887112fe1d8e3b1895290e302c403a80ed00e200d401c88bd0ae617bc4388d978f3225da438c0ed117a00e401a8967016201d403885730bde258c24b858f0f3e255c6cb88ef119e21c446684d50dd602cc6a24d97917a259c4bd870912c6163c3a78bf7117a25ec4b3870912c6125c2c7852910fa238428086630e4535d646f866b1ae723743914c41863a0c846ba48bd81da259c058807500e2192c4bb88bd11d218dc326864f0ef61e544b5897312b6251c4bf89570afe0a4437888c911d621b44b1849718952aa624b88c911d6310245ec8bd00ea01cc5544d498e221db2697c57b12c534b63738bef095d33864ad807100ea33844b58963092e15ec69786f117fe347e69a894a99c31df42f748e98f2617ba45ec63700a601544b9869d0c961934327897712b6251c45e894b05161bb446888b9115623a44b148bd8cea192c4bb864f128e32f434283071b02255a076c0ed12c5229600e81c08e6b2f0c258424f8c6e1a72076c0ed0bb6259c0588035007214a424b824f12ee1374273895f0aea256c39a896f076212bc43088eb114a22f44bf858f196e338245ec6d70e2223a43b6477597b61d3a39ac24f12ee00e401a80ed09ba15d4275894312be259c24b85db0a521dd44bf858f117a252c69c89570e6a253c5ebc0b904f234c419087ab8f5621d239acd391286014c02885290db60a7c1068bd70116347c11c873505fa182c36a83531a5a2d8245ec09117ad1dd6076824f12ee13ac4a18039006a13742ba895f0bb602c429486d70e221dc418e88bd1b62253c69c894b04e61dd269cc07300e20ac458048bd81da176c01c8035049e25dc26e85750e2202c436b8771063a13ac4a1895f0a52255c4a98343129e09e43ba894b05fa19d43a0477581720244683824515362182127c96701da176c05880350072093c2c7897f0eea15d438888bd129e33f636f8ca999521dc267dc2e10e8122f64b3858f12fe2aec37588cb11be22f44b3870f092e1afa64bc4d10c412aee1368c971576252a3e5c7cb009d30de46f88bd15c91dd64b3824f0b1e25fc07685db0a52136c2b2897b0e121dd2474c6850d1e33ea3bac95b00ea01cc3ba86bb0cd630da3bac6850d1e25cc3b9c3df163e1b9a22ec7730d821dd2127c0ed12ce125c2ed80650a5211744bf870d049e1bac46588cd1192237c46788eb10c621ec477886d0a061d3c3a984d309aa118c0a9804f0f9223643f88cfd12be1594474897a99fb341c617c11b0205093e22e897f01da176c4b38529185e09b4386849700e601c46f288cf10fa23bc281875302020c741ca8957050e09ec4a5894f12a61c5412747ad85260a041468957129e1eb44a54c2f84da03b42ed8035007214a44bd857509be365c4a1829312ad11764b3849701da176c01a803908ba30bc2ba84df12860a4c61fcc3f12ad30be2ed826d192e252c038806f0a52159455d895f129e362c4ab829312861b9c46588c911be23ac431886d1a0e135404586ef816603d222ec0ed12ce125c2ed80b10a521bac46588c911be23ac431886d09a611742b2871112be341c61784e912b60f7c3774c2f92be1c4446488eb10da135446688cf1076250c6988d4901a2253c4ab86df0eda1dc418e836b05c21a7c3a0445d92ce125c46488eb10da232c46f887b11ba03b401a80390a5225ec2ba870909be1c9c281894305c204046988dc7129d03b64b380b100e201bc01a803912d615c42b98cfd01da30bc07a84e309ca09b44b1895b12ee125c2bd845d12fe1bc4697c711119223ac43684d307be1dec377cded12e61b743b6445d89ca25dc4b184e312b6033c6d2870d0a52125c2bd8b391752054c03286ef1196232446f88eb10f621b428084d308ba0f7c02789730f9a34bc45b87950fbe255c5ef80bc9a5f01d403986370dde25bc46588cd1192237c46788eb1136224c477886d0b7a1d3c26983f50d0a35ca617c96b016214a4697897709c2256c4b184970af630bc31f897f12e60f7c2698873117222ac6824c2f8e221de436b8771185e258c6e48d389bdb1a1434789731bd70f7c6f4c4d310e622e4455861c9bcf19d465e4c2f985e255a697cd2f12fe250c4b580b10a521b9c4b18a91919223ac43688cd119e224c24b857b1a6216fc4a7817b0dbe2a42697c52912d61b944a1896309ee0fcc6f288cf112623bc6974de5919a1b9a697c70d0afe125c03285bf0b7a05cc5cb804f0f8e235c42d8d2f1196237c43d850108521202697c5bf02f6255c5d4831d00e601c462c894b060e31da076c0b301da25fc6978da58e1a15fc0328529019e13944b18977092e1354437886d10ea237c475889710f6223c46488f30a0616fc2de8ba9023205145cb804f0f9a1bc445b83610ff205f2697c0ed12fe1c342bf80b300a2247c294894312c6032c24b84d510da21d44758897111e23244798d2f1b4a25da6ebc6850d7536960398071175216fc18e817b12ae1e446d24d2f80e601c45d485bf18b20c740bd894b12ae0c1c14c838c980f2e842df4aa98cea1aea076c0ed12a52a464ab88958efe301a076c711016602c4039807100a2247c44a8dd70ee2) (ReplayFast.packedGroup 6 0x39c61ef8e0c90db21b43708a310db628cc36f8a371cdf32343734b1d963a1b9a736c47b082139a638d82de90db21b432c8a3291570b84392486d945239a451b87190542084c13181ab146206a45b680b30dce234446488b911d622ac4368e6d02c20b7a736c92f12be018c7368c890eed39b62bc85ab09aa39ae24b8a2a9cd30a841098263035628c434382a10426098c0d58d7f14612eee33c8bba9aef021c6bb4e678e0e1c9271cc04f1c72201a424c8d7109139960d5826286a312642ad8743183e0d3e28e81e102622b6c023426986a201741a7426184d21b1c1304e6387be1b9c63984d89cc3238444985450e4e048c2df4e5f864a39762cc87529cb715bc2b680469cb315a42b580469caf160c2e1845709a539560b583529ca72dac3744e51847208d409d80ac9c9f0cdc06182649c9b1c5c38d8a009c97294438c89f4984b12546124e4987ea16f25c7cb8f07fd2e7e00c8b9e9c8f1a5c1a2876e9c8b003c00984c6957b125455e4e4387623682572c3b115ca17f456188c09c83111c35d4e379c6e17fa71fc93b00c538f636b8a40874b148429183a5084138ee0988524927324e448a800a974f2e9c0de4e3991ae1f1a71bcb25043d38d61ef8e2e9c670e6c2104e31949a138450d4e2f8c3a37965e985fc9aab003c09d8bb2961b1afc6aa84d2913700741ef8b0c90c7003c00984c88ec725cc431897f0dba03b438b884b01621a3c3b1876c90c7212c4bd8705156225dc4b785291bca1b9a425c96f113625cc4b180ed0ab6257c2498ab10aaa25ac4bb85290dce34b446588cd11920ecc1d888df119e23ac431889310da12c442585851c5e25fa425c06509a616f42df845702420f943d2884a9c5f02c4700489b956225dc44d8e0d8dce2dae5b588d09ab3013c05e87cd116e1f7a44dcab112ee226c649c86d11d62aee46486e69137258c076855b15621554294897712d63564277896f12be124c03a80731576255c3738d2d119623441d988df1172226c4558e0d192625fa706c9770dce2334467889307c216142de85bf02ea0fcc03284811c13216c6c5c8d70f8e013a55dc0ed0ab62ac44b185550a5225dc4b58d5909e6186c4af849300e201bc55d897f0b0a1b9c26a88cb0166237c43184b1011603d41518e0d129d2aee4b7897715761ba446588df113617fc3358c8719792aee3bf826d1576362c4a74da1895e2cb43014d5992be124c3738d2d11a20eac45c8de31ab1354e1a1826a9a0b03446834caf8ef21b5c6a44ab1956203b4682855b12be192c4b789630aaa25ac31f89730a5225fc2c28d52956303b4682855b12be192c4b78963092618fc4b985290cae256c1d88ab1195d3416076863f12c602c4294864b0cae256c4bd896f1c121c0c38b897f0cda36846824e0992de25cc32b895b07be382430e88a71c5b237c46e8e2b8e0e372266ac70519a938a638287229c1325cc342875b1c11378e03a806f07b20f7c6f148a9919e22a43104e2785c21caa712c64b12dd2196467886490e31c144384e238926309a44ec8cf11391f9e46787e69c431e143804e1f8642384270ec79b17253846616826f1c2136866d0872290ab233c42a4e1b8e3638661098e17865a0b5a70ac6370cda25ba6edc31d1bb5384e34387509c2323846b582449c1f028411b4e0d92fe2c0437588d1117222ac6458972960301cc038826d04f609d44ab894b0f2a2c02411c83f1045382e58f86e89c131a1c4bf4e078e161d42702c2f705ad380e0ce81d49ae702140884cd1812212d248fc8fb123e002a548c051006a084c10a811091d3083436a487191be35ca3f8c0b3048d03b6058807500e200d401c80ed0fe215c447485748fe3258c668897710e215944b580b1152238044bf89670e1a019429484970af637f437388cb119a232446f88cf11d621ec449886d0a02140c2df84d508be053408c804f0f9223643f881029c031dec34786dd1a9137f63868df895532b344394a9199a225dc4b988710aca25ac4b38aa91522258c24b8dfd12fe1b7c4a78abb1bff1c3c53f4dfd8af61c346fd4ce196461d3a554ccd112ee21c44b3877b12fe258c55486e6952333444bb897310e215944b58967016233846fe897f1a921a14668897710e215944b580ed12ce02c403a807100de14a437388d1117222ac30e83d912c60f7c548895b1286104425f80fe9bfb1c342bf8dfb8d0e37e65fc874e99c333444bb88710aca25ac4b3826d19c225fc386857f1be31ba446688cf1b0b23bc68ec6870e9d3386670894f04da33444bb88710aca25ac4b380b1006e00d429487110ee2352444a83430d3e1d0418886e9053a258c548894299c309b4668897710e215944b589670162014c028823f1a3a25fc38887711a92338434f874106e60bf41a64d1d8e1a15fc37488cd119e23bc3a98bdf198a255a670c23f19a225dc43880ed12ce02c438887711a921a7c3a0837312ae0b0c32d8ce099a321c407680b1006e00d46f88df912fe1c4436b87710e023524136868f0d3e25cc3a082e106e63474188894b0686253c10f8cd11b0937e6438856512d6259c2bf870d1bea18fc4b98df79ad21d3a6fac63f1be71a1c4b94ccb9996258a662c07300e233126f8c78d10e1347e6b3874e90e303b401a80390ae602c403a80710bde21c43cf879912ae25dc1438d1e9bdf1e1c4bf48718162)) (q (ReplayFast.packedGroup 6 0x6c00c86349263369c310892f899e091a496c9e305562652495c0a1125308e411b81dd0345249e1e884c0924b1e5476149238f2e305248ec71b19ed24663898c1080172434005490f92162472475c90711d5237e48188de91b3246446c48d79222235a467c917119d231e48d88c6918b242446248c39202230a460c8fd118122de48988b6912f23fc44b488b920a222a441c90f1105248638a8b6e91ef0cb45bc406391f6018a41bc8f9106d00560068014805700340154027801a009a014c00d005100860338020803f019c00f402380ce008a031c8f700c5001e0038062800b0014031400b9262002a48ec92f001523ae495800a91bf249c00548d9927a002a46bc9350015233e49d800a918f24fc00548c5925a002a461c92500152306490800a916f24dc00548979246002a445c9290015220e499800a906f2474005405980b2002a02bc0570015006e00d800a803300640054015802a002a02dc05b0015005e00b800a806720dc01947f3906e1fca027c88b009d1fee44587fa8fc3222c3f047c5916e1f123e0c8b70f811f7646387dc8faf231c3eb47b9918e1ee243dc8d911051f5646c87d4905b235c41647cf919e1f3a43cc8df10f520fe47588788fdb20fc3f6487f912e21fa43ac89710e91afe46286be917f230c35f47cf917e1afa3e6c8c10d7d013e3e7804e8f8b1f3402740338f8a00ca3e0c7c1006513fe38384fe996b0a0465a481980e220626bbc0851aed33de2508cf698231e546084aad8e0e2ab2581c3071605328e1428ca2956f1c6455b4eb18dba3ac2763c6e11d8d39963708e649c9f0a8c7274b6f841e2dba6a6c6e11a992de638a8b7883ef01ac0fb41f580d607d20bec06902f90606034818082ff01a40bf4ad98e222b62241c06d09051206036848095e31b345784ecf8e0a2a32766c7050ea12ad63838ab49d971e4475e4ec985622f2273dc2ad1cf534e63c88d389827004c60948958dbe2252607c013181d0fc600d83f087d7006c1f543ed80360fb21f7c01b07dd0f4e00983d280570054015448f80ea123a055c00f015502b600780ac815f003c057420b80e6082a0c9c0710325009e00a8026833301c40cc4029802a00a20cac0710329031e00b80c68197005c06540c9802e03220d7c019035d033600b80cc879f004c1e7419780e2065a0d9c019036506d600c81b4836300640d843d580260f521e8c01307a10f5e00983d6834f00440d341a38022068a0d2c0110349068600881a09ceb01c473a4e33887e38ca725ce4d1c950c5600983149d8f084c7324ec582f60a141b54ebf827e15dc75bc045063532d605c8cb50dd5035632180d49c2717b42f3819109e923360c7839681ab03541998a37063a384c13682bb14661bac46688cf11de3afc7034e1384123adc4af890b1c2628d4761c71505ee20641cb4e13946203541998a37063a1c1432c8e129d83062c1cb4ebf81aa28c41998e929d7b1c547474eb78c863ada6b6c2431ada381a75dcbf91c0d3ade06a879b14620ccc51b831d0f2a28d43828e1394662fe47094eb18d1e333245cc16505bd22d645c88b495332a643754eaf8b0a28a2408c8cf10213aa62c78a2a9167237c4594ea7825a0e4273fc6dd19991f2636b8ccc8f8f23bc75687bd8e0a3ad4345804f0f9223643de87c71d612a6673f88ca91bb059416c486d892e28a242bc48b0bd920663a08a990e85035632c8a331d4e0352407c47b0b85035632c8a3310da276c06a8c011032270c13a86e91196237c4078cf4903303541788c008f771a142bc845c81ab21b44ed86591466196c50b87890f2a1e7c51b8a35145a3aa413682b9055a26344e187bb0e0a1b9c46588df11ba3ad446688cf11de3ab446488eb1032224c46888b910ae257475b874f0b12013c3e488d90f7a3abc01984350872171420180d5048d3ade38286e7119a233c4778ead1126234445c88571196237c40788dd1d6e3aec2c4845b08c616f4200872101ae088275dc7051d6a2574633c04f0f9223643de87c78ce200ca3ddc7050dce233446788ef1d5a232c46f88dd12ba3ac43dd88d70f8e3aec633874e9d77257438286e71196237c46e8eb10f76235c3e388cd119e23bc756868b009d3ae60b785c49d5321b44ed865914661e2451b879f145a1e5451a86e71196237c40788dd04123aa44e182751d6e05bc67a838c9d6f1c1437388cb11be237475a88cd119e23bc756889312ba2e6402787c911b21ef47588eb70c9e28ba1dcc3b908053ade33980329d6b1514759c2e90e4d3ac6392872305d23abe2a180329d5b0c94755c58b0ea53aa673d8a2f0cda083c1788705145a1c8c2978a2b0e360b5a753c2b9131a21b44ed82ad1386316446488eb103209b464e8a289d4b04a411047c38066222c3e14ea38b1e3a8624b84d29d3f1b4c16c4e9d8a5e28aa74dc15f0729189e05c8273048e189c26c4e99831e0e4a74bc7050e492f3e5e7804e9d2b28c4749c687146d1efe01983b50f7e211646388449d230b8404582209087217446c88429d1f0bdc3a04e8d85c20b5a745cc9d13193a2636486d105ad3a1e384852f0e453a1640d82469d071efc0194e818a5216fa73fc8df11ba1c9273ec04f179e0ca26fec57f1bf91ece37487b3119139ee0ce8bc89cf30bc41c84ca785ee329a73bc3d91cd939d60ac812d032939ce0c4810d02d9) (q (ReplayFast.packedGroup 6 0x244839c90120e3083c445506f80020c1c17b821891f723ec00180010172091441088751a623da424b890f06a2220a0ccc1990326174c836c15d0ee141ae0af8196a0d30adc833c0a7046d419602180410d05418e6ad84d6978f0f7c00e8621178e1002830c0b907be007464f887310ee200c3f68823037e037c1b18248a0bf0c341878046a0bb1c3c82dc3df1b5d41664538620a0af21844358a9b0fda09141af80daa0a70bfc1809052a0ab208c35f50539cb6011c226873ea0a312542958c60a09f0b9410f504d892602445e184b2a09712342f85049892e1f3a823c13305b9411636086c705bd410e1368222a0833ee416f503f85ce05dc1b8503d82be064a747c6cd1d1d40ee68785fca0731ce44fb503792d6001446b5035853e098a818c7a5206140ce1578bc8a06311840ab8a84a05f0b941428dca96cb1314263813f16c940b6309861508a140ae0038016a053064407f50278b262efa812c4971885408e00780130995408626e8f2ea03f0eac260501d80da019c2018958a037164c3a7501983ee070280bc66b0bfd40562c78a3ca027310c4068222a023122c2f8500f892a140a806c2070d75402e3c9874295a7024462c8ad304411dd61ed8774a0131e74793500781be40163f68876a007236c41f8500a00331942594fff832217aa7fec49313513fee202839907a13fe624c855109891fa63f48e3a8b371f442cd4ff78ad61d0a7facd6517993fce26e870096b319fc5ac4fef875a0ff27f6cfef1fd93fc60078013121615942654fef80e201d405885f09fdb01c403a85ee9fd700cc42f4fe98d9613127f3cb9708c210027f2c28b050628427f1c8931cc23d246414d0597b221946828f6899e714a46794fe189823f7e1cd843f07a13f766c685c09fb70f7c1fe4fd98f723a0a7ebc3df09b13f560bc81290b7d1fe624c855b098905fe3fc817e8c47186432883ce87bb1a341ee8623177d3f4e1e584c69fa31b6436d89e49f9f125c6d34fcd81663da27e5c49309a53f260b98aa49f833f0428e4fc78126341a7e2c01d07fd3f0e3458f2c9f8305942924fbf82fa1fe63e287f89f7b170c21985be9f7706b431a4fb9825e01e40554fb7812e088a7dacf5915093ece21d87a49f6311f41ed84009f5f05ec1b54fad9296001400388c29e9b3dc46c58f910fea10d47a64fab81a216fa74ec53f1d393ea67918f710b7e3c3e6c581211e1d3e9e09c80fe9f4b2f943a94fa3803a037a7d0c1530292037a7cfc1570b062a127cec54b0f822212792cf25012d3d262a18f489f3702f426c4f918f4a3e445424f998d0e29927cbc7f7150a05f47cac47d0b853e4e2c28a409e5f0a947974f918b123dc45cb85431e2e170a7c7c3cb09813e361e284c09f1705242df4f898fde320a5bac59716e93e1e23184d297b7165c5ed8bbe9ee316247b84f858db218d27c1c08f01c13e0629482e10e853dfe38987430e821a044584f7d8b0a3da27bdc0931ef33a0c3dc8f77804206f27bac49314893dce033806b03813c6e1228f1b017d3dc65cb85bc9edf0fd42e14d219a4203d27b6c67512253dae1d884b49ed3124c26a4f6782ea0daa7b2c4930f9d3d8e04982209ec3057c1c94f5f800e001400c4e3b803a100a1a7c7130e861cfc1a7852086a31c4c2ad87430e7e078424c886306a238ec33f8047026204ec29284c91ebb11c47194e3b8e26156c3a1873f03c2126443183511c7604ec0238adb0a4a01e47724e3b83c212642ad88630e26131426484e1089a0f44023839b1c753d6e0ee81a09eb3150429e87a49eaf12ac30147e997ea1fa27aacb2504452cae0488b2b18c13d4e4b88aa49ea32e345c886031af2088a7a7c08b098d3d360be85c49083362c4204ce199c21ba27a5c52d1e9311fc2de4f4782de0e4a7a2c28b0dd53d0e42488409e83124c78c4f3f827e15c279ecb090e9d3cee29584b09e732ea47628f378f6223d279ac47d15493cce3438da711da1d3a798c49b078a0ea2797c6db0e013cb62ff8a850cde1e92794c6db1e513cae36d84e51e530aac3804f2789ca3c7a792c7d71d053c8e03680690b853c865298a3d0af629224b3c967000e00144414f1f857a1c0278ec1470232040a78dc7dd0f953c666d388ec9e2f05f43e087f89e2b14f4789c3b3095d3c464e3857b13893c3e3fa817c9e1b2dec5424f0b9e160a44143899e9e17269414589be9e133c2413f828b13753c264cf827513413c1e38689f49e073c0c7828a470b1e28ea782c57f0b0a28e2781ca5b148a15ec5284f0194ae14bc5264eff919e23ac45b88df1a563bf65a88cb89df702a418282369df302e426c4ef79dee268414a89849def0a0413f89809deb1b0436284bf07361492779c66d13c53bc60b28112914b0a544524eef82be0652776cbbb008e0f3430c4eeb88ea11c41d44ee988ea0fc2771cee31dcf19b45314ee582ca0442771c5fd14c53b863d1896e9dbf19b42fe4edd93da2f7c4ea4edb8bfa22da76cc62114d116ce008800f047116be2d9805f0b5d3b5e02d80570b693b563828a009da705a40634ed182d20332761c1a3047900ae037802a99ef33dc4d08279130133de14782771309305600082189823264405c89de96f3131c09e84c096df084424e86d4927f1c244fa493d814e03e249dc8830a5e235a495c211125524de0218110926b0044007823c9267) (ReplayFast.packedGroup 6 0x241c83b891b03d2233c1438257001541b6835906d032d095e8528907000600040f488cf0d9a1b1c01d800f001a1bac46488d515362f543d890a701ea02cc7b485790ee20c7412b82451205429e36686c702de0dac18e87710ba641aa852c003000207a446786cd0d8e003c00680ff01f6056c059890d019a1bac12b88c90ee22f542bc8f68a0ef000c00081e9119e0a1c56988fd20ee000c00081e9119e003c00683210dd6232446a8a9b0f6209141b59099816605bc07a50978da6004c0078003000213242ad8565110615fc48850958d2e425265ac003000207a465a88cea1231e745c94d4f9a9e088a7e6c2bf0e0124d666c8a8c84530b946b141e98006000448681e9126a3f34485907b118608a446080910006000431f86570cb224e448488972122088a802d00501b942461ef801d0122124c409880d102a2fd45ea8b330fd6100462584b1181211ec2bc852902de42262f686f90bd108a6000800320f6230c0f48fcd121624d411488d921120af48498906a11307a42758001001e003407f80fb030e421c0664fcd8da6333e26e8e44926b3f3413681e90d8e24d447e84eb0f321c0249ac001000609cc83b422983d2243436686c70da6000c000878f126a218c39f8743121619ac170849304521c0427584e71182242484488df041a230c0489091051223fc3298ccf1225424682683b12121422636687431f9a08fc837890704f20b8436988631216000c000821b1a2e08642bc8af1212e220c83ac58f123508a636681e90f1e24d43a182e10e7e19ac001800104da08a4461864b1c6e244a68bc4931a2d3f262c78bfa926b000c00089351923195c46249358a5224340f485651216124c3258e43122507a648686c70da600ec009800f001a000c000891103d214a47e488d920ea42246488701098e1e4439d890b120e24d44618d5711fa361607f80fb02b6065a648c90d122200040018fc911b207a42948c91121641d436890990cae244c85089089923324448d890d122200040018fc911b241d40f4855b09c2220c484870d092e18fc49c8c4b17b23612844c90d1922246c0f486d321121bfc7224d5782f6355c63150899222242c249826d20ea14a40018001211223048528b2b1185429610682b112062f5c48350a391be083448050a1996e426e31f8914a133000c01f80110bf63db4311508992160aac15e8903120e1c2c8444c91921a244400080031f92236483a81e90a5200ec007800d2132241410782131186240c768909b1922242c84688fd057a41ac37f80f69923426c136890d120a084c48181e90002000c7e488d9122241d4369855b1c8a139444188c1092e324284fc823048d426e48689050426240c0f4800100063f2446c90991da2083c4618779122241d436387010c7e24e484d84e109ca2424460909d87be189a84dc21312060004001820f118614a4366803b001e003401f890b0ae242342d585ad0a2223f403180f5068a065c17b82daa133241484bc6cd0d8e1de43b88caf03de0d1c84ac69500c541d600180010af216142bd891b20ea220a845c333120941d63c090749f93243448881e90a5200ec01f871d0ae61b4c2bb8e4509c2000c00084e51f92230283bd08711bd3f2637f86f90c7e000c000893912121c7483b891b0b0a1c141ef88f907ba22a44498e610b7e3d247e450778d9a1b1c01e803b20ea16ac2d680630d2e391c3b7833b06920c5c49a8c14a0eb1b3436386d3000600fc3ad87710d2e1a54210806302c6149a0f4d0870da6218c4858001000641dc46c8911121a240c0f4890720ea23f484588c304de424e172908fa11e42463258912a11f195c6b18908a11700f401d820f056e0c5c49a50758a7e124c0018001017205ec83a886b18c241ca0f4c79b03d23f3683d890099cf310c46d41e992221b4c431890b0002000c83b88d903d20b84481853f121a1b34363821b04320b441658fcd12361dc46738579057a42344604fcd8a7e1c142c28727211a238447e8bd91f9a422a673c9030da6218c485890d0d9a1b1c007800d000600fc00087710ede15e47688477211a23f407a818519ce16c20f4c9030a7e243436686c7001e003400180012122230c10c908f12360ccc3b8876f0af23b4423b908d11fa0af407a838f030a07a40315091856224d2847c90d0b0a240c29f80010436086484688fd057a422c066815b06620e42846c493157334c455c8c60a1171614382853f09261b1c47c800f001a0af438080f509da05bc48485bf11262244447886517b22d3c59084af09a63ad475683ad07b62a9283bc6cd210e41dc3c8906f0e8541ee1078904a0ef41dc48d890d12221b4c431890b210e240c2498585120e2f5c47e803b000600048458883211a41ec36686d31da203340b08520a11b1b34369819702b241ac290508b8e1a42267a08be0a10f084c48250858a56420e0b785bea10337ac49c507f88e2149283ec00f001a061406180f4a0ef1b34363803d00761de439f874320ee0834109831106721a7c3b750778d9a1de43a1890d12221b4c431890b09261b1c01d80030002240c837890720ee241416587711da241ac83d88c1017205ec698907510ed41ee007800d20f303dc37f80f4a0ef1b343bc874320de1b1c3698003000215e42bd8caf0ee2220c16581ef0a42058c1a6507584f2000c00087ed01b6))))) (q (q (q (ReplayFast.packedGroup 6 0x381448081e9001e004411d909785e22412175c7c110520baa702c903212a425c8658e04a1c342943a150dd8b5a1472866c003007e1082702d0cd0006000446782750dda232c7028da6a19b0cf400180010dae1e143b8857902d2057c48690cf118234c443b88230172000c00090cd118609cc12350cf801e003415e80f4a19b07a40078011219d425e0018001212e425419e90cd12061a1486e90df8f121dc286ec00300021b5c36e88cf1272435c61550cd800600042d690cc9c0b07a400180010e0e2364702888aa1b743545684e058666381286cc1e9001e0044183823aa1af07a4136827521a543560f4826d04e2434e2d98900a1a342943a050cf856208e2866c883092e2432865c7191209432617882d6a12f1c5c84b8882a18f0a3456950c58006000429485551106125425850c3801e00340c884e901ed42f621884331a3542ae854836b024a048468350a98256049c68350a389262432843c5a30ee141ce34d806284af1c2454141e9a0e6246c12b8001000642a446c8795120e421c4818321214607a44678a9f953e1baa854d0a911922a6c12b90ab12221e7c48390a320e642f448d50bf91be084c44550a984ae42ac488879f120e42a4851c003000207a4467828704f6428a855c003000207a446786e7120a41cc48d90bf1706232459088d30f521c144658b4f0e4642ac48986732182162c7b88003000223e410788c31d6a2a92860c7051ee21d3c3a990778e0a23e43a68e6120ee16fa839d0c111962d3c83950c1800600040f488cf04ae1e244839087120609ec854507384ae1e1c488800100061dec46c90bf0e0e41ca85fc6d32163000c00085290a7e218c487507384ae1e24483800100061dec46c8c2d20e541be000800311b2220c54ec4970e12369a253c4970926220c487855b0991095e12b906f0d8e1b34253891b0ede092c481831d04da090c54e90b0894f095c13684a7120e42c44648a9b217b421c48190bb8642090a858c25704da42a2837c25704da42a4253890700060004837891b0d0a2324590888b0426240c1908e06a0df1a1412b826d000600040f488cf0d1e30ac49c4cb5800600042d6890d110630563878fce8b8f125c6ff44a7800600040f488cf094e246c12b826d0d9a1b1c37688d1159a305410682af120623042e3876f063a32d400545c7800600042e34c1584ae09b4253891b000600040f488cf0dda234456686cd0d8e30543b785c78d0a1a3c30f8938894f095c00180010da61b4400980110e16171c431890b20de23648588619000600040f488cf04da1bac4658913169e2e3400180010cda1c8c76d84a71b4d42c6001800103d2233c13686eb11a22b3485889130c6e42da858c03d007e17ec34150af895a088a837c5c7000600040f488cf04ae1b345dc873f0e86230c335867520de244c15090b9112d171e385825704da42a446485c7121609b40018001216242a2855c6d10026000c00080110c3219ac33a872311b142a6001800103d21bac46745c7800600042e388d90ab6220c6219097892e002a2e3c529000600040f488cf04ae09b436880130022171a83bc1491549171e84b86ea84af000c00081e9119e1b4c3688013001e004412b890f099214a42e3891b20ee236438286e7212f232c5a787230cd6186483dc66d122541de001800120f6230c12b890f0b8e246c83b88eb03d2233c009800f0da61324294855b212e159444189110e1a1b9c46488d316421ea43a985bf063a05bc1c890a585ee241283bc003000207a44678013001e1b4c2648529050e1bac44588cb1192084c5a78b211206348446c855b212e2fec4414d218e0a30b22e3d07b0d9a1b1c8529077215241ec8528c15120e004c00786d30002000c12b890f099214a472281e9119e230c36686c70076003434a876d0af2171c2d5891120d62434441849717fe30844648d2111f942960078001000607a4467907b11861b34363800d0ede1dc434b869500c6057c2d68169121a220c07a84970e1e2304621828d17e5095e83d86cd0d8e095c857891b214a30543b787710d2e1a543518e9b00c5305619983391829429612b90af1236129485d86cd0d8e00ec01f8cbd0e7e41bc8558339112a1dbc85286970ae216b403150bba17642bc48d82570002000c83d88c303d2233c01e803b217a0a2c13a88ff11be0824109833906320e3a85ec003000207a464288cea17742bc48d82570002000c36686c705c2222c1998e470ede1dc41c8869502be018a85cc28b18a542d65668c8aa15f000c00081e9119e41ec46190af11a22b3485a828b11fe190c85bcc8b127142d6000800320f6230c85788cb172233d412b8001000641ec46190af119642dc1c7831d11922a6c85a50b797222e3400180010d9a1b4400980110d621864489821f04460b847ab874111b21c146d350b59116084c859c243120542be001800103d21b9c4674257894a000c00081e9119e41ec4618907050e095c17082e511b2222c857891b0dd61c2c00180012163232c6d38493001542b60b590aca15f1b343a186c71c8e42ac03183470ee242b60b282daa15700ec01f8ad9214e16ac2b850a980c6391c1a48c14a14f169c56c50a58d9a1b1c3b787710d2e1a542d48062a0ef0d1c1a58c1484af0004001907b1186241c0f488cf050e095c56988c084af0004001907b1186) (ReplayFast.packedGroup 6 0x222c38a831d194a233c62c88c917aa09bc0f485292186242c7468ad2a187000c00090fd10c6220c248890d20ef15ec69850578006000465288cf1206129c4838c59119641365c8903184de413a778c2e5012214fc110881510222ccc47084b10d7a30b2652c903094e241c00080031de223641728ca504de372c470906f1b793e562c18f949de30004001800b094e241c6528911120609bc0f4803b0006000405c853d121e43f444184970af62f5c26a891b10ee1b5c3bc87111046091418e87711116345e77882de8a7b240c05c84a7120e05ec13788f90122124c06d87e50fc62c9c54d8bd518c609147b484d70a7a15048184ca59206129c483826f0006000448680b9209a1e3c86a809120ae345c8618221194a15e42948815118a1fac27380db02de17aa82bc90d209a435404889030172129c483826f1eda415c862504d9206243405c84a7120e09bc001800111b20b9483b84dd09ce242c4848ca58122124c8268221101a20545ea87eb194941de25389070002000c46c82e5007a00ec10d831b1206243405c826f03d2004c00790770a52430c48784c71ff21b1436588830e12384418e83211116246c16c87831de21dc2861c09117872f0c6315077894e241c1728903121a02e41378013001e132c48580911a2e08842bc880d102a2a6c3f5824501b60c840b7891b0f0617aa7b6c00300020b8417288d911161e3c6f6c7150e8524ee690891a903b1d0438a888a894f240c00180010022129c48d89051bda245c76488c3103a236417b87911276430c86a8d01223a220c460870d092a3d3604890129a4b1254631858f1a4924ee48280010006207446c82f70e2a37b448b87910e8614a40088ec91186129c48d890312223d3487688c1127624327a6c9110002000c7a6800a9a9f02446a74f4d85ee1c543c887430a52000400180111d92230c49d88fd09ca13b44858f6d121124ee2c2871503d2000c00082730172449448790fd11061c3424b84d510de21dc411824510f243da40ec001000624146f689171206129c48d81e90e3a1c147a6890f21ae244401f84e5121a230405c8585103a218c24886cb09321354441893b10de2f645a7887911de1c9c17090f8903b000400180111d92230c38e90d7007e13944608273122224342c284e112121c14294881d112623bc7a48f71175241dc66a481d8172207201fc03b0026003c01f84c7204612642b950d78e0a004c00780030002137486b84c71ff223042488883121a3ea62c78da91a613d360008003002224146f689171d92230c4818f4d12263ea44608273012219444848653112e007488180dd196332c412351258b0a42327d4cded122e129c48d870512060d64067911d122214fc48684930b0a3d047568c4310c2223c7d484b09e9b00040018011120a37b448b8ec91186129c48d870512060d6447c9125113222844518ac316421ea440b88e30cb2225c13882230126024447e911d122214fc7568f4d0e4544966f689172247195c890caef1211447e32c88fea23b13ac86b4c6d98da1c926f6c90503d2003c0088ded12020bc411d511b835e18d288ac6830d7537b648184a7123637b488a8912a2331a2c6c55115a22a445e31b8914a22b09d46474ded9bda09d437488cb171a2e44111821f18a620ae093835911f20bb6176882b0f86444e21c8602a2230c9412281550ea5443e3398601086e1c8a6f6cded04ea1ba44658b91043e1c84629506f92220004001906f12754436486910b8926369a884c325016a0912883c2b9205144163758c7309ad440e05c800aa20319cc5524ded8e0a09d46f650ff9eae369a87ec013001e156c87dc499099143e62bf870d0ea643de281831d02020b6287acb9118f543ce63d890aa1e30bb4414c7c1105143be3ca8c00a1430004001890f09be3fc27b6c7430e8214a42c290a11ed943b6007800d00020af407f80fb030a0332874cda71036090a86bc2bd205143560018001121e13747f850cf8d8a1c02814c00f001a40a2861c00f001a09b4139827511fa245c845c4eb205141be00180010a7e42c424c890e894f422c2534e7d84720dcc11d4e058f121dba253c789094d12de3d782d8894f000400184a711b2240c70290e9096e233c86b81e90026003c865876f0d8a1b7449c890d1da21bb446588c9169e2f5486189112162222c8378e7d0d7a124c393890f05c2132428882d89cfb0004001890d0dba24e486b86ed119215e43a48e7d153d430e2bc80030002168c44184971a62312c47e90c3118912de3c287c91209129e70289030e221dfc25390d7122e12dc47dc6d70edd12de87480011da2240c25390d7122e000c86c88c304e623f486790d511fe191c136800d00220cec0da838103a9129e4818e0521d224340008ed10efe1c442bc800311f6233c25384910d8a1dbc18e833b067a018c2d584a3096e230405c90eb8f5634c225bc00f001a43ac3a184b701f60df407b50eb801e00341bb837301e923ee486877f0e2215e401d803f0dae1dbc18e833306760cf403185ab0b4e23ec47e8f27219e15c41bb8742894f000400189030efe1c4487485791c0a1d24009800f153e0c743b786dd1272243437688c9094e39f65ea835911f2135426980bb07c239f2874ce050f12422c22e50e78d8a1b2c3b650e5989624e27c5c5871f15438e05d84d49c0b)) (q (ReplayFast.packedGroup 6 0x15e42bd84d11106188448a86dd0eee41cc71cc10d05bd1ece48184a7120e24340bf891100060004467826f0dd6232454d87f10a7a23f4271890922061ecc37588d50f62234c3d488d117ea232c5c888f91c721edc542801f1f6138e625288f90faa449c7ca8e391f3d449e0bc835f012e08827cfc7d5094a23e400180011f3e025c11082e511b21e9487e847f110615ec2e14f9f85c60dc60fa83708f67129c48389030002000c881890d02fe2444467826f0dd6232454d87f111a61ea45ea853d11fa086c47c800f001a06dc16187b31f3e2a141ed8f95213213623d9c21b094e06dc16180010006222c38c9103063a1294481890d02fe2444467890704de1bac46987a911962e4429e88fd03d200f401d800f001a1f543d980b3224e03d4171819702b2088416c8fd522530c6c2bd90fd11051ece00080031206233c253890704de1eca893c90302fe129c483826f0dd6232c5c880010006222c38c853d11fa07a401d800f001a02cc07a8097032e056411082e105b1440e00180012206233a652c16f032e05740ac8ca4a24b0b8c0bc8b80a207240c253890704de2a7a87cc1e905bd32962538907120609bc0f48003000232941b550f79e322f7a876c7091859436e16c90cd8ef20c6a847c4610c3941ce34c90729fe309bc8744ca585c20b644454aa383de0d520bfc0010006002c29e88fd1206000c000817f09d62a8c15f8897219a246c36b8783194a1c4468b90db120614f447e817f000213ac7f8890b094e241c137800f001a3b4407b85cd1eda423a68bc1e90076000c000831d0ee2222c2d18d16a1b71e0c36b8d490d0a436c84d4ca58006000446c8707094e241c1728ff11216124c65250cd800600047f8890b0926240c253890704de0c8486688d904861c1482a50eb85ca09bc6e588eea19b129c48389030642000c0008ff11216124c13790cd11061c3487450cd82fe129c4838903064209bc12185551eda2a8440d417f9206129c483826f0006000446786ed11922a6c0bf87f184de0c7c05d824482ff129c483890304de3fc448580030002233c29e88fd0fe213a40bf891b0dda232c5c888c917aa23445fa89090926086c47c800f001a43343db8a8507b6134c26b858d08b202cc44184010e2e007c0db82c301ea17942ee821f05c20b943a188d8a19b129c483890304de3fc448580030002233c29e88fd0fe213a40bf891b0dda232c5c88f63219a24227b1c2e31ec5433637688cb164e23e40018001190a0b8417288d90f4a1df438890eaa1871e1c3b64b818dd62e041b5417f8a7a23f43f884e912123fc448580030002233c24989030b72129c483826f11f20c8437588cb119223545938a9b17aa1ec412290ab0176433486b90c302fe0daa861c9030926129c483826f0dd623245ea90d70002000c4658b9115362c9c19088d50f6242ac12280bb2186236447c82e111161c5454287a521d70eb468d85290e85435e2cb83db09a5433600080031206233c253890704de1bac4658b91218643163c988d8a187129c4839031120535ee38a87448fe33fc40018001119e240c253890704de1fc436286cb094635ec48d905786422a7a6bdc21b094e07a401e803b000600042d18d7b063a1dc4445877d06360b5a6bdc53d11fa129c483890304de086c01e803b001e003400180011af61df437588d90636232446a82e515361ec41b58b7d02de03da6bdc9030a7a23f4253890704de003c006800300021bac46488d515361ec412280b301ee05bc1b582e105ca340446c47f18006000446789030a7a23f4253890704de003c00686eb1192235454d87b120ae35ec3f880f69af7000c000888b0e2a14f447e818702de240c253890704de07a401d800121860b841b5831d0642246c6bd877d0aaa168c28e85e708ba11b486650c38a7a23f40c38903094e241c1378243094e241c48181e90076000418e832105b2246c089877d1a01415e2538907120609bc37588cb1722000c000904f11b12df648184a7120e09bc0f48003000202cc0668161048a059c190888b16fa246a7f8c53d11fa000c00084a509be428446c90230aa2220c3848497094e241c1728ca592062b4e1378b5d043d2a8e007800d000203ec07f888982b6033229ec9030002000c253890704de32944678ad30002000c2538907120609bc65288cf0a7a244444485291546222c38a82e120152cde3a98b7f0b3522260008003094e241c481826f194a233c444890b01222cdc66e48898006000465288cf1206129c483826f1112220c87e8ad391b20b94551caa318b12226253890712062224190891b0002000c445831d0a7a244465288cf019e086c569859f11b21c246168b511a552b4e38c84f9000207a401d8d169113240c253890704de222448680b9092e43aa444c003000215e4444891b0b1e002a444c53d1222240c0018001019e086c25389070b3e236438491031c21167e252803d007615947f8877d0e22218c3a186c521ce0c440cc87710bda0d141a3846d00c514f60018001194a233c48184a7120e09bc62c88c91536090c000800320ae236465288cf094e241c5698c210a7a243c87e88830af6002a29ec4a7120e240c47c831f0006000465288cf15a630840bd8c5911a61ea42e284590f8a222419088cb164e14f463084950b3d2b4e000800320ae236448184a7120e) (ReplayFast.packedGroup 6 0x465a90a511b132d684b82e102fe00f401d871d0a7e0c64393832d0e0a246c36f878919691bbe4648bd50dca129413690b1122607a40078003000200448698939227e23ac37788c1051a240486c913aa27f09b40f4800f002244fa8a2c00300020f7c00550d3a1a6450e32188fea283241c89fc287227b08e4480513b846641e446c46efa05213a4377513989d240a289bc14902961d4a89ac473084144ce3bb86a50ee144c6894817ea25f1c1c546512d98722a32894c32d1209445e0c985eea1f307ac0d850b1a162192c48b50e583da06c2859cb4f107142c688b90e5120e000c000864f112e434c0f48013001e004485886190cd619d446c87070dd2232c5a78725151a0b8411d8900a1631b3c87289070c36000c000864f112e434c0bf81e911f2004c00780110de2232c46888c911aa2d3c5668b210f6243e4480823904760a7417088c12162246c343870b0ea21d3c312832308c2222c6c590b311b22a6439386710a52320c2648549121542c617086cf0d86000c000889721a644ac8589128a2570b84483817f007a00ec18e834306920d2c1b5831700c605ec8538910a1f3000c000864f112e434c37888cb169e4394483861b02fe323448d90f90d9e000c00091290ef642c417288d8a2531b24361817f03d21dbc3b890950d2e05a4893c1b104d542c600180010f0e1dec48888d9216236ea881c17f21f30d0c48250e580060004327889721a61ba44688acd0c3e0004001817f0026004434290e50c321ab4343891b11161b7c19c8ccca1cb1a140bf86c30d921a1c48d89038f12240a869c1e904da0a2c8694eff82ae2f4272bcb6d12091bbe4858909001e003448684f509de124c1ef81910dde135a481c3390edd22e622b848282ff240c00180011172233c72b86eb11922a6c0bf82429a2f171422c8480894f42cc482417f83d205fc17080010006240c253890711160c8448d871918a905fe000800302fe240444590b311b2345c3618003000222e446784a71cae004c0088eff0e0e18643358a989a2f000c00088b9119e129c483890302fe240444590b311b234ac4658b4f0642246c38c87070e4e41bc3c38d16a1b71c1c54c50cd81723da245cc17f120207a4007801104721bfc45c50b383d2003c008908185fa08ea7cfc5a700c522e60bf890103d2003c00180010022222c7cf823b05c20bf446c906f1b763e7c0bf89010002000c48184a7120e22e444581e9001e004411d82fd11b241bc48882390642246c38c831d1cae23844728b830f521bac48b86d7056e23040bd85bf0af21e043b8507985c232e265ac719199a1dc465a90949f3f129c483890311720c8448d87871f3d41b65858aa49f3f000c00088b91f3e233c48184a7120e222c190891b0e32395c0bf890103d2004c00780111a2e1b14486823b098e0bf448586ed11b2124c7dac8cb1f631c1c6d34f9f8002000c48184a7120e222c190891b0e321b5c3c18d16917322e472bc17f120207a413685b29173000c00090b3103e208c56688d50dd6245c31f893911721882652c8f90c42187c2318b7d950a32cc3d248b98006000431f8939121a0f7c64848218a6a1ece38487268e77125429a84b08a7b02ec552417f921a05fc488853d1236129c4838903064209bc1218d6b11de19263858be08a7b05fc29e88fd0436129c007800d0006000444586490e761ecc1a380cd20f11ece3d984a7043605fc00080031116192439d853d11fa003c00688b901ee208407a48b98f660004001888b0e32058487c48218dae1c6437e88b90ee11ece3d9882110ea129c10d817f0002000c44586490e761b5c38c890d0a7a23f4007800d019a03dc07a84e509da1bf448589090f921dc424990730af243923d9c4a7043605fc00080031116192439d800f0a7a23f400687b301ea03dc276890909ca1bf44818907121a09bc6c4890b09261b5c38c800300021f243b886850af222e4839908091731c640f488b88f67192436b80010006222c38c821b094e00f401d80cd1da2059c5be90cd0ee11cee36b871903d200f401d819702ba056486d906c8c930004001888b0e32240c486817f122214f447e84a7120e09bc10d81e9007a00ec007800d119e1bac46488d311aa2a6c3d487b10c921ecc18e8ca5121e408c294873b01ee05bc0cb81590b7e44a416c473b8c9200040018ca5121e408c4458719094e241c467890304de1bac4648a9b11aa1ec43d9831d043600f401d8ed116fa0c6c39d87710d8a3912652c0010006129c48388cf120609bc37588c91536091c48684930002000c4458719094e241c0bf8911119e240c13786eb11922a6c46a87b10c921ecc3f888d30f522f5429e88fd11f2003c00680b301ee3e7c0b78e571f6a16fa3d9c90302fe14f447e84a7120e09bc01d800f001a09140598ca501ed1926481890d02fe24440018001119e129c483826f0dd6234c3d488c917aa14f447e821b0f66242c32481b705863ec42538907120609bc486817f12221bac4658b911ec6232454d87f111a61ea459380010006222c47c8a851eb21e9485e8243048e3e7c2de4fb18926003c00685831cae42647b446498c9223fa333c34505ad19260bf87b309de129c483890304de24340018001119e1bac465890b0926234456686491272369c333861e9f3f0c7437588d1159a1c640f480030002))) (q (q (ReplayFast.packedGroup 6 0x2ccc25785290a5614fc44188d90e261e448704f558002000c65a88c3121205fc88e879d1182408448580911eaa05fc3ce90211b1a242a84cd0e504c542563789093a136232a7edc5e11ca53e06858891308f6123448483b11fb53dee2c784d491ff19b454c465d972e120a2cfc1e9001e004489e85e10006000432e88cf0de2234440188cb17222e3485889130b3e242c7bd88ff0cb644827bdd0b11226363430183b31ef53dae8588913076623e47b54f7b91f2088c7b5c0911ef536368588aef1225197685889130b3e242c0bf800300021b6c65a88c30cba24446c688d90f1e1c0427584e7118224244868d0d812234326c6c5e1120e167c4858001000632d484988c28cbb0004001817f0db6003c00685b90cba246c6c688fd2132436407a80c311161e0484a90749b1b197448d8001000632d4461817f0db6167c48589070bc207a4067910304ca3bc446c87790e223b4c3b8465d8002000c65a88c302fe1b6c2cf890b120e07a46c688d922a2455c460915904ca099c18e8f6b118a197432290f89ed7000400190b11226222c38a817b01223dac604911e9ed702443f287e7164e20ec7b58f811d8945660bd80910bc2000c00080b301b61f8c5ea8f7d0015455e0bf86db22a21c042dc90b11226167c485800f001a13b486c890d121203d41d880b31efa45564379153971a180a8a8c001000636343c688d8a27f21bc84dcb8d15dd426601d800f001a36126c6c001000632d4461859f1216241c29f8d2111c223944328bd90f52002c007800d0b0a318c7be85bf213223f22cfc9070006000465a88c30b3e00fc48688c12136246c89f8799122205ec2c2878d11b241bc2df8d8d1a41453e059831d04c944fe0018001007e23040bf86db0e0213742708909121a24442c2817b0bc2000c00086590c7e225c49c801d07be44fc2df8893100320040de513f92221614009800f0a521324248912b8d0e37a284dc0030002167c01f88c1121a05fc36d8cb51186241c2f0803d007639b4488817b1f3e23643bc90fd0e221c0444184e1092e15ec484909b1076224c2df85290e7e1d0c188912b0d3e333284dcbd91896426a7cfc911121a42c448982e520de3e7c65c5075868633327cfc17b02fe1b6c47288e70f521ec476285bf063a1e0484b4e6d89ba1e0c380459f8006000446790b1122632d446189070bc21bac4658b4f0b3e44fa49dc3231549167e0018001119e32d42f0890d0dd623245ea8b21127639b40bf81e90026003c87e85651106132424b86c51f3e09940598ed309aa167c83a4f9f8002000c87e888302fe0c748a6891b0696167c1a48f9ea29b1c34869c58f0ea524ee0018001119e39b44608cb51186241c2f0817f03d2004c007891102f6434c486893b11b243f4441857b184214a426486c50d96099418e8b8105c2452e3a291498d5a1d0a49dc5e10dd6232c5a7817f03d20b945c0831d04ca1b7c837893aa1a724440018001196a434c00551478686222a571c71115c545162f086f0a2872d3c65c50d3816642c448980010006230c48385e10dd6232c4648b4f17aa450a736d0b1122600040018cb51186241c0bf800f001a39b448a86e121a6137c488890d17fe232c4648b4f17aa436407a80b3228743b44419141a1fa44fe46c910785ca32e2876c4970af6135286cc17f03d200ec074819702ba0992869c001000632d446184a5120e178401d800f001a03fc07d902302b614a40cb86eb2142154446588d911062d3c8764e6d8002000c65a88c3094a241c01d800f001a1b9c4658b4f1cda03fc07d902302b614a40cb90a10aa2429646c90ed110539b62f084e312122434377c3df1ca51786001800104da1bbc48785e1119e32d44618e6d050e241a736c00300021bbc48785e1119e09b465a88c3051a23f486989390dce234456686211cda138c8a289089cdb000c00086ef121e178446790d312721b9c4688acd04da32d4461828b11fe003414688fd0c420f6446987a9214a2444009800f01fe408c0b7890d0a520f7c2e28e6d1189434e136800300021bbc48785e1119e32d4461828b2285429626f91068bc309b40018001196a230c86c803f82fe00ec007800d1e56139407f80fb2046056c2f0803f0f22065a377c6ef11c22f645c186e7122e42940bf86db04da000c00090d311fe191c32e8939227e2422852d13122811bbe136800300021bbc48b8cb51186429486cc8c10512447a852d0a51236436443786ef122e05fc8a3912922830004001826d196a450446151478002000c1368cb5118605fc36d81e904ca02cc4868f7d122244748a050a58002000c13686ef122e32d446190a52283241c141911ea27f05fc0f4826501662434249913b87be418a852d0d910de09b4377891702fe1b6c0f483390f0a0994059913b223a2444852890ca27705fc36d826d03d20ce413182650f0a00040018cb51186230414488ff03920e540ad80c6a0e741cc87251238762443629f8d1aa1b31bbc48b8b8d2162448c48950d384da07a40bf86db04ca02cc0008003196a230c141828911d623f488e8911121a3df448d8785214b3da484bc003000215e42bd87710e2e220a65ac1e90b651bbe37388cb04da07a4007801122821bbc488826d02fe07a400780030002004465a823311860a2c47f910d22521af4001800121de3ec446c4cb58006) (ReplayFast.packedGroup 6 0x342bc85850af6246c4418fdb0dbe1c5c1ec84110d6a1a9c3b647b3921a004424983f11222000c000889700c6241c01f85e102fe1b6c14f82ab11862304048817b166a1f944378891181223143d989050a7e161446c891b22061de484b4905807e004c00684d30b860f6423d86ff08211ece4868003000205fc01f82ab1182004414f88c3012217841f8891100c6241c0bd8b350fca036c4538c971aad00461f88911121a000c0008063120e00fc0bf8013001e243c00882ab11821324722817b0a52138448483df0f66236487e8883092e15ec69d84d28f67000c000817f007e0aac460829f11863e7c817891b11c23482008c0010006243c1f88911121a018c483803f0bc205fc46786e71196232446988d517222f543d487b10f66220c87e88d900220a7482788c28023000c00088cf120e00fc2f0817f047e07a447c800f00222304164817b120a171411d8c2108b20b842c2858706d6218e5e7832a8f67000c00088cf1222241c009800f092e15ec62588c51c8a138c4608cc118410fc60318907007e000c000886311060fc44878ccf119e1b9c4658b4f0f66230c16490a109be236448bd0230e1214a461647b3800600040f48013001e004411d84c905c214a42b287b311b10fc648680030002018c483803f0bc205fc5be83f11142228c5618b33102e23443788917053e0aac46188c10122318c10e85291ed92df601f85e102fe000c00087ff100623443788917053e0aac46190f511810fc60018001196a42c448980630c3600fc57788c516fa245c273848d07e12df685889130006000444b8603076632d4460890d092e178447c86e7119623444648b27159a2f545858d8d16fa341c54285370f49363605b8d8c96fb023c0de80d316fa36362c88f68996b42c448980030002225c01f85e102fe0aac14e88cf11861b9c65a88ca90c742c448980030002225c01f85e102fe218c4858ca505560a7446788c30dce232c4688b8d166a200c3018aef1ed5329648684932162244c0018001112e00fc2f0817f1182363414f88cf0dce232c46888c9171a2c9c4018bf5159a2f54585861f0d0a329405b85ff037a06e433580d303e62df468385491f02431435d4ca5a162244c03189070006000401f817f1b1a0a7c46786e711a223044868acd0c3e1a1424988c917aa2c2c46987eb11962e347b48e571eaa05dc6524f558bc23ba606d808f16fb42c448988f916f9395e2bc817f000600042cc891b0dbe1c5c8a387769057004c006882a9b1b000c00088c1121a225c2f090b11226230c0488b3510a638146c688c49c0b0f7c1d88fc49b1b018c01f865705910fc601d8013001a000c20886fb07e23ba402f911690c715444314cb58c0636347b58b34920b16e4837482b891a10422d9c4951b4d018e001800100c6002a2cfd0b120f5018e85889130006000401f817f054a233c14c88c30bc20a8462986e711962e345c882a300c6246c2cf88831f9e3214384882b0445167e0bf83390dbe1c5c2cf85ad21bd167e0bf83390dbe00040f480c704d641cc70240638006000401f817f054a39bc467403f800600040bf803f2162244c36d88cf0dce234c3d488c91642232c5a78b8d1706243436f891b0b3e018c3ca879f11b2244483787050b0a443c8604063800600040bf803f0db6233c37388cb171a1b042cf806311b242c448985ff0cd64342031c003000205fc01f86e112721b6c467890d0bc216cc03188968b67196c25bc6ef1211018e0bf803f0dbe246c00180010dc224e485889130db6233c37388cb169e2e3446881e90b66230c2cf83590bc206dc2ff865f0cd6018a119c597177d018e56688030c3e06e425b868503e608cc488403f8b3e05fc0f4806312360ce41328263007e1e24865876f0ee205a4839403f8cb600fa031c03f0cb6000c0008063112d08ce24686ba80c7018c468803f228a195c48b406380c600fc2cf83590bc2000c00089050cae233c375888b119608cc5a788c3096e44e448849059006018c01f859f06b217840bf80030002222c1968b6d0cae233c8a288cb169e08cc46184b7037224440f9879f018e06241ca423383d2003c00882f1046512de858891310062b0c38288f9221e3ad40dc87c3101607da031c003000223642cf817f225224140f48ca6807f2424031890b0006000401f88cf2162244c2f0909484b70e4435b838c80c7167c0bf81e900c602cc898826480c7167c12d8e57122205fc83e8003000200fc467890d196a230c2f086f111a61ea44648bd51642232c5c88b4f170624240f484b712360ce413190ed00c6220a72bc4df2051018e0bf833900060004467890900c6428c482406382fe15e42d58e6300c606b448a44b7819e12942f088f9000600047bd888321fa236438284b72046137c48885851d6a3d243e087d91f6d12de000800321fa236438290b1122614a42a88723122219cc2c290c084b7000c000803f119e24342f086f111922f544658b4f0b3e05fc0f490d91cae02cc0638ed304b6058448288f711b2428c48d8f7b0e0a220c7aa871b0a5212da851c71921bd3dee24b8f7a9eab004c00790fa9caf167c72b817e807f24242cf85e102fe000c0008f552146243c01f865921b2395c00080c700ba18fc0d850d982fe07a4000826304ce0cdc06350a3922242c4489800100060ec48518d8d1142)) (q (ReplayFast.packedGroup 6 0x307248ac4e301ed244e0008ed6921b0004366805700b62434489873f0e8a33bc3c688cf122a16d436686d30a422bc45dbc13102212456000891f0d9a2d4c47588c7122a235c4418b7d8e1a246e2bf891797f21d4a48ac321217d244e4898001123e396c17f888a9227000483888c30ab6220c48f86cd16a623ac60e8cbd0f1a231c467870d050e002c488c6eb092e3112486c6cd12171594483c7930e7d2416196888a92031c4448048f9860e0df409c81350e8620763668236894f0004183805700b2247c3ca8919103a23e444182af0532241c020867d0e8e24142948393032a078c2b2819f121e22dc24a84a71b41241e000881d05320ab447c8795060e015c02c891f120e1d1c3a18bb30cea1b34388871503460d5c11d8909826a0e4a483c001103a0ac4467826d123e24644418e5b15c2243a482ccbd0e82240638a835691fb04e40ca48f98002207448f89190f2a015c1bd888b0e2a24845dc813302252076000891f0f2a0c1c02b8019002e016447c8209040e20740008bb30cea068c7618235027a1b343a148f980021e541838925071e0e5c47c881917661b3409a823691f332f43a086cd0d82099c1ab482b84ea3212407c2ad1c051ece11b823b056a068a2f0c29b0345167e2cc83230ea914b62c285bc89a31df467844a7800222dc00d801507560ec4462848d0822129c32d8896894f139c46784e911820a5445b86ed11962e3430184db121e22dc00584e7119e13a446082950dda23245ea8a9b11a22b344658b270926129c258864109a224e2279c4d708c21352268c4931616187c342808f0766124c41b8aa5016e363426a88830af216640ab88c704921c5c46f86df2185129e26d890f116e0ecc00584e7119e13a446082950dda234c3f588c917aa2344566880311962e342498837095a103c32089391616128c2ff866b150a187c0dc868503e61aec3d287930a922362251c0b709aa052c06d41e985420cb4763417f8672047e1508260807f02e406d403d803a2eda008cbef096500360488d0a80071e748104001a162244c0bf88f9000600042f0803f002223f4155829d119e230c37888cb11922e3443c8b2117aa003448d870b18a619b446c803d121e428487e891111063c0c4868dfd21da1d4c24b866302a61424280811f1f8500f65c690b1122600ee87f8b34801b0004001817f007e004447e829d0546222c006891503d200f401d83431d621dec18d8dd28023004448084a7094512de3bd876e8947128c00889010002000c01f817f0bc20a7c46790b118a6244a251c0010006167c46c42ed82c2031a008c011001a245431f80cf06b2086c0068915007e190c16440118002000c0bf803f0bc223ac15288cf0de2232c5c8821f0bc2000c000803f02fe23ac15288cf0de2232c5c88223011a0042009ce83108a35041da40118bc2000c000803f02fe23ac15288cf2162244c37888cb171a23e400882ed216217fc48940118bc2000c000803f02fe0a9446790b112261bc44658b8d0b3e17fa007d0170e7d003601f85e102fe000c000800d05520a9c14d88cf1182230c37388cb172243cc001800102fe00fc00682a9119e1b9c4648bd5001e244400888830026242448683f187be018e24b857b09a5004e32d800c802342c44898003000205fc01f800d0552233c37388cb169e0a6c46180632282241a007c003000205fc01f800d0552233c37388cb169e0a6c4618063120e17840079023121a136c25b400f8006000429485510aca4292006c063120e00fc0bf800300020044006829f0556230c460800f121e126444180131222137486a902311b214a43848c2d205e2382009c00100060044007890f0932220c0068491121a15ec0098c4b1921004e00080030022003c4878499110624342bd817f007e003415588c100c6241c0bd86cb2162244c4378bd9171a224c2ff85bf0cd614a4297902311b21bf439f400f800600040bf803f001a0aac460829f1186004436586c5092224348588913112e018c48385e1094a02442518b35194a1f94429886f1122229c4888e0502f6231406d890509a215e42c2861d12361a148818776801b000c000800d001e2302006c00d1222000c00088cf0dce234440188cb169e2e340088063120e00fc0bf829d196a230c48790a10932137c46c89171105003e0068911000600044678011121a033c7ed83d907be231441584db12163294251400d802212440018001121a233c37388d1159a23245ea8b0b11a61fac40188cb171a018c48385e1001a15ec2c388830932242c65a88c102f63f6c2688ee8801b004424880030002243446786e711a22b344648bd51616234c3d480630026003c00684d3189613541ec88c501660fc44878499110613cc47e84e32046104407b852908f63ae2279c0030002233c48388f9184202dc298852d15490fc60018001119e1b9c4648bd5121a00442488c4b118a134c1ec85b911a61ea4468880311962e340318907002600342528cb5118213cc0bd880f0821004648680030002225c03189072162244c009800d07e2244400884a509262df43d988cf0dce232c46888c911a62e345fa8bd50f5232d446084f302f638144628bcf09a639dc2e14bcf800600048588913112e243400887b3119e1b9c4688bf516fa232c5c68cb51182381446284a507e213cc488817f0026) (q (ReplayFast.packedGroup 6 0x3a243c4876512ae45ac4b985f30c8625bc4a387070cda0a446df516b9c4a25dc2bc86e7119623245a78bd512a6459439386bd1896258a8b2c6d10d923a32744ce2512ee01d403986bb0ed61c1c37388cb169e1c9c1708e8912a5313612b916b0af238944bb86cf00ea01cc029805100aa45b44b1895f0982132437388c917aa45942d1878712ce1aec24b868f18994596712897712c61b9c4688acd07e613dc04e8d5122bf2eb44b94257a2d61b3c4ad864d04ae45b48af4257a2d6256c32089730cb6251c326896f0d9e095c4b5917522bf257c8af84c084af38944bb805300a201542d1916509d2259c336894304ae34da8bace2512ee15e403286e71196234446488d3164e2b345ea87a90b7a16fc4b184931a0e42f45859173824245c67f58480a2df2174240516d80a6014402a853f0a6a25ac2d18966a2d70eac71289770c1225bc8b4c6e722cf454c46551658f0e3fb28a8c8ef1aca322a712ce2522a2458e63c8962a2c3124c6f5515f9dc213228a8c6cf156245444af84c122be18244b7515f80721b3c558915112be13041cf85fb22bb195c1e850b3a1660daa8a8d1510c9625bc3c687990cae25ec4b5914712b530a63368c28a2b70e7c1ea51598a3a259a8abc10f0a494546325896f1fda25ac55886cf00ea01cc01c863f0cae25cc4ad91410982257c1d8915112f6451433586bb0d0a2d1c3015151a2a225fc31f89730cae256c55886c90e7e37d43358e2f07be258a8a8cfed12d61b0c55886cf0d9200e431f864b0cae25cc4b7895b228213044af83b1228e25ec39f866b0d3e258c2fe876d092622642bc914997aa312a8a3c66d228b14fc614c3b1184e17f435e8c28a2830e7c1e8513d9146205c634904f12ad31a6039807118d144e61cf8ccea263321c4ab51298a6a3682890cda710362b0288fc2f112a544761ca83330631443e4b990ff87be2c32879c4971e32453286ccde304da01c4037805300a20154249853f18be022c07b80b3019a1354876808300fe15e42908966a1ab020c0664de380e201bc02890f4917b0b9463647639bc625cc31b90f30166378c038806f00a6014402a876321aa1b9c46588c917222c843858753117a090405c8bdf1286255c07e80f7055e436245ed0f3221e133c2488de312e625bc37388c916421d8c86a90df11962e344ad8b2711a22fd45ea90ff12be1c2c3a9874f02a62e44029805100aa253c45e8fad223a116c1fe83ab0c86130c4a3808b21c9447603287cb0fba3e6c301828d0756445e111808b0985443e37388cb22071c2c6d348bd9bc625cc4b786e711922c843b190d521be232c4ad90f3164e23444018bf517aa43fc4af870b0ea60c7446987eb153602cc370820d04d609945a081ab04da0a744ab8947128622f400e81bf01160d8c07050ff816601c403784930762435c25784b3011604a407b8943016e034c201843321fb019455250d9811643627c6c49b1f1943d607f80fd00ee0332879cde312e618dc6f1876321aa1b9c4648bd509aa3da4248895f1bc61b9c3b188cb171a350c26050e58516088a870c6e10da9437e6f1864112e543661118faca1ab01d403885790b0a17a44b54de38dce23246f190d10c9a256a868c3df0d0e2a4a6f1c96f0dce234456688cb171a180c1d58de30c4134d624085c2917b34d445e89432196131429480ed0aa225ac2c28c20a197127424d891e917b01c403780ff01ee0a7405988bca18b029c26250c38756378a860c32d217e04bc16a50bf853208da7bbc20f041a27523dac2fd1b051d2e4648a9b048e02e4121815311a2200c1ef8d8b0f6a3dda2cec74b0b3942c66458a00a14b099c87c8264a14704f460990a1801202b284bc20f046a41fe17c82fb008d41f62c2874f09a6118c1f2507b842e237a839c4a1093e237a838c44f027e011a837c20f20cd417e28e851f0e3605640968110a0a740a438a856b194a2ecc815c2ff0e8140a638a87430e7e0c045d95023892a29fa810c7430e8e1b2c36684c90c2e08ea7edc89d0c053ede24684db0bcd0ebe33983ae83071e6c7db83910306011a7dbc79b1f3f081c1c7482d864e20b4641447d9e9216f42df847d02462a927c0c33d0ee13dfe3bf87110d360cec3b74f6d929e001400388de9ed717d446f4f5f96fe44dc5424f55891a1e7c2f84eed969e36f2774c0a10152044a76bc49920fe307a5e0c0931cb22f046834eb981063b4a73bc943000e00144604e5b84de090a72cc1790a8216fa72bc6d30d8a098c1338167018d39462058c12800300048294e458002417a701c00120552d660008b5896cb00045b2434f80020d3a6e9c0011efd36360008f5e9a27000477640598002016202bc00100ad005e000801680b7000402d40198002006200dc001003524ce00089329033000440c49258002249265ac0011cb52eee0008bba994b000472c4c4f8002394260ec00118392ece0008bb296a700045a94c0b8002302a491c00112452cee0008b3a9233000448c48b1800222c2023c001008d2f3e03a80711a252bc609f813305b5243665a8ca515e2243436686d3189e138427286f9199e1d0c264813b179d333e22683d0989f233c65288b7121a1b9c62788ca996b0004486891f176624343698af1098a1b3409d9148994b19d44864c918e1a163c3a74bcf845602aa578c001121a1b3448f87370e7a) (ReplayFast.packedGroup 6 0x2f647b48962a20b1c14029805100aa3eb488282ab129e43ac5ef510580e201bc01a80ff01fa01dc0574dc7995225fc2cc896299531e1c6544cfd83620982654c7a300ea01cc01b8039195225cc3478637222932a62798fed09d2256c4b187a312f60f7c2498c3f9f6241625e7c8cb129719b4628459d8dbe0ce43b844f3a20a25fc2ce894309e6252c4bb8cdd187e1baa4a5d10512fe16747f689630926250c3d1897b00ea01c4029805100aa2ac427385ed179e256c2bc916d12ce1c24654886f189634c426a8973129e02cc4a588e110ca12bc1d8863912dd252e6d88957185a252c4a9834316c132a63848493164e12bc1d8896f0c72443a279c59d00ea01c465485790bda2ac42ce910512fe232c654857900ea01c42f680ed0e2e33f44a789630926250c4648bd509f22a6c2dc8977050213cc6d34ca991922f54465910512fe16744b18493128601d40388d31129e1b7c6e385ed01da1c5c6544dc790f22d3c882897f0f4625ec029805100aa168c8b689670e12403c410810105c2371a882c59d1fda258c24987a312f61c148828c45212544164b1894309ce192c32c863f12b625bc4a389731c0b3814428c3df17c62142849c6e712ed3e1e0598b608b3b16746cb4ee18e36360a716c81b049116764a1859d0526315a712c0b70b3213526a8c4651f0d2dd65ea8b2116e916764b184930dd6232c2ce8da69a8f1284087871b0a411f460328323150916763d1875889e7019405c8d31158213cc0ab87d10b3934be477874e9a4702b411d47a38f261e8a640c94f16030c8456047a38f4601d4038806f1fda17b42bc8b010cd632044bb8d2f04da1eb44a184e909be258c4ad895f092619d44b78ee1076203d430080b31a462262697cd2f190225dc4b78b011a8b19ac6294d2f8cea2c0265fc21f1f5932066af8fec96032c043d184d096031e8c5808c418e261cfa580c7a300ea01c42f6805100aa16da548c70b11922c843a8831d1882254c54882d68f471554076460784f642ea058c0b112f632fc30387931fd9181e3d1895f0c0e25bc716895b076234bc7128977016225ec42586c900ca25ac58086f1119623244698b8d16421ea465985fd0cd61cfc677879512fe255c3858e590ea61d3c641832322312c0665f8c8112e63544058897b1c4a25dc580894f1a8e255c6a282930182250a6a3ce2512ee02c44bd8b01129e09b403980710f2a351a716ccbf190225cc01c86070f46456c03a806f0c521042697ccbf0072015464089730bee1084058897b0c0e212c36786c900ea01c402980510af217a428e896b1a5e259a65fce2d0c0e25bc712897719f202c44bd8607109619ac65f4e2d9c4a32044b987a30c8213ba6e4d0930dcd33a611c8077189d3206303896f1c4a25dc3d1895f0dce232c5c68c811c4a25dc3d1895f12c61b9c4648bd5092633a405984d50c0e25bc71289770dce232c5c680b112f6212c364800f0ef61e4c4bf858512d52ee63ca8bb899d3186c36886c319d209b46e4826704ca196c87c4dc99c4a25dc058897b1602253a674c607016225ec42586c91b9219ac3a28ce90d9202c44bd8607109619ac3a282e11c4a32144bb4dc98c0e25bc7128cd29a871df43a1491f84d6072c13247a38f460e7c30385f90c0e00e43d1864122811e8e058897b0c0e212c4b786cf09921e8c26046079c4a25dc2f98973016225ec03a80730c0e1b9c4688acd0c9a256c4b183df0c3a1894342897f0ef61aea0dac70b0e9d02c68bd85f5123e06d405880ed0072015448e8952901f1b9c71688ca84af043c16e41b59c4a25dc5fe86cf036a095c4af84c11a861b3c8b584c084af203c04582571c4a25dc36786c900a6014402a80391b9217d4210851d12ce430c39d4dc984ae01c403a81b50bd225ac29f880f011638944bb8dc90962430e5938c329b9338944bb825700e201d40da85e912d614fc4b78bf711c21af46e4480f9c4a25dc368880f1286430c136828d0526252c4ab911f046d430e407894304ae01c403a81b50bd225ac36784c512be14fc71289770d92014c02880550072258c24986eb11962c9c25790c3220a45fc2109158a20b06d44af90c312de0ec44ad90d98c8217e2861c3ab00ea01bc2fa83a312de10441d8895a901f095c0388075036a17a44b586cf098a257c29f806f01fe03dc13680b3101e35444b989631c4a25dc37588cb164e124c88290c31a35203e12b807100ea06d42f4896b1c4a25dc36480c112c62fb486c41b584ae1b3c364805300a2015401c917b0bea108448f851d12ce258c8c08943036a257c04e916b099106d64a184970bea247c3838e2512ee17cc8c18fb500e601c4037805304da03d4060894f036a09fc13d8275128e255c407894aa307022c632873aa30345ec2fa891f1c4a25dc36880cf230209b414682951296251c0ce82390caa028427a518180a2014c02a86c90d9e095c01c917b0bea108428e896712c6125c71289771f6b3ed4375516b879645aa8bfc4950a6a38944bb86d10dd6317c465808b01222d3c4a5882105c2182c11d517d85d232128bdc96f1c4a45d68bc897684af38944bb825712fe1c148ba896f22f319b467c5177964234728bace2512ee25fc2bc8df90be637ca8b5c0390c124502744c76312c5095e12b860704ae1c7401b80390d05313604e84f684af38944bb8257189a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc323895700e601c4037882b04460b84045838d1bb603d2643c07512d625cc4b18585124e25dc58188c909c6256c25280cf11a61ea454d88cb1722015402980510e5e3eb4323895700ca0a8c4a7882b0446049c04b87d504860c947cb4b03924e424a397c72f12f619b44938cd28e5f191c4ab85fb10961d24581872f17712c0e3238957060e17ec42587950e8d25ce4938de28e5f1c543978b02924f195c643895f1562191c4ab85fb006a00e44b986d922c6249c662879b1a09331626584c509360f425c5c247171606f24b9c97312c631e432b895b0bf6191c4ab8c8712be33144b183df00ea25ac2c2874900aa01442da8ab100a600d401c89271a720f4424d839b098a3414360851d12ce1c346cbc497161934e626584c10d8a34167938b930155249e004849d124d332e00480aa998b191c3cd8956990f191c03a896b00ca321c4bd87050cda14fc71488e111b623944328b210f52258c2c28ba91a0e16fc7b88f8b1a0a3c3a643c64712ae1e4402a805300a234e47d68cc500e601c4643826d054a0af44a7894318f6203454d8cca990f321c1cb4ccd8926310a63ecd950ea11d8e29f8e288c8f1d8c6fa86468ec7191c3b18df28f4710ec21a85c48ec7258c4bb876300ea1e8c3208d0912b613bc27b80cf00ea25ac3d186e711922c843708d9717520c8c03a896b0b0a1b9c46987a911922f544658b8d0c8e1e8c11f80650d1645a43e587dd1e5a3e6c0bc8f6e8c8f01d44b5864712ee1b9c4648b211bba258a323c07512d6191c4a987a304260c74029805100aa1b6c666895f1bde23bc4088bd912c63df40598b6104ca3eb413682ab18f937be4b1807512d637762c281b49b8f0a147784ccd8f46084c36d8d9700ea25ac05889630b0a1d3c4768b4f21961b5438a8ccc9b2f02c4029805100aa1c0c38686d51ad312644b3464780ea25ac323897312c616146b48754999b33344bd4ca9841a40d2323cca9128e191c75d8976999b01d44b5805300a2015438d89670a5e38aa654ce0711de2e0c43d863f12ed21ee14886e88f47253c3d1894704ee21ec62b89730c7e415c4bb4c5784ee187c5fdc8af104642ea548c8ef17b23da243dc94f0f46251c13b887b11de2e0c3748df512ed21ee4a7870b00ea25ac5f089628f471e8c32c89768fa314bc2798be51c511e8e4a7827b20ad13ce2bf8bfa81db35ac72d407580ea365c279895f01da256c26d8ca88b3f232c5c68ede81db03b44a94517824a0daa076c0751bde01d46cb89630f46145c4bd870501da13cc4af85b900ca014c02880550ec6137c4a182930dd6232c46488d311aa2d3c5908a9b0fd61ec43a78ecd0b3e315c2cb858f063a1f446c5896710f6201c5488ccd0e4e10ec2a5903f025204946d2caab03e9333638d8e8c952313cc4af871b0f4625ec4648b211d9a0c844a784df12860a4c3828a9905c22a42076c51700ea13cc4af87a312f60194029805100aa03b438187190e3625fc4b386870d1625cc3cc89771c2a258c3b1858f09be250c14986eb1532232c46482e7169e2c8439187530a721e943e840ed80ea365c0768ca992c601d43b18dee81db01d46f7851709e6257c26f89430526258c37588c9153602c43438c5712e603b44a786e121961b52076c32101d9320624b858f1895315e1098c80915704a47ce451798ae01d2076c0b90502091203ac0ed09e6257c3d1897b00ea01cc0388fed0bda13742bc89770a2e168c4bf87051952255c37388cb11922d3c590874f0ea61a1418e86bb072619ac4554ca98f4625ec03a807101da17b428b85a312fe1c14279895f093213e47f6896309ba25dc26d895b09be250c2bc85b9016201cc03282930dd6232c46888c9169e2fd4590874f17be1a144a786bb12a619ac109871b0e461c941738f9d0daa10cc21b86e107fa0f7c4b9451789e6257c7f6896300a2014c02a8967092e1e8c03a807101da17b42db84dd12ee136c4ad84df128615e437388d11192200c5ea85171896255c4b982930c863692076c4f312be1544076451780e601c401b80351a621354625894f016625cc36f833917621a3c6668319072513ce6ee8dc7195225fc27990fd09d625dc4b187a312f61c1437388c916ea437c03285170a922a926e3c7a312f613cc87e84eb12ee32a44bf86e711922f5459089630e0a371c8adc75322b3054c26a4517995225fc27990fd09d625dc28b89570f4625ec3cf86e70e0a01d40398071119623245a78b211c521c9c33582e10d760e4c342831d1d9943f628b8957195225fc7f6879d1bc5437e3d1897b195225fc382854721fa1c8c470886512c6145c4ab8ca912fe13cc3d1897b092644144ad84e921be3fb43ce8976a1fb1e8c338897a9d13124c69645178f4625ec654897f0e0a13cc74484e912c6256c249851711962d3c88f8b27220a43f288fc2e7222b152439350fd8a2e258c2498ca912fe1e8c4bd870511922dd488a90fc8a2f145c849510f954a44162a383ad095d3a26654897f0a2e378e74489768a2f32a44bf84f30f4625ec25280b100ea01c40288055156213ac2f48579220a0adc6f1910f063a0c844a78953041a16dc38d86d50a2e0b7a6f1c6db1bc54456654897f06461e8c4bd8705221e25dc6e38916a21f01c427984eb00de1e8c4bd84a5195225fc55880750bd215e488282b701fa02cc382875311de) (ReplayFast.packedGroup 6 0x40fe10383968a5b14fc2c28cb709261c1447788ed11e621945ec8b4f0f52346c68384d30e4e14b41d9812707c245c281ac7051c522f945ef502783de098a7f6c16902d6099260cc1a918313efe470889d0c093e5e1d88e2e9f23369c47687569b271c1c6c98e2a9edf38ac799c8e11e6322746244f0f8a7e37b2778c3df0d0e38ba75dc68718ad3a7615282629cdb0eac76f4e478172418a71bc3b11c69385629f84931beb1c1c6f64df38e0e19b46f64def9386124c4e24ded99ce1c8a6f1c26f050626826eec1670699376e293851d026604426e7c0410aed371603f81109b83003c0028e029a4f28c44e68d2714a936ce74e8a2d0a6a291a42ac85507f936c622084209b370c54293851d0266112c2bb4d8d82d2357a6b4c00f000e001446c4d5f83da35060078d8c9a73040416f4d27932e371c507482d85ca20b268ac2891a9d2e761488b9c960309e45804d0984e62b02678c00f025e011a669c7051f2120b6174882c998f09dc8304cbf8e163cca656c0691f7d32ae3438e0699431c348134c878e32391a3dac7150f6931ee36b8e6c98f317d4798460d8c1a44e2634c00f000a001c49c4b9f801e001400388ea85db01fc1764b5f801e0014003893292c7003c5cf495b946a29bc7be8a42801f258c4ad800f1b652c4e3f6886a92e70bdc6f6496f85320ce41314963801e25bc4b18972960709bc10f496392c6003c4b786e711a22b3431b915e956305d4650497fa26e11f24bdce330a3925de14382e5190925ce325897692d71b7c109834304c5257e86888c892af06f44018b1092a7068430c494f904636243b74947803a2d7c63d4943841a33a4852492f8e222c4a493c53f187238a2397c70517c11cb66e286ea8b7702441398220816316245df407587fa16ec6254071814e0acc11c406f8dba1c6436a405580a23be2029c3211cb501464978d30806b35ac138824680271b5c3c28f26801f004c4bf800f0f0200d201ccac311c638aa01ac72f001e1cb44a1807512d600d44bd865712b617fc4508b33007213944af912312c500e600780350cae256c4bd872f00ea25ac01c914512bd00e6397805500a601440378fad001e004c4bf85ff1146205c32b86d7156217ec01c8cc50e02022c821406f806a25ec397801312fe003c36b872d128601d44b58dcf17d6257c276853f12c6388c4ad4035802625fc00786d70e5a250c01a8d5f17d500d6007801312fe258c01a86d701621c4436a872d128601c40378051124e31e479490d501ed249e007801312fe1c44558873f006a1b5c05886d500ea014402a8d2709321a7c493472f801e2ac4009897f0cd632b4336872e806b32ac366801312fe003c55880350ef21d0c89886cd006a003c558801312fe1de43a182e10e7e19ac02a805300a23eb4684894f04de38da01ac00f002625fc3c0897b001e1cb44a1801312fe19b44a38957057a00d24a3c05500a601447d68d09129e09bc425c2e51c6d20a617e874480e720a4177400f802625fc007877b22ea25ea007c977001e45e44bd4037929631c201ac07300e200dc01a911d072d003e00789768f5b31cc876400f802625fc38885fb10961b9c4658b8d001d1d6613e8d408e5b32b43d6897b0cda01d44b58c6915862344373897711c6004c4bf805300a2015439682e10eb21c8c2978c8712ce251c7d682e51606255a4a3c7170dae02c468a47598f5a1d62396c7ad12f619b4009897f18d22b0c46886e712ee1b5c47180b100a6014402a872d0e4a321c38189530daa083c1098fad129e09cc02a805300a23eb44a3801312fe31a43d6897b195a44f24a3cc6915861eb44bd88e320f11eb66568c69158623444a389770f5a1ba24a3c01312fe1c442fd884b195a31a4451881700a6014402a874305c2251c65f801312fe32b438885fb109625ca656cc6915862344009897f0dce1e044bb4c8780ea25ac029805100aa14fc2978d6912bd31a66348c4912f531de199876e98d317ec42585ff002625fc3358cee988b1af462f4b0398d2254a4b9ccad0e85251e4a38957051e37024a3c05300a201546d88307129e09cc7d6403d807a1bc2493c5b121cd1cbe678897a8c8f022c87d406586723062009cb0311a2200c4658b9100aa014c028872f1f5a249c4bb806512e6250c1468647128e314c8b4822318f610e404680128c8f015402980510e5e3eb44b9894300ea25ac58188d30f5223245ea8b2111962d3c323806512a631dc4bd87051d6a3114026858916fe3dc43a7854308c61f0c41a83271df2258a622c92712ee015402980510e5e3eb403a896b12e6250c1468b0311962d3c63b897b0e0a3ad446987a90fd6232454d8b210c8e255c0328c450ce600cc3d2885f150a05cc2c585c30ea612047d083fb22d1311603a896b0e0a3ad41468065153238a42a182e10f4a31144a79109150931de4b989430c8e255c039807105ee31144a78c771606232454d805500a601443978fad124e25dc1468d88988b01cc03882a1065a0e324b9c97312c6257c3858493188a2c0a4b9cb0311a22b3402a805300a21cbc7d6892712ee17ec01b897309c6258c4ad8c8704da09d4145894f128e069c663915e990f321c669894f1606232c5c8805500a601443978fad0c8e255c039807112a6087c1968d9a99a7321c58188c91536232c5c8805500a601443978fad124e)) (q (ReplayFast.packedGroup 6 0x32ac5d78edea51b2324945cb210e1632ac935875295ab2b547715279a4f24a248b48f98a5131a1c52e52878f0e179a942cf0b0de14a0e5368a6f146e499c52d52818dce299293fca6d14de28544e98f0b05ca2e0293ec8c924f72c8488e52798ea223bc44e8b830c061b9c52f5271a4e2299a93bca6d24eb45a4531527384161e8435d527194aa299451889cd147e46361ad918ca4df29844bc8a67136e27a45ca89d0a4db29bc521858514b149869308a3ca4d729542c28a3ea4d3291452d910d146d499e29f8d2ca4cb29042c28a56a4c71d4c5d785fca4c31614529525f8a7e294a92ec23504760acc056525b9dc61c143a952598e36148c1668744a4af206c46586e713ce26646848a40a4ab2a343918a050a7e282a5d2c6dd1749494e6558c68a4a309b413a82671ed9493e2198f9ca49b2b048ff524b83d60d52924c16100fe0332923ca670a6a292a1fec3df09260ff442c88bea48b010c0228318a4870a0c0de50938f3e424a7fbc21705bd2b1e2508ac692471e5c7fb892282e705cc2df815501bd40463cf9010a1030cd41ca48f791620c242b0855511ee0cb4086838f07260a8c0ca4add861a2b72583c20f21011d2e4688acd0c3e118c4648a9b0e96091c12183e302a62c1a028c86f10360142920c4991dae38cc292523f8992022c67151dd808e3ecc8ee4c05891a301291ec5f30c6a18f40d7523b833608f2195c835065548e6388877b239d48de1458036a46b03041645233842a2432918c1651b6d48be1a4916aa45b0064135522b86860d24914c34b22d5489e38c82dea44b0b946cf8c2c925f24bc3a1830b16b1488e41f86630a0112de3888697096d48864058370a43f131c5bc80aaa43b132407284c0a4370a1c90cc2e51b3e32e290bc2e506d5485619682d8a427081c908ceef0725483e8298a00a41b079c35d520b826a0652805c73f2396402a904c005000e231a7c1c1771f05481e19b8963041a0a6419a8dc104cd4816347878908b9480e106829b1cc9480609b8192a3ff001c002800aa3fb083414d8364a3f71ed44fd51f98d2a357a45cc3050329100e1ff88b9080547de02383cd098147d650f8cb9144947ce62780ad0082068a8f8cb4f1d0d2e2614a801d0de22e2406e51ef852a00f28f6c4df22fe13128f5c02b09de03ea8f4c02b01f9479e01580fb01ea179427751e586861c643bb50bd89262c32398c7310f2242f41c9838f02720af416d82d71cea056410b8555022542f6227873103b62bc40234fefa17a3fba8f1c2a316d947863438deaa3bf321c3b786951b8135f639e8d7ca3bb028c11b51db85fa20a46bec23701462eca1b2c1ab0dc2099a1adc5850e0a14fc8ed872706b61bac46488d316421ea46be8ba886b716141ad8365180f301c5d451db8a7e1c142c288e111b623945c18b210f521bac5d483610b7d476635b86ad03c53ece1828303008d3d7e052804690770b94382883b11c223bc1b58ecf185a3d7c0928fb2a3af0a4c0bd8b80a3ab127c25089389a8715943888d42a3a7474c4c4827b1309474e149828113ad40f62f8903d0bcd474638789f49caf006472b51cf983a472c3a0873f0ada39126fbc6871bed47363a1873f239719ec72251c98c6a18ec1f551c78d361dba8e2c49d0936002a8e1c6b50bd5470616e8163022546fe17a82f3008d46f63a291bb860246e617f8046a36f1d0c39f830116b146d620a8aa4a36746bc60e91b185fe32d28d7c77b2051414e3c99052a35b0cb413151ab93560a4450351a98b1e37aa0c1c2772175003e0078182a0e3003c8385097801e425a829c00f20a540a600790288003003c0004e45801e3912701c00f1c052d660078b5896cb003c5b2434f801e0d3a6e9c00f1ba50d4600783509a27003c6894005801e0012003c00f000d24960078924996b003c65a4bbb801e2eea652c00f194935560078d54983b003c60e4bb3801e2eca5a9c00f16a5302e0078c0a9247003c4914b3b801e2cea48cc00f123122c600788b0804f003c0134029801e00a2023c00f008d469e2498a7ea34b003c2ae8559008d468e24d849d002d468605381370272419c36984c4a33f1c443898a50834f07740d3519d8bee233a8cdc5f5119d46660ef823aa32f003c00388ce9c7f003c2d585ad1c7d46563b78d5f04d541fe007907ea327077409f8316a32307840ef823ca31f028c1578ec2a31b1b9c46987a911922c844658b4f0b0a124c29f87051d6a16fc61e8f71226e32b28b8c5bd1faa45c28c5c53f1c5546262fb8896a30f003c24f80471162107428e5185801e001c44b51838e32199a46ec16b11b92e5613886031132228c5798a9b100a205c30f86210486091c0dc821f0446118c0a9835d024e362c5ca5181898a132426d83d0a2ff003c2b18567008d45ee2ac8524a2eb0c843aa4bd78d7a16145eb516da2da29bc3848a50a2db1c143868a4ea2d7003c002800711151f6e05e80950faa1f6a8b1c8ef11261614382853f1d5a08cc2de8e61150a42f43d24e218dae3882554caa909b1457e10b88c2a27b002406351398d361dda6e2c1611b8944c609a8192a24745344e24f579eae12d288ec70b0ea544263858ba8a1fb0c7465550df850226ea86ac7051e3232aa868c4971196432e3878da6a12706442f750798e0e16ca830c5070a02054408150578b4e2b5a821c1fd0d75) (ReplayFast.packedGroup 6 0x1842da85cf0af207ac98d933724824b147fc45cf8b9e174435d533780c20eac99a92cd122e393299ac6c10d92190499952eb80be4baa93cc64509320184719851d24f2147a999c63507d70e641f5532f89ca1bfc133929180fe031a93cc6450932017496284c508161b0436686c903ce07ac0f780611db60c741d59291265e1374967844507a20e6431a931b24f14cbe98d831d07564b1c35d929b0df20de411b932f0c8649e2997c9f913fe27f44d1923713794a46322849900ba4b14262840b0d821b240f381eb03de018476d931b063a0eac99784dd1c9a4ccc1cc9290a66701841f592918c6a4b3437388c916424a443a893318d0e299a997d2c70d761be43d04edb8c8a1c5c92081631db616ac3b587650b464b1c906916aa5c70acc11b52c7880e11142474edb8c8a1c5c9208163258a126428e843f07360f44611c40b0989191632283151846496476d87650e361e4c963849f25c54cae02381a503c54c763739281262f28cc5118a41260b1a1c8b052fd9a1a2662963c315258e128448952c78e36149408789129db71c6c39f4c238c8a308c9638edb25a21c6c18a831d0756195c31f83d3093e14742bc92e7254d4b1e76d8315258e0c7498b92d107564c142bc92fd000e00148cb8f6d07a624dc32d827f23094c5e76d8315258e0c7419692d107564c142bc92fd000e00145cf919707a6196c49b829123094c1638d831507562b1c28e849f2597236446792c9916e167e2cf86e69db71c6c18a92c707564c9c00380051ad20f4c45b866d1db62b0c46886e70cae465a611c6450e360c54963831d00c207bc197834503ce0cfc98c85250a3a043c16682d300b2308c3a387930b6929e653c89e704de284253cca7114f1308e1cf930907562cbc96886570c82196c9654b2f8af21aec37987a10ba2175c924893704da308c32192cd16e603e40458b2f140a09ec4ed4b2fa5a215e448b8a6314de29147738493165d308e136802b21ea33dc5b98a10926f4b44964930d0ea623bc5c186e925391bce37986d48c8b0c5496393090c8a4c14611931d06ae0d4c98b89372556147423b932aa65b0834601532b8f2a4c941ba8746a63b0c549639327126e4c7428f4c23862a4b1c18e83ab2636308c1ab8353262e4c2c49b92ab0a3a195c97e5317a6120c54292851f0d8a1b4c24f84a107a6005c489801908164c5c13353058e264c12611c315264e0eac49b8c22a64f16ac28e92ab893e128402d4c23a556149428f8007000a35a424885a3121e40dc45b853f18463b7a982d32702c64c2c32b9304926f001c002893707a94c1618e9304a64f191418a851f264e195c3228717062a147c993857907560c74952c63f25494ca61ef90bca54b4c6c95289fea64f1c5c0b5931b063a0eac97e800707a64c1632092c0a5fb15e42d092770ea623bc4768b83169e1b9c5198a5f14d6462c52b4645a6120c54030805d25fa4c64292851d2616102c982931d0c8a16d43cb874706ee17c2992c7950d75191697e83152632149428e9305263a01749858269263e191436d8d7726472edc3a2531f87564c7a990c70b14014c7e4fc916913f94c763b2873ea60b0c5497e93190a4a4c1428e531786fe4c5a962c07925894c6e38389fea60b017498581e703de4c2418e83ab0d761d94320865726094c6624f84a100b14c5e1be85f0a62b0174989c0610b694bf697e81ef0e2e079c02e806126120c5432b86bb26161e642da851ea62326cc52e8a21139a34544cb530f94c628dc5138a6f1dce451452d530d9dc629ba985c3d307ae002449b5309880e11141eb5307863a0eac982d2cd063a0eac93b9303a2d24b82980c1e703de3ecc1bc84450d754bf636492fd03d607bc36086350e261c5c381831d075649e297fc1a304750c5e0218045062d4bf6202839907a54bee50682e513954bde968926f10961d4c9708fdb11dd212e53189d313d626e450a8ee704e2212a5b9d2d116e64bdc5374b73a3a64b9496488c916e63b8a97cd2d125ea2b5497bcb7725c94bd652f8a6d0ea64bce5d78c48a5e31b9c977c8c916421d4c50052ed8ea62c8c96d52eb82d6058c719851ea5d349d4973c753254623ba972d1d30dd14b8e3a282cd0a492b565378ad525b94afe95f8a66a5c329748a8d15119554b4638392d0a5bf26ac43d8a06a5bb26e443d8a14a5b727f496ccf090dd14b5e4dc8a6d13a60a2c5368a9f13d54b56477889d256d4b4e76a92d18e1629ba93cd2cd22d249e2967c79f0d754b369478a6ca59715e493c860311322b0c59088d10ea626e450a887b14d949e693c8a62a59322645618b2111a21d4c3748a6ca58f05ac0b1851f8a3e1b2c29152c5825e0442961c4730d754b064fe86e71c9a23244fd92bf964232aa95eca4514d24aee5d68a26a57329bc6fb8a66a54b4a9450052b78c0627e2008c0110dcd4ad607d80fd026a02ba959cdf714614ac67d992af853208d2956c9f3092627c292fd25f145d4aae38b85ab0a454a9695292a9913a359476f929ea54f289c5378a63148a29a41ef8edf17c62262952c8ef0ea54a8e44e8d652543180c94fca3d14ba337c50f529d94be3b7c535529b86fe0dec35d5299855e419a94bca5f14d6290452b870b18922ebc5d4529594da26e45378a63246e274a949d28f250a232459092911956299a948c70724f14a3e52f8a6514d6))) (q (q (ReplayFast.packedGroup 6 0x1b0428e92411c6611cc23387f9020a011c806820706f2078a322c4050c6e0c5c24c8609063a4b04322489b944629944da8a4113321a1c44d4b0f94da289c4dc89d314d229144ce83df18b2007458752dba5ce1b9c4648b21140232ac4fd4317880a192c18b4be99916299a18bc08525d62fa41ab80611c664c6413484050c2a0c7418b86c70d8214742928579258a39f497692db0c7a1b8a976d31b25dd0c5e0428be9263609a4202831d266a15e418b930125da195497853018af218f4976d2ed14010c5e2028269010a2fa499a92eb06ae01840f581ef266602149758be906ae0184719931904d2101430a831d075619343279301267a09b41578316a687288c53289b514822f1c4cc4317a6360c5a99ec235047a1b349628524a667182431d9332a66b4bac1ab80611c664c6430a8609063a191428f86cd258a39f431b864d0c9e4b9c96c932f91a22b34858d0b113f52fa60428405063a2fa436286c10db61b84974864d0af24bc698d92f097d310143258405010a2fa432686370af24c6c18e92f1a5e24b9a5f4cbe9080a182418e86450c6e4b0297cc43f07360f3a551c7511401021613484050e2e2a8c24c83cd248202143b387690ebe147471984670ff2041410cd00d008d021697592c504d20ce438b84050c2a182432286d50b561dac2d18085258e08647d9929b04792a8e19d8717263618245f48aa30ed24ba628e843f0736498a95fd10d13e13f167d9823a97d3127c250888a95471c5c97583ab0c8a16ac2d18007000a35a481b91ff121e14fc2498c651a350fae0f1804684d3101432582690af22a8c990831d1402245c4fe43178af24b9c37488d111922fd45908753144e26e44ce8a4514d20f7c7e24269a5d62a8c1a980611c664c640f381eb03de09a499084050c2a182418e83ab09f2147428f86cd0d821c4c9628317098a12941e283cb079a4cbc02c807f020a099c023826d03c60c4c14e83eb09ee18d42dc92e70de22fa446492bf14dd4b9e5368a2314822994954ccab07be48be6b3862497d30b843788a991196234446488d5169e2fd459087b10f5e407421d8f9d024a0dac77a8a1495471014304871715460f1424c924117d21da436a808511152fa638b8be90dbe1912551c4050c962a8c3b484050c121dac97585ab0b464b1c71987170eca1cfc1d5924b0daa149404292a9245e0862954c60911d248341a65279a55a27cc6988986a497124424f84a11f0b236448788d724ce233a18bc6c10d9a2a8c13484050c120c741a9806103de07ac719851f258a3e14004807f04ce0fac31a864b04da1854925823b062e498e32683cea4974c6c50089fd0dd223245c18b210ea23bd49a08951107627fa7c2c35300c238cc28f92c503d607bc36086cd0c2a18241d5805902220e641df81310c6a08ec3258a0113fa27fc18e864f1f09094607b825101fd3e163738f0b11a223245c18bf516424074766934110763bd66558a0e95471c5c5518be9093e128498c805706992fa6290851d02c638cc5b9c06106992a8e38b84050c2a18241a586df0c8a1b4c24f84a10032005400b87f904ce147c9628111008604c409683cf0c4608ec205865501ee0b22322c6d50a42147404287f8880b0c741d5864509324bac202871b2482043c166810705a61d143fc851d0af22a8c197833325a22dcc76d85a109ba1e7490480071ad2131468288b70db23b7c63488990d0e2fa276dc5b5122611dc23583c1073e011c379900c96e74b442bc8eda9547191424c84050e36490408787f90a3a15e4166874505a6041c975831d07563bd493183551546492c03081e700b20e641de83c1073e011c0f185b516e63e149688659034a41a493c92a6a53b1a1c3ab52798ea623bc6b592a91426290c4f48b0113352dce2bc92790af2173c3218b72a4f34b4497492cc96e706948628b7325f229aa931c4990e3614741a293270ed2001c6b488b70cda17f456188d10daa17e4373863f1c7d3bd62bc871b063a0eac19f834325a23bd42d09209000e35a493188b69deb126477a86db0daa0e7c4894ef5a5a215e418e8edb875643e23fcce330736016a202c64525d6126420287130e8a490439f92c506f21fe42058fdf0a3a1d942e8931306a533161068238983722746b285fd253d10169738edb26361914975831d07564a743cf840506ae01840f781eb03ce49e435d85cf0af2101c22285d507a24cd499e8cc501164b1477a9091254e4a8c47787572512180c451881718364d0634389cca67b19149758edb080a0d5c03081ef03d649e494e81e70b9e4b9c3cf86bb266a17542bc931b26794cfe52f8a6b144629045328ef18cda3bc299ec1e7063a0eac966893704da0e5c9808917267727ac13a89d2a66b126499a9241258a1312931c66d24c54cde5318a6f148a289c7738e3514d14a9614c8928a53b3b6c975840506ae01842da9278880b4b9c76d931b0c8a0c741d584050af24a7420592a521f14a762bc931b253a4cdc99cc79b1e5d4cde98d9277122e4b3294ec5790c7e43e693b875311de22745c186e7253910169758499263e195c32c863f0f361b6c7ef90f91e5e147428f86cd265d0fae20283eaa5cf19149758edb06a649e42bc81e703de018424c831d075616d42e793370cae18fc26292c524824c6c9738e4ca66f19149758edb06a607bc0f39279063a) (ReplayFast.packedGroup 6 0x12fc22586151ace0b0c07f93610ab614a418e8e111422273c5358eed24ad38461258343063a4b644648a9b1c22290c4e889e91a12266a708c24b06864b644648a9b11962d3c19980850a520c74383935505c2384410b915f185a23aa708c34706860d1438d831d05ba043c02d88df249a230248ac08526d6154412583330aba0d1c0cb8343234a156c25f8e51089614a418e83ab07a210349b681dd0e36196c708820f046e0b74163924912294db66b3833306860c74708c6410cb649bc16180ff26c24db452089e71422273c4cc8707017238429b6c6e711962e343018a9f13c5359e1078d66a6d702149b58c0ea6b722c417f8dd285970b2c0f15357a0fe0b7284ec9f713aa28044de89ef13f627cc4c385852139394625c8e50a5e333544f950d984fe2a7a605c6df11d1092e86c864b04951da63c88c0a8ca716842e585c9241a001a125d0d904960f149a8808486e7155c0234313a58e4832125d0d90c96092c042936d0ab643641e583130af20c74978863721b1092e042936d234a12e425f855d21b20f2c2a883130a1e142c30a86090a521d943b485ab258e4d5c32987010056092c1b9837b03c5092e36a824b02d641ac9ad834ca6af1dac3b2816b0af2193c806920d005641ac1a68005206e465c5cf8251184223029a9ca350926290a18bc059062d4d0e9a18a36a6a314a41d59368a47b08ec11a829d01590c4e189849f07360214004923d0a4e1c5c86c83c5077e14a418e83ab0c6e192c1bf92e6a68732ac51852db827a04fc11d525980be4d42662c29b19890c4e189936d21b218dc32583cb063a4b6a5b7c0b9130d119e0f7876c8627021486c860926da12649ab8717269e156c98d91a5097e15741e585510c2a14a432786370c9600ac189847b258e11b435c86b500c2119c3b6834d0a4e1b1c6e28e7d03c60b841bb837301ea4d0c784925913fd0c4e38b91a50ab6157424c831306764d249a9431389321c5c9a7834d00c207bc0f38e330d76078c293875f06262dbc08853578e2e0d2436f9356a6db4364042936b8c9a304a9b4c9fd06ff27c49568d2c86fb0df41bf85eea56308349584d299a52346a92cc72724b223829b3c29d19894d5e9a993570da94d968b48a60a54b0834952536382ce058c02b821501114d867858cf7142149665c186e913f948360f7920ca1b34d84042925921b2156c29483ab0c7e0c74976d31b13f227fc33692eca6c3021492c855b26bf27e44ff917913f94d763cd900ca6a301841ab50d9810a49642ad855108960eac86c816b0eca1dac2d592c726a24834003915ca6b71b5402c8b6f01024d6607b82c0a6a316ac3b5876502d64834964cd691c7e4b0600380052591436638b92590932021486c800907364d4286cd25909321c5c9a78085234a112c1e88407258243649a95357842a016a86cd0d926931e2434a900ca1b31c5c1a690d926914d5637388cb169e1c9c52c8a1323ae266a9a9d34f1c6600149a8d23d0a4d4d3e02f8163269b38cc29353498dbe1b5410a888aa583021492c84070e2e157424c806100ba07bc0f38e330a4e044496086411aed4b063af86baa4b3021418a9309181e002424f923d25821c4c293925902d622c49a4800706a611dc9a5c20726494d260b5855526254d1e51793459d12297a999c8a115862ccc46886e71466346c52052c18756021422583152612303c1eb92c10a524ccc5308a3514864cf62498da0a667190498d831d25da3b9c33692e0a5db1c8c47088db113a2c8498685fd25121d42975ca3514863a2453552c1801248f424f87170a4e49660b587650ed616ac9068006a47b04cc0b181109acf41fc11d4317800a465c003890f0b46002c18b9036880b126428e85211fbe4b14611426994be273c3018b8d24ad021620280850e3609a439f8745059a0bfc1809241008e10fc1e483c324b215e43b292c084d31014042871b0c120c7413483c509324904980810f05a6236436a87070ed2192c4638579122e233a134c4050c9609a2322cd67195509a62028615010a4bb438d92eb063a09a49688645065a48f42bc92ef0ff24ccc24f83c30a4a0b340838047266b081c0f15333919e245c463523da5a21c6c56393010d8a127c95588cf118e006c37388c916421d446558685247a31a2980c71b158e1fe428e46458c2a09a4975864506a909a61998268a5db1c6c03081e7263238cc8ab852500b20b3408383c307d5191630a82690c8a4bac18e833f0c9a4bb2977c00508e2455a976c609042615e438d83ab2582127c00386d50b421b8497386e711962324593927b24d229ba960d2f922ae18dc62c526784261c6c24f83c30daa094c84b51578e3612848ab4c59918e243c00588c5260a24e2322c71b25d60c741d58ac70ff2147428f84910d8a1b4c24f931925560b3447588d9118e0064467890f106e005c1aa86e704ce00445c1826d011620ec11d8fac84d34bac1d5834504d216ac2d18e3f000e00146b491ff206e243c18bc49324cd09a61a183450e364bac18e83ab158e1fe4993851d0a3e2e7c7b68007232e124436982cd121e1b9c46480111536022c11d8e5b1f59021613480850e261cfc1bc8744810b10143258084820b29b499d86e8810b02142028637062e0f2c98d831d020a15e4500875311de2e0c18e86e725cd04161348405062e0f3424c86150c8a)) (q (ReplayFast.packedGroup 6 0x27da941cf7525054f560b493d4a7b3499453653d799aa27da9eac1610a3d3dd67ba8a36a7a316949e8851ea5e327fc97889f6a7a71a9c2f653d182b217b29e7c0a523d907ee0fd81e2a79b005c00c811ea79727dc2c289f2a793274c1438a14a78f083414d8234a78b3b7450052e999de4ba29e1c7170a4214942d58e32a78329545e68a1ca77b28fc6988996a45b1b4c362922c96c728b451d89c916c6264a974d3bd25d14efe4e289c3221a27229dec5ad00be1c5c719851d0942015a86ec5ad00be1c5c04291330d8a38cc86e53b785ca27b258fc3df163d3a9e0988ea6a5d34c7c9db92e896d70f7c5b553bb858603d29dcc78907261aa43b753b7879618dc4fe86e7276b234456693b193e627bc5d689faa74f276462589e4a5d31c5c04293a70b464ba436284a10eee4c649d8852308e645aa9d8c111008604b41e7840b080e17a2974d3a70b461c5c974931ea74f02149d384a107560c5c9d853b3946228a46258a16a7631b1438b9132921304ec48453af9e4625a29d6ca3b0a7e28a218bc5ab062e23629d5c53f13e14ea61c78393057239d29d3c717263e1824326864f25f20f3c277802b0a3a14949c78043088a15e42d584051ae6371434b86d50dbe1d7435d8201032e03dc93cc9fd0dce23245ea9278a74b00440948d2ca4f349e44ea53a3858e24a29d0c53f14a94e7e13a828d13094e764f189cb04ea0882948ca43146a27445b1899a9c07380c0d4826304d60a9c948407f80fe005a9cdc19b04694e6603b8016a6f34de44fe5397892640ea189c31324824e1426253958d921b0449953938e2e0c4c92084c50b5a4b129c8c9ed0642275291ac26b04c648d400b538f8a3a4e14292538d9486299c6258a24a71716146fb536ba6d61b9a9c4c92b13f94e1e00b8264a163229c858538582ca4b125e9cbd31dbd4e0e0d18942a6f34c849bc86e8a7031a4c10092cea6ff27f49b9937f09be3bda9bfd3731dee43147845373a6e61ba29bec1ad04d5380e0028e031a8209aa9bdc9f91dbe226457990b0a6f3232c4648b8d16421d3c4fc86871dbe299a538ca7114f226ea495d3730dcd222607f892b111203ea986d32f13f900e65318a6f00724c329bbc40b080e179a997d32f0dcd4dd662489f8a6df4dbc4f14bfd94da2ff4986537391962e349b8c9f91dbe27fa9b7cef30bf94db60d981f0a6d723445668c8b13f54d566b290b0a68b3f7c1e8844b0a394b364658b4f03a627fa964c55b181d4a4e10086baa4af16ac2d692c8880b001408843138a3a101402f8e328597297c5178a3d24be3a22125ca2514ce29ac52183df23a6394a0e9ce2b13f102160e9864b04961c6c0e99257093e0e7c042934522ba469425f8551269e0e641cd865925260c4c1aa82f30596194c0d28edb856208da165c085268a4694125871b03a6495c24f839f22ba4d3c1cd8399252615441898355040e157400482cb1db64b32189c65903ce0c4c379865305954a4e38d83452526355c3ad846d000d4d160e9808508964c1e32b83d6a4cf168423c5257810a112c12881d2a2bb084c36d86d48ca7083c0d242518c9645720e9c25104961c6c24f934f03a61854042865311620bfc94b8555078a0efc1cf8529063a0eac3278637123232f41aa926725ce3c2c92b934ca52f079c0f1465383a61854125871b04a2127c9a783990736021422592970aae011c32992cd893e1c6c29382cd03c61ae4966529783a618dc042844b049609441cd83990e36127c9a783c5252e4b4432783bf0c2a0c742bb8107027a04fc2938d670af24c0c96b875311de2e0c96c92e6a607084c16e5297893e1c6c1a29293000e11ac2438527026615da87cd3330c01438651793451479355e1a285ab000d094e4f182751395074e04282530ab60eac125825107360e642a8855d097e12e48d283bd0e36127c9a781d325a20c7493b90f9252e45a49304269842643820e9c49f00121c6c18e834506860ccc9498007032e033435c86b508d62e94293865f059a078c0e9819b01ee09a412ed36522d228344bb89ca84a74c1c1258085116215842aa844b07ae196c320840d08164c24128839f07320e6c24f871b0a520eac9a7891905fe4a4c24f871b26060d5400483410426065c003831d0e821b54352825304ba11e407e8579015a08dc93b9355146629045088a57139e355c4cc53558dce232459093430ea61af46965303863a0cfc9818a6d136a29944f38ebb14214c0e9819274a60f021422583d70c82092c128839b07324c24949930697a72f4c645534d946e34a452252cda3b2078c90686a9252b11e40035293868a0d1c00385ab0d2a11e2128c08508960944926c64f0cb60f42128c08526d64694125924d0c2a0944728c2f32669245665586711ea50946042936b0ab6112c12584bf249a18546b386370796154448a855d0932394438d83ab0f420c4c128835500be04340b5934c84a300ac18e8341032e09445879257a5ce4a34373431380c20c4a926c08526d6156c48a91a504961c6c225831d07560f443209257065a0bcc949820f24994a4e966929525b2459c9705257810a112c1e88641122a4dac2ad824b0756495c949534f82d64d3a949c31d252649da92bc71b041e41fc926c2dd021e384645b9169119d245648a864f04960d0c0428e5126d60d1c48a83cb00561544199855d032e) (q (ReplayFast.packedGroup 6 0x24e4a0b864d28462312a13c8c7284b1a1ca105423919e1bbc00554218e163382a0bc017003209b413a826111bd2c6e20283170c6e19043218fdf22ae2c6a9fec6e71e12232c4688ce1169e2fd480e916913c60c944e58a530f7a29825c5c271003a02e45c54b1b8756233c46188b7112e0a2c58d860288eb11d423b8634a59725f453189b913a62e544f543c9879212649fe864b07914ad653489b9144e29144f58a15198e26728dec1c703e1313e8b4882b13c50f261e484a1075638421e4c40509320f2420592f909de492c25086d30d8a124418b9053189d3e163cf8e12881b2f3420648c1941e0c844f2440d9442280c64d89d88793128424c86d30d8a124418b840507924be4460840d2496313e46788c30032005c02c88d900b649447da440d9182128424c840c9183101482984050e361d1417b8499062e12841e483cf008602bc24883ab119e005448788c3002e015c0088091032e03dc46043d3a18e265a1e4c499080a1c6c1e491bd094212441d58c4f07a6233c487808b0021313e250840d89220eac7c243d38caa103425086d30d8a124418b80850756233c48788c30032005c13580110122230407b819105864ad218bc4050e36021410783d3062e1264202820f0e36313ca0b92cb081612f437f83d10472011432c81a2a597313c31f8317093213140509421080a1c6c6279417010a4b2c9a2942312254b864f18a0d06424b82a11c4990e36083c36b8ceaa597083c9655421862e313c26e8ff90152126498e84050e36505c32b83d1008a111432c879903463b2481e5417841e182430a83cd0daa1bdc84b4c4f880a0c5c1d58c4f081612f4a0b8fdf22ae3842a0fc20f05e24a62a0ec6e711962e349b78a9928370c84a0cc66d1419505e30a9407879a359a627c3170932131404284050e3620a462780a1280e3f7c7e083ab119e016446c805b258150561079404989f083c6275407841e1c6c965c3c72809313e1e69404862f1014107871b010a0c5c1e9c44b28090c5e18b840b07a618dc18b840b07a6313c32584ee989f0c5c20583d30c2a1014042940722ae083c96586ff09d6313a965c085080a501c38d9157062e102c965895f919e231449c800b12be231aa09ca6b14de299c521895f14494b2e2d191330d8a147218bc31707a6195c96554119dbe2a0465c50dd94be26c4506928921b9503e165860322d24ccc5198a6b0a7e295a165c2cb14c14e1e9c3826b053a188a965c3ab080a0214a03871b10520c5c8ab92caa81b28fc4d58a071d762772a04ca311352281475d89daa51f2844947832113cd2b5656a8a6ca49704342d2851e862f192c31b83168a470c8446f4317880a0214a03871b10520eac32683170a464b4438d9283221a15e4925851c8a47101404294070e3620a48ab86150c9a0f3c0218317088a193c1d585230af23162291c71b22ae348c28e85230bd21244086816f0326502404580e3245a4fc4a0586e70022234485a8a30a813083c11c823b26ce09b417093f12812502e4f38a1106424b9aa04c6e711a22b346458a0f13ca0c845c050dd8522338218bc64d079e111494383169a47083c17890331a450c5e86e840522ae1c6c1d5924b062e1472943c5a3250d501e107871b087e501683f82d6a75b25444fc89a313f62e544ea4405880a1c4c9d692c908fa500e3c6873ea7171c0c9c58e4ca6ab4d549788edd28031a1c93553d58d8e1bdc9ea81dd046d101623e863f08094dee0d68262880b4eb420283ab26f627fa9fec65707a54fee30f8a3ea7ab1b1c37b8238a2f712649c792411c66303e02f92c48c474f540634405880a1c5c23e877906a21cfc3a0844b181e22c40ee86090c451016042847d27f64eb424c86d70e2e195c128878122663f7c021917b0ede16b42d5869708094fee042847d07564eb49fd89f913e24cf44f953fb92ee4eaa9d6c64b08f94e868438a30a5d34eb45215087a742299a609c23b046a0adc05649778dae1c5c3c1908688fb4ba423e83ab13fa156c9fd447d88fa18dc98f447d92ee4ba498f83ab0c9a304c4fe85290aa211f29fbc8cb169e27fc76a872688fb1b9c46588d11192234c5a78bf516421ea480e8a0113de27fc4fb89f325a61c9c5d485851f1611f29f4ca051d12281a99aca1d147629544d793e9139125de4fe808525d24c7c9fb93510796469425f85290c2a1b9c4bb88cb11a22d3c56693dd0d0a4cd49fe8a6714862f3451253dd8f12403422e846b258d25de4ff86e711962d3c9fe93dd137a25dc4f653ff937a30b44f653dda7ba08ea9fec2e11b752c465fa8b10a76f4edc4de53f393de4fcc4fd53fb8a520dfa9fbd2e927ee27f29fcc0c31b814fde2a8852907560dfa9fac9ef13f623443438acd27e72f344f94075946e1b9c4648bd511a22fd45228f751d120f7c03a52338dc248cc36a53f194da29a44dc8a2713d6291413f86eea7df37dc4fd53ed892636b29f5c15315094f9603081b0a5d34ba49f2931e92bf257c37353e98516382e1ef8e0aa7cb27f49f28a00a7cf1ae41ca53e58c6e4daa98ec4df2189443698e88cb11922c9c590874f0d0e299c51f8a31221a29529f1cd411b8209829f0c68713f538ee58b8e3a886710cc71d53df84da08f29eec21111154d569aa88eea45b1284916538b93ee27ec9c589f2a7b729b437388d1159a4af29d5c9ff2756) (ReplayFast.packedGroup 6 0x127c2778269249203dc8638a5f144628cc52092fd139d431e38586e711922c848b4825e989f1d141e091b880eb0f2438d839b093e149408380e704523f041d581f907760f0403a90530b6901d62bc85a100ea29b4597d31714c901d6a188a2714d201d452d44758dd22324590870b19c2512c3a941f987921c6c1cd849f0a4a041c0fc80e684530f0c0fcd1b90e89039e1e4849f0e360e6c2928107073e039c2d18fc10b56001c96384750732002404283ab28461a5c83581f90c82190c36e8635035a4924597806f09de0b2c015820f015e03dc9b0893714d6288c51989cf04522842597c6431d620e6c24f871b0a4a041c1cf83c1008e175c168806e926f1b9c4648a9b22d228f44f18c9d1329175e12a91d883f311d41d5940f08ea1a5c1d583bd0782197c02381f9237a07c4170907f0352505c627942c88eb0f0c23a80468ba307940f144758c2a1a5c0fe86bb03c61d74168944484ab194c16b40eb8dc65112073c3c907360e7c38d849f1f8214942bc80850756039c35a86a50d6e03ac31b86410c86095417082d108ea41fc17883c10f422b542d0800703e206b4597862f07a511d61cd849f0e36149431b86b70d4a041c1d58475008a0f0418d879f281d11d61cd849f0e3614941688fc1073e46fc3d085a108ea001a12ac0eb0c86190431b86b7020e1c6c0428d8304a90f4e4f383211421097e5068bdf13c50956968871b0af20e7c24f83ab2656109c1e0927704d209544ba89cf14d6297c5118a33136a279c1388c4925ea358c44c832505d22c8464191190e9d095693b802b25a215e496c88cb11922e345938b2117aa09543cf85d10bae0b0c87a929126de2f7c5038a05219a262212ac5791e1224dc96893fc81d7041c2bc8085075603ac17082d104aa50ac12f907f07760f0486394112571097e1d582e10d6e1a94042825f237e0eeca0e425fa856505c96885790f424374a2685a1000e06a40f8425585c21adc35292d10e3615e424f800907560efc1e2864f07865114941907f000e02bc0f881b304aa510412f91e7161e4acc44d8df707a503ae38d80851b0603aa778ca351452285c7788a30a18f297450f8a3d260a28ba075d0c701d6196ca0e544fa6821a1c53382e5141d5126a089330a85f124c625542d939650444e851bda37a078aa0ec3ab252749dca18933e81d7431c32f81a5077603aa863c615078603ae8ec804681cf0f241cd839f0e36127c2928fc10af20e6404283ab218e039c32180eb041e0b5c170907f05f20bc42228ad503fe1a4c35d81e50c6a1b8431789b51422279c1908277126d18be56a862f14ef29dc947c27b04fe2692317d2d1126e1ba44648b21283a284c5ef89e883ff001c105862281d7039c32183c90736127c38d85251f82431c083808501d607fc00386930c5e01142229293063518be07383c9093e0e6c38d8fc10a4a041c1cf90c70c86021407581ff000e1a4c168804703b211d60f8862f0da907fe1d585a10c46076402383c1281d03ae0d2839f073203ac023844504d207fc34986bb03ca0b5c363863483ff001c0d782d70d8e11d2075c39f2892001c16b86c7042606bc23a40e787920e6c24f871b0a4a3f048638107010a039c10780eb07765012075c20f25a21c6c2bc80850756197ca17800703fe0b5c170907f282e50ac222942d0d75039e1e4839b093e1c6c2928fc1218e4b440838579010a0eac07384070776196c023927701d606949478007289307f40f1528f8af211dc80690dd05ae084c94740e781ce0f241cd849f0e3614947e090c7020e197c2da942f87564a0c31183c1040a011a311c46b08ee1aea073c3c90736127c38d85251f82431c96881070af20eac2d0800701ce0eec32d8047034a49dc0fe81e301d70b848df90dd282d039e1e4839b0e364b4424f8525020e002404283ab0cbe07fca2482d705c2069ca0b942b01ce5134a178445237d039e0ff81a903e21a143538ce104da09840ea862301ce03ac2f8544da856505c9688a71126e3384a25c6871181512632f81ff25a20eac168821317fa51240f18047088a1aec342933f19c250bc5385449838e07440f8838f0d0a4a3c5388ce0a18f041c38d849f010a0eac30a83bf078a18dc32783c3008e4a0c00381fd03c60b8483f82d105e651142da92d10dc64f6c0158579287e1a149a086bb03e2173c2ea825504be03f4959889b250a234456690c7288f322c4cb543fa8521d3c5118a6514823fd67fa88ee96371b5c3b843c9879210149808b1b080a1c6c7ae9157287e1cfc3bc878f122550fe2028b1b010a50faa22c6090da9510e36b8781190d4ae696892b8a883274c6fb89cca87f0eac7ae9157287e2364005864b0cae18fc3c088b7118a24e43e4866d07be1a14717543fa5a23d742bc863f22ae231c6fb8938a87b20ac46f543b919e22dc8b39284a873082c35d543794aa283c14383231b163d4c403817906e150d638590dca8671a1c4d954318dce23445669169253d50be967942d8d0a37e2a15ca63282229ba86ed28511962e3430190dca84f124c65f54238d2e1e24949541794d6504452f4b1b96360f242028317010a4c042bc8f5d22ae233c4618939282e509c20283c928464c047ae915700b20eac6779256a50715e496885a1221b443494154299e163382a11cb1b0792101418b808526023d748ab88cf1186))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc03a844b04b20f5c32d82d125aa172c2e48557008e07f435d86930b464b44288850f0a5202141d582df05b646fc959803884b30b4496a80750b9617242258557008e07f435d86930b464b440d785790a520eac30a83bf03c609649758b6311b61eba12cc0750896155c02382d125aa07f42e585c90d7618540f1864f077e1a4c34285a325a214442878579010a0b7c76482f9042650fc9f841af80ea156c0d782d1078a09620d7c08500ea143c28891a505be084c107855b05a20f142a884bf0aba12e41de80090a520eac76881af0b56495c9638697284607f483581f105b60b84317864303960734a0b80ff04971b9c5a6824a8c5f00ac07b9361126e29ac66d8a5e835f0b44004808500ea143c28882df04263b44107844b208a156c25f84b9077a0f141cf83990af214a41d58bfd25a21bcc02e815f2526190c0d789130c6a0b848df86850c5e1bda489c02b0cbe06bc07b8635058a1a14352839128521bde5358d9314bd1bce03a85510ab6469422585b50de607648df87a10c451bce03a80850a1e2baa1e4d34d14d90b4603a85110a1e142c29480850756101482282d12592156ca228217121e233c744800a85a3112c168926307a90b46288850f0aa20b7c10b83ab03fe016492b891283ff0f2c31b8939119e2314738800a80eb0f24004849f07360e7c03a82d103fe0e6c24f93010a3e192c32b86f326164c245db864b0cae1bda82fd14713a12ede3cc93d08de70e6c24f851d2602002482f86f30c7e4e2a379c4dd23850b4638987450e7e14947e086f305a22eda97ac0ad125132a636d8ca8a5ab16842d28006a57f083c36a5147944a28d44db8a611a2a266a778c9e10a7e276a772c20f21913b2630a83c31d3b46fc0fd804683ff01d40ff871328051bd6100839284531c5c36b8e9c83ff0f240ff931b045201d432b863f0c9615e424f800907561bd41eb80431dca4f0c9878bafa5aa039a37ac085079201d40ff863f0cae192c2bc83ab175e1be437a8d050e2e3a762d585ad0ede1a5c0034baf80ea0f2424f81ff0c7e192c2bc83ab2726280498d80e7175e4dc2682ca0126364a8c47780e68def27fc4f789f713f2451c4f841ff80ea1c6ca0180750c96195c37b83d7008a0f2424f839b0e363f049488525020e0e7c11480850756341431f86590c9616d403081ff257e083c3794d05845201d431f86570c960f241cd871b0dee127c7e092910cb20f5c02281a3010a0eac764930f25a215e42da80610362341493782130db63a72682d2a311c223bc3a792891de21a1c8c58a548def0f2403a849f07361c6c7e092910a4a041c1cf82290c7e195c325808507560f048ae80470dee1be495385b50c46081c68246f787920e6c24f871b0a4a041c1e0839f00ea45747e092910c7e195c3258009010a0eac26286f71a0a4a9a948c5ab2886001a682c63f0cae192c2bc941518834b8438592a311de1d3ca2794488def011c3cd91bf040e341437b838e845301d43cc8c410792021403a8229093e25dc968863f0cae192c2bc83ab25ea4a4450052f592ee4b4432583ab09ba0c4c726863f01ce23bc32b863f0c964a8a948cd2f0c0622645798c431de2124c800cc8b147d34be50f8a2f147a4ca452e4229879216942d0800700ea1e641cd849f0e361494083808512ee4b4431f864b0cb2195c2bc83ab045217542e9929107ae01146978193257e083c5cd82b705ae24a4170808b28565024a06849320014afe968831b05ae084c959884b24dd4ace10992e10c065024a068ccd113134be9688799040234ba948d2d10f320eac1e0804703fa34be35d8685266e4a8c69742298736127c38d852512ee4b4431f85a50b42001c3cc86590cae192c2bc839f07564a4498485f10dea1b548ae820f05a24a9c11492a325ee23bc68e88c0a5231e6431f8659073e13748ae85f103661ae435381f0a38f1b3414d823680eb01d41e4849f238e4c0498f52839f7e32e28e1d1c30bd149e633689f8a38f0f2424f839b00ea4c0431b851d0e2e4c320fcc1e323b207e28dcc79f072607e635c85ec80eb0f241cd849f001201d40fc87130a4a3f049914e8b9466124c52041f980ea07e438187171d164d7a86ec27f13b543365b18abb13f9306636086cd18313a2e2bc863721992d8e5908bd501ce289c5228a6912573dd462543bb8dba471a126ce8b13b507e60fc85a30b564b1c1e4849f07363f04003807500121494772812d176e4e3c2bc80852846093412cc9fd075624aa126c69726360e7c1d58615077e0f1431b864f09de00ac1dd94450ede1adc0f881b304b2302c12680fd13fa1b9c4658b27169e2d8c94893ff257e4ba21ddc02b09de1b1c36f823b24920b0c07e927883f302141e48075073607e424f852500123b9409680411f822edc9c7857907560eec86e86410cb628040d189fd26f24f7ca1a50dd875602141e48075093e0e6c7e0839f0a4a00245db8ee5025a07e41dd804100860e641eb90dd0c8646e43d0931303fd46e624f85a1000e1a4c9bf8fbb8dc23eea86ed31b0af2433650089fd218f2fe407343bb84b627f4136937284531e7c2d083930402001a0fcc5790c6e280498d93ee81cf4f843a7407581ce46bc1e481f907761c6c1cd849f0a4a041c0738229189e20a41cf83ab00ea190c3a29053020e0bdc835927700560024057871b0af2) (ReplayFast.packedGroup 6 0x154404291a5282a14a41d586410c862ff49a2914104d206941ea91bf040e07ec003869108f211ec35a839302de194c52f8a6b14ae1714624889d1125194e37388d30f521714203d16914a50f561ea8a6b14ae284452089e7139e43ac39743d5a5a21b9c4648b2122d2498412f43bf81d601d42258039062b19041eb40eb8c6e00e607580390ca601d2075c03900ea4d4401c80eb00ea112c18a871311620bfc1eb80850cb6175c3a04315807201d422583bf075600e418a80750a521c6c9b44315807201d429483ab26d2021403a844b007203ac1ea849f035e366c7fd86f7062a149c08684070f0e001c34b845c8def01d401c852907564da403a844b007203ac1ea849f035e366c2ab8047261214a404283ab0dee46fc103879f259e0e3c342826d25d64ccc44d8a41185628fa44dcedf268d1bde01c8075089603ac1eb865b0a5202141d58ad5282a4bac37b94170f5f284417289ce8def4fa494288cb171a2d3c3018d211395194e22583be8ba317440d840eb80ea112c01c83bf01d511f601593ba879f393c9f140eb81d601d401c935087972f3450b43c98e361b4c28982de87373dd495a4399a0fe083c60943178a2a244a0e5c5df072503ae38d8039035e01d422580850c96193c32680eb25f20f3c89983990dbe411420381b30266043400380470d2e07f40f840eb8e36185401c81af00ea112c32692f9079e002424f85270266011c07581cb05fe47646e940eb8c2a41fc107923d01d504164538acd169e23449428105139e348450841e383e2001a0e6c79f040e46fc1c9838f03220b120e5c0390c9a4be438d8075089606bc1e7849f0a4e04cc32786150a5202141d592eb03960734342825d03c629947448a3084bb2904785825083c7078c4538acd164e23449428d1b1465094652089c51bc2281a125ceed1195078e5e68a231d12285a0e6d2d100ea112c38d81af093e149c0998047021a0e6429481cd03c60b8439388e11aca2e0c9428a65191629b2102c48724cd073635c81fd2529072e2258577008e1934327852907561e7c10391bf07260e3c0c8826d0792226c37888d1159a322c5188d29147d00e60d780850072072c38b86d72265072e01c80750aa2156c25f84b90a520eac32586570cb2073438186cd0d821c6c1028e4d039624a414f93548397072c5d7874d25d908163cd8f2f1e4e387484e41cd807206bc03a844b0c96094400486570cb245047ef85510ab646942ae84990a5202141d5852725a207346e2811100be0174963869d26ba28049aa8b6127c2072a0e6d15d039a505495392e124de4a8c4708e2a839b1e6c10391bf07260e3c15e8e74839727fc5008ed527fe2f949784039807201d41e5855b0e2e15448d284bf035e14a404283ab22661b1c18b83bd0cbe072c0e6819b04760b84a0b81ffa59a1b9a0e6c3ab039a09744fe41cda7ba1a144fe86e711a22b349f941cb810a06bc01c807508960f2c7fd83170736101c8d283bd0cbe081425c871722661b7c24c852724921b1c2ad84bf0a520eac08681ff000e1a5c8de81f105c2072c0e6941701f6092a203c69508ba1ad423c43178072021438b81af22661b7c03a844b0796156c8d283ab080a0c5c1e8924d208a101c937810f021a50eca1193492582465a1e5c3c5062e0f2c0428039080a1c5c0d791330c9e4114087889700162314467893911862dac7a241ffa37e0b5a01cc0750ab614a41d581ff0ca61c6c01c847d077a1bda329c0750ab607fc29483ab0f5e194c03a81ff093206bc22580850756101418b924d1226043ca1d49138a4e0b7c10b87f88ca701d42ad81ff0a520eac32987af877a00e437bd413267e1b9c46588d1169e2b34714866d253d194e0ff80750ab6157422580850756101418b924d237e0b5c3298213042e3a7402d926f00ae4b0446741ff80ea156c8d28499089614a404286150796193c1e28405062e1c6c37b92d1282607fc36382d705c21c9c4708d6517064a145328a6d1482337c51146f7840e46fc0f141ff83fe085ca2243bf8c964c1a168d1bf05b509665e683df155108a61c986fb071906be0d780750896021412882590f0208a212cc075035e192c225865707ae15442ad91a50aba450431f85110a1e142c2bc8085075634142bc852922ba411416f820f007231043cd91bf1e4e484a0d7c6f700ea09642aa8561116206bc16885110a1e112c2948085077d1bde03a82590aaa22c416885ab0b5a1dec96380070c5f1a5c82143bf8af20eac1df83d70c82196c9b4871d05fe0b7c6ce821324ee2464a1a92e112ea29944da89cf172a279a1dfc0090af20eac1df864f0c6e2464277906b0c5e4c84866462f80560bfc16f8d9d042602bc16180ff161e4d8423a889a84b301d422581af04b215dc09f8139027a0b44288850f0a1615e429483ab0c5e16ac2d692c7000e508c37b82cb2666180a37bc5790c5e0e7c00483ab0c2a0efc32784ef00564bac37b931b0f5e302c11e8ed101ee0b1a3d7c9fd186a4ffa37bd2eb005613bc2bc8d6717563b4416180fb0e0e1bdc4e78a331482279c84689988def1b9c9f488cb164e2d3c61693be8c5f0eac975862f05964ccc76f462fa5a20eac1df86372219096603a844b0aae011c2e485cb05a24b540d78529075607f435d868504b218bc2d192d10af24bac01c874f11da1bce5a781d28c5f)) (q (ReplayFast.packedGroup 6 0xa5400e83271f063d4a12dc1050af24b44326864f04b62cbe5328a2314821a1c575cd1f1799096e03a92d10af2257c24c94130dce37ec46588c911a625c44d98a21139a2d3c59087a90e9e1d4c18e8aeb14aa1ef437b81430646130426485b5141e13dc079846b08e203c422891bf04b52bae2bc86e711922c843a786850ea60a2c46987eb0932129427c85b90aa216842d284c1099231a426f85cf0116265c100801d18123e84219495f965e1b9c46588c9164e2c845ea91770e9e1d4c5338a211462273451f868b09263da4882815312be25fe2a48f5292bf341c0498f52926f0cfc00246f78a521c9c4bf85be820b19349ed86f7020a1264326864f00ea257c49b8b0f234a067c30c85f512721a1c575919a961f130426480a709ed2bae2ac91a5033e186484b85f504da2314705800a92bf504c4af8a651446290452b8ad58d0e2aa67fa8cd492bf504c24c92d10dce232c46488d3169e2c843d48e6f12e226cc4e6926b147e2954145927b0e9e0c743de8f8b064614a450784c1099248fc27b80f305c203c412d4937841e12640e64915833e359a0e6c10f039a2b1a489cc8d25b1233e10b8bbc9137362c40381f68def041424c84a50c9a193c03a84f90b72154459e8ac70a3a130426484df01163ee444d86f712fa29a44dc8a27148a26741ef8295003a1bb446888d317ea2b343f5840107fe187406e845b086202dc70484829137466c30c819f19e2107446746f7841e193432786f7011616e496894130dce234c3f58c8d1366288451f8997052a007406e80e1016e05bc21982f1065a46e2219c01d052a25c437388c9164223445fa880311962d3c50781771136244c88c88810a9610dc21949139d9a0d8c0e0489b8e4e1c8c1af8b7f12291bde3718ef70daa1bc42fa88d103f742d449c41058c9a193c08281fb062a226c37b93f091370bc41078e16862b4f6c9388e6f06291bde178820f0dee29946458acd11e2315465546f78dce234c3d488d1159a200c4658b4f164e086c1ac92d117d239bc4b889b3144228c44f28a55210e1d8c13f87270ce20bac0938123096a17141fd81bc8ca7107c02d4577883e001a291c0451b9d07ee32693db020a19340fd8a65062b28cc5118a4127b24c120fdc64f0c9a0414125820f00ea0c5456381fb0a461744474849f0aed17462fa857798b2002c2c288d6862b193c32681050dce232c5a7824b041e504c96880750a521c9c17083150aee148c2e8860b11d2144c16e45d1a5b648f22bbc20f04ad0c56a0992d10dce232c5a785290e4e0b844648b210496083c36283150dc607340998577088e0b5c18e833f0ea21a14939424ba826174451b8a6d14b6274c50a824b0dcd1746a0992d124e217449ec8687287d17469388f0b250a232459082510d0e335499a4251a5d20942125c53f04951016785928511922e0c5908404839b149c2209356820b041456392d10c9a193c2e88f850916121c1d28107008e07340cf8d228ba30414563864d0c9e01d40fd81a5041e4f6c2e8919b0daa127c46745d18c9a1b9c4648b2111a22b344658b4f164e4b442e8934316fe3bd43a98c8b14ce288451f911f0926194a2e8cc8b14ce28845188a0f147e124c88f832316ea1742291d2d10a4630d48a88a67136628845188a0f147e4a041488493223e232c4648475164e2dd4329c5990ba344147a945238ba21b5424f852311d517462fa8f6b064223aa0d2d2d127b617444ba8a651466288c5358a11139e4b9c5208493064606941ef88e117b6447c6338a8c8ba34a144648b2111a22b344658b4f17063c2c2028c8b14ce28c450789cd147e2a34338911f09260c8c5ba8f52881b17d400c923483f72b1c36186c50d8e186428e8521020e07ec0cf8047083a257a0fdd2d103f60b5c18e92e71e161ba446588d111922e0c5938bf5159a2c845ea9343080a25f45348a2714de29144e98f7524fe2c2c8be8c4b07be3fbc0a58aa4880b3bd43a89341195625c441d8a6686fb26dc5358a1313d20a4454f425d94ca28444e789e721d632aa0fdc1dd063504162a98557008e4b44326864f020a0734107819f212e40cc69184f5021e247416f848706f907363cf81cd063a0cbc198832d25ce4b5c78486e911922c843a88685201a121c92941cda37e361c0e641af91be233c86c8896820b193c0828a67136e29ac5378a130d0e3602082c0750c9e19342a98557008e0c54294810520fe083c0cf909704761864136808b0bea4e642e881af063a4b9c37488cb11922c9c59093431a0e291451f86871d9906be1078d9d04d6043c9f8940b001634cc48741058a524b4412e81a511c223bc39382e1020a084c0fd82d6820b069447092d10e4e23bc9f88105289e06bc20688c0834b2e0c0d2928514ca0f7c51141fb863a07ea0d2cd6517064a140d28a6c87ab077416d43bf8bea005a18ac5290d861b1c30c819f03ba0b5c18e831514ce29ac5379285062f2c8c6554315863a4b449738c35250a1c9c4648b2103f706bc4e98c2d142906bea278e06834b18945324075807218fc03a4085856224a203ac039035e021403a87170dba44ca075c49f000e0434293407580ea06942ad8039089603ac18a41a580ea0eac0d2871b080a4e2429483ab078a4da20d2c0eb26be01d40d78085077e126418b83bf093206bc293810d007201d422580eb1ff6) (q (ReplayFast.packedGroup 6 0xb4c29182df021e146400c938685a72ef4169451b845a2892169c5ad0b5601640f140ed8bea193c169831d06860ccc20685ab01d910361a38343068a00140d740ed80b62b1c294837d081a284407689ce881b3c2c3af8a9f13750b4e2fa86d10d86193432791330b5616b41698789190e1dbc8ef8fad036238fc634800523fe1a14928889685a71b445de85f50da21b0c02c840d03c509469b086e7119623445a78acd106618845f382511b760f7c116ca170a7e28720fdc707234d0686169864d01d606841a2834306660d1c0fd92ef158d07ee32981e2834301d430c81a1041e0b4c0758d8320fe0bc411687610d6a114416f907f08360bc4087810d0a36302c0fd476181d60b7c087810d0ca607ec36f8c8727c507ee326864f0366078c34b805903e2107435c902c83c7001c7b68c69232e2e7c4628d2b16d6002a0d0c0750c320b4c32781a10c9e193407581d703ba095c6ea81b30ca606bc1ea8a7d11d605943b0878903e2078c1618b9f1f5a35a471f82e503f506be18e8345068e06ba329c653264d23ae6ea825707aa0b5c53e81650d8e188c643876f1eda31a48cb9185000e47fc342827f112f1bb458f88c481db279c3838c2d01da23823afc6e90e0e232c5a78c2d153e275a291d1330a23144416f44698b562b5a0d7c007035d0b4e326864f01d601d430c84690f121a94169820f033e469429182e1046208b45b4875f068a0d0c1a386d50922127c25091d5255641cc462801711d6225c00591e7198e39da5b4c20f0a520b7c28885130eee302c92491e716d229944da8a231422279c5198e3d1332124c6634b698dce232c5a78dbb16d2299c5f3ca2507be290a5b4c8d1159a232c5a78dbb0c42299a291c20f05ba144c36a875f05ad0b4e32781a10c9e1e1c0ee852317f6095c6ea8499063a1d7c3b28345068e06bc36a800705a6107c293446980ea1864294864f01d62f9c5358469033e3104170907f05e2111c6dd88e11aca2da41a2834704161bdc622c6950d752da662c80ea88d3193c0d0864f01d6075c0ee846916d22fec12b8345068e465a5f3c0750c32193c0758be7033e310483f82f1088e1b9c4688acd18b20d141a3820b0d761a146224c59841e0b7c288810d08ba1a1434b8c458d2a187c6344c41841e0b740838513008e1b5422382d7068a0ccc3b3943897cf193c0758be708d206825fec4850d7511a632780eb03ae077429182571baa2fec18e8345068e06bc0038695083e1aec2348c7897f70f542888a7c97cf193c2d1837303ae07746ea8f0914fa0c741a2834716d22a7c7b64a7d85ae1b1c8994937a6b61cfa2e8c2ff1161096e385917683f7016c02b805911864f8ca1e41058b0a47fa075c1050c9e193448c80eb0da217d430581fb14da26e450a829104b620a458385290ab6022c51b8f7518bd096e4dc8a6914da28541488a270de223245ea88c7021e17442bc82df063a05ac96b833f25de156c12d45d1958e22c417f825683f703ac368864d03f6466c08792e7077f0c7416f41fb81d6182c368810520a619340fd882905fa2c1c294855b046a022c13686f111922c841df85790a22248418e9343188a1d4a1dfc5f50ba2016c0878921063a4a2a0fdc0eb0c1617d4368810520a62464326864f00ea3c2c1df857914fa07ec39f87450d6a0c0417f804708a2146449c847505be0d0449b44759e1611d249cd425127107ee458851105fe0b7c46e9285252e234400281fa877f3c2c2fa86d10d9e1b0c53e85d1158e1d1429083bf1272006447582cd0a1609ac7b545d18abe156c48e85d094fb016c08782df063a4a3494240eb81d6041448c8a6d0c9e01d430c8be7250a23445668a69034207746e982570d6a1a94463849f17f63bac53e4bfb8342077412b88c703c60c7496b8341067e482253ec41f14fa11e2075c10520a619340758a6514461a1c385926515d62902285cbfb191503ae327810500ea18645f389191e1606840ee8745250a2344566825701d642dc2bc90ad0a161444775800707aa0cfc23a4257842e095a5f3c829033e22c2075c075020a186482989190c9e06840ee87451ba61ad4352928511a22b3485b92851192234456681a103ba3c2c5f381e3063a03ac28a82dd04261c2c94288c916423c2c23a94010ea103ae94288c916420c7477a8a9b01d60cfc385875126821a1c72d89e483c706840ee81d705ae0f54109810d03c52f9e20f847907b22f9c10982d7063a49ec312926a97cf18949358474975f2f9c3a84baba34a13220e6c20f03992d8e24f8b4d8a421474083841d008d2cbe294872292ff14a4209851c83c706cc0f1492b8bda103c2f548339a4e299a1eac3d503411f4e15791dc8def00148cb4433842641ea1b9c55306e50416082864d27b5096e4958a44820b04142bc92d10c9a193c03a825b08662cba2e7c32f0de910ce2bc92d10fa612646fd897114ce26cc51086e7119623244698b4f16421ea42198a550dee2c3a219c5790dce2324590874f0d0a1d4c46987eb0932129427c85b90aa216842d2931d0982132463489970b9e022c14a801d04023e8421980e08fa7086c2bc8dfb12e2299c4d98a21146228fc9408493119623244698b75164e2d3c5908bd50fd644143a787531ed2054c88c87d31066033c4bf8d070e4e049c04a483392e228fc7b481530f8a20cc2498997277a) (ReplayFast.packedGroup 6 0x17141d884590902216c42483e2a4f703ac4898a6f1dce298c67c8a6ca4e7155481452718a320b7a866c6af219a2eca592c603164a2c0a7b0c16b1ec1499684d8c589a3f1c2c1388d1ea4c7252c453525780ea1142928c41b08a21a7c23c524d8116341a91ec713242b156c60e92138e7e2ecc6aa8131248243ea8fdc28b23cf00ec63851d591964ab46d351bd8926276a8a8c67d06121d1a863c48d1256179c0ac84e9032540de0039036a16f46fc19783929a3f316401dcb8d00752d36156819b03a924e66b082170da9244e48989fd12261c2c532893927b237da49cd053216d244e07590b71226196c49c8579169a297468e88ef1aca4a7a5a6cb4d264215e48634b4d8af21c4c32d81b7169a156c5a9902920a61ab4414874505c246ec21386e71192234c46a8b210f521ec49d791dd139a1c2c3a9874f0d1650da5a6c6e70af2232c4648b21169a347c84d8a309a3f15e48ec4b4d9a3a288249cc0eb22a24dac07589130cb642dc8ea8713158e39bc5108d1f237a12645a98a0f069e1ab44148745139a0bfc1438b4d1271477637391d984b623228eac55b0dce234456691d514ba4a2430f51d5991a475268ec70b1a39475651091bd9b9228c264cc1f5193146e650c85851439466e03680690b89465e0928370a30b01b4033896107be10028a3c209055a1e7c7d9838ea16f03ac8a390b6a2ef150c3398e28a2e72274577514781d6451c8a8ce6f14b9451e8bc8e6f14cd100e17c819b041e08d200fc7b710ba007c20151158f3e2cfa886c2b903220e5a866c1370bd9235e487853f11ad244e48989fd1226299438590cd1bed23de458820711ed441672c85bd0f4a115c86cc85d0b81433648990cd20a64f62866c9132199373e3438dcea19b03ac85bca5f14d6366c532507b811e036a681c0330f4a217c68150738d1a0f8430e4d03950a1204681504386820cfc37b45c1950a12040ba85c0984726f485c89a28ebf469424c875f0152308a819c005230940b622b861ca01716fc8b985bc9ff739143a24f8b8b863dae42d84809ecf234c3d488cb171a05ec3d185c5086217f2796c4810b893bfe38285890b162a143d2854505ce1c9a766ca3507664bac764c43b0bf939362a984508a2f23543d888cb169e0b9c28b87269c2f2d3c5c686730bfa10dc7144e0b85d244526b8c3ab1ae200e2704c7a500e63d9c542493ba23e24ea6fdca850f4a37862a490a90e4d0f8e1f186209ba70ecc33985fc92271c2c48980eb0cbe39bc4d98a5d1bc230cc4a58a671ba624643a98a0f11de2e0c43d4de194ba25c438583f30dce232c46488d3171a252c59087a914ce24645078dd30ea22dfc6f08a31196637ec52a858b22322a1442d84811ea63d640bc85c49bf71c4c2aa87932015378638991cf0f2649aa6e9c31d23f5373e38592f30e9d366e4a58c589b071e7c6c0c1911809348e17b874697f70b8c1b5491381d6244c73789b3139a297485c828b0cd619bc374807511962e446918a31123227344d9828b14ba2fec4fd4d238e26156c87d8e910e892fee50786e911922c844658b91171a25c43858d230d162fec3a983231ec63cb25fdc68b0dd223543d888c91642232c5c8870b0e9a2fec89b858b06d6295417085551a4f1e4c3a34d238e16338468fd05324d534160ac8c79825a064a5fdcf631ea5244e4898a67136e4cc44e8828b1855244e5fd835901d6244a633c5511f6d244e6338913047e4b448bc868712da26c44e5828b0dd2338446888c9159a2c843128cab08c23bfa633c9b3139a48dc52e4c59914e322a620cb8d26e9244e96c88cb171a244c6248a5c97f74a144688acd17f62fa24bfc8b3169e38ac4bf8ab497f703ac94288cb169e23445668c8b14f72734507910714b903ae0758a7b1c992ef60598b4094f703ac38d8a7b13f92eae3cf829909161ae42438fb3240e0e3a5b4c48b008d2c7e1488293130129ee075871b26d5069605090fa81d729ec0d2867501d6280253ec05f0b4a0e9253dc1a50cea03ac53d864f0c9a24644d189ed27ea21ea53dc1a50cea03ac4fe495f89c6225a475c0c1002d225e24c8a7a9067270413a89d88ec3270c13a89da8ebf12640548baa87ff1e9c42f83fe8c270a2c14a898289070a5400e80b70dda23244698bd50fd613640a580de87ff0ffc20084310905184624c85512639182e4d1827f13a9148e3088038834b0694986431585e60b5a125c8b30cd1069607586130c22193c32686790cee2eec35686b10d5e041c0d291bf062a10141258475841e0b72202c2132429092e8df8107049605ac1978405093246942928ed7000e1082202c57925a2257c9f84315820e0c541078d67212e4b6c54792b1026a09b418e85ed27e24b9c9458bf2862b041c12e840506e60c52202ce130629092e1c7839303160b120d2c107034a092c1079356849715e4083866b04964c0c33582e120e204ec87d92d112be29b453793c91531092e968824b07a63c2c3748475119629bc50a89d3169e2a321e9c3d314d9069608392d10d5e1ab4335825d034a083c83f8d6725b6367409a831d0bda4b9ca0986e7186a23243918b2125164d0c29f8a5a84bb469460f424ba5a24b5c1be840504b90696083824b183e0692125c55d06e6092a169c0ed0c161b0c89985a305a60bc48198a8f1cea4ee2169c6c32266193407685f50da2)))) (q (q (ReplayFast.packedGroup 6 0x232454d88d1159a232c330cf0b0cc22f3e5e79284a3ab4a144648a9b11a22b344658b4f1e1647545a78e2b0cc3299c4e88a4313d226dc30f90b90cc224c2981c0eb0ef61ab403a878726064c7c99186e7119623445c68b4f159a4cac999d2eb25d23124976532b94ba4c9e50f8bad14794c8e24c8b0ea63f03ac3bd837f0d4a479453886e911922a6c4688acd11962d3c3c3931712da297450f8a61141a294c51e89cb13c61c1c5e687f1185a3ad43448d8b0a86320a98bc6e92627234456688cb171a312497351e58dbe4792981c0eb0ef61e1c29493030dce232c4648b4f17aa4bac4b68a1f14c228bc5068a53059628f49838707223e0eb42c3858315494bae7158a35144a0ec4975530da61a3bb65308a0d1dda272a986cb4f1c5628d484d8a24a60714a432f80eb0f0e1dec1bf91a50ab21b9c46588d3169e1fac981819b20fe100c6b393c704da0acc045930b1c564b5e5068a53147a278c96b8994a617284c52c89e914864b5c4cd530391962d3c3bd91d511a22b344658b4f1c564b9e53391fb944a2eb452151d594c21c1c5068c2d13952ad650989e91cb627421bfc0eb25ce2ad41bf85a3184715541a7437f81d64b9c55a91d507e6196c61185790e2e48541bf93031e161b9c46987a9275e23245ea88d1159a232c5c88b8d13f227ec4f689f713e627c495689bd256e39646598b0b044612b4796437f8e2e485429486e711a61ea49d788c917aa234456689f913f627b44fb89f306fe27c49568e5907662c2c1f14c23a3aa196c075871725ce2ad490a86e711a22b341a788b115ba27e44fd89f11846268c4de91fb2613198430f50c795b21b7c863530794ba28bca178a3ca60733bc8e5914aa5fb27ec4f989ef255a312a943c6850d2e31a4002800723fe2f3446251d581d64b9c38b8ab5242a24ae373892b11950f2e51883cb1451431e02f80610d2a0d3422e492b93f227bc84d89f0869f24ac362834e9257352434f8cee833312342d1871712564a1c27481990d8a148409690c683331c5c2348199008604b41d24ab5a6362ad48ea86e6a5df2e344fc89ef13e219b462e4ab581d62ad42d192e70e2e12642a88b3d18ce14747ef84c9258a058c0ac93d308b92ad655a92f6a52b0d243b74ab593fe1b9c97e83f3156a15e424c88cb11a2234c5a78acd0f52074c94a8529215e4bba97ecab50af2126437388cb171a2d3c0e992950a522c3c6b889f8956b03ac97386e711962e345a788b303a614a455a89f8a5f31b7c8994ab58e2e126428e8413183e35c426492c502c611743428ab4a5ef4b2437352efa75e27ec4f689f7205a261a94ad2950cb64a14620cc4111954a56373927925294b264658b4f25914bb65338bad14494b9e075877b0dce232c5c6937513fd4b5e0bd803ea59b01dc06352c993fe4b1e9d581d2a56b063c2f652b38932242487d84c5081613dc32f818b25570ae41ca4c23984627e294ac9ef11922f544658b4f13f626f44f689f3252a2a32207d423081e1302953c4990e2e148496284c8a52f299ca178a34a52b1af4625475f8ebe011a949c6c7046d4a3619e85ad08b94a061a3927b800e0014487527391de35ac58052139f7249028c8c9bd051a261a89fc0d513e1395e27184c09227283c14389cc918f0c743da4887a32246922a6c033110e1532420c49f0942395a2e0c275048911862a18e2888b70a1c4c141a5826a04dc11b40eb81d6244c53188c70af249ec389845b0cb606945a98a27146e29a4522913f285d0696489927b0e2629b423084990ab6452c17088410d5a01d40d289d3279248fa0d2d27b08c2156c389914b10821ab403a90fb0d6e126422d865b0b8208c40d28ffb014e08bc9c7802903aa107400c48418ab61c4c90944619226116c32d8a2701d6298c5368dc9146d116e93d8919122603ac53688c724f6197c9398a5b07e626e4389857914c629a44be8a1505221ba446588d111a62e3456687eb0f5235c423084a50932156c264914b0982022c17084e3133a05ec8eb8fbd0b86036c0a986030c3e116c42083b488c3244c5008913142a03ac93d927314b628dc53485c114da26e414886e911962e4423045c1a4f61c4c17e85c1109149fe6aa873ea4e71e4c9398a00a05b30840bd85430a8a40b42e152779cb216f4816c7a510ba120422d902ca30f1e543a3839703162eca463d27b1232231a857c4e32189231e4898a01215e49ec389891305fe0c044589187158e231a857c913215e2802796cc830f4a362c42e81751e5942be93d925d1226296c3898a1514da29a407585c110924f248578c1d0d5a1d12857ca6d0dd2232c5c88a3708c311844e990af24ed118653686e911962e345318cb313a6234c3d488d1159a2e444be8460a4bb1e4c680484990521ab481445c1922628540758a6314d229b44be85290ab6157c45885610aaa28dc52d86e7119623444698b8d17222b343d48cb324ba274c9e48461a13611847b183e399061e94552884910ba17042c383e2a4bb1c4c38e820f05ba244c53480eb14c628dc53686e711962c9c4688acd11a61ea45c68cb3043649fc107810f2502197c0cd925ca503086c37388d50f62234c3d488d1159a25f41f9865b13720a44230928102f20dac18e9414a503320c3d28e091b1621740ab85c088c31a2430e8461220949fe4be80731cb242a40938179096a) (ReplayFast.packedGroup 6 0x10342d18a7b05960f8c2cf86a50cbe0fcc0cc85290dce232c4688b4f159a38ac99f46a581d610342dc871706fe0b2c1f1859f03f213e432d86e711962d3c97588d117ea2e3429e894b146a1a94512453d92e246144ac440d81d61c5c1bf82cb07c6167c0fc820f0dce232c46888c911a62e345a78acd17aa1ea420685ab0b5a1d7c29e8a2f147a29842498fb08a7b15e4624853c8b3f2b7445888488a7b4ebc39c8a67142628d452c8ecd13d2124c7b48e59161614f2206c59f0cb60fcc0fc80eb05961b9c46987a911a22b344658b4f07c6086c1bf840d0f7e25b452e8a2f141a294c30f8a610a7e1a2438393450e451efe07586e71196252c3df440d8e2e10323dfc6e711aa1ec44648bd511a22b344658b4f164e2e3439c897914ce284c51a8a59136e3b3424982910c3e2c2c342845d063a42ac7044739945228ec8c58a428b3f1b9c4688acd265603ac16581f90dce234456688cb169e2e341f1837f0e2e4ccc206d1af15ba22c20fcc3e305960dfc0758717093210342d18551167a319c98e851d021a041c32f81930bda1abc21e907f008e066c0fc440d81d61c5c165921506fe0f8c10787390b5616b42cf865b0dce232c46888c9159a2a6c3af840d13c629745308a3d251e24c23afc3430dbe477c8ca459f8cbe1b9c46588d111a62e345a78acd0fd6167c995473981d61c5c165921506fe0f8c10787390cb629ec373840d119623444648a5d136229845068a3d13c62b3454d82911261103637388cb11a62e343f58d7112be0b1c77b89291892103239cc49901d61c5c32f81b70dce232c46888d311aa2e345a78acd0fd61ec42cf896d14ba287c5308a0d14a628f45e687070d0a1a2422e91e5063a278c13d85170e7214a45878fdf0a391ce638387230ce21e944048c991509167e24c8d71161e14a48d285591c56066c17c84031ace4f1c13682b3081b022c98543e381d60dfc206875f0af2168c37388d11192234c5668bd50f524ebc2cf83f30cb60f8c39c8a5d145e28345298a3d09263da458587bf108d2f3e00388b6908f28bc72c90e10b7e16f40a3843115491ce62d1857907c61ce43dfc529235d1ce637388d30f524ebc4648bd511a22b344658b8d108e1ce45188a0f14aa32cc249910509a51ce637388d30f524ebc4648bd511a22b344658b27171a1efc65984931a0e2c2c80587391b4d1efe5028a2d0b7e16f4301817908621efa423ca3f145228ec5038cb324ed1d7e07582cb06fe1c5c2cf865b0ebe211c0cc852923aa29ee1a192f8908f0dfc2cf865b0ebe0fcc20683e39c060f8c530475f8cc203aa1f1d28511a61ea44648bd511a22b344658b91171a3c2c701916912f2299c5098a3514b227445218ecd0926088c58584ad01260f8a2cfc40d01d60dfc27c859f0b72211c373875f11a229c6566932a908f15548d7475f8dce232c5a7875f144a280c88389c08ebf1b9c4658b4f25d62e346248979146a1a965218ecd0762124c9d2854c8b3f03ac1bf859f0cc346bc458867d05fe32f22cfc40d0dce234456688cb261a4ba49768a71081b03ac20685a301d610342d685ab0b3e196c94288c91536234456688cb05961c5c90a837f0d4a29846b486610dbe321a352c59f0cb64a1446583f3081a15e446987a911a22b345a784990e0e29ec5e7896d141a294c4e58c2d151a14a43358075205a395c4ca440d8b3e196c94288d1159a03ac1658717242a0dfc99186850d2a103489986df263e187c52e459f81d60b2c38b92150dce4b9c37388d1159a232c5a78a7b22f24c9a165c37f01d61dec3c386a50af2167c10d85d70dce232c46888c911a623545c68b4f159a2f543d487b1275e1d7c1f9865b0596299c5308a13146a29645218ecd136e39642498f6905222c2c3d293eb1c110b2e3838c4914ba28bc5068a53059628f492f8493223e16f458584311e591d7e37388c917aa234456688cb169e2e34999875da60e287a2ebc20f01d61d743b286ad00ea1ad43c3871709321b542fc83a70a222c3c228865b0ebe41fc2eb459f81d61a942bc877b0f0e211c37388cb11a223244698b8d17222b345ea87a9275e167c1f9865b1e16380c5338a61142628d452c89d114863b348b4849304462c2c25691709c071b9c538c8cb171a312437388cb24be3bb22cfc6e711922f544658b4f261a146c9749307252e167c383866d076249544e1484781d61a943ae87650b5a16ac3bd86ad00ea1e1c1bf86e7119623444698b8d169e2e4456687a914e2196c78583f3093212942bc884712da29745308a0d14a6272c3838c2d0a5240b44ca84e3222d211e7858579189225e45098a5913a226dc85c93650cde0ed4423803305c63f5410e4a7191a22b344658b4f01d6197c70192e714f64c9c5389316a5cf234456692e69c071c5c1098e0305bd1a96075877b0f0e0dfc98183f3266a4cdc37388cb11a223244698b4f159a2f543d486a512da29745308a2f141a294c51e925f0c3e1c1c24987231aa24d1688f86711e591a9607588d1159a232c32d83f30d4a47943bd894b267f25e45338a1313d226dc13d874b0c414cde107865b0d4a479435680750f0e1dec373895f1196234c1638ef7171a1fac494808b2616312496b5335a606196c075837f0d4a1dec991d1e5250a232454d88d1159a232c785931f14ba298451e89e312631c1c498531fa50a)) (q (ReplayFast.packedGroup 6 0x23ba53dc0390c96211c32b930f13e227e44f783b117a51abe3578a63147a212493091608d5f0ec453d86ae958f161465b4a7b8cda1a1c60d8e3511c24ba471446afa4d22cb477144b3807212cc24c855109ba179c26086af00e912ce4fd80390c96211c32b84f90b7227c453d8a4314de25e45128a6109260f7c99883b11c5e187433788a7164e12cc68d4a7b93de27c498d8a7b14c628f49f6929e94f729ec4f84ab791c23a5a53dc9f307623b7c44c8af307be18945004765989228ba259c7650965257e3438a44926f2f344538acd171a23c43a8934307623b8a498d34113a5240e3438a2690934a2453148478072192c32b87810dae1c5c58d876d0d0a1a7c03a884701e614a44fd89f313fe1efc47081d28f7f35943df484780721e0438b86d70eda192c342931b0cae212442389fa90931a1450c8a43145228f49fd866d07623792423d2ad0f9a2b343dfcbcd13dd1eee0eb81dd07251d96094854c8ebf122c7d9474b84e2273a352c0b904fa091a2ebc33b067a1bda291cf651481146e0cf861886fb067466242d380be2dca128c131008d07ee21b8ec8839b066c9e341af8f163e020d0c8cb169e4b1a076c15d02ce03f201cc0eb0e2e00e432681cd14ca288c0fd840f14d603b42bc85a31c7e148c5208a57068a28cca17853f05a6068443787071ae903b6075803903f6103c327871714f603b40d780390c9a07345118a6501d607ec0768a4107be103c38b8a6b0d2a11a487386c303421c1c3358bbb0c42041c4538521169e2cba076c0eb081e0df4075840f01d907ee0e689fc83c71a5c19d845c839b00e4327864d005603ac38b81fb081e07342d585ad0b46148c27786e711a22b3428d81e3034219dc5dd869f020e0dfc2eb8345156e0b8483f91bf026e04ec12882c301fd175e00391ff000a31a45d688c48a4703ac2d185ad0b56103c32685230e2e126428d81e3034219e45dd91a516f243ec05284f683c703ac207864d0e2e1b0c36882d3190e1d7c0f1451b81d6103c38b86ad0eca0b4c0d0440f8e2e19d420741cd807207ec075871714f6193c0e6837d035f146c0d086770d3e24740d7845c8a370df4075871714f6193436185f505a6321c28d81e38666078a1bec0eb0e2e29ec32686ad0f1206842fa82d30a360d140f1c00503c5073607580390c9e07ec38b8a7b0d2a03b4234845d21ce1b0c18e833303421b9c3358bbb1196041c5a785210a52370c1be40ed81d61c5c35681a10d9e17d407681cd00b5146e38b8347119e015a207c77b126d0f8e5ea92fc8597088c4de41fb93f600e432686e711a22b340ccc9ef175a27ca079cc1f21f6058c962403981d60b2c330803881df22c433e902a80730b2c0778a5f01d61c5c53581fb0b4638fc1a280390f12080464386c70d4a144495980f305e2507c90840f381de03ac0fd8e3f007208043c48a5f14d6168c1658717068a321c36386a50a224acc3628199062a1a0c226844321f613048ab80ab01e203cc1ca419981d61c5c16581fb01de38fc1a280390f12321c3638a6514be29ac2d1894b0d4a144445386c5148201d42078198807303bc07582cb03f638fc1a28a410b4616b42d58a6b14be1c5c28d820f0d4a12642eb875f07c600e422694048d4b19b43838a570d4a290228dca1114d6297c3368707126a273a0fdc0ef14d60b2c52f8a6501d6146c3c4833303f5146e07780eb0e2e0b2c53d8a6b14ca297c28d91330d8a38f40fd86ad0f0e01d452b87070cda0f8c352ca330c8f124c78743e381de295c50889e714d6297c1f1864721f62c3c4af808b0cb6266467b817b017232c401f464794d6297c3368707139e1ebc53c941718da0eac323451b81d603bc1658a6b14be1c5c1a283470dee0f8c563865287c714a47b742cb81de27f20fdc71722661b140fd840c83332eb451140ef833203bc1658a2f147a124c37388cb12323ec453042cb81d6066428d85a312320b2c19986e71196234456683e28a37066448c819901d61a9419980ef0dce234c3d488c917aa234456688cb169e2e3438b87390a36197c1f983e30af216ac2d693af1892299c51a89b71ad2124c34b84d303f227a413f874a87c71e2438b91330d8a0f8c2068a668a371ce419987890cb6035497590870a3650bc3dd8bcc8d4b066448c82ca8b3f0cf48b542cba2f227fa077c0eb03321e2438b921501de29745308a3d0f121c5c37388cb11a223245668a9b13f20ccc7388a1f0cb626c420685ab0b5a0b2c4f1837f84261d7a165c27f126107e636f890281df03ac38b81990f12485424c80ef0b46154459e8c670a3a3f7c0fc8333021a117434b8695250e35a40fdc3e3114d07e607587170f12485437388cb11a207ec5668a67144a290c0fc8bcc81df30cc0cc80eb06fe0ccc165865f0e2e1e2490a8499171a35c44a58a67136e1b9c4688acd081a16ac2d68d69190e1b1c288840f01de19ac17890b913a11036644845c87c71c5c4bf868508b90dfe61980eb0e2e06643c4921513fe03ac0cc8789171a35c45a78e2b197207ec29482e10b5616b48b580ef81d61e2419d820125660e3c1c98eef01de43ea165c0eb0e2e06643c492150cb64c4c37341fb969e38ac29484990e2e25fc0fcc685251a4a9a0ccc0eb0e2e0dfc16583e303f2167c20685a314f606645178a0d147a278c530827b03f50666075871706fe) (q (ReplayFast.packedGroup 6 0xadc940c20f20fe425c11b819f0146011a6a9cd41000e37047b684331aa5336e36b871b28861e042348cdb173e16b43b8527785c237528baca6f24da45d2077c64b01dd49a636b871b28861e04234922d1ced495636b871b24a949760868db6a4ab510c3c084691f5a48b62d69211868e1dc28edc9a9050642ec4ed51cb946e16146fb4eed8e361b5ca21878108d214b493d85ad1635174638d873f0ba21d026f9c345068e2f3a66dc345068e2e7a296c345250103be37284e70e3614b43c680ef205114b66f98cdb129227344e289c31392272c4e889d30a5a4d0466a4cdb9be6336c8ed8a6e99b737cc91687052422336c9748a07147a30b4470889d0cae2bbc50c4cdba42237cc916870519b62834930925f185a23845ec86570eb9336e249870519b6283c9d08eec99b7472c50582e519b537763828ddca39716148e552119be648b45148a31242228ba916ca37148a296c531853f0cae289c1d8933c9be71b94273871b0dae510c3c084691be615e42d692911ad20014634927b23fe22dc46b9215996e477e32b88c49be71e04a218b1b068e37cc6b451cba3960b948ef8d1ca42328b45028e9305ca33548efcbe51971472e8e58a0aa3b7290c5338a3524da509a8eac66d0c8d472e4aa91ca926f28a45188a05145e276c7498a17064224da8e5c52d1ff937ce3c0944316360d1c002927b000e47fc45b88d7092637ca8dcc4eb21e94656a178cb710de2f642a383dd169e23bc49d875289cf139c4fe48b18e2e1dec56e88b11c133824677504b90ca12c2267c4cf0c41139e4fd84e7209626f2870c7170b5616b4787916aa09727cc4f8834f1c5e4eac2bc86570c9627bc65b89f89e1f1b5c1a48f2c89cf139c4fe4ed5961250ba273c9fb069e3b542d1857913e62804273891913e23c3c4f944e7940227c410d8f0f0e2615543c7873f0e860784188813709ce27bc33589f10c9627e49f08e3689cf1e3c2734f0fa1c2195c99489ee89cf139c82549098f3a064415e84eb0cae196401590f501fe03f40608dc1015e080419a89089dab0d3c78789190af227fc95691951daa195c6d492fca32b1c5c2d585ad22d6463e36b833b1e5b1e0434b876e918b001400388c49e1f0d3c78789f10c963cb44fc89ff0dae16ac2d6916b096e0d2432b865913de0ec49d64e818f523a02787c71d255a27b49d5871d1e1d1506049854109610c4e24c8312a1e70a0c62950c78e1a43ca860c16b24611cf638a873c9bef1c2c6fb47318e623b2a182c305218d2d8e38d8b62919f1c6c4674f2385f6430260bc79315ba32948e649238f2e248c60b8b3a9a073c8c681493b8e0a24ea189c3130981251e144894697b70f845ed489b80d6226a627c715189d142e141850aa2f71c648ef473d841e476a398c73d0e61431e020918e978315045e0437f8e320dfa288c77b218d143e2878510a2e70114a0a5171897e45ea8afc49f24592d0e3868b429a3314ac68c5125850e44920d7c5a9035d2d361018b4ca2a31b849bd44698e2e11a2329c7170ca544e633e934a9aaf05ac6ab40658dbe019288bc6dd2271430610690c091f30e1447c40018e2a0002794c3591e5144163ca915083c71e240f14c19866a306212bc71b04ad1da6389876894f3086c53c50e785324cb2414c7151051428e25f90a29eff1b747bf50e18e924b4a866c20f22bd41c60f09070a157024c2a08d06a0db161c816c1750b7d402e78a906c9ffb161468e40198ef61b7c8638d4915c61a5c91440178032005c1334f87a77a2792072c0e521493e065678c8a9edf3c6466a4f65833a4f1a796c9fb13ee27cc9568a010b0a32fa6eec32104de377263cc5ed18f2147a794cebb04f2260a787d31b1ddb339c6164edf87625042764ca3f139a265c6868a209c8f0f7c7234ebb84de09cc4c44dc79b8e272a6eec7cf107531ae635883a9aef077402340ad80f204bc0564c2387623192563ca5b135e282c75d89e086a327ac4ec89dd158e278a1a7c03909661c4c1a7849906a2156c37c84c522f613021a7c03909663b7c3bc8c23069e196401c4b039386272c4e28e2313812bd657a8b02995f35dc776434f9d9212cc01c8edf195e1c4c3bc8b1b03de1b5c32b891915b200ac1a7855f0ac248a41a68ddd02ba058c77680af1dde1bfc9ac4eef8e0203d42784eed8012128489a85269dbf3b7c4fd4c6598ca12ba76fc0390cae12cc38980390f1a3b7c92e8555219a1cfa76fca0113e64ab44f789f707be16149f08de89d9b289c7ba8e429d9300e42598e2f8e261e3456e88b1239938268e587429c070c747c34de584e20a244c24dcf908e269c6b889aa8f7f35943df93fa9b5b12642a884dd098135d610690a49ae336b45e64cf7a73224a2658c3b1144d32660eb81d904752f3e0028bce98cf1e142ce4889814e0adc272888897bb3d444534bd389323c9c05384e5218a4f548d247ab993e02e413e87aa976b13ac7944b8b9352276c4e18b8b13192de63cc86570cb200ac15e819109d603f42f790f502ce4f9a5b9c19109d603f487a816707212cf61d8823701162ed253dc3df17b9211e7fe89aa896727ec4ff84b30d5a01d401c87990df2211c3258a7b093213042948a0103a6236c590868725e112ce4fd89ff108e280401c86570966192c4fc8b730d0e2cf25b9d1b91b9d2cf64f98bcd159a23c49eb4b2fa2e6) (ReplayFast.packedGroup 6 0x3bc829864b0cb2465405786a70e361e6436d8213176a3404686847318f2154c2ab8caf0326031c2f786ff21490e8e7668a62815f05b407790530c9619648ca83a324de0d54556815d0e0a02bc8448529267e24dc61492e0815f196432580ef20a646541d1926f155a1c140b6835502ba059c02f831d0056122c1e485570bb2247499f893725c202bc1d880f725463b244778caa87fb28f4506896d1396124c6ee43c9821a1c6c53e43a381de1c6c3cc8213176a3404686848707921aec10581d900820e8a1e4c48720a634043cc8bb504261c6c8328a910747064c16e90890a2a144c102915d07460fb20b6c0ef20a6192c32c91950f32233c0b686850d4e4cb44258529079249bc5568705267e24dc97083b115de22644508af31666346c9fd43c98db6084c5da912682db03bc829864b0cb2465438d8799267a49bc556870502da0ff410586b903b20b6c99f893710960f2433692e0976f506c779416d8cb21c6c086816d0416076416d4aad946e289c50a8a6313d6274c1728f6f1ac50ff693780ef0e0a2ab423d8487179e47fc462927b18d20ec41fe4aada4de1c1407791950e361e6435d866b267e24dc8328a9105b60f24425ce9f09d6179a1e4c7050a52145458183c9040a0f644258aad25122bbc1d8889920762bcc2498621147d2ab663e82e5266d212e46086871b9e4cdc7cb850b13c50f268198b9f18d2142c7b6424587da08120b6c6590c9603bc8299195267a49bc467871b0f320434968884b267e24dc12282c1019205b482287010bc617745db86bb088629f2122c0ef20a60434937871b0f3213ac0c391c302da17bc2949045016611ec1e487010a4e09b42098aad268e215497d909b04894d1e556885518fa0914944909ba136206a556c8c10d0e2ab49a2c4931ae14cfe9738a02a67b03bc46787990db6084c5da8d01224d46562bc85a10b4a4b540028d69173e2f3c8ff88c524f631a49048705106e465299bca05141e281c5018e3714194cd65218a3514ce298471b8a249a1b39dc5e791ff118a49ec6868faca24f031c8934c7d8e0a31f2999c20b03b20b5a996c05f0d392ab650389c5147a2ab4521485593ba27a44ed89d713ca25344ec89e3137620ec1ef83b110a93a7e38d85ed1a0a064c29081371d3d4c9e75c915ea60b49ec90491ff118a4c1463451b9857a06448dc5323826a0e5a5b9c79d057a2dca98fd1612621492e15e819109d603e28ded1bd13b92ebe3828bae8f570f7c3d54d01821a1c6c2e8c3411b6d112638d878f0aaa34042e88973060246ec2248adb0bda179c92584eb03254c5e1998770a62724a436a8d6123e5139e100833509cd4c3e4538624a61b26e44f58a631db209c401d88a6a61725b455253038f2238ba97ecb2127894be61a993e2a5e3359431252ed8da209aa975cc8b14a94b9e5108903134e315c4ec502fa05e20ea68aca03131226945068d15137d49be51a8a61144a0ec493752d38e4e3a5c336925e9b8f371c4ca52c594c2499451252b38cda272a956c8e118594a9e4c58c291329485668e88c10ea536c62938db10a4147561908644a39737dc52e46458c8a1892841ca0f137e347c4d24f6f84de09dc4cf4e1584de09125d0c5c317423472637cdf7141d2a460f0831a87af11341eb44e7872a0e3c09b819481df139c51d80ef1232290c3258a3d1c2a28a2357c89b0371139e07786e509ce1c6c357820f05e231bc35780ef05621b94273820f05e208dc04589190f362a445188a5514d2299c9d0926b1a0e2abc593831d1122420c1c84a918d5e03bc37284e7041e0bc448c871b152228b451a8a370e0a0b5c18e86571752285c47783df11512a4607789190c96472c24986af01de0ac437284e7041e0bc411b808b0e36192c48c82d7063a195c548853f1a0e21845908f6f167a2abc5134f6f909233545314a9194c22cf451246af81de24643cd864b0dca139c38d86af0dae0ccc776918f08d21dc49168c691ad215e45e790370a7e4852357c64b01de246496886af1462295452e91d514cd1abe07789190c961abc5488f6f2397294c52d8a590d0e19b471b865714393dbe24992a70a7e4ab47b78ee7184e195c5134f6f89261a1c7b746af8d5e2a468e58a2c8d5f03bc32b89190c962a4452c86af14392a4637284e704261b6c077832d054a099405984930cae418c1ef8a270b0a2a427b7c7051edd4ab653187050b0a195c69752a794c2195c51283b10cb249ba948c3330f0a38be3988972955f1c1429f85850ea62abc6834a9195223472701c6d728861e04234922d23fd03be7018a3b145203bc521864b147a385633691450cae2862077ce2f01dd380e37284e701de192c7178e03146228b45178a351dda28dc9798ffc9c0703bc717864b0dca139c70186d728861e04234922d1ad22f3c81b866d1c2948b638d922c9c07196432580ef1c5e380c94892a7141e297453492b313c94a9e9568ac6a52329bc99892909c0703bc71792d10926192c70192a7255a296c6cd8a58a5674e84935866d2069380e52a8a691b4e21bc4768f7d1c062ea2956d2b325a2191c95652b3a54e19b4956c49314de49b465f52a7a5a2124c5298a6314c221247b7529785da0b7a8bac74f0e0a45d2434c49310d14a465338a1314de26dc62b89e8a51b28540bd899ca2eb284c8ba89e8a50f08dc0568474a50b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x43843b841998cae01ec36b8199245a354c701926918d223141a6c9770cb240ca0ccc64b127201ec0558685247a195c24c871713fe45ac2d68b1b269e03cc2948b8b03a502ae36b87170eb61dbc2d6834c80f724e436b8717247a195c643931b0c9627fc03d84e517d60c4c29489fb27fe23846b2819880f725ec91e86570dae321c38b86971e5a079c32c864b00ba12645b986d517ca10f48328d73155a01ec05589fb13e6261c7bb89a312ee27ba21ec4990d7601d424784c9087a4e3a5f2d23d17ca27fa609c66b24192dce91e864b13fe35845818b7317cb14a40e988e11aca4ec25c5c7bf11c12dce24c84c9271e0e9c02c47bf8f7e27ea581c60d00e925ee24c87170aa236b42d1897a955b12649e190fa95230cec1dd4a8992ee266a49cc93900261e1436b871708d2195c8c78659206637040038005118a39dc005863f18d229f44bb88de94fb0ce41528cfc92ef0f7c310827d192924e63c287170b5a0cf458d4937a3e624a21d2c10d068e16b402f871b05be083c1d282da923b0d1488b49099ad63852481cff700ad21563828d950e9d212e7ba82448a3f1074168451394260c844f44449948a274c4f58d0913390ff61d88a1918c6262a1e4c63f01dd0e9675f83a50737010c75b42f98762286212bc3e9151109563c88972848b28dc51389d3133a003453140ef8cae03bc05785a3069e112438b86d70f061db43428977068e0d143258eed08d2380c4628bcf18d235a43368e3684530adc57441e5a37e0e420d9c9031441006e087801a815f195c057416d85f20b72064c1b104c502be057834f0af227cc4fd89f1140227bc9f09160815f03bc3cc871b015e032410782f1056208dc0b6832d036602b416e41b396e61964015416d85e22a3c1c881910159032605780ef20a60324196864b0cb200ac122816c819302bc064864b01de1964030805d1212414c0d9816d87964b4412a822902da07949328ec883cb28f424981e484ab29a45228a2713a60f7c9864229a5121a1c76441e5947a35c452e41b38db60a945b688cf018d032607780af0e361e64064864b0cb200ac0f28245265a343424384730d3e1aa403a8e4d237e08a40c7804704aa39420b6c39b138103260779053015e1c6c3cc864b0cb200ac0f292d1048a05b446780c91ce6343424382570cd61ac40d991bf071e1bfc02d85e70aee14a41028b0307b20f2c1e4930c879728a45c58a1687930e6c1e48a3d14ba21249a243c99d921a1c7cb439b9442276450f8d1f134d06ce02285530365095e243879926ba01d41b98b630bda0fb40c79251008d09165bc85a52371079636d8213054a2ed494b8b6c83672d8c20d824482db16842d28d0c815f03bc829871b0f32192c32c80af00ba0794107816d036607bc96882d705c241fc2458553109615e41e441b381de1e64325865903ca05b410780af20a606cc18e92d104ae122c83f83cb07364b8499f893715de22644508ac316422ccc42c88e30ea6503477a8b7f0926166488f853d221d0f2e51a8a67258a29ba12bc0ef20a602bc0f2864b0cb21e640b681b325a2083c906866b20ca0ff412b85790796144c170839b946e3dd45138a6307360adc59e4513a5c24cfc49b83b10887306c477921484af083c38d844304ae0b7460981df06e6179c2f684eb1a09110e83f82cd20e2110c28f43fd94de4cc499a41b381de3b84170907f091606cc2bc92d107930f241e5c3cb146e289c76f8a6287974b8499f8edf126d0f265218a3514ce29bc512933122c10796057865901de414c325871b0f32079434281ef03da4b441e5926f155a4cfc49b92e1123a23bc3a8940d11822edc71b41e5815e196407790530c960f242bc81e5063a0cfc9378aad0e0a1d4c4778d6b07fa247499f43fd940a476c4e143998e0a1d4c5f28e9683cb0f242bc865901de414c32581e508f64b441cc864b0af219640778799176a0ff45348a45144e26e45e3899c87fb472c6fb8ec9146107961e48579015e196407790530c964b440f28399a4de2ab499f8937242a247447741e5a0a61c6c3cc86db04262ed499389391da609ac0f282d705be0e6435d43cb8db6084c5da929704d50f26057865901de414c325879907960c7419f926f155a1c141e4847b0a264cfc49b92e10cda0ff21e4c33f155a1c1418e920d0cd64cfc49b92e1123a0f2442a43cb815e196407781b30d720f2c9b64855941e26944df8d1f13ad0f2e077905325a2192c46780af00ba196438d879904262ed482f80c722be45742fc83a705ae1474170852907960e8e1d18a368797215439388e11aca24745188e930795247644e8d6515de4a7a42aca211206287c420c61f12fe229a0d9c05d0e361e64425837303fa1aec0f8907105ae084c0d9451393ae26ec6f1885487fb0ff41d892a321060f2647788e10e0a2a3449887508733041c54840af8cb2192c07790530e361e648ca80af041e05b41cc86a7265a0d54425855328090e6607787990c961964057816d20a646541cc848b090e0f245cf91ff118a31a49048f6d06424aa21e4d07f041e1c6c08682dc8733083c38d879907920d54467933310961aec2a9855706e6077c1cc43c9841e1e6402f83c902ba42242f785530aae13ac37f891d25e90f26086820f1cd105b6107871b01de1b6c5da829f10824c4a057c16d015e0f2499683548793) (ReplayFast.packedGroup 6 0x18d613d8a748b5b103c01c45aba156402a1d0c0090bee0e8431a440f810238021d0c49f0742376a0dfc5f32391020600d83c90072020471f801b0b5616b493d840f1ad2190434788c5037e17cc5e783b1258122c6261916a881f16b42d5916b0b5a16ac5568005003649ec320840f118a2f3c1d88e108e732e0c69541a1828e3562040c01b0e2e02040d080ef0f0a2a420d0c1a1007115de1c78395237e3ecc0f0813706310c4e1708f468343020438b83128103006c1e48080826b1b7c94a4081807218dc53980811162006c09a857714be29840d086e68aef27c497b8738826b020400d86dd0af21c5c1a284b7026a06b455a896b04da0a741768d9d05c218c42bb8a5f141a294c53089950a7e308239cca57144629ac1fd91448c6328cc5178a350e0e23fa09ac6dd068a12dc00d8579026a15dc52f8a3d141a294c4f18a1f14c2124c695853f1a5a23244698bd50f5239247e545778dba0d1425b8643003615dc52092df16a21ce22bbc717003602041a286dd096e04d464386ad00ea15dc52b8a2314d60fec1d8853f21f115de249820f263215e437388cb11922d3c5ea8f691f9602cc1ec8577021e02246ce808b05c200441d891f48aef4c642bb805924e20ea209aca33145e04b68bc8a34810329cc00d85ad0e2e4c643218081003627c44fe89f91b9227ba040c6dd068a12dc0408213035a09a42fb923481032b14161808120be04b45298dc71a2904b6383866d185214fc3188cae810300ac27790f5032e04b409a813723d6020416c4ac59466281451789c3243628d255ac6dd041a2e2a040c0811da101ee52a8a2d143a50bc51d401b803601ec539c641007107c60d681f092673dcc4a248c3a0e24662415ca7914e6273a407d39f21be260a35bc4991cae145235ac17b04f200fa037c5f300dd18c678486eb11962d3c391810a8c5310dc21885bc8aef17dc02c45198a522c3a28ac4990a423ee487d450f87be27ca261cd530dbe3db223fc29d04c9108626f8ffe87770c7472d439b88a64c2a0ffd3b50dd5044656286e68037006c03d8038821729844e890b9136d03ce0858db0803718dc088801b0dba01ec38b868f084244cc3b686ad00ea03cc29481ff13f903ce38b80f2822318dc210807b0b4616ac2d6857900361c5c08885290a1e0c4c1cd86e712ea288c5208a5714be29ac50881d311c2239444e87a9075e16fc2de906d02f23cd21cdc8cb11a62d3c3d489ef03a64ebc52c8a43142616fc2de906d02f211fc79a43138f122a42088c5ab0b5a006c8b581110626333c03a43138222016438b807b0b46006c1cd831282231c5c03d84210b5a006c0048111077627f2088c0752482419408843bb80f6168c37388cb169e17dc00486430d1e1b742d6801b09321c5c587851515220eec3b78ed103d618d41d0938f0a4a130c08884f7025a11f228ac64308421e244ff81d30a2a1c8465c89f88a2b27b44fc89a321e626f2210c77b24790e6e62690fa837f1b742d585ad16bd006e36e807b0e2e1a3c31b81bf123a31b48998e010eda0c741a383330f0e0e6c29491a50036108428a816d195e1b9c4648a9b11962d3c28c8ab51c564bea28ccdbb13d220ac4e844218c521ad431b8479179e35a48bc86f680371c5c34786dd037e44cc1a3891d18da190c5af801b08de446a00dc6dd0d1e1c5c0df891d22660d1c5af84990eda1ab403a82570d6a149c00d847884af17dc12b800687371ab403a86370c86126428e8d47161e15dc1cd919d231222dc46c923711850e6e2bb8932837f18dc03d84990b5616b40df8529234a156c286839b0842143e71f8bcf101e35a2210c3450a1e01621cdc68f0bee355c5568eb103fa1ab40f880750c620ea20dfc6dd0b5a16ac2d186430c6e1a3c03d8499235e06fc1cd8e3f000a2d7c5e790331ad22c0c33690b9161e230a1cdd1af00f6126438b8c8700b21e243568217021e455c03a82dd08422c3c1cd41bfa35e168c32186370d1e01ec38b8d57155a3ac43c486b70d5a01d424c8b0f0bee15e413490fb0116336428c81bf05b60fec1708f090dce48fc46589d12286272a66cc5f7075218c40f846539a8e194a657ca5f14d60fec63cccd91c5531b638b891d0dba08fc8f2834304261a6471c8d5287f7297c3368a6a837f06fc5088a0d137e42e44d241bf98da29cc37588cb11a223245c68b4f1722200c54d8cdb18f232bc2fe8c95138226ec4cf83fb048632e41ae81be99b7298497d939c98f34b644658b9118f232be11189d098f3234c3d48c95139231e42e14c9585ca338a63cc8c91536232c5a789bb04860d7c65c4c6d93ce29ac4e787071ede1ebc6364c2994ae272485c89ae983705e41b5450f842e143a0b6c20f02d92f960bd899497bb1a3c3ad4b8b86924df21ddc349077501ee31f807a96e70bb41354b6f85062602556c5ab0b5a001a4bdc08b0a52131249ccbdd0c41221e4f98b6f13a901ee3c0807a8f7f0274263446989ca126486280a7056e221c21ec4e500ea225a0ccc8e1169e2f640288ef880f71b5c234807a815713947e6407b80f624e436b923d033213945f587010c9609b4055922d19b649546b49219179d02ae0cc84e50c961b5c5f58f2b0cae48f403d89390e2e4c6c05584b3062627fc34285ad0a521efc5cf92ad1f59066603d86d7033208fc21e922d1aa510f636b87172452)) (q (ReplayFast.packedGroup 6 0x31a200bcdc1000e001436d8017054a2db444540179b82350457f8fad0db608fc0038005106e2e7c00b8e77050a24343cc8ae9241245ac219905304d635a418e902e95d3001c0028ae8921b47fc81b890d003618fc3c0837f0cae259c63491d1118a125c740c57b21fd243600b8e77173e40dc0bd8005000e1b6c88091ff1b82350457f8fad050a48248ab85851e6e2364486923d04d6259c18e83530e1a2ea48148e8111e53cde382823f1e6d455e81b8b9f2412005c73b817b1b82350457f8fad050a1b6c11f8007000a1e346b4870523fe3cde445843304d60c745d48f37242d44068ff91010c7e482407789670b1e195c9825101800e00143c08ae986fe222a00bc007000a0aac00b801b0c7e1e0432b8ae912ce31a479588c5206e192c48791ff0a5615ec65b88b6802f001c00286db002e084c97c4c6b864209bc635418d814a063407b4f579a8615940f084d09d7315942624d47a0a6222a46bc6e711962c9c5c685b9000a001c48788d707623d5c69647638e0a16e40028007106e243c46b8d471d5a1b9c38288cb11a62e0c5a787a91cc21d8c7b891009a8f23b45a7918a95cf29642dc8d471485031e0b480c71d722b9a6b9cd730dd5451609f857485b7111422585ec85ab0b6c36682d4a28728dc29f8a6e9cf30c7473c5127860e19d43ca8740a237112c11d92db097e15c25bcc6db16f1064e2f385ef0272064a88bc4170d1219a2887c49b078a13248388618a1f30ab420150f589ca195c31f8a45144e29a432583df1272298a879c965003625f2870c70921c1438e2c2857b21c327ac00d89dea1bf1c6498b50ab82d203f284dc44b0ae52ade66b8ab6a10713747fc5077841e411638c82dca0773b9c00d8ef4a01701042b94fff87923c0a7fbc4950792293a6a3cd4713353e5e7158994995f294424b8cae9a8f284c7cb89e8926f28ec521852f1471002e0058a3a80ef24a403b893696c73bc44f4400b8a52290c2978a3916c6351c0054fcda4e61cba7cbca6f24da2f5c7cb4fcba4e62f827cbd27317bd3826294801b0f0236cc3888e089eeb2f7c4ee4f47841e1e3438a902905fa1d048238bb29e6b28ec2498a2c9e633dd400d8e6b9cd6358c5144f2da7222802779cef313d13b9e7738a6e9deb29243368a4e9ddb304451c4ee1944a0ec45304edf93be0c845044e6b9ac639aa769c98f14762ca45034ed1942614d45024b1396260382764c8ef1ad6060a032c1a900c9065e09b8159032d1ca6470887d137e1c143a7852f092e140c28081011d920b8433187289d9308fc76e820f0ea60c7416a490997be0c8448488ee9d7f1c6c60f4eb793c215fc4ef4e038e2a46ec70182d89d3f272450589e106423852739d39b008d395e5318f3114dd1efe272849d0f7d39461f88a509c93091c4f54e3f833e011a71cc7151401380e10b890c81a722644518a9b100a205c12381bd01a6088a6f9ca2f149214ac5294db39b66293c52c852b1469378e13a90229bb71c543a0873f05fe3292635c2e518d5373e24b8dec9b8f05a42d84db19ab23da26caca351486293c2958bf08b6316c400d85b4969b113c2b84411969a011a1f3c3e7082135ce6398f689aaf358c6ab84b09ac712542498a389ac31e2459f4d579b6614ac5274d5380120332236c46d08ee17ba680c0a9056e13948d080fe99b7289c4ce89eb13721b645348cd992ee2912658c3070f221d02657c5b914a23c0c2978d3c98db0b941908dcb1075313600d89f498530a141908b011ad620ea5eec49720ed2e963c98fb697173dd40f58a4494eb0524121439b8e160e6a39cc73911dd23fe51b8cb114c51c5e53a8a328b472ce45ef408185c248fa00dc71711fe02042d1801b17ba03ba53cc279133123fe47f8a7900712d7e3388e82965b1b7c1a1877094f302042d187170dba29e2562c9a5052a262247fc787010106fe0c292aa826b1a5c09a4081803606fc040871711fe03bc36b8a798d1e1db247fc781037d1dde8908a068ca704346d8440f875634b20dfc1bf00710e963428a96837f06fc0408717069d0e6e13a91a6869f1b7434787890ed906fe01c840f003606fc5208a57146618dc47f41bf837e02041a7840f037e006c1cd86e711962d3c31b92c68737103c4ff81bf873608fc00d840f037e02048f28695074a130a1cdc39b007114b613d91a68737006c207839b0dce18dc964439b8036103c1cd8a291476290c4ee8a071a56232c5a7918b0c6e28f21cdc40f0a5a1b9c4658b2711922a6c5a786dd0e2e02043478777063a0e6c5058a1312aa275c29f87071b76341c39181270ce20bac53c8242873714b431b86e71196234c3d48b4f0dba1c5c040868f0eee194c562853f0e0e447c8c5906d0e4637cc338839a958b29848b483b114e62892329cb8d14b23124529452d8dba1c5c040868f0eee006c50289db0a5a34ac4658b4f0c6e006c51a8a2f0ca638aa330c19d056608d2207c40f0cc202041a7458387c2160a329c5290ca5167e3b88ba50666167a55acf15165a32ca2c1c5831f952ab613d89d49517022c5834a7594460ec452f469b945a2a2c52941bf803606fc077869b01021c5c3ad491d940a34ac4ed48ff94d61c1c1fd86468b5b09ec50643a19296294a0dfc1bf007107ae2c390e2837f006c2d6805d00c2020438b86dd222e247434d81eb074206fc96486e713f9) (ReplayFast.packedGroup 6 0x1c5441b8bcf1246041481b4837802a40cc00b86f7000a001c2538fad1e8a232c1458b530076243a3b1c005000e10cc5cf834d18d2005c34286410c6e231445b8e110762243c9ca8b52886700146a080071b820d346348433002e1bdc00a903305221d8c4648b210e1618dc32088b7118a47fc8a68ba9110640dc3c9923d1c220ec44874763802e1bac37b443391160c7419088df08661b841354507803a0ffa215cbbf06e31a34847434d802e1bdc37388d1159a2ba4645920882ff1b9c0a8d0791195052e3bd91b2802b0dc4904801b12ce00546b480170dee1b9c4658a9d23fd005600380050296243c1b892090e22005c37b801b12ce00545cf877b239e3eb414381510aca40dc37586430cb6232463488c517aa05fa0a8c3712412001c00291af1115052e1b89209000e001400d8967029614d446c87110a5640dc3be852902a23eb43a182fd1115054600b86f7002a2e7c0a8827b0dd6232454d87631cb5052e1b89209000e00141a68007000a222c003842b219a3eb400a8b9f002e1bdc13d814b06e2482400d8967092a001462f86eb0116232c4648bd520f2236417e92e31cee34c48ff442b86e2482400d89670e1e0dc49048015173e006c4b38763092a3fc20a8c371112d052e1b89209000e00141a680170dee00545cf827b0dd623543d888cb06e2482400d8967092a317c3b1850706d604840a5888d06e2482400d8967000e001441b842b02a22a92215c3712412006c2158966911b0dc445892088a0f0dc4904801b12ce1c3c1b892090036259c24a80170dee00545cf827b18be049c37588cb111a1d8c0038005106e235c0a8842b8b1a47fa0a8c495164e12bc43c842b0a0e41840a88f0c91af09ec62f81270dd6232454d88371cb601ca446c3712412006c4b38495002e1bdc3848c468ec747fc18e83712412006c0038005111a236438888d70ec645aa46bc3712412006c4b3870f06e2482400a8b9f002e1bdc143801b1222259a446c0170dee1b9c46583712412006c54e89668ec7001c0028fad219a0b7c08982fb05ad0dc649c88c9164222343b18d690e0a24e446a87b111922c844658b4f002a2e7c0db8007000a20dc6e08d41063a0c8c190888b11be10cc130826b04da0a9c14d86e11cee3eb48ff8c6905ca3b3c11986711b16320c403817706e11d8e3b19037000e00146a3488d8c86494a3b1c0170dee1b9c38588c9164200545cf810522d6001c0028dc11a822f7c3a988df08660c7413586e123fe3ff46344015802a40dc5749209020a001c0028d0d111639ec45b821b219a0bc446b8015206e005c37b8ae92412129c6b486e711922c844828f6d0e0a0ab43a98763063a3bec0ca888c91af0014003888b1a1a196c4628005000e129c6b48015206e005c37b8e7b283e235c45b4d0d802e1bdc00380051f5a343413a890511bd34366868015206e2ba490480170dee1bac4648b210e1604143a74d0d95d24824343864318d124160038005120a4f32649c70b1d592cae7b88cad0b7d2bd6295849516552ba600b86f70dce006c4b388cb0e1e369c24b91fe82ff0fc48ff40eb8e222d4a00ad1ff01d6482400d8967092e37046a0817f1eda1e2c00b86f7000e001400a82090cb6190c4628c6907be2ba47d682ad03aa2bd473b828117da327a57ac2ad0322443411880f495d3190c6348007000a005c37b865b118a0f7c10480eb2412006c4b384971b8235040bf8f6d0f1609d437488cb1192369c5ea8709193e222c46c8e7705ee4432567cc93190103ae32d864301d524e600b86e70ded03ae4628c6901d62bfc4b3490d8b1e4782075c0170e9203aa458c01b0e1e259a44bc8b12411130e7bd858f1e790d36261888a802f477c686834d1cee1394002800723fe24345e7863718d20f7c00b8f6d15d22e7c57a92090642188444588ad115e21d44118c811cb6220c7d68897079a4a121a6c90d179e18dc63491ff002e0d347b6490d802e3db48ff89391cee19644869032927317ec57a920915d22e7c00b8f6d23fe24e43c687991ad240dc3978659000a001c6868ae9173e005c7b68015111243ac7d64939800a001c68684e523fe17ec5748b9f002e3db400a863f18d20f7c56786c50cb240cc444827712723eb2567cd0d09ca47fc31f8c6907be005c7b68ae9173e2bd4904832117d63eb43108acf1cb52bd66868ae9173e005c7b68007000a18fc3c08c6923fe0f7c6d788d90e2230748e782e11f5a2bd43104d3d8af634f26d7c01b12ce1c246d74f379b52327a6d7c63f18d247fc1ef801b12ce352e24b8dae9a1b001c002890f0c9622dc1d8863f01de259c24a9129000e001432588b70c7e31a432c9033121e0ec400b8f6d106e23644458b951e8e3eb25e9c4951a9613ca574c007000a005400b8f6d15d218fc634801b12ce195c46291ff07be125c3109063115a02e443a8e7707e246e481b4ae98cb240cc3cd80171eda2ba47d6863f0cae23148ff8c692412001c00283df0c4222b443a8c81110602bc5e989771ced2bfe64090b510e52ba69048ae90792259c386865723fe163c57f8bcf0c6e4c1257fc8c5000e00144878495002e086c00a85fb076234348dc90370a563192574d03315d21b1436c8c6923fe477c00b8f6d04e20f7c4bb8e7709ca24e43258bce95d340cc00b8f6d0f363c9c8ff8e770cae2314486c63f12ee))) (q (q (ReplayFast.packedGroup 6 0x77c67447fb826a47223f0c2f1134510be100833b072906863888c1682fb268c0d089ad085e26bc4cf828d04ea0a1c7858f0904da2514109832d135615ec24b8ca7136e14bc2da886f112223b487685bf016605f413286df137116d63848b4f10f21c9c28182e102020b520d0cf0b1e12268c19688cf1e123c2c4d1832d04261c6c16b88f7085e26bc00d89b91e16267c4d1828d04ea0b848df82f7136e06842da8c351d2d16d62da841d00ad16d633584990e36006c28e8fc10b6a11ac22883cd08c719b44d8417d8e0a161466a8ba9226e0c9c41a87e10ff6013c0be84631cc22f647cd41a18e0a26ac2c289451352211c29f872711c2236c0d088e491ef10bc4d7801b13723c24785899f13460a344d5858504ea251429488f7136e1c1454e82e1237e1c9c2ac88e111b623944d4884703432f645ba87a91ed206842df4a9d9e16268c70d8f08862b113c838831491ef1e5447b482da2d61dba217c99f051a09d47858f0904da1e7c4c08191210210bc41684df22fe081c1cb839520e20cdc00284870c4617ba416c981032210bc81f89b70a5242044d48daf000a121c41680b3135647840228041040e15d41cb839500360b84838831d13722a7480651e1a07e26dc1b989ad23c20e44170813f10420c644708bd91ef63da44dc85790d2a47928f0c31d067231a44dc503fa07e3292416c981032220b48f98390905b26dc4c08191210236bc0028487085e14a41709071105a0c7419c837513724b3c54ec68518f920b609f82e1136e26040c88945072a07641b98319135a478c24a870910421b7c46d89ab13722c84416858f153a45326d7c981085e06444a28143066e030c6d78391072a26dc170813f03b20c641b991e3135a1b7c4d5882d137110be0c89081133e47842178005066e030c1c8839504c207648f484e9005603d409d831923c61b840d851e983223d548f4482d8b1e125c382882111c2236c5ec8b751b6110be4db8191128a121c2f885ed09be15e42d085a71356211c4d489ad137245b429a8bf710fa238447785030a021c9c714914d085e053c41651e1832247848f9c32d134540fe184903ea3d71d1c1ba8622a3c30e4417b89a29b5f064419b8daf0ad219ec39f86cd0d82393a840c2012101472636f859d035e47228efc1910f2a0abc1838b3f072e0c141038bb3194a473a8edc19109d217c2462c8c51319349e2b28d26a39f0c1c8e5c7970e8d2d363a18b4d0e8147262d380049e23271478885852383006c4e951b3842626f27d3c0a31f4d46860b585b0a33b3d1c4fa5199860e2ecc33e86b126463b0a8cacf4713f13cfe39f8f3f0e81462e108805689a3462c186830f16b213428c5c7110efa462a268cca509a1446e88d8744a3171d043a1868119491e462d38790a3131c44491516b88ee16c28afc6b1072d455e18e87c88f2316a4002478f87e228b210bc21700ad031606280568ed3026407040af8c062b0c46884a51b421ba453680af14a214ac29a8a5b14de1e3c5da43018f221da452d830114011da63b48a510ca2289c31c8a6922570fc4894c3df1ab5440605c8c68a1e3125c52150cd8eda1dbc64390b582d60012830c0a5027e13127c4d1bb0f1a15b48144f1d89ca0adc05380fa86a7017c030835286ab0c74763416385ba0b5c0b1835492131c3427988ef11da23cc5ec88790f52403c28093af1cb216f42df8429121233ee83089cc92131c344848f891e392a86628866b19f62a8255cc9c914762ae44c9508f868e0d14002506387ee12d2830c9c1285e271218ac2d9062a04cc023409f813e015a82bc5511d7d32a65ec88651cd601ec6ab93b2834b06c46544195834a0652801c52f20063a1a81bc79f25690d3619e833b069940ce3c386cb0d8a415a817c37724013fc68bf91f69f5b028402b4f6d8152159c262449d893a126c02b4f3d8e4629ba792ca1d0afe289a786ca6314a615fc5244e7786620012739c0470ae2080c88640598942127c02bc05700b1016e1568efb1f6639ca02cc05b00b20012708c4f70995376e8df83310725353e1388d4e8d271a4c34880049b83163c5274daf8f2e2cec1c84d47931e2864514800d14793506535885514d92a463c58a908483281c1208d411411090624b82410e06369a120c24118e11dde50384970eed350638d89ec9a1b029c678c4df1d712efe24a8dec84832efc1204c69a29a2c247bd4241940e28544eb870313da1c6c5048497218e22fc12088751ef52f3e8d290ae977f1c644f64b9f8446087c0938f2496e30a6c2018cb510512ba650a801b14112a7629a831d029e0e4428182e110fe23944104967855e0c1c1c8493985722dc2487c49523510c0638a8ddb16b215ac1808742920b414c4ea48df8b1e44aa46cc6c5263a029c9ea917e91af0d2c00242d385a61dbc23b8770889b113426048c58762262a45bc4970a05077e0ef81a291631304262844d19e1223610782fd0e2a223244bca2b1a0e28e2446d1c10f69222e10788ed10f220da441c497140d20de281876382020b7237bc2fd0e2a1d043a18b59094f04cc23a4433861a1d02002c00515d2482200ac547000f19c47144005802a35a40028007002e1bdc37388cb171a0d346348637189222da082c223043e049c87840158ec6005481980170dee00140038433173e129c7d68f4511922c84385874f1116) (ReplayFast.packedGroup 6 0x15e40af8529129e0e5480a8c6504da0af48f98d4f118902be2528a7119b6192c0578711120a0b0457a8bc1182e382459e4af5815e1c4436b878d026a2bd48998ad911ad2bd605787110f1a04d41608af5120a12945388cdb0cae18fc32c864b0af21e442788b9b1a2a4232160caf5120a02bc38886d7094a29c432b863f0cb2192c3c690531e8e13c4846870105822cb41a185790ede1a1498f4af5815e1c4436b878d198e414c7a38af5102615e48998ad9068e386a57ac6d715e9331e48280af0dae29c466d863f0f1a47444f989fb07be35c43428d490af22c325e0c71114e2336c31f88130af21d6c34291d113e635c44fd4b3da3a2308c4fc4905815e195c48289ef0cae286466d8a1b0e221b5c3c690531e8e28742bd881315eb2cb41558213068609940b4917a920b195c66d8a1b140619644d3898b051e0f8c8298f47143a2bd44e043e38cae27ba057c657015e0f8c82989ee87c7195c66d80af1436289c386863f1442192c50f8a0312b229c450e8f250a5627bc7a389c1143236845ed8bc107663fac2408d191f9e2242057c0af07c6336c8ce43e39d6e02bc6f98f4714e2336c32b863f0cb2381459e89ed120a3c0c1f149058cb23d1c31f8a71120a261c4d189fb198e27ca59ec4a514e218fc32c864b0db60a7c1068943167a0c340d14e05948a26e45348e0513393ade0578df31e8e29c466d86570c7e3adc78183e314013ade3c68c1709d61b045f543e387c629544868a3a87c712942958abd07c621826f9c64b2329142e566929e801b27340068996815f142c2528a7119b6195c31f86590c961e3475b8df313a6298c50a89b9048a23fc14180ae9d6f292451c8a4b138e0ec400689910c062ed444c8f03229137ce31f84a514e2336c325878d0e1a37cc82990291e0614a4721896d1396283452e8a3d260e294c1ef886f10e629ec5ed8bc1164e2fd41918fef154937ce31f8a7119b627cc2c78df29a2b3454988481f8b1e27ca285c64b0cb218fc38e850b139a29744f28a0f14d20ec440f93ac8a171964325871d0a1628344aa89a513ae26fc1d88b948a17192c32c863f19b63ae44098eb7139626c428589e29d6f18fc66d86590c961c741d88f6f137627ac75b905327593dbe7b789d30afe272482989bc9edf19647b783b114e2192c38e8f7913721c3419090e89ef33dbc1fb90bb25953ae652489ad13be292c5288a091d72271a538ccdb14e239aa75cc27707ee42ea718ca49092a28ba6a3c9ad092a26a263bc045008215c48824bd395da187a550cdf7147d29c67c48cdb2401095624b92091435093631f824d19b609547c4873084ab18fc126881319b60954398c3fd2161095666d86570c7e192c82982551d961cc433586b1063a249415e8c76849b204c66d80eb252239ac126881b07fb47446d3424d99b6204c0758e6b0c7e19649488711231e1b5c4a78657049a0c7419e8005214e47446d3824310de09c49d991f71359093666d80eb1cd64a4438886d70cae192c3c68ae30ede12dc23b85b10d3e1aa40af8cef23a20e542948c4304da0af44308d47049a0ff468d494f9026336c32b863f0cb2192c3c689cb1362278c50f8a5d04e229c453186d70e2203ac51e8e6b145e0f7ca178de910ee1a144a74a718c9619644d8827114e2090c18e930313f129c6325863f1f022972285c50b14c5207e31f8cdb1496414c7c48a5514620ec45e943f7903e2b34401881b171a188492183f70c05204e32b88131f1227bc4098f8913e6204c7c4863f13f6336c4098f89175a47fc484cacd23a21f32409c63f19b6195c73588131452285c51891292765204e3c68e310cae1c5466d8e6b1212033c31f86590c961c745388a1f1382269c4ac8a0313b228841388b951542204c4068ac3159a310c98485fe95430ecc7b18aa10ffe3de2538c6570c7e192c75c875d14e221ca75cc78d1c6240a42948cdb1cd6390a718ccdb1cd618fc32b89f313de37ce4fd8d1587be47445864cdb8c7e1e3491e80ee92131964160863f0cae192c3c68e310e021b1436086d719b624247c4909d157330742b2927f1d7124267358e81211a486482990291be614a490b8909142e26344d489771461242668a8909157138c632b863f0cb2192c71884f11cd6414c90cc9ef13f2485c846898713f625dc4d152179376276c4c2800d13b13a068f989de9c63195c31f86590dca13747c48e811c6228e4904c9ad1322277c4bb8a4a9d0347444f984971d013e263c687151f123072900c9f323ff125c4fa51f58e22467c52d852b07452f4e2958bd29a9f47dc6a789c923ea27028fbc9af134e47d62958c229a9f353c57a8a1ca3e7292450d89ad138e26446a78a2aa11b351c4e24df3939628bc51e89e3132a37cc84651e980be017434e51e1a14e12dc09a88d6a393269c66f89aa8113022402b4e8193e627ec4fb89f51d0227ba80ac9e513c227744ec83df21c62c3225bc4b70f222b8a766c76f02d6352270dc0050b621a5c3ad4daf867a0e4a1a8c9e506a22782674cf911a5e31941d881b298ef09143858da711da34444248f0d0ead2a765318a370cae3b3247bca3f0b1e292a467d015149120d638c86d70f0a31da273c1910f3e0e5a09bc05d09cd031e10683390dbe098c0638791240a06c2063c3391762083410081e321020e3c2ea85d3026e1734a1180c71776)) (q (ReplayFast.packedGroup 6 0x1254673882098db0b9424b8ad2984b09dc912483b84ee20ea4b5c71912d60d0c3c18b1b0f9216a42d38d5e97831c3487b4b9384de20ea5b7c33307212d562728700907720ec1728dca967b14ac1d88c249663029c6c24af58036289c0778469133a27ac534865919b226e23f2c01b142a05ec4dc828f001a29bc424820d053e252c3f2865703660074559c0e1011624a254ec94b114e4af2538ca550d0e296a4a7c1790b85242651d9263278101e603c8056918b1b4470788c4920b19b493044b7896e26144dd828513ad23f64df832113a51fe64f090e313b9194e6d68551242503ce24c80f30a4e1fe490f44a18e36194a079c4a10012017c07948d7872e0e3c0ae88fc919b095c02b48c58bee015a409c13b03ba08c4188475b8eb6006c00692d08f1f1c2c50a478d8e16274a3adc00d09e11cce1a3800489e31c1c278435186a232d4340902a8e631c2c3878a508d3f0a0c63645379f0614dc55987e48a1f143c4c48b6f1305143e2878289050a2692287c9bf051e267a278c70f149d12de7948ebb137d008e7ec8022879715fc68e43518e2a46da160c6dd16a9093620b91b4801b18fc1a889fb19b609343c6800d1e5e0b0426e80eb1e060d44538865713de18fc4f983cb14010b061608351801a09343c6832d1c5d0036126800d14e2336c32b863f0cb2192c3c6835120a61c548148f89145a28bc50b8a2b146228a42bd83f107be37a44378685171a405c79f8045088e1aec1058f0f1d250d4612686db14e2336c31f878d07c627d44fd89f3121a2804388813506a227dc1fec57b1ab90f2e9f08dea86a3429c46b84b6849b0d447c4824d13e50e8e4d6858f137109361a88f8919b627d41d183510cb2192c32b802b049a222440985791f121e342c7857b140227dc388875b0aca1a7c39f435186a2003466d8657142e28ac51483df0c4222b44f8887520a61e3a1d1c351049a00345388cdb0cae0e8c50b8a2b14520f7c31088a7115a21d41f88a2d20a60ff21d1c78d07450d46126800d0c7e1e34518835107472d4c3608f2686a3003431f8a311f12195c510864b049a1964015888906a22f045344351801a18fc518824d19b6195c32c802b0c96222447b8812849b18fc1268f4713f609347a3865713de09347a38a7119b6143c4848620858300344f8424d801a195c32c824d1f120f2a126c00d14e2336c32b863f0582273451089e51462093447b8a6901d62f02160c9d50cb2268c32b82c113dd0be64bb89c48583261c122c97713e500365388cdb0c7e0b0400690530e6102be424861e801b0be4160863f001a02bc2528a7119b6195c325878d09e2231412282bd1e060e8c765873f0a522a741a88f07049a308c4e042458c96196431f865714e20be416084a5048a003466d8e810e1a369c39988a70a564baa462c2f9001a0b0466d864b1e1a253a399c64b0cae29c417c82c10cb21294122800d19b63a0438688bf18ca2ccc34d88c50afe253a278c2c10c7e29c438187151b4e42c217cc0af094a336c32c864b0f1a0ac418391990e821d1c36686c1046a2e4c2ee8c770345003646682f90e2a129432b863f0c9647d49f0800d119a192c17c86cd0e0602bc3c68f2f054a1b6c16084a514e2336c32b8f0309e247d40748af504c90036466863f0c960be43668703015e1e3479782a50db60b042528a7119b6195c32c90810e662cf459d800d120a3c0c8fa84850362098c13383751bae2cc2006ccdb015e192c59e830705f21c5431f82c114e2195c00684a51962091262ccda718b132c69f089090c3d003652e800d14412cf605782a50f1a0e4418e82f90e661d1c29488cd0e060b042528a7119b6195c31f864b1e0633a48fa47338e66457a466c2f9015e0a943c68b3d17661ccc35888cc967b1e340578f2f054a177417c86cd0db60b0466d863f0cb21d1c59d848b167a420484480c9066e47ac2db4b3d87160ddc84c92ce8bbb177481f42f9815e0a943c683a30e821cfc17c8ad98ad22cea462c4a50762231450d905113810e8e33d86b1167620641cb42f999b6129405782a50f1a3cbc16086571e0616bc27883a3167a03a40619081000a0be456c867b0d622cec1cb42f98f1a02bc152863f094a29c466d86570c964c0c1c8839516761ae43588adb0e7e11e429491d107b234bc63290bd05f12cf61d180af054a129466d863f0cb21e3459e873f1e7e2b642238cfd04024c9259ec0af0f1a3cbc32b84a509e22ecc0c586b1015e0a9436d84a50cae1964015878d1dde35541cb4ad9815e129466d878d0e821cfc79f83751c810e8e057878d1e5e195c25284f119b60b04781863f054a1b6c53886590056192c342869f0d523b2c3a0873f0a522b648e883a3166233f418e83770eae3bbc477808b20952cc6074839515eb0c747c84ad983de07b484080e904c1241600280c3066e33f2160c0af0c7e19643c68711231e0b0463381f90ff629f434a8dc685831c4405786590c961e3448282bd0582466465842c1815e4a4466d87110dae463c1608005214e2b648e886570af218fc5388da7202a21bc1268cfa920b02bc9488cdb0e221b5c3c6918f0582001434a876f094a429c56c91d10af211ac538865709e22cc470e929b129e19ac68842c18c7e196405792910e221b5c2528a7119b6195c325878d1d9a0cf40d7869f0d522b8c6588cef23a2) (q (ReplayFast.packedGroup 6 0x18fc32b8a5d0056287c03b80ef1c6236145928a3d1e4243fa6c2ca5d0f021e64680cee7109233265298aa9147901de05384e51e5634043cc8d84801f33242319051051e50648468ef319924144231828925660a541fd826d0cd6250c73e80450606003c03b4e7d9992118c828829507f60a248468ef30f3609b431f92b30cd642244a1c335066e00143cd863f26721b6c106894299934234779826d0cd626dc4cd8289051e0a544e88a1307f6083431f879b0db62e6c7cf9207066e250e03b81a3199239f4958894306ea121425d84bd2586114203bc6db0f3618fc1068303040e330c0ca90a5000601da7cfc99b136e0a3c509829507f61e6c14489d104da42641818f9ea133423477989b713360a541fd828913a20a3c509879b04da18fc844c6db041a422409b80c8a11b42344db827d13354236231827d20a1422636d8003270541463368994a0971e7c7d98391071e063c1038046a05b1e4422e502b93fe39fe3c4868f066639fa814c8e111b62e0c59086eb0ea629342bf8a5682c301fc0b0800898631e2c6184daf831236ba80fd09328461e42558c5bd0b7e10d4558501788960f4280ad13703013fbe31e803896a31b9c5a88e0a9fd709d48884fe38d1a2c627edc27505d23a946ec4fd98b123f363458ce09f972c8c8a64fa19f9e27ca2cac59506461d4a49cc1910f3e24e20a8c1510dd53e2613d8a7e9f03054c3a94f798f363c9a786c49d098d39b62fb8fac9b23127426047e987561fa424d83d10086111481e47e9803a3db4262903d011611ec3f480dc9af313946654be39b22228a592c4eb17d5026631f809895a741e447640998c960262429d22f1a3909162fa8fac845314bc69d40998cb2026436b8f7913f2268c42989f709ba08a44c3800d13fe09144f6800321222f8a122c9f91ef2026442989f7045200344ff898718f63b544fd89a30cda24d432b89bd13de0a7c12289d484533de404c885313ee1e0c26e8ed513f2268c00982291e5627b44de89d515a63d444ff4ad3a76e30945698b250a52124480f4d3b8af634ec1f8485393f6026432b89ef10a627ca5f1c9d5137a19b406985fe90a7006c89589f489670f7c24b885310de135c58280b707fd0f8e26e86590cae3c9c015821081b31b146634099813227dc32b89fb13f23de44f9800d13fe28044f783df0c42229c4568b8d10ea32044fa8e6d1b5902661f189f313f60f7c4548a0113f600344ff89f3263616141ee809913aa254444988ef1cc23d247568aa4813327cc4fc800d13fe4c6c4fd8a011ef212944a886db0966000c3cd86591e4e195c4fb89a3130e27bc2c2801d07be0f745f188990fc60ebc45488ef1cc23f8c5d48e831b1605243eb80b71f4203641448098896727cc006931b13fe27ec5008f7912a227b425984dd09c227dc4f7858507be0f74454858511de3f8c72e8d8a89673e044f98a0113f63e243cc89f70b0a12cc4fa84970cae35744f744b3836e27ec7bc8a0113e63e243cc89f7001a1b6c98d89ff093235e414f820d09664c5472a80c89af327b44fc8951137a4edc49a82830ce63c344088fdb1af20872786c8e111de3ad41198f0c9f1300344f6931b13fe27e45cd89bd0cda24d27c0c65913452f5e5eb8fca9ef3195c4fc80ef13ea27c400689ff0a6a27bc24a866d184d040e08189fe9edf064415183949ea300344fe801b13ea3b5446689f2989b22845998d1a90872f5459081eb0d7a3ab23f7cc4d140111962328d8a828b462c11d4103892a14ac25887090e4e049c25787230872254464187ef0a06040c0a285bf20f222421dbc3b71086120245cc2090f120ce45d88f3f1796056c45c4f3f86720a841c74f298e221b7c8f04f258dd6232c5a785471a5210e47144f1da23e0054641893b22321d42787ce1715493c365528e5d86463972783c58b226e16fa25ac12709693bbe6d38ed5a3a2006c9904ecd8d7a00ea765c7910ee13aee2fb93989d73137c75bc4c51f1a027247dc7790e2223ea589c49d0da91ca658984b08a6f1614394408f811e14da6abc4a51aad034e13e80d29d031d249734e418e164b4a67bc749267d32be3a49174818301640604bcf9f9a32ba5d2d18b19ed240e02b8902893f0164980425789322f3a10ac5651749042624f825680af042402b409d813a015a04dc09b00ad043e0878056810f021c02b407d80fa015a089c21500ad020e0418056801300240894e2f936e47bc5124e21933626dc5c48a249c373b445044e0f8a5640b2704ca4f14b215ec5214e058a5e34f624b8d3c9be714d469245138a2629ba6f4c8fd1375372e52c8a1302f6266a6aacf87274e135462580b913151eae5078a07131226944eb87ab1405353e2c789dd0642281a6a4d247146131868a18a5a911b14fc63045e989262dd20edc19109d217a2050c13d0ab6028444641398e2a0bdc4b98741089e0e441c7813903b6011a697c7cf10f9345636186d12149233624b8c468183030c06088cc99f741e44374cef8b1e3b548a64b798a5e30b2444c3df092e432c82c4211857a08423dfc49711bd08460c891b921562de2066c0a7056e13940158d011b323c740ad87bf019a222410883cd20ce35dc11c47bf9e3a0adc2728d9902b61efc0664ce9814e4d9a66dc49721fd331e1388f5099631ffc40d88a711da06e4888842b113531de15e8e209043) (ReplayFast.packedGroup 6 0x3252379c6ed11962d3c616843b22fa03021a5c43b092e14ec5ba80c08693145c5bf80c083a71bcc19c94190e3a0d241a580050c7e0fec072845306860c7400d8ef5092e13c43738643119623240078b4f17aa2d040e985910e4213540a38b808de718fc37985790e3a006c77a84f101ca13bc37083fb18ee07e416094190f0e0a0c2978c2118ea4144959820d053a480c132800f01661eb43764c7781ca1c741fd86f30af2006c77a849709de1b2438c8643001e1ba446588c9169e2f5426983d91f761e44141852f03a51bce38e801b1dea13bc22e91e50f0e1e0414183fb0a5e1bcc3734b4191962d3ca0c81d30a2e2d02622c1e700092ff634580c0968310ec0604aaf8dc206b49768fba8de71bcc46544ef8c7e1c743478ee70d261a141fd866d09dd25ae7518ef4925b19044ad490596723352433c6eb16463242277c4ef10ce1bac38e8643001d219e38288c916421d443a7831d119e49744fc44ef8e0a1b9c4648b210e9e233c38d89f889db1e24622448f8cda2972207c63f091e03bc718871d06f2414452e870701ca195c4ad83df1e6e103c779448f8e3a0de432c846300063bcc8288a5d01ca25dc242c65712b5103e6c2871d01de3bd452e865712b6103c7738849121e28f2207c2a512d602621bcc6e50e3a0fec067840f17220de415e892d056e283481892b2881f1c741fd8379114e206c52e80cf057a24b415b8a0d0c3e4acc34288490132396c3c0915686f31c741fd837901de38c452e840f1dce1e0424284eb09da3c840728d5d12b5121636b8700881f297438e83fb06f203bc718870725122d121bcc71d0c7e0de436d86d71dce103c3cc83e325c1103e1bc80e50c7e1b5c424871d1dce0a0c66a88ef1aca195c99543798c7e297438e8b550cae1e043cc8d0112b50dd61528b6c840b111c24740e3920a0a0c38286eb1192234c5c18b210f524ebc7308f49040a3dc407142838cda294a102c9050dd610ec46987a9275e1c144648b210e9e151434580e38e0a1bac4648b210ea6234c3d48bd511a2200c38e80c1226e397419281530b863bcc26c8e6307f219b45068a5d13f21e940f488092032118a060c66d261500463cf848724ce1684806841b002102163cf8e4d201a00460238373206d003e335826d001e0a0c102846310ce02141fd827f1de6083463b86e100222d048a880e50166038c3c486e71dce23245ea8f7b1dea01d406040e3840a118c04283fb04fe3bcc007886700220394141820d18ee1b84727826d22a200143498b4111d617dc1f480b301c60b841818fb305e2068c24284191daa0dd4773801b058240b477a8ce90d9636cc24b8d85081e0ea21bac66b0dce232c4648b4f17aa1c9c7bd852924ae3bd2008c66b0506219c63b800f040a118c04283fb04fe3bcc10686e11c9e1a4c903837906ea190419c8ee725a20c7413680e50dce2324590914d0ea63bd42bc8011032224121bacfb306ea2ff2008c20d20ce330c0088207090e0dcc709437985060814231808507f609fc77983391dce219c63b831d001e0834136879f06f20e148338641002336140728493005613bc07f808b155e1a6c0084c77840a02141fd80e518ee006c27888cd1de9038e1c8838f01c6081c7614c77840a039404283fb10ce086c1418359001e4b4477386e7119623445938acd2056361463b872121523a24336843912da0baa63bcb4f0e4e39042948c76a057081404283fb04da003c141886708c609fc779820d19d2419c18181a29cfb124c6234c77832219b494f88df89d23d523aec59922b503963368a3c810b219c1028283001e09b43ad86570f3618fc015895b010a03346c280ef1dea14d407284eb04222c92072c63f01de39ac63288bf076221d43ae40858c7e4ce436d820d01ca0212433c20508c64acc14583fb0c7e0814007828308c64acc14583fb0f3609b41388ef30db62d546c2865712b603bc77a8e6b0a6a19b451e8a5d07be219c46f84eb18ee3b9a6c2c66d145d256e3368a1e90cf256c430886717aa2b0c577875d9e421d724adc4af076228f47908d5d14b90816141800f04da29844db820513a209c41458ef307f61d6c32b86db0f3628945aa8a3515de2b0c9a987cc840b26dc00782051de609fc1fd8657019a18fc73e8a34840b2984141800f04da36141fd82050f121e7c9688ee714b2256c18e86e711922c845d48a4292b729641068a430dce23245908bd51ffa299c370826501663e7c4ad4d69866a0cdc00242059ad20814007828314863b9c5308d850c8200e45338ef50b1e37da6b4c26d001e0a0c106866b0dbe0ce45d88e4f04c640ac9f28d68a1132c9c6ab4d699abe35a422e842f284617546e3420585064234102902b14dd0816007828304da29846c2908d148608343708e4f0d2642648a88b41000a02cc47583e921120fec249820514b21b9c6398f7c840b1c2c141826d209610641028ef5213b36a47bd5099865a27fa846c26d001e083473e9089946a3e7e05389289cfb299c5308ee123f6454c4534d858cae1b6c3cd863f144a3cac53380ef1cf90a0e007826d1b0a29844db8a13052209dc14183fb1de6274436d863f0cae299c0158a2500ee28d40778e7d0f021e647738a5926623c148b08a429cfb28d45928a431c1236cc65b4d85801e09b4231866d141a1c1c148827705060fec77992b30db6))))) (q (q (q (ReplayFast.packedGroup 6 0x16142bd903a811f0de495986db01b2506400886710e3a1e64592865917364144231800f09ba00746c280ef1cd63bd404786250b1a164406046259aba103a2c9c8531dcd0de632c8378887b0f7c3128645115a2b34191885911e208cc28343798e3a003c20783df0c42229c5c880d9209e506206cc40f00221c7424783fb0f36045c2c9883112b6036426e84e501ca0f7c04c83791de60a9432c832d026e33f40598d5b09b10de6207883112b61c7424783fb0b26036407283df09ca414421e92b3022e189a06cc0e50e3a123c1fd85930f363cbc779865908c620c44ad843d2566103c00883df12ee188482888a71e4e03641bc48318e3a123c32b83fa887b1c7424783fb090a10f44398acd081e2eb407247ad8f363cac32c80cc887b1c7424783fb0b26039408b840f0cd6312c3d6849720a210f477a47ad881e1c7407283df022e033c3d68ef91de51eb638e848f07f60ac408b840f0cd61b6c32c8943041a09940598fd701c91bce36b879b28861e4486f45938e3a123c1fd8d85002203bc77a8495022e1d6c20780e5161a195c1ef895a822f1c7424783fb0b26045c14145bb9962369c2488cc68b271c742c98ee70b0a03922c9c5790e3a123c1fd879b0dae15f686f8098891f1c74277848f1dcd13be3738c8d081d123e00d84f11dea2334072446f8a763aca207c011091d0d2e2948dd8869345fc2104327890e13b20e9c2ad04120ce43fd8c190dbe0834618902d04c606248fc41178cda103a071cb5d0b750216087808880231c74008863f07f5004638e808505060044773868f0dba49e4046c7870e32321c3c8876c80230044a0c871d011a3bcc13d8705176e038c28b8d2a81c70044a0c808d0e3a3bcc39c80e2821307d41b740e3802202345db94190e0a2dfc33880c11cba0392042c01128321c740468ef304f619c469588c9164202147738707176e3ab41a440858022506438e801b09e202347798d2b11962d3c77a852f0e4e0b9c33880850afa16040604085a4f21c7400d84f10022506477a852f18ea4acc107808d1de634ac4658b4f0e4e0b9c170871911a61ea443c85bd0b7e05d433882dd0182040422a85048023074c38e808d1de6190c00786e9010a006c773801111962e4433880e302860424060859701c904263838fdb256649e438d810d151d038e38e808d1de6190c00780e30dd22324590808500361c1c773866b00ea00444658b910ce200140848453022e03047ed92b324f20bc4107871b021e0b620e9c71d011a3bcc321800f0dd22324590808500361c1c773801111962e443388ce10ea60c9493c871b0cda1a2c9858fdb1dca4aca042c71d064e074c0718085000a050c38e8ef509e2190c00786e9119621e43388ce117fa14ec6ec811d0cc614120e9c0e3010a00140a1871d1dea13c4008864308c6003c320895b0dd2234c3f588cb1722023477986710af24814773857f0b260a0c3cf818901823f6c29d92b31bb20b84091812707220abc45540858e3a3bd400880850506074c2bc857f240a3b9a0e9c08505061c74321800f0dd2114c27888c916422e0c0468ef31cc2074c193cee71cfe49e20e9c6711d5a0302042c69108a61c7477a84f10022190c00780e30dd2232459088cb10f2023477986710f3e40b477380850ea60c94060853b1bb20474281849701c9021638e8ef50b1e0392008c6430e3a003c37488c916420c7493c8e7f1dce1c1c3a9866d119e190c38e800f01c61ba493c8e7f0e0e3b9c198800511922c84349831d0ea619b42bc866b00ea4984243801108de021208bc71d011a3bcc72f80e481c7038c197927881c71c7408b80e31dcd045e38e8643001e006c2788ef512220392071c0e50e3a190c00786e911922c8438282010c82256c231808d1de619c433580e31cbe4e0424581170182165c3828fcc822f038c3cf86e911a61fac4658b910e0a045c7ed804725660c0c8258393055e05bc82880b91f450236335871d125a13bc07281d31dce1c1c1a58643001e18fc1fd86ed01c6023446481430b322c845ea87530eba0c740a98493092e13646c28ef507b2154403a8011000a3eec5578ebb21f5023638e892d0696190c007846306b203940e98ee70e0e08fc33886ed01c6234446488d310062c845ea87eb0f5a4acc499808d064e0304379857917a21d4a193c3db0b2e2dfc7cd83270fba20c2046c6ed11a61fac4648b2111a22fd4338801d011a03041ed8b9708010236174808d1bb225ae0928c088f5b24b432184630e3a074c773800f0dda23445fa88c901ca038c38386710f5a03044b5803d20a125ae1a58299041a24b4321871d03a63b9c00786ed11922f5459088cb164e0394071879f0e0e1b84727819121022eac002896b0af216843a98ef5063a2ef47bd496b83221e7c84985ed09be14a46c290a91bb11bce3cf82e916a237646c28529024a04a42108c0920a10d2e072871d03a63b9c383892d2832190c231800f0c7e0fec37992b301c61bb446488d117ea1eb45908e5d0ce20d2c06082e71bb11eb65ea871d07b61eb44b5434b8dda23245908e5d11a61fac4688bf511962d3c071871d08760d2c77a87ad0182447c09281291b0a1844455caab20a11eb659083db0bd22e5c2008d85003a184482846f38dda23245908e5d11a2200c4658b4f01c616e46168f7308760d2c37985e91156) (ReplayFast.packedGroup 6 0x48326e3ca3720f229ba6d4c045008215d26d0c29d015908a632c82289b2327ac13f89b89b0b016438d849f1eba14926b7c8cb1a9f3cc46d3471f9e8a232c5c8828b19f23b346d3871f043d352e3218038927b138c49e4d39841a4aba680ca6f0e0e3cf266cc5f50135307e24e8737014e13225acc74720422ace0548b58876b0f947a183b49503160470748e78dc245449fc8264911b1c6c2a8810d0b4a307a431c123024e03823f2c09d098d1f8e0ee813b008d1ca63398a811ba512ce6a78ede86273aa45144301a3760b5a114c6571372289c2598d010452192c4ce863f14d2336452d8301047e00340d28a6e8603298c5138a4511fe45546b742298c9618fc259830113a600344dc8a6f1a02267450a828f14b605ec513801d148a29a41148cd914a20a7c106831315e61f945e643138fc62aca180c9b9144e34044ce801d0966296c10d8289062628dc798884b01220c0450a817b0e52003463043019e6228dc5228a2714b60c04537888d10c22f5431c8d6e862726e4680899d0512289c00e84b3148a1d6c0068a6f0c96298c0318c49113222844518a9b0fd6201440b81c103e6218c3cd81a501722b0406f821f063a0c4a431ca6f1372007452d897d142a05ec54688e111ca239c3f387a90f623e541728cfd1d8a02dc05c88629a0326e469c89eb1a9603344e98271001a29bc68085fb1cae23846c291071429361627282bd21ea1e6c8674d6f94d203bc7284d399a72352e51384b314b618fc0068a6f146e291453480ef14a233ec1f84d39801a192c03b8a6e95eb029c57a4cfd82f60a3c06f4ceb998e229a259c9b90cae289c3cc8cfd0c7e137453484b31736033466c899c8967195c51389b919fa18fc534800d14de1e6401589d3148a0f7c259899d176a27ac6758ed9142a413445344b38c7e29a452283df0c96298c0068a6f0b7225f400e8cd90512000c50a82e5171e0eac6d68a51043e2e442594b8f971e180a680c64b14c533f651b800d14de195c798863f01de294429a864b14c623fc6d04ceb93d61374513821119d5336666c89ea99d73c9c4bb899c999306246ed48558b1e2152658c2d706820cfc0024c7b9ade453263bc3c922d9319e69c8502961339745848e2498132db4176840497fb401c7bd4bbd81660c7463447778eee275a5dbc4dd21212eae504852f14252e9e38c92be9703032413280611b8d2a065408e2896cb0294265483b941e25c44f288c1107524f6157893c96bb16546c5911920350b7616e809895eb08f40cf8b65098e08dc1e2918a847b08e457a823c95d315ec2c28ae896a3006c50a4b419f5a1312598c3df1df12c961ef8a0295eb1b44887918a8e6f32d4186856f196a2d640cf873704761b448c58ad7878a186239bccb5033e15bc5ac84bf15e90d4638a8351041e2b5c65a855b0e6e067c88d823b15eb091430c4ad78cea20a254ec57b1f5643b24a9c0450cfe254a53ec791242200124adc04722fe179c22284c092871a5c3c84933810e33aa17cc9bb1382260c17c899e915706240024783813222ac3c186d70e320d141a3879115ae0012496cde5130609f44dd48cf80c614d471148ab81321e0c38c94430f222c6a454d0c7138d1f1e47087c68de714bc6e741a5856a004c00186570cb218fc3798831034a26bc4d989a713562b544dc483194ba212450f8cc914c5069600982b5000619640d286f38c7e1e6c15281370db60ce453e86f30d9a0322379cc6703f211dc6e341a5856a18fc00980030cae19643cd82a5026e2a743ad8d9b132e2884935801d0de6252c4768753063a0692379c9cd18920a245d342b580c6278c15a88a90de627ac45588308de71bcc04c48ab9152277431f89e50d0e22ac71a88ad075621d46d68c8113bd22a631f88a8919b2e9c62448a993ca278432b89d918a221bc46688a913d5233600d89df087b0fc44ee42b593c6004c4c2875b00c6275c15a843d13c205ec31f89e51062278462888a913d6006c4ef822913b922a647688a8887b10f44d047338d2a1ccc58d443d8c7e13744c2865713b200744f285b913ae25344ee843d13d6006c4ef84b3171a2d3c2fe8723075614a46c848ab8d0e2f34418c65713b10ad645589d713c61d6c03182b5106122ae031801313c6261431f875b0cae275c49a89bb13ba27944ec83df1156278463d89eb12964c3a455c9d913ca275c0bd822913be2b5457a48a99ffa2772009c657002521664768ffc802701dc4f189d90c7e279400989d70eb6018c32c80cd106324d44dd40138f36004c1f189eb13c22b544ee407789ca1d6c03182ab1e564ce431f86570f021e6432c802b00ee189442c8831141e282c50a86871552281a42cc931139227344e98aa9138920c63ad8063151a23846b28831253e298a418c75b1269189650f8a03126a2702242c71b2481018e38e848f07f6018c2424593892e164405b84d48b1b0acc5984463986a1c9a207c3231d5503962a28dd880c71c7403183fb081e39c40724283853a419a031c06301c9036685987268183010c245844b2079018e207871d07be018c77980c11dea036445488ee81b30364a0c871d00363b9c00880ef0cd61cbc141837980ea36b2060c40f07be1d6c6a5408f81b22edc8694063881e0f7c3ad871d011e0a0c0608ef5092e36a403140c18e3a023c14180c1081e0f7c00d85928183)) (q (ReplayFast.packedGroup 6 0x3e40b48d53174925764ae8d33146e37c4518495d948a37c451f47d389d23ecc0ed840903220abc2468f5512ba36a410787d2927b39ac62144098812360a308c5e91e4a37ea204c2af0b42169400284e9032212346e98f5486e742a4175408386e613a44b489e912e20c440418dd905c2076c37488cb237a369a0edc8df2531020e1b984e9032225a44f482af0a5218444ef853513b6029c46f80831b32132c20481da8c230dcc4b489e9003618444f589db0a92151c0168971019e2774543893c86e725a44f489e106e614a42978b63215e12644ef437392d227a44b883111bb20b841b9896092e31c14870496192d227a4188929913b61bac465907912c125a61838311055e24644ef837318064a6404589db0fc22784323c4e90c8d1f8624a852b18bd0dce10789d486230c4413f87e106e625864ef86e514e50dce4b49299062209fc4ed849506e627842958969055e1b9c4658b2720f212c44f4808b18051f8632d87e086e71e7c1b9493d805a276c4ee91bd0dce23245908bd50bd21d746d84373862209fc4b484e90c8e27a41e789eb0e0a0abc0c88d810af2020c4ed8f55127a0e5c1c88207063a0dcc3a98ad313bd24f6294870505c2118a041c191014e4a6449e830302d2354c04191ec8fc30bc430543cf855e1e2c0c883cf1b0108ae0c8918b0d9a1b1c1578961067603e4236822b0fc125a632d820f0c150c4632d8311041e268a4b0c6cd0d8e06bc6a9495d89d206443cf8f552126374c1c8879124b225660b585b691bf462c36980a716211f8636686c70f1606bc1cb8c450721191e0c882af0f2e2c52247c48f19f10c463f082af046e022c32d864d0fc20c444d482af046a068c0ef81d711be006c4dc870b1c9a24644d789ab136e003c32348dfa186351c4d689a911be1cec25889af136e14a48e748df935226b46a38f3a8fc3196c3f0477d8322237a188c65b283e268a000c4df0efa3d5c2b28d431a1a13048308001062125563c580c68fcb17d43f24951945214ac51d494d9e2227224a4c879201d058e02e805f1962058a4a2c00d149925066e08a428a7b151c7894023805a008a033caa5005b00b44ba80670cb22512200c6dd01190cde33a8b3b1a4d0c562b19010805b395c01641458e6e13241e683c51c8a0512046c7190f0e0234643869514f901c612284c880db19ec59d406985ee1b043638973062a1d02025c5351a35012636284df23da02947f8402d92c2019c4a2895912a200b41ef8400805f1274038402d92c200b4879853d12d201a4036857b12b900b619b8955050e252413d894d0a7a25a40258049005e01a4016806d12c216142e1888f164225c44a08f5292e3019c4a2920312cb0c7488e49418a7a25a4034806d1742258219bc53d12d20cdc4a48275129a25044bc89710af2225458b897c92830cdc4a48275129a0a344a0853d12d225944be8b170a7a25a44b8c06900da25764ae85c292cb019c4a2820900d201b43a4878903c63cfc879857905c214bc3848fdd0e4d20663c483070e2220646b049518c8625c219bc067128a09b429e895112820a044a6833712f225a43728bf70a5e352c4b24bf78a7a25a48cd895d97ee224a19bc20921ce0c1c3ca90ef072e0cdc905495192a2019c4a2865b12b2012c024802f005a39eca0f930b1876257229ec26d00ce251429e894d04ea0a0413d8949128225540c882090f3e24e4726831d05c23ecc18382f1091625e4276897d18fa17b42bc816b0732304c1ab4c7d8a52113c6eb8c7c89db122c3cf842f067a1e4400285ed089e13b229ec26d0a7a25041468293129225547078067128a1e7c0e98cc312fa25e437381178e0a1e7c10488cb11922d3c59087510e9e0c741c782e11d2e193c08b4e0f80ce2514342820d12da25f40258049005e00b432186871ea5330e3cf820911460c1c0cd8cc3194a063c5d991ce92db1e2c19c8065205914f629e8949050e2554033894512720cb44a8453d80ce25144b6849d0cb614f24b6c067128a08340388e570a7b383c4b68067128a18f429e86e69caf019c32d89449c1f25744ac8c3b8dce0ec47074071814e01c40cd91ec974316145d04b15a07e3d524b7c2132359228e1068307255d031e14c80c71146078a033c0671cae25d2451c79103224202428c6df041a25ba033c049009600b401780671ea6195c4ac896110a24612033ce8b00ce25e431b863f12ea2c5413f8291052a25344aa894121ce24648ef808b014e25944b4895d00d71b9c29584951875019e0178049009600b431b930b00d6019c4518c489caf1b9c46888031cad3a2e4a4863f12ea0a2c58a4e5b9dfa1b9a58acb150dd1395e035806703752c5658a8f729147228c40281ba96230ef4263440180ce01b458884009ca3083485f4d179a2e16fa726c2af09cd2f261568bc8970f136c3628b869c77011c8bf8b849c6b0afc0539067218a11a42639061213538c65dd8679279d388e71d8d369c27137c74549a184121a9e3cf8f6e879f10bc3c842db8f0e1a5c3c883cf0d2a001416d861886771dbc3b6833b0f210f3e36186c90ee10b6e3c3818905b6006c35486a71b5e17b42f784b92289078e15186df0672078c2ce845d0d9a1a541e7492d843624b44d0827313012c5e2c289608a7b2c5c29e4e0f91a22fd480e4de58a7637626e9c2010f3e0644273839520e2) (ReplayFast.packedGroup 6 0x22b443a8c9f1312264406cc321218d034636b8379001a1e6426e891904521b6c36c80d10cb20f8c32b883b0d3e210c32380d9138e23f486340d987be0de448c86d70452034c4d289ad0746125c5e040d38d8a331c82c40d1801a1b5c1bc916d123208a436c80d1147e292c4cb84971f5103460698529001a1b5c1bc916d09ba246436d80d101b20d6432c8c03092e195c25b85bb9382391c4c144b7925a12dc82d898a896f02e435f40d989ba034c29480d10db612dc0698529001a1b5c1bc916d123208a436086c701b2300c4c4858f092e44843e7831d1e5a21f463340d9801a0c8406c89c72202260a06cc32101b2431c77640d98642387c61d40d1801a1b5c1bc916d123208a451e8a43138a263c13985bb140e0c846228e1f05ca034406c45bb923209cc00686d706f245b411483590cb216ec4d540d3801a1b5c1bc916d0f32137448c82290db61b1426084c50756022c4548611147a281c4e283e30cb2263c4d580d30c05184636c86db0dae08a448c8379001a45b426e86c5098a022c454879918d619641f18657141e18445014c6b8d8a137426286d7045224641bc800d22da022c4548c03092e19646358983133e02e413e86bfa13e1afa635c4970db624b436b8379001a45b48094c038f3213741bc89190db61b145248a09138e0f8c32c892d1dda300c4d648a9801a311445489410b1e2e544e34c4594862e544e24c3b949e274424b90551c2922a6190800d0ea623bc6148b95115130a68248a4e98271b148bf844d008d2a265218a891449300e6638e84849302e413e82488c230f7c308402d805a3c5a5fbc02d249d2cde0168b36956300b45584b5d805a2d723e3c02d0f8d0936016824c88cb00b42324bd1805a2f425d2c02d1e1d2e4e0168b92974300b478e4b9f805a2e7a5cac02d18d5041601681048a0f00b42834b8b805a30a25afc02d16bd2dbe0168d588b5700b42d54b63805a37722a6c02d0a992cae01690d88b3700b42cd493b805a24ea58bc02d1dfd0ffe01683fe962b00b488c4b11805a2e52175c02d05d501ce016807295d300b48b14aa5805a3d62543c02d1f392a160168cd294fb00b478d4975805a3f0a4b4c02d15091f2e01687ca91bf00b46c547a7805a1e9a3e2c02d0f89013e016804e8f8300b43e047c3805a1f0a019c02d006522c60168e828f4b00b43d247bd805a320a221c02d0f790de636c80ef0dae1b6c36086c70d8a25a446f90831b5a1374920917106f219ac45881e105ae25d43ad8dad075608a4087849f077a4b542bc832f08850de636c80ef06f225a2539c0630e461a7c46d8b21242a49ac2c28ac692fb282c5748a0692d3195c4b4497989820ef47d649759f1a01e24b4c64b001a1b6436b897512d22964484ca5314e224224bac00d0db21b5c36086c5147e28f4521895f12ea15e44bf88a727f525d636c86d7154208a24b4c00d0dae08a436c858512d237dc533497194062f5c4c549698dae1b64418809900c61b5c11485850eb61b0436389690ea60c7466b88e11d1a3a5a4b4c06319c9246636d891912c300344f449198db6246432582b4927f3e347d649199fa21b6c36b82290db203bc4ef8e6b0e0a277478c858f1a39237e2a880ee8d3f00b44e289ab140e290c34f89dc908700b44e08a25134e280c34f89d8907700b44e589e3141a26c434f8a608c8f27344d9883b14cd18464df8af7134900460088dbe891331245308a351dc2180a217c6bb241a082a060c0c109810f461ef928f1ca5030606083d088131f2416f83cf82ca45aa188c2fd208e2d3212bd0a1273106163c4842e8207462c12b408f813617d40d140838cb6020c00d808f02060c1c323871112c1040e1888083011e006c1e786eb11962c9c5a78879023627d44fb89f30af6040a08dc78900360abc178820f16920ccc08d8ea7030a002412bc09b046d076e178820f0666374209cc93f0e4d046e1788b6e811f138c05381db09123eca041c08f0106138c12b830303b5020e016808f0812020c18880cf06b20fcc08d81390dd623244698b210f524b4430892e91cbe469c5168a350b0a24142a285430d1644646568f8a8c234b4437588d30f5223245c18359108600b437588c915362c844658b4f164e444446f8a3b0c22296246fc02d0dd623245908a9b2222234c3d48f710f961f748d380bf048d210e5908a29145a28d442185850e0a257209cc919011d046e06783f3123200b45228a3714b60d646308a6f0dd634a438388cb1192234c5938b4f17aa1ea479e8de1171610e43d28f1710ba345a047c40901060c4404788df0236294409c8dc718e104e632d8e3912c1046e78180cf06b2046c3ca813892cf1c544fb49618f2a449c1828b4c82731c2c15786eb1192234c59087a90ea60c7409c896713ea27c484289f6823739ac781916d1b661bac46588c911a62e0c43c8b210f521d4c1928961149e290c51a8a59201e2dd43f08d95023632b24b0c95d145a41e4523495d9cc22caa081c9f513e2040c4fb48df85c20bc41838db327ee1baa047c311055e138c053941f11be076c60182e11f6645b41e384c709964714294864d1672023c6ec8a6e811f27d44ff808f15311f4e27181da89130f1c78644098f3e10221b9c02d06e5102615784090c8e1f4c24491db0ac6064427485ef0af214a48b683110cb61904326895d0116))) (q (q (ReplayFast.packedGroup 6 0x14dc272800d01a20de436d86c70d8a431483480a71c6a04fc26380cd078e15ca328c9190dae08a41f1872f11da2d3c47788650a6e0344006837922da36cc3938c2d05c219444e38a2b056e4934949465181a21b5c006837922da23b45a78db30e4e0b8404c8e6b10f23c0c36086c7106d14de36d80d10dae034c0068ae707c60de4781891904521b6432887290a6e1a044e48b8b14151a065e78681141d194636d80d10dae034c0068ae707c60de48b6891904521b644c88989132e264c24b83210e5e14bc53d88ed12e22d3c3288f968a6f086c1f180d10dae034c1bc8919045202e439487ad179e43b45ec88ef0a6d1eb605c8a0b064231a23b1c97909891ca65238bcf14111afe170876281a7034c1f1c6d7045203441bc86d91e062a82069c0d1001a0f8c06986d706f21b6435f865714491afe533849722da3c0c87f45bb9f6221ba1f1c3e30b751a7e24b8daa8d03125c65f45bb8dae08a406886d914aa034c1ac8379001a45b47818919096714bc25944b791262572259c497218e369c3e7832510de22444768bdd12b90f8e36b822906f2034406984971e0632fa069c6d706f2034478182290db2292c0698e6b197d034e1bc80d30c962922069c3790db2292c32b8a1b07be034400686d707c645b478189190db62c3432c8255135a139406943e38dae0de40688f0312321b641f189c70966195c5258a1b0f5a0f7c4c88d5b1df112ce006837907c6293c36c8a4b01a2291c36b8f03123208a47358a2b0cae0af44378bd9164e2ba21f1c3e30cae1b5c1bc800d22da0344781891904521b642598a55143a12dc3a788ef17b22cc403d87ad132512de36b80d10db229c2259c79b0562125c36b8379001a45b40688f0304521b642598a670a5e12dc44888ed0b7e2ea44fd816f1cf112de00686d706f245b46d344b3892e1b5c1bc800d22da03447818919045212cc3a788ef11da2f646258bdd144a262c3d69079142d12ce36b86d90366125c36b8379001a45b411486c10d8e29ec18e90c901310f8e24b86d706f2034478182290db227244e686571382312c5ec88ef07950af65258c4b143509261718c1a8423271424b89c6837315b465a8b3b0d021d02068c00d06f2034473589190dae08a434f82bd049206dc1f18657005608440dc84b70b7612cc29a87fd147116ee50c8a1b1be6262a25bc5bb138912ce36d86d712320de415e82490cae06dc015821101a245b41f18e6b096612dc4c744b392320de473586d7045212cc4a38a18896734947238a1a87c709240db865707c5092612480d10d7e12cc4d446bf86f21afc32c89ac8d7f195c35f865913551afe35f8659134d1afe36b82290b1e0af41bc916d26510af634f86d706f2092406889190db2273415e865913650af61388a4b045228c451f8d491a4a265c15e886110d62f5440b8f7b01662b2c92542bd836e0af45338a3114961cec045908b0cae00aa34fc24906f2034473586db0db21b1c32b869f0cb200ac10887290d7e35544378b271002292c533873b011602641788eda90031b5c06886570cb200ac10886bf06f239ac39486d90db635544398acd191608a235fc7290dae195c32c802b04221a7c1bc916d0db228e451f8a19131e290c4d5895f0a6a09241bc80d11cd6246436b82290d821afc43e88ef0a061d5c080831d151e0262394c6d701a2195c32c802b04221a7c1bc916d1cd6246411486d911ee2504394858f14361ff672389908e531b5c11483790db223dc0158211135628644c7837914721b5c4af85350492034448c86d704521b0436386bf11c223bc393875105c20c7404c8edb015a2a3a35fc01d04fa2002108c2490db6084234fc0d10492195c1f184b381aa02621f1c6d901a228c412483791cd6246436d802b05ba084627582108493195c12442dd931a28a47238a168493196406883790dae08a436d86d9001a092416e8a3f149628c44608ad322990b76325800d06f2246436b82290db60b7419084b3140e280c5028e1b196e283216ec6d90db61b5c1148379001a092416e8a071412280c6778a0485bb246436b822906f2192c006916d1cd60b7434683e3147228a450c8a3d0a6a1ca434f8b2f0b291a7e4b487a50f9e238488f46478b2a019a1f1c9190dae08a41bc83e304ee00348b68e6b18f6416c50d42dd8ea223bc6b5864705ba09dc121464798ae26aa1f1c9ab05bb26b44d38cef135109265338a430a26293c5128cef1469034632580d083732a244db40d9938a271c64089c081a30de448c86d704521b6c36c80d111b2036451f8a4b132e02e40dc88c118d106e636c80d10cb203644d9891911b2265c13e8a3f01720de452586d704521b1c34f86571db62884045801d200a3dea06cc0d10cb21e6446c837912321b0436380d90562195c1f1869f1db6191c4c5827d049206e40f9838f072e057477482dc8493286448c86c10d8e1ff454d809918aa0922323c0d10cb224641f1865711b200343238a3d1486263c00e827d11991a7e26e86c51eda1e641bc86d71f660c0c18a895b182606241c586230b6d191e36b837922da1b6c36c861184aa416a1f1c0d10cb2195c46c86d706f208a436d86d9135626b44d3825512190e8e190910081b3246436c86570db6034446c86d706f208a41f183a31406036450d43e38db21b6c36b940d04510e8e12a83df0c42) (ReplayFast.packedGroup 6 0x2e5c46f8f6a8afb125c84e44b999d6187a029c65900a618fc7958a67068229bc32b879917ce12e21fbd17f0995014e0688f790c7e014c32b80cc80a7284c4db89e914ce0d04537864b14c22744029865707ee28921bec37d214914563c187190f920cf21a0c6570f062894521801b09ca125c704863f0681127e00e8cfc88cf1c641a382de827b011c7d9813d1039032e0658fff00ea03442bc8466819701d4065863f0c961db424f87330451127e6cd9260819701d4068857901963c0c233c7850af9032e00d82290eb601d4068857901321c6c065863924c21e6c7938c491586238c10b8529093e1452065c01b045215e424c80990e3649ac34388410c96498203ac46700ea1e0478140858262058203ac0990792126438d808522ba119c01c86590df21bec35680750c7e192c2638d1500ee4b32042c01b0452021431f926a810b006c114897d0ff20c8406883c9093200e438d85790d0e32ac476897f24c2246436c820f257e032c2fa8245010924663fc897d21d6253219ec0d10679242646f83e28ee31c64596476d94aa28fc2c2857b0452006c27244678eda08a423385850c7e192c51f8d9b14791db604c80d10af20cf2233c0d10af2026431f86570c96242419ec7190ee21db41a3869508cd06fe19e81be8fcb1b3c3f2490d9fd22d4a153c2a711d6099a47ec4c1077a027247bc4972072369a2c6c49d215d009601282b31f4e163246cc7c31015235e3ee87ca919b1e943fb48c1911a24f4464488d89ca1b9c526473381320f3e3c2878301a22d2486f83cf106913963258a49001a293c27289c70e6628243ad888c8e67192c524800d149e21ac624889915e6026473f88351912292a272c0990cae286c31f8a4b10d61e0432c89ad01a21c6439985790f9228e44ef897709ca2fac4c84163a59e121c2458cc9000904be107823708ea058c056812f0012026a454cc8b1495223677a893490d708a43728945149e18fc3258a491b36292a421c2eb0e4d20ee17387a4906f103c46f481798ee085a3bac70507c62c543ba88de8e671d2406880991c96510c399876c89cb28e44bb8d5d1322139473547c986861f2423b923106fd204e030805d0b6120064f389991c7a391c51147fd827a0c3c11b47ad879a254a3a5cb3b2395056e36086cd226205740ad82648e5f00bc0664729909a1f2a36dc4dd0f322e6a36cc4e5056e194236bd3c114751b1e022900a8d7f08341414681856648ea328c49d15e9174611884c88a6f264c51d89e101723a7a233c0d10b6200142338b1a8a3f029c15984e3004a42bc8d180fa8a3719f45d980a925fd14365d98747196a081c46b423d814e0acc0ce823c8977265c5258e0513c912e6936885289431f5c45843ef89f2382431b938c87ab38fc95843a782a62f421a0cd5d14cd0b4605482450a36011a15fc58100cd09764098618828302940a0415f893a13220a1c4e3099504ee3da89f481f3043c6c240f782562a1a079c12b05d502be0578a5c80bf28f450f89e301722e2201cc71b021a00e410782df02d605b412e40398276043424c871b0072156c7e08ebf1b0a107407991bb0cfa1d1201cc2d1027600e4446810d09321c6c00d8143068215e40af81692182017c1d388ed169e03dc6c284c081ef4b44294821715ce0f541de84bf01ee03e415f802a874f006c11492d10941017e38d813b021a0d040b582df0da2050c02f849909c213941d38fc109720ea431f83ee874f04ec02f84990a1a38cc26480f30082332a1a0c71b021a050c00d82d1111a00e409d84991d7e149c29483a722ba0d02250c63f24290f56114926d13a22b9c2898a1313d2447413784e511de131c4088aca868308a496886590c7e29cc93692b88287043438d85d10036223401c82d1068220ac968810d02860f542bc926d1d7e14a423ecc39042d0f561a092d108fa018c1ea447d93a2144c5098a6f0ea62c8c5ff43d5868220ac9688b3907aa274c8968a1487ab20ac9688caf223a37a43758a9911960b945a7844314150d06536837914d60fec1e987af07310b46198813b021a126438d82d10a3e3f02168c71b066204342ac82d0858719bc082421780c61c8a09dc217021a017c24c84a102d639a2076ca6b1972297a01cc71b0c9600e448183c50bea192c01c810d0e360b7c10780ed01e60972076c71b1fde03b2079c4990e3646947e084c9215a10748dd813b237e0c6a076c3d50c32078416a4039807212640b5871b021a097407682c31fde131c1a083310a6e059c0ae888d0c7611f407942c38e3612649a740f38c7613da076c10d06820cc40b58ebf0e36097429b84bb007218ec0798fef00560b0c07640f38e36043475f84bb01e514de38d816c89671e2419c845c87c719c43de437994ae29049ec857b00362932069cf09136a1d2c4f340698efe0ccc03440d1801a12cc0688a5907c60de436b822901a645b448c8a1317c230a447744b387c6034c068837912321b5c11484b3148e282c24b85370d022d8c4e445378dae0de40688f03001a45b40698229123212cc5058bdf11da21e45a783e3148e125c36086c71b6627dc39386bf0a0512ce1bc80d3001a14dc50483e301a21b5c8b68f03123212cc114453787c61b5c48c822906421cbc4768b4f0ca2431c340853709ca1b5c006837922da246411486c5138e30b44bd8b948d03)) (q (ReplayFast.packedGroup 6 0x4964c885b906b2007c2728a4d084e2d0426d81251436007469b88d30fd6037443180e1028e23340c0454b85e227d2092c7070b7212941ac801f09ca293426d8a39143634dc00e88d30fd6038406e80b71bb204942a58aa70301147e053802f0da647b41818680803f2b24569801f14562c8c504826d09ca29343e98991052a147c4d64b418ac62cbe24e8b5b12c11f4e0c884df062a36647d991150fa600aa591c4e5149a0a4413d8293135a277c4c8820d005d045e3428116803f27d45698ac91646007c3278a48803f2b245698b2304da1394526801f13220a4c1408a0913be0bc4196879f1801007e0678ac915a62c8c0db84a50b7213945268a391cd6196c50d83b10dce3a249d288d10a8e2fd43d2801e9647139452689ad052a0a4413f899114121cac4ef4ad395a62c6e52484e5091e293257aca0913222bce05392a495a713945268ad3135a0a4450482951322291c5648af505c23ecc1788af31456223405383cd11962d3c24e8cc102712bce29f8af295eb2b242728a4d15a626b413f89df041a0a544c88a4704da1c7411b8283011628ac6ab8bef11192bce61a813895d3507c4fa4ad389ca293428fc64f22f22922012c4e3004a147a564c26d09ca29344e38287051609d414689ad13222b24383865b13be28245698a4709ca293450d89df14121b9c4648b2113ea28e45748a511e062ea405883a71cc52ba6109832d0dbe1e245b68e4f22f52b4e52581e913e92b262728a4d051a264413a89df051626b41438a0913422b1619689f4951f08242734a8989ca1bac5264a7b83f603da539d1a7145525c638c8343147225c41a186df1472139452685b90d1e25ec525877115c60f7c3c48a4f09e2286c50482e5050e2a64326806292ff410426449718dbe07e44b88a0892f71c644bcd0c122d525c62728a4d17fe232c5a7876f0ef6293c2788a8d00c618dc52583df0c9a286a486ca4b09ca2934528871d22da23245908a9b1fd6232c5a78e0b11a22b345938247085602fe25288df12d21f143de890d0fbe3c94714843919a202fa4b7ca490036298a4b1c6eb11921c145ba8f2500cd1ade2bc8f030e36469435b4961893a2d02484c8d30f52205c7b88bd0896f2e0c40b84b68657013c195417382e6242215ac9610c960ad44ed807b12c12576386922492b71c1444988e11cc216f43918727086a0baa416c3cd183d167636f882d0b39251e4a389fc8a23188c2884947a36246ba4a2cb7b185d25068e6801b0623083c188492d986e28ca48ccb1f1589243648685390f49243651588538a8e1e92420c8cb169e399a41fc2ed05a91046243848b0f3e451c7d98b3f02ba063c4b184108e57064414e82f1065a1e7c1c842b780c62a320e9c72b0f9102ae03d8a3101a22d540558013056e26cc61289cc818f074c0634533840e376a20ac4150a66140215cc2b91d81205e46987a911922c8478347b38532122c2438d6920951eae89c8ca48f0b082488645738322159426f8315220a3d7c4864133a0821314263844b0ae604cc56440078a86001a3b5c6570ed61ccc1148a03141e281c1ef80cb10a51dae50387331406283c505801b09ca125c2dd83f08e671cac507878304521dac34387328ed7192c03147338c9628345a385fe8e571e0c114864b00c63b3c4708d65113a195c275c5ff253d121626e85511b5a12147c6810e87ff21cc5fa83fe88d7165465088de830f285c6408a2881fb17dc04d89288187061c06180fc8813125429a884080f71e1427284a500f61e0c38e8c770e66192c03d878509ca14d438e84a50f06205a1fec4eb1e3d0cf686588a680fb14f4033407b8cae192c48c80990e3224643c083fd041e0cf420489190f020cf4068876b219a11ac1fe820f0196196431f801b09ca01ec03e80450e56022c6b38c9903be1aea395c4a50e1214fc38e8ca9125901f648c8781067a03443b590cd08d605ac18e83fd041e0f3c03180cb0cb218fc00d84e50e1201ec29f84a50e3a10bc83287ab011601f465486d511c217e4395800905c241123d5c1a307fa083c48c83cf00c6032c31f883f00361394384849500f614fc3d9823905c20adc39587ab11ca1ea459492a680fb006c252871d011601f4654800911c2389c82243fd8c96246400d84e50e12125403d853f07fa28f4621865710c22af450c43fd8c9620fc31f80cb1232006c2728709092a01ec29f8941128a0ff438484950a7e308c52e4945928a195c51049458cae006c2728495143e15044ec4941939a272c32b8cb7138115065868da7188631941f0886f10c20ecc0f5854100cd24f60bc8066907f246404c85158f02145222fcb21107e1d4c3a785010a06053c22f8bd09233192c48c47338e662382496c8e1042d246603d878509ca125438e84a518ee14fc420486b96f625a2279c9d909e6280a420cce7042d01ee32b807a8f0b12941e442a5906a1e1406882a50ee225bc5b684771b1903be1908b9280f718fc25280ef09ca33ec065807a8f930034029c65700a51cce24a87ce8df316544b44341946a36cc55e40538682192c0298c770df2298468784888df3014c7fb8a3480a7192c530863f14ce0d04029899b14de1d6c37c8a590cae196451289b7003a290c5f38b8f075636b443589411b2d1be637c8a428df74cc430f46f98c7e0d04537858525711b6658a87bc8c73) (q (ReplayFast.packedGroup 6 0x293451c8d63223e258a000c519000229442bc91d906110af624e8762824b13945268519003e28e437588d1159a232c5c683730c6e218a000c03d14121394526834513be09ec375837b138e00f4504834513be232c4648b9117aa00048188a4e800328e41bf8a1b068a277c3c38749024a15e401e919f0582292c15e8b31000226421bfc34513be1394526803d141209ec51c864114960dfc46888c9159a2a6c12389f520a613c42678c4286ff1394526803d14120d1469589de86f70684527837b1456139452687910e9228e44fa8e4b0802292c1bf8e7114350dfe107808d170e41fc333437b89ca00f43838a4d14120d144ef852d14710d163c385a90b4e0dfc4fa41ef9646271a0f3c29d124202b45834085810a0b7a000c491000239aa092c12503ce0d144fa41e7824a01844ac4125863a15e401e8a0909ca29343c88a51024a26b4148927d0dd104965288579111a190c464825b149502fe151821311cd01b67358c5e807b01b42728a4d007a19ac3508125149e02fc29481e7206e2eec67c8a4883cf01b42bc81e7128629420f3c06d007a04945278707003e1a142728ce11499049635086a30f3e19ec5d98b3b0ad6063c1c985ed03de05ac23b8004817f1c1c00f803d0cd613946df8a4c807b1394526803d138e02fc50d865b135a0a2c3208125149502fe2728a4d06f6292458d8a4f03ce02fc2b29095145502fe1bd8b1b149e1e7c05f41e78f3e00f44e384e5149a09d4145828d13be26b44c889a10322079c6b491eb074902fe05f8746874b1e7c42b874a86f714641bd83818c6e292a1bdc01f09ca2934092c6e9074a01b609c8a4f06120e040928a4b00da0dec3cf88d1159a27d46458a5108ba40b4a1185d50b9d103679288c907072c845ea85e90f4a1d744b4438180da1e7c1bd83811776063c3588392870304e458d8a4e86f70b8409c8a4f0e0e007c2728a4d007a271c2dc86e91bb223444fa8acd237e109c51c837b1492338c8be9169095a2a1a1bdc64d0c6e0dce50d8bad1495072e3cf81cb167615a4245867b0bda0e2c35d41cb8f3e0dcc0e58bb30d663a620e5c48b0f3e1d2c35c81ca86e71e7c3d58747206e2eca184c01f151102fe17b89f480db1394526803d138e02fc564827505160a3452789df135a26440368d6883cf1e5c2b2856b194a15a41848e7280db1e5c1048487259e01b43c240bf86f61e7c1b981e722da294454484e5149a293c18e803d138e16e44648b21153627d43a98b7f065a15e44ef91110b822cdc60881910bda02fc2f784df1b51079e1b98a5103ce0c742728a4d0f2e0dec96787ab0cea19ec5d9873114922cec81b857907021ba44d688c90c862c8494e8a4a86f7121c4fa8331865e39da0f3c37b03ce121c002833113e902fe2728a4d0ea615e42f6917f0dd628ac46588c9164e2d3c54d8e0b0b82444405f437b958a0dea1c0c4e5149a00f44e38381149e1eac6a2874686f70dec0f3879102d616dc5288579041226b418e803d138e139452692590702414c52743818e0e2ddc7a2437b841226b4103838106f60e0c2728a4d007a271c2f785ed0bba45fc5278a2b06e63d144fa871f065a29244ef8637121900f63cf85190e0e007c2728a4d007a294406389df024a292c37488cb11a223245a78acd15360dcc20687910d2e08045538e4d1dda091a1b9c33313e9049628c86371635045e3218a4a807b1e7c28c8707003e139452686e9119623245a78b21007a082408b8aa70c861a6487e8a4a807b14641b989df007a04944c884e5149a007c37488c917aa232c5a78b270e0e28ac00f84e5149a28e47358e251bc2258a431cc4914910dce28c801f09ca293459c84e5149a146400f86e911962d3c1b9469984120ab41c7437390c61a144fa82f109ca293428c87070ea20c743cf801f0dd223445668117135a22a41b9818913220abc1c84117855a045a1b9c4e5149a146400f86e911a22b345fa880311962c9c38388630d0a1d3c2bc86990f3e086c1ac889b1436123445481890bda17bc29484db0e4e28e45158f2506e522a634988a8913700747f3835911362a42431c23f0f3e1464383801f09ca293410d83590dd2232c4698b4f0fd6218c5538e4d132227d4569847b091a286c0148411135a00747118b410cd6058c2e7816f1dda037a5a0c6e911962d3c6df8e97086e03ca569c4e5149a146400f86e90e0e232c5a788d1159a0d64967866b1b7e3a5c5698a4915eb18dc4544ad3971a086c0958601086e0baa553c2e11f661c94245866b259d218e2728a4d0a32007c37488d110061c1c0f98209135a218c50d8a9113220abc3e988c0952313944528a4c919b19cc3d2486389ca293428c801f0dd2232411f8083132208244d68a9b0d4a28e234cc5190e0e397c51c433b815a10120d7c6dd0f162a440d7833b0d32001228cca4f0273414c4fa412589ca293400f803d0dd6232c5a78e6b024a146417082f1027114662728a4d003e00f451586eb11962c9c09284b101163942092c03d0e3a36cc39589f4807b0a641068359003e1c742728a4d1df6049401e899115ea507c94c865107aa4c6c17084e3093a0f3428c8dd8807b1394526801f135a233401e8a1a81cb1bac46987eb10c60392466c64d1635152e01b8a48824b0a641068efb135a152c8338e51011604941ea8b1a828f1394526801f006d) (ReplayFast.packedGroup 6 0x232c46888c9164e2d3c4018acd153612845158db3223e36ec39189f505c22d7c3dc87d7012a33640568d891b39025627289c7000e08dc11d819d135a0b1c0678621037a02548318020894317cc525830911962d3c36886cf13be13940038245094227d426684c90a5236ec1708dde899b091430794068943001c2728a4d047a28e422cc3d11436138c7e9437f86fe27d2038c6cf0e6e0f34038437d8be61b0c66c88eb053a0df21bfc0b1138e008c5248a510ef61bda1a7c175127900f60ba803d06d50c5e000877b128227d2011c02311810856250809483d32bbc68b802106ce0702011c4e5149a17ec05889c7000212740f48a4f003e008c37488cb171a0854053831705c227d4107823b0346180c3638cba862f139452681e9149e007c37488cb169e17ec77a8724842b139452681e9149e007c2fd8991042a3bd454c4215800e28240f48a4f09ca29340008a47003e008c4d680b1094a0b9c10a872119f10856374817b11a61ea43f58b9d1ece1714458803308b21f5c42f82150901008e0f48a4f0612232c5a780231c550c4605392e2804702c44e3849d03d2293c0008a47000e282418488d30fd606dc00f85290a8a150c18883ab062e132404580a7132205ec01180e0862f000427283f3093a0eac5874311a2ce0c220f4ca51016248e44e3411785fa3752040c0810e8902c60588a4f1c96045c52841478bea2b5a08bc0071412139452689f5050e13945268a39029629ca058c007141213941bf8a4c809b1c742728a4d0002001c5048db318e9001e0588a4b028e001c5288e4b069d001e0008a4709ca045c5278a4d003e02c452586eb11962d3c18889c70e0e3ad4003803310be1f0c40587a513ea234c3d488c917aa2c84468880306b207dc18b804d0b163ab489b875313be170c0a981e9090226b40e083f909b228e218bc1f90b1225a20fcc8cb11922d3c59084430e9d051e00080b1149616bc73f89f4822f045c0588a4b000216bc388877f028e0c74160414789ca293418889c7000202c452581170b5e051c4ef8275153d045e2728a4d0622271c0fc828b135a02c408b41f9862e07e4515431789ca29340588a4b14720c5c39891a6886b0cb41098ca6862f1c443bf8f7f0dba167a058c4e5149a0c444e389f501620c74199832d14a2277c13a83170dd502c60588a4f086a27d4000879505ee1c545a68af112e501a63ca82f70e2a0ccc0348ae30ede45ac46e8f610d463a3a21ac0b1149e07e64fa871516a506e6388877f037207be388877f125d02c64fa8001148e07bc52881f90b160c244648b210e3a45b40588311138e232c5a78eb512d2001c3d241f983de0c244648b211a3a29420f7c4e50002007c5268311138e0d645238a390dd6232c46488d3169e2a6c3d481f90a321af475a84cd09de07bc06785290e4616fc2de8a75086a00b2266c4cd048d07be28c849103f21394526801f0dd6232451c81ef145613bc5b584e5149a007c37588cb171a286c2718f8f10c507e638c87890002277c0fc897b0ee114662728a4d003e3ed20f7c71d09e21394526801f03de1baa277c9911536327451c446785e2083c11d8237055a068a188c4e5149a0c4452486e711962e3423383819892293a188c3810622293c8cf912686230c444ef838114a2051c52586df0672083414c800106122344566861f0d0a193c5c084b2870300045238a39111a23245908ffd07010c464fa84ef149e000418844ef861223244658707003e2a6c11f82471b4e3bb45748e6a88ff150c3388dbe88cf00044fa83118f2a1c544b98b5306210ee604580a70d6a26421a2c16508cd051e4fa8e7f09ca29341a28a09028e271c527837f85ca007c6424147941227d41a1821309ca293400086dd028e0d14527801f0dd623245ea8a390af2291c1bf8a2b1b663da461080b308fe26421bfc9f509ca29341a28a4f003e152c36e85f3093a2e9a1a2c34513ea0dee3bd8eb0868b0d0c4fa414793ea036e34791e4816b05c405a80da807b054c0ab8f6880031464383801f007a1394526800114121bac46588c9169e2c8451c814714a239741a24147828e277c36f808d13e907be4658d631b4d051e28c870714721394526803d141209ec8d38000827329ec392400193ea28ac0a384e5149a000450d813914a2100452586ef1471057e83f83cd0c3208c40af4147807a28242728a4d050e07ba09cc70b06f6292409c864f135904e61bd8a49028e277c01e8a0909ca29340008a1b14560dfc4e384cf13221bc446588d3169e1fac09c8a4f07720b9c393817702522aaa267c4df053a19421dcc4e5149a000450d86e911922c844688bf511962d3c0a389df06fe271c106837b145616e426787271c520b841418991003a13bc4588033108a217c32e83b889df10d421c8e22899f1394526800114361ba44658b4f028e277c1068a2b0b72133c39282e101ee0a0c5fb84371c462642267c43b150d0dfe2728a4d007a28242dc86e913ea232c8298b4f149e3484767843b150e1394526812919290dee2fd85190e0a0dea10ac01d0ed1051e28c803d14121394526827b0e0e2a244688acd15ea0dea000c0010c9a2922000c001145608540a38a4e86f7007c2728a4d0b721ba44658b8d169e13945268a4909de085c65c80f7086e1802092c27b0b45000609280010c82292a1a2c01f09ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d600680530eb6006c1148ed70a5215440658076802f195c05b800304261c6c06884990daa01d4325801680eb2c0c6d640178006003402980cb0eb6084c38d80b701a2126436a801b045200e403a85f7021e36dc18e833f002e3b5c099c52900ef3e9410b40758cb2000c006805304261c6c05b80d109321b5401c8d150bf201dc89e401382c204c46ea400380060d0c38c80b70426004c03a88fb061232d423b834505fe199c00b40758026000c1a182a50f06084c3638dd5027e01d45b08161244d01d609f831a8027000c38c8343016e084c0688b1300261274913807f05da0e7c90e401380061c6405b80d104262c4c24e801306861e0c5b082650556410409984c90dfa0e7c596876f120645aa009c3430f061c6447d89790611000e3e4864b000602dc11f81a48007192c001863f016e084c11f801300c6001c03a88ef11da35945a78e8714e2195c36b407580ea018c11480070e1a1d3c3a98a71063a14bc714814911c2239405981d2829301d403182290e1a08fc0688b6104ca0aa406c88db11ca2c843d4874f029229c212cc4790009074e5ec87a91ef63b4a0a4c50f0e1a14bc0a48a07092e117a0a4c52f02922ca44c141498a5e257206cce870e4a27241728a0a800718fc0018659045216e4003870d03a605244e6899f042227143cc86570b1e2ed44e0898301b20f7c1ee887316122fd428341498db602da001c799016e000c26e8b9b137e18fc39940b78a2a0f2432c800d00a601ec5148229062602dc12c89c2816f0f240038659001a014c735822900f60c4c1a5831714520f24003800d00a614ec32c807b13521c2411f87990cae2ed450b898d003a0a2405b8bfd098631a47bd868b029221bc5e88b4f0eea2a3205bc3c9000e014c29d853901a202cc05b837306ea3b421b9c7090eea2a3446d8b2116ea191a18bc07b145208a44d483170f322ed44c6828f04b225744e1425981a2195c50b863f053e35d45188e95016609621a5c05300f608a41898e6b000e28b431f8a31079623bc5ec865727650c5e384823f08be236c325821686131de43b8414580f61f2209dc17506460daa037c0d109362c4c1cf84c11af21322036c09913f9007e1148a6c800f007c3988001800e0004523813b138e27d400f870300de293c51c814b14560514524806d11922f544688acd11962c9c35e84d709a605542bc8e010b56292a003c00714120004523813b138e27d400f870300de293c51c814b14560514524806d11922f5454d88d1159a232c59386bd12e2277c3f885ab14960eec1bd42ef9f7a16fc3de812905c6088210ac5bd129e07ec3de414580de293c09d89c700da232c5c8800714121394526828719ea379a09dc01f0e6204ec0378a4f003e1c0c18b413b80de293c00f92390e6104be2648145079a185c7fd40b18f4a45ba037c707003d008e2de84d308ae2ac200fc00100461d24781806f1496007c4e3806d11922c8468e802280df01bc31b8a4880df008c2728a4d0002291c0038a09003e271c03688c916421d24781874f081e234c3d488cb17222e340374095890216f44a7854e80df0a1c1118fd512e901b62728a4d000e2ffc504401f89ca29340038a09003e26441498bf3000e28240008a47003e26440bd84e5149a0a4c0118b21081e01b452786eb1196234c5c18b4f0f522e6446f806f1cc23ef43de406d964201b418e813a80db000452380071412008c207801f13221d4c3a88b7f012a01b45274095800e28240008a4702f61394526829300461bac81488d30f5201be58b87a308c101b60038a090002291c0bd84e5149a0a4c10d871d0dd6234c46a87eb0f521ec41b7836b08ca201c413885b05de00c4093812b0b8a3694240401f8046001c067801f13be3b7c2728a4d000e282413d80230002291c69588c916422a6c2078be116fe29f200fc9f5041e1394526800714120a7400f89ad052201bc940806d149e025424e8283014e0f34170834b099102562728a4d00da293c0038a09003e26b414880230002291c5158db30dd6205c46588c911a62d3c59087a91ee22e82036c29d13ea01bc940800714121394526801f135a0a4410782fd0cfe20b411b88291456022c294806c80df0a744fa820f00461d24003806f0e2a0bf4141812e80df007c4d68007141213945268a4910f6232c5c68380803f0a744fa820f004613945268001148e01bc527801f0dd623444648acd1642196c7828753063a39941b98a3880df0a744fa820f05fa08dc141808b0e7a14a444688cb164e225a011c37f149e2944037830911962d3c00089f5004636cc93b8726804727d40378a510686392c05889c7004629241bf8a4f0612232c5a7849d1816133412284c90a524594393406f8162271c4fa820f042a277c1bf8a4f0162271c0038a090002291c51c830911a61fac1dc80b1138e008c524837f149e085424e8a5113ea01bc525830911962d3c04a8a39174e10e4170907f0e4e0f346604439893a277c00384e5149a4a4c11d819d08b20b1a10ac37f149e007c2728a4d0162271c0118a490002001c5048a2b1b661bac4658b27169e447c393872313ea0b8410784a1011608dc11d819d058e033c73584af08720852250ca4f09ca293400f8001148e1bac84488ca812b277c1bf8a4f003e008c52480b1138e00040038a090d921b442f98a4b0612) (ReplayFast.packedGroup 6 0xaee0018fe4856b000c7c942b180060b1a155c00305910aa600189b4854b000c52b429f80062842138c0030589095600189e6848f000c3d04229800629aa0e9c0031445069600184f6832b000c5204161800613d20acc0031465053e00189ce8293000c4cc414580061b8a09fc00314c904ce0018a5e8233000c32f40fd892614fc3938d8f11c2236c0bd817517b22c845ba84d517be2dba07cc2e702f2363a078c67323e2400c44884290b79036e24e8fad12c2405c26340d193762de44f040cd876234b2065c00323a6279c53c8a10810f000c5208cdb14450006001801b0002290424b837900ea29ac7808500810b000c00989fc80f7018c06c401381820d0c10987190dbe006c03d805d002609ac0d682d705be24cc098800880f7084c00d8343010a1c6403d4085810a1b7c109834304d61c6404386d50c5606c2043c6df04260d0c13581b104260d0c38c801b05be021c16b813100120d1406d40c18026021436f808d04260d0c135809903da204c8f240998c6e06c2042c6df04260d0c48f407b810a0b5a009c34304261c6416f801b002501d6278801b25a101be36f907480a71bac00f40518e6e2d62001c0030131013600d8000806b2f94506400d8da203f2001c0d10dca000c15a863f00de030432c8075001a014c03d80cb0f3600d45148a3f1356195c79382711432263c00e8aa1003e20d43428bd2806b033403a879b0182003402980cb00de01ec32c8003056a18fc3ad80d1006a26cc4d486571e4e269c4c086111662006c1148bd9015500d606680750f3603040068053019601ec32c806f0c7e000c3ad82b501a209c40268a310cae3c9c5108997003a02e4028801b045200d4055c8ef0f8e3352028c0b9000e09542978bdd10de21dc43c87ed1046140c28080dd1a12053c617841710d50136037800d00a601ec3ad80510792013444480aa80a3033403a879b001a014c32c80030c7e1d6c06886571e4e01444c5861100362b54114405180ea1e6c0688f270cae000c15a806f04e20334060800d00a6032c32c863f0172189c4bb824700a235ac7d888ef04aa006c11481b319a9033603a879b001a014c03d86590182000c15a863f01a228ec52a8a2d135e195c7938a1d12ee264a03ac06f00ea18fc3b587c8818301bc31f80d10f921ccc03d879d0182035415d8ff281830304037821b019a1374078871b0ca63fe2078c63f0f921d6c00380f1147e125c32580631a222972078c00700de033426e878300060ad40788491092e26ac4af84b90c9628f2078c78304521d6c62c40cd81821f2403d863f000603c415a40c180de1f2403d863f0e661e0c3ad80d120120f247358e95168a28c2037c075000603343e4807b00de26fc502820f0182195c39740c180ea01bc066863f140e1e0c11480c1000e163c63740c1819a1f2403d807500de281426e89bf041e034438d84990aa236b424286d5073e1e6432b80c080df03343e4807b0f0608a431f806f01f227144e689c309ba37dc2bc858f000e3fe47dc905681f31f2403d863f00060ad40688bb701e30f247358a310cae0b72066c00d00a601ec31f800301a203c432c879b019a27344e186571e4e0be2066c79b01a20034029863f041e0f3c17882b11c3a192c1148edb00c6195c41885ff11324a2c18e839105aa056406640f1801a014c065807b00ea18fc00182b5140e283c4df8a0501e2006c32b822908d2280c68e898911de2f6459840f180ea282c31f8a0f140e003402980cb0eb6001c5d584970cae280c1f88d3b10de2d3c43c91f10a0619c408c8842819b03c40ca40758cb2033403a81450157195c50b4075819a0d6431f800300ea08a40a2940880eb04cc31f83f3019a0f2473585fb00060ad43c18075015628b452a89af0d3601ec6ae8b1100a63d1c4a640ab819a0f2400381330bf60034055805307e2018c8f8886e80eb0f240038e6b1452254403a40cd826617ec1ac863f0eb6000c372800d00a6018c0a480cb01f228ec32c940d003e24d400d80010cae271449b91f1019a224476940f98cb200340298149019604cc2fd8063027e18fc1ac8003056a05840d28229158e3a0481a87d109c214a4003849909820ef407c41a5801a014c06585fb00c618fc3ad80030036000432b8497143a18948f880cd10de35520b0c00d00a604fc1ef81610036000424b8c3e82c304fc1ef8003056a47541144149827e0d6431f8003056a1e0c32c8657045233dc19092a9281904fe31f8a3f026617ec1ac8003056a03440068053027e1e0c26e87330f3219641148701139a195c4d9832104da2fac7408997017231a400385510fd236b209fc63f02660034029866d147e000c15a876d14aa02ac11483210fa20e645eb800705ca265c23489cc81570034029863f147e04cc2fd875b0006006c0008781097614bc05541338c7e04cc3258a5c82671b94099801f0f06006c000800d0cae014c3258a3d00c6294c50f91f110de0fc2099c359000618fc32592e0816f0cc416b4077940e2f744c440759c8628f2037c79d01a20ff201cca050a56282a00bc44f0899000e001871b042600e416f800304261c6c05b80d109321b5400b82ab053e00e4820810f073e1bfc2634039802e0a7c001800d00a6192c155875b04261c6c05b801b045200e418e833f000a01d40838fb92106032c099806f021d)) (q (ReplayFast.packedGroup 6 0x4e1400345a19eba38cc60785208a0b102c7ef417589ee152c3a282e10932007c2fd82a5105246ec0ba8149032a0de40fa81d306de14142648fdf0782043c0034505803e022c2a0826905ba14145a5911c8a8317dc04e4505829e0dfc110436f827e000c1b6cff51ff907d62718b8482eb0a7c00f8175063a0b741b681f511dd0db624c84f704260a940ca8ffd050604fa0fac213019e152c24c84f71aca06540fa828384d217dc08782de83eb04fc0018bcd03a60f1c4bf4175829e0a9400f870b1e7206520a6c21305fa0a0a09dc14d0bf60c5c0368715054a0d0c00f857f053e1c2c337866b02761d3c477881102ea14a4298874510521f04170814f0fb2087c1128285012d05d620b857f0e161d3c4768879093e140209dc14d00da0a941a1801f0afe0a7c2fd83170cde19ac1b7813f1a3a23cc47a87a90f622ac438a829f0a5214c43a288290f861e94170814f101625a4191817502760db415d81f486df17ec18b806d054a0d0c00f857f053e1c2c337866b06de2e8c558449f892e06521b7c7150afe0a7c29485310e8a20a43d282e112d20c8c0ba875509ba20f20a6c5fb062e01b438a82a50686007c2bf829f0e1619bc335868b0006198c0a6836f093e141429485310ea61d1441487a511ea0b8426e89690f6204ea24fc87911da45340ca436f8cc6007c34582a50afe0a7c3858323162a1ef4298850510f22244558414d8686007c001868b0bf60c5c03687150e1619bc080814d063a36dc16e414d82021c54152801f0afe0564335875311de23cc47a87e710221ea43d8814d105205b465a414d8afe0a7c0a784dd04922e7c3e187a502f63b14405896906de0b840a681f50e8a127c2948b2a89bb053c15d85a2868717ec18b87110ef60d0c0ac839f18390d0e2fd8317068613740ca434386f20654152804d0a561254387877b0e2216a43b785a1029e169409f854104aa0d0c03645a9854a013429584950e1e1b7436f813f04aa16842a0814e89bb1374347813f114e32222d2c2a5009a14ac3208e4303a5168e32182a88b431dec388866b0e8215c617e806c89ab018c3358571148632f417e89f284cf1b9c14e820d119623245938bd51a0e135404580b326ce099c07a81c5036115c62b886e689bb305402644338c861dec26e843304150d963bd82c0801b17dc106829d11d60d9400644c38986266a2cfc6891631167637385351505165632d80d28aeb190c0694571a1a201322b4c14f0ad21b9a2b5c2a10412306445583948ad3232c0268c151389158634a84b284ef18d412a8277055100362f9800c8abf13dc60b455d8356283c785855d1c1912e627b84df093212e22aec65b164a281a2adc0cb25ad03e62a280f884571e2c115412f893a04ba153c70f054d0df62fa837c89f313e42db455989f215d22abc4f90ae1002627c8008884713e4211442589f2109208ac4f90229149627c85ae800f1494003451d8a3a001a290c521000d043e0878006883f107c00345558ab2001a2a9c55d000d15462b08006820f041c003410d821a001a2a5c55b000d107620e80068a5b157c00345278b4a001a291c5a1000d14662ab80068a2b155400345118aa6001a287c551000d106e20d800680b3016400344998932001a27bc713000d13d638d800689e31c7403a8eb481e3150c07844898bf61222055c7070155036638480d889df1c3437c42dba3120b6a272c70b16b9138638287c681cf3b5407344dd8ef614421a0c4f9068111ae386846a88ff1c1c23f44d786721672115c20d0455134e2fd88ce898738bc11444bb9c4208a225cc793157110c648e81588217042c114441589b638ea097c737025d0ede21883b6854f125420a4279852a2aaa05ac2790169044e08982a6895f1c342ca435185fa0d42250c0c71171126e3738228890b4b7400f437da3160df2034d05300d102fe6b480be88d30abc3e941e38f12078a137c26f18b5031e3c380c688cb084c65844618f1636ba22fc7890ff511663879116831b137c0c644578a562af21e4c8950791052e38c814a889b1dec7944439a32201b2214c83303a5094e129813287fb1d840ac43fb8c1601b21e7d33b003d0d569e4801e8483090414f421182ba40ba0bec17d055106ae3218f0a80373c2c0d582870036190c507401b83560a1c50381ab050e282c1e78a030dce23245ea88d1159a0fc45e6801b000e1a345a8401b842206ac1438a0b079e280c37388c917aa2c84146837f047e398c1f88c4b000e1af400d93c91f022dba108c1ab050e25f20d5c1ab079e27020d5c9c5035627241bf826d129a0ff44e68abb1e160dfc1368b2117aa084426a80b307f50846785837f04da1af4108801b279226f41aa875287fb1b9c73188c901662c845ea826118960c7435e8211175247020d5cf0b06fe06ac48983cf1ce227021fdd1b306c90f76293800687a71b9c1ef88c917aa2a4c7cd868d11ad0f263bd871107910f3e32d8f0a87932cb400c43bb8c9a27021dcc9d104520a1c509400380063e621cfc003128d0e06001892c86ff000c41540d38006034a1bcc00306f103b600180ec86f7000c708437580064e8a1b9c00310010d2e0018e12868b000c6a0433f80061c5a18dc0030c610c5e00183fa8627000c82143098006148a17cc0030bad0b7600183d28593000c3d742c780062c3a162c0031f09) (ReplayFast.packedGroup 6 0x4fc326833c819346fc2458013003e1e7c06485ed03120e2c23840c9a37e0cb4109879f049e0e1c31b80c8849f122c35d8623049d01fe01f832d042601fc16b433d9bd6074a03fc001007e19ac2ee83170026007c0a486c1067a0cb43cf838f05420aa41c98189031e11c403f92cf08f618dc326813f03a62f1c0ca407f80c2084c6af826b05aa002403f44718f3e058c0028691084b04fc32681d307bb2bfc0ca433d8d8200fc33585dd062e0cb41098209040218dc16a81b116e503be19682130f3e0a641788f23072208dc0c48ee505aa13d4071c00900f100fe000866b04aa00fc036833d01de10940718e7b0552013400f86370c9a182c0e988af100a0f742388759029111c6178879f03220abc2f5833107210f76178820f0f3e13d402685110a32011c103819f1c9a3f1474e80ad2142058c89a80590d3a188c1ee40e381de0004036833d09ea109449182290f3e013400f804904aa118407185110a3246fc02382070c6e193c09f868f15a1038e12a814f067a013400f80ef000201b427a8425124608a4024870b007e05643358471063a16ec2ea81490686038a2eac79f009a007c38581910bd6182400285270baa17b424591be8c131df40e981910f3e080485b848b20224e041a5813f1ae206522f5c4870a4617b22eac4f50ba916ee19e804d003e09542388325063a053c077800100da13d4212892304521e7c17082e907c6237c22985bb0322173c00285d5821a149c16c86d30a4116ee3cf85bb000a193c0c48271072116ee100838f0c9e09c2238c00100da03bc212833d09ea248c114846104aa013400f80491ad9118632780d2884b03bc19e806d000219ac18b85150bb903be12a8425067a013400f806d000203bc829822881df053c077829e884b00fc0ac83430cd60004036833d084a08a418b804d05ba007c31b90d5027d109628a8828867b01b419e822920a600021fbc58f03290cf601f8159092a018c1fb801f067a182a024c04900c50fde031806d000210040ca813f0c9a0fae44481d286e7318c0a7427384e60522168d189003e012631b8002807f199431b82d10002199401f866700da04fc14f864f04ee0fac026808d032a1b1424b8373263a029c024856312290fae09f8255003e0b740018ad085a3000401f8651045201d414f814f05a2007c026825518da0652168c0ef04a900fe33280010cd61e7c1f582d1007e010c022848b0ac63fc42f384511f1a12642388424807f0b44335866507d618dc09f866703a60954000803f07ee18643f2864f02920aa44bb819487ef07743f183f6807f18dc09f879f03a6095401f814908d21e140a782a9032a0f7c4448af709323d3a01fc195066e18dc0e9803f01b90b46332866703a60954230800081bb04fc1ef82290b76327a01fc491092e143c264808b007e0b440a7403f81721e7c0e982730446203440a8a9b0fd62b0406e803f063a00740b78b570551118626f814908c206521f5c6650cce00041f5825509be05240ca81d308c318dc09f89770c8d0fae33283cd000219ac33783eb003e159c30a84608acf1e7c103820122fe011c3c8818f0bd511863cf832708c20be400282db072611742ea942287d70f3419b8637027e01d43cf80030c2a322c56688f10c121a342b383ea8d1f0c741c9838f032209c22b3c18f0ace0e4c2f5831d18fd1a363cf82070d7245fc689818f0be119be33283cd0cdb46fc03646658cca0002333c0010c9a199618b8651a0a601b215fcd3d03290ad62e285c30a620afa09dc2f700d9000615a801f000204ec328804d0e1e0eda08ec379010d031636f87890d921b442fa84d7026a06c4062400186f20ad400f804d093e0ad400f8665027604cc0dc82290ce2194402682a5045214bc09f870f032a310c45f88db111e21d443f8dbb07e20004281811d082e02c42de4665856a007c026870f027604cc152829f07c20e7c114852f032a0de424b8c43117e236c43f8dbd1b76140c0a7806d05c2040483b419d846e08ec0ce82b0873f0e7c6f343e18ca20ad400f804d0e1e04ec1dbc2a502b214ac24a813f032a0de41848c6511262c3468c83df07c20eda062c0c504d5197e59d844b12a5197618e87b500d9195e32b813e8cb3056432bc19506f2509a32acffd11de3594329cbcd0c950ad609d8651027e0a9415a88ef1aca04cc32681d319be0652328c13b0c6e04ca180c715084e0c021a8c35100d90ad615a8d1c8c9719340e946478c9e0aa231fc2e105ca35ec1144635927632aa307c5510c1d18c61a882fd250d18ae32a827680df1dec1e4897b00dd189e5908b75106d189624085bc8c1718dc30546218afe256a30bc4130a39174636586c9079a174468946118d82228c0ce90e705321cdc3fe90a1273218dc6ba460f8a5a011a305cc8b027d0d0e2498194827704ec1a1860b054a14ac24a801f0afe1c2c3e7887d0cca1402305c5fb02760d0c00f870b062e19bc152866b032a0de424987cf112623bc305829f1cba396436c874e8c171e542eb4601808e043c0b645f9853e053c3858b7f0bf20d3c3de84dd17f517e6385840f162a1d422eec7951a45175e27b87410e7e14b459d45c18d9a1cfa2dbc289029116be3ca8afa8b5702cc7be8194827717ec18b8159027616a65a985a58e2a01b209dc5fb062e05641a1866b027605d403645a38a3a))) (q (q (ReplayFast.packedGroup 6 0x8e45d9854b264a0ff43428abf0ea108e603a89e90ea2368c714423384aa09b40e4837f01a6082437388cb169e0e5c3ca820b80ea085c4f441c98392094a0fec79f16760c2c17b8bb315b2122c92c920d216a0e920e4c37f039227a41708e5b04a9072617b89d4828f125c3868c910eba41f46a887288277086c145817c82630654146898e81df17cc9198d4d1eb6051a01fc82900d9000601f80ef0cca00040988085003d04c60ca813f0c9a074c2bc81fc808332fc09f400181de19ac000803f0092010409d86650ca208a4338806d026204fc009801f0c9a06540e983df042619143df831d038f13d416b4131832a194409f806d0026007c001813107be192a098c195045201d4098829e82b713d40878520826301b430e8acd1aca23c41198c9103e213d428e852102b204c4087841d1aee051a030c48700c21e4c2e08747089a305c4148e45061a0d4c0ad820b0232188c1c386ba82b71b04243829b04c609940e48623038e33142f685e701d2056a09dc66b000200fc024804101de076411486cb0276007c001870b09220a7c24e805902b214d40ca834900da21542c78c91029e0b8444541d98d96241a09dc6cb0d8a1e1c819813524563b2a077c0ef0275075e11c815b0bda3fb427c41cb861a190c0d1407f80c2121c34886bb03b2190c1054041800201fc28a856502b2010400f8529007e0fdc24a81ca80ff0c5c31b8001009201fc0208317027e007c00181d6849f0a7494041d7845219c400f8453053e075c0ac81f11aca194c0ca41f191c223bc31a41d78a1e19340e98195092e46a2020c00100fe121c0308049007e19ac0268787089a1e4434a8317205a1aec32686370c9e10bc022804103ae051c1f6842308f101fe000866b00fe172c2e481f10aca45fc18b864d03a618dc127862f0f21093e0ca8579003e04fc0fec0031fea34720f8c03f000207f40f8844d027507c6000803f00fe15e40f88159032a124c294801f03961c3c0ac8049053e00fc19e822883e314a40f841fd800201fc2bc8529007e07f40f8c04d0a2a0cd40f8801e83fb04fc0ac8195092615e401f81fd003e000c48781d30c9a072c18b41fd810a00fa03fc00100fe007c3c382d1007d010602280410ab101fe03f824f01de08a403a819502b214a4024829f007e08fc000833d0a220cd40fe8d211b76053c1708f7700da067c18984f51ace08d46d082de83fb00fc024829f00ea08a419e81f10b2e1664470886500da13d446f846507c641fc7e3814e83e31d240368213062613d416f810d000a07f423282e1068a1a140f88002867b124c2c7806d06260cf417383e309ca16d4476433d8b1e215419e8dba8693163c1728d2110aa0cf691188da849f01fc0ac8195092614a401f8001062e113428a801f0b1e072e38787cf10fa140c28081010cc63e4418e806d04261c5416f40ef8ca2000203fc03f0002143c2b283170c9a01fc0ca81d30e1e03bc00f858f0e9e23bc5ec8c810c6e04fa077c78705a101fe34286370006007c915805d8f0e1172024c03f0002017403f81590396159411480ef067a012400f40ef800201fc0ac81cb007e159418b850f00ba065424b833d01de007a108c01f07ba04fa0e5c07f02b20174000879f0842093a03fc05d00021e7c01f807f039608442f684871ad20e44151824e842300040e58191049d072e03f80010f3e00fc0e58515194a1c3c24a8207042206440a48389071e09b414c8f4d029d084600081cb194a081c01f807f0f3e0e241c941cb862e18dc03f805d000200fc33581cb03a604fc294819504220d2434286a9179a229c593837307130cb403643738f3e1a9c1c7814905320dca1a4c79f0966403400f8aff066b144428c804684231e7c24584870bbe35a41c982070d56011c259851915fe007a0e5c64d062d01fe252805d00021e7c335807f090e0d2419a82c50bda0c5c6c182111676072c1c3d37708e611421a4c00100ba01fc01f8561003e06541a4813f00060e1c56c8316870f19340e9890f0a2219b21a4c001090e1a443d5813b8c6e0c5a03fc19500fe124c09d407f82b201b402e80010f3e46fc1798563069201fa19ec79f05a104ee01f805d00021e7c09d82d18ee201b209dc4a5032a017401f8001003e04ec0a783070f663ecc18b822900920b4419ac64d05890b4600f851101df163c077413b803e0654170805d007e000403691bf05ee0c5c114864f00920aa409d814900fe02441448529178504ee245879f017e0644602813f0bda074c487851080bb000401f866b00ba0c5c09d879f0e8e32942e685c90f56081c23b8d6907250176000866b00ba1e7c2eb8195092e0b442bc80ee80bb00fc04282290c9a18dc09f833d003e01240e98001007e0cd410086a700ba01842bc819509f245840ac850f049d0cf60e980010f22007c0ca833d000a2bfc291433d95fe149a127c07f00d903be31b833c81931e7c2438473206e086203fc001007e19ac109832d0bba0c5c1148013003e012403f84f505ae13d4077814f00260cb410991bf0c9e0aa406482df05da122c3cf826504d60e1c1c4838b049e17b2064c14905121b84326813f032a074c00e8aed179901fe33585dd045200fc009801f00920c5c000807f01921b8421240c98c9e03221c5c20103da1aea064d1bf0916004c00f8195092e163c0649381067b) (ReplayFast.packedGroup 6 0x90418b899d148a1ad44f54353868a16f21a8cbb310510d2e01a83498aca0af2097c4f70932168c2d084c080ff4a342df4035a47201fc65a854b0aca14a401f8043006a1afc37888cb119221e4590812f1e5a097618b8a00825f1c540b6917302020c7418b8a5b148a0d1438788b6806b01fc39b854b0aca14a401f80430de2234c3d4812f0756101c01a83450b7d00d62039169006904be03f8565093a04bc0d284c6825f01fc2b28cb504ba073424e854b0a52010c01f86f111a61ea44688acd025e0cf41a285c71da504be0458043007e1bc446987eb0f5208343708e6d0daa1c0c38a812f068a2444769412f943a04bc50543258e6e15b41a48cb484bb01fc2b287370ada32d42a58529007e010c19284bf069201867968ed504ba0d140308c210eed097612e8a5a8693083c6b3819b06e90c96021803f00fe15942a581a5093a131c0508324868b15ec2bf8a44867b29c436b43258dd623245908bd51e5a3b5418b806114b60c664f58bdd14890c2e50f8a3d07e2297203fd23900fd07462bf80e680ff01fc38a81d1007e0c2c35f86cb034a131416383ab127e075e8b489f8825f27dc4d1898702f609e203fc745025e074435f830b00fe075a185c05103a108e620f823883a30c2c18c86cb263a1b346938bb30152207411d81d105610c6660b830a825f2acc097430b807e010c8a58715061613da18bcb43229a28ea189ccf914c5075e0d281d68617280412ec9f71e5a2ce45a1414d8222298a0a1c0a7028500fe01f8565054a0a7c0a68cb5061a1afc0a4817b0e6e04cc2a58529000248e400f857f054a16fc66b889280e3391417e849d0cfe0f34038825d09910af626d82bc83bf2cbc023403f8ca200fa028cc170f2608346938051176602a411d91c703bd00fe2b8803e83af0dec26281cb873a333a01fc351029a083401f867d176602a411d85e1046d05360a69239003d053612a829f064205342a590c7032905362d291cd0d5a00fa030c99312362672021c14d0626018448c81cb00860c2c5d98b70829b0c4c0308115930e0a4c4f641138ada06945974061839615b40308043061608341368ce9014e053435f81d7093a132421f83c111d602240cb80f5038a044c13086c10dbe4d8c1a981150b6214720f6ca15052226e20a1c3c70285075e0e5882d0616073e10680a704da24a20e5c313061608341368e450d7e08dc11a80a9008e066c48c40618aca0c2c106826d0f26018472282370e8e01fe0548bb280c3159460b86cb263a1b040d0855f0f260c2c106826d00860114245867b082a1d1c2e881cb03ae01fc03041cb8f261d1c60b86c1034208340e5806102321a740f6902682331aec0e7811886270c2c189814d00d90c4e14f830b041a09b40a4828f05520c4c18b8e45008e02a411b4317808615c40a48bb306160a7c14782a9062632d46bd806c862b10747d64313861a0732185c0cb04da0c2c189826d01960c2c0364313955a27b2185c2fd20dd0be6373829e84ef09dc53b829e85a3165c16842f380062f3409f428b8322137c18a427582ae4562139cab10b0225a2128c619214608ea0fec54f0f8222120f0c4f70e7e1d0c0f0851d0a422b6c12841d58002074c0998159067e313462e418b845201ac52c411d83aa196c01440d38a6a2efa043c0d30cb6062c0e9811d06f2021c02683cf032a034c3858643027e000c575411d83160dfc13680d304e62a3c0c88087009a24e40fe866d0f3e144492285eb0661021e069837f0412062c139826d010e08a432d811d03222a3c49c8b3b09da07f208ec18b0e1e15d408e813e810f062c06980870157190c09f408783161c241bf80d304e602ac13a83cf0cb606542c7808684eb082432d8643027e047419382f91271098e0fe8938840b1e541bb925906ae1d1c102920c82c711b40b1418b81a6190c0c542538af214720c5c18b04ea15a4101c9cd126235fa003c5211eba001a055c0ab01a6062c13a837f04e60a2c4e8846122f2094a055c37f01a609cc145846104a619ac11480ab04060a94131804d1f7e3a1a131c37f01a609cc1458203079e0a94055822908c2053c03a82530cd6033c0c583590c0a22644508ac3113a2c843d488e309c245dc2788751064a2a12101c0ab06fe034c139828b045201d4136846104121e7c0c8893909ce080c838826307fa0bcc1a5830b06320cc463285350bd50c2e139837f01a61184145906485e7082427390710f3e080c0c8828b20221a0a131c19109be0c5434140ab84da034c139846106fe082432d83ab067e02ac3cf819109ce137c101831520e22d9402340ab81a609cc1bf828b045201d433582a50156098c02642d187b61362055c195079e0dfc069827308c2062c0a782a504a60a2c114866b19ae02aa145c20917661e5414542738316203c139814e8573373c0ca420384060784886428b86160ae2131c6f30329062e069864f031508e6291851c83930bcc17a8ff083170724069837f04da08240c589eb0f120e3c19989d48467041c0a0420b91922c842bf852f096d062e1298255101e09b40e4837f01a6082437388cb0316461c4a589e88317094c12a880f04da07241bf80d30412139c4f086e711a61ea44648b2111962d3c5938529046605bc2df85c50afe11ec0c590ef0415062e1bf8255101e062c29480d304121654214831d070a)) (q (ReplayFast.packedGroup 6 0x271451d8a1902473d2c5cf402d80362ce418b870d06ea1d3437588d30f52076404e802d0d16205c7a585bf12d204843d2411380362ce418b831d0e1a0dd43a686eb11a61ea44648bd5119621e40d28373098e125c6a882750756140c4b4810116f60b64617821303ad027e02b854b00e214a401a801b16720c5c18e870d06ea1d3437588d30f522344566856d0ade1c540458079019e00b411f81cb067a06cc3458f4b0b7e0d3c484402d80362ce418b870d06ea1d3437588d30f520764089809d102e3d2c2df835f024600b204eca0b17be278203ccfb91996380a02bc715006a01c404e829f03a6007c0a78195054a0de41b7870b02ea149424b90f704aa084c13485f700f2131426481a51fbe450430688eb088a35ec04482cd00ae1a4c0d640798e2a09a42fb82130e16072c04f807902922ecc31f83bf1e7105d604e807102661c540cb8bb302e9027603880350036027452285c7013a00d44e9807100361bac4658b910e2a12940cb834b2376109c111808b098a06940678b9e813b00d4038801b0dd623245ea8b2111a22b344658b8d0e2a0274292870d06ea0c5c342831d038a131426481a507563f7c11082cb1af646ec1e08445050e06b610982690dc2240c475826b035a18cc12c42cb875619ac3068269067a17f4185422180e200d400d86eb11922c8418b870d06ea1d344658b8d0c06097a0ecc4f31439071603880350036027438a808b03b202941a582e1038a0eac08981cb050d044e37588c91642232c5c8822102250716045801b0dd6232459083170e1a0dd43a682cb03960712165c6eb11922c8491f811283b3022c038803500361bac4648b21013a0c5c18e8715034a3ee426083ab1b6e075e00d86eb11a61fac4648b21062e1c341ba874d0f522a6c2ad80770a6e13942798f4b0d1604443de8531156102760388715032e2ecc04e84c9000e313c087409d8e2a01c40cb834b05c22ecc01a81d703b2313c04e428780361bac4688acd11962e3495041d983ae022c00d86eb11a22b3446481d903964a2c14381c5838a338491f8930850f49ac3a6861e83b3022c00d81d90dd6232c5c881c5122e08846f441d9a47e25320ebc1a51f72001c2604197820e001c26484c1014a0692038c071089a15940ec84df032e414c036849d03b2159426f81d709810766829803503b219d4485863709ee19440e88a0104c31bac4648b2104bb207c07342419382271457f89cc83b31274829806d03b2075e1d5905303ad07ce48889aa83b300d482985650992022c0e886eb11962e4416541d18aba0a4c22d41cd8be609a20e5c54104d107163c7878d050e338a0b5c2870ab901c603890531ea101c624e816b00e2137c2b288fd19e105ae829806d20a63cb40388a0109be15940b581978cea076475b416b806a12e426f856502d6065c26284cb039607620cbc035010e022c0528bb31a4e0b84671416ba18e27120b4c4991fc21472089cde9224501c62b2879320a601b47968ed5006a021c37588c916422a6c22487530af201c48a689f280e312640f04043800e132201fcd3f099100d691c8043007e00d4722856d0226050c0b481cd0dd623245ea8b21053a083417e807102d60c744fb89f3068a125c87680b304ca1b840e88a691aba289a0b5c8c916420972038c113039a0a746748169006a39142b68143014e01c418782fd09ee12640b584c90a0a001c28e81971b8a204c72a80f504c2071401541cd806a0bf4796803f02d2010c0e683251401073601a8e450ada044c01f80a700e20bf402184f7093205ac26485050a3a15e43758ed525fa23220b4c0351c8a15b408984df165d044e91c8169006a044c17e8356822705a401a81131c8905ae2b6812e82d3073410680351c8a15b418682fd05c200fc0218793182e157c33d848b0d821bac46488d516421ec40b48bd51642280418e89f31ef63a8c2c78c9101660f64073868523fa2abca1c416984820da41b581f302de1aec2f6847709f247a40b581690c59090650a914d140d01de4eb8a0b0dd631cc03b41cda47200d417e8f2d05c200fc0218ed5039a1bac46488d516421ec44fb8241142a475c4ce42419dba2ea44be8faf131d04be24c812f0989073601a82fd1daa3cb472282e1007e010c3c98c170cf6122c12092e51192235459087b106d207cc35d8685154501fe4c38bdd13e500d691c803480c323dc51d4035806a00fc0218061014e1afc27183490c9a01fc2a5849d098e0eac0e69275064b2ce418b41cd863a1ed4796407f80c2163401a406186f632d42a58529006a01fc1a4803f008601840e683770dd61c3446488d30f5240941b940618a9614a401f8043064a01821bdc03500fe452c36584c5081613221bacc910e9e15fc51d435183a227da1a5cbb30e8901fe01a803f00860d2c03f83510a52152c65a81cd06ee0dd437588c9164219040504375807e0d2c1a885290a9601fc65a81cd06ee010c38a86f111962324469887916421ea41ba837286ef296c50a899d13720d145ce4375892e1c3418b858f063a140c0808d9c86e728ec1a28ed286a302a41a58351006a0d5e01f80430dd623245908641140202869e580e680ff00fc972834b1192234c59087a906ae14a42a580a113ee3cb41a2831700fd02861a580a106af234c3f588c9164202a4045835113ee3cb45d9874509ee) (q (ReplayFast.packedGroup 6 0x45a401883f5076900fe0bd8c21007e0a1e0958ea48507326c4f14277852630aa135ccb30f7908ce12e8197046639bc93542338e1616140168a29147a065c4be858b0b1209ac00d894d0dd6232c4648b9116423d8c119875127960c7419088df0ff2084c18087bc846725f400d86eb11aa1ec446987a911962c9c5c6858b0b121d3458a823312d109ae0cb93cb0b0a28f413b86eb04d6232459088c71c0d09de32191aa84d716242c58b1512d21d342c2802d1452065c4be86eb1196234c46a8b8d164e1ea43d8823390b632cc55287bd04660d3c240836b076212d2130c4f7239a2b74307425d832e00b479a9039188d096600d91a68493403c4a284ee84670d3c55285c48443232c81c803a83ff1c5417e874083c31c2c31387bc832f065c32841d9892a34420cbd20f0f26076433a81e10c6e414c110819683c313dc28a873e832f414c0cb41d983fe07840ec802d13e2088624a870d1e3209720ffc02d03b2078438a8c1703fe12543868c46843f12543868a7e843b28f44248c9083ff270c74a8a2902d6219a0feccab147d07d65188a29159e285a0f0d05303b21b9c3c9851511922c84073857900b207820f9cd1d234e28fa0d9d053032e3b540d991a713e5076682989ed03b200b4829864313e2125476a89a3052229fa0ecd0530c86065c2af8f0b0a2a13dc3c9873f0cd626f44fc8ed52172469c4d541d785c6087a0e6c64f04ed072e3859214821b04342938520838b13943de41b382d626f20d6c2fd1ec9051e0a38450832f00b44f841798f7a13942a641758a4e00120b7c599017635ca0adc4f7029701644744147883a00d2038c07112d1041e38a80ef80b20732040c19f151501c67b187a480af0164134403580b2056a016c02d006a0e7c016864d006a007c0e9807100ae04fc00182a506da065201ac02d0c9a00d404080710036051c37588c917aa03bc4fb804d13de27cc1f889fa81df12740a5802d0102051c3888071020e18f40778de6829719d40164147829602060408057141e1b9c4688acd19162852040c02d0c9a00d403880570102006c0ff4081805a193401a80710036015c04081470dd623245ea8b2102de0f2c51383f1148905be37588d30f522324590834514d2288451f870d081e0dd43458f4b00a63d4a0a3c057006a01c400d86e911a22b3419e40818e2a051c0168675006a01c400d854b093235ec8dd83cd0101051e038802d006a015c4e6801b12620eec37888d1159a2f344e240578c6e00b602b806d006a00b4038801b00ae04be02681278dd6048e4658ed51f41041e36e87110ef60b0470082d323410256586819481130d3c15a4057829600b2029c1790a622fc2016c0531402014c036803500e2006c02986eb119600b43868fa0805b00d4038801b0dd6234c3d488c91642014c016854b07e601c4252871d1daa04bc27193cb0e9e27dc34589ed106e261c42d888102f63ef404a4053893a00d4044835500a6234c3d487eb119600b45228c15148a007c0388a5b142a00d44e984a50e3a152c02b8123133a05ec09389eb0426041c18e9125007d049e0bd80b9194600fa044c089032a00b4385812711de412447a87b111e61ea40388379032a0a9401a814f053e129438e854b024605241428bd702f609541098107063a092401f41278e1601c41bc8195054a00d414f87530e9e103c5ef831d05ba000c34587cb04261f7408384971b4e21bc04fc6e11ef602cc05e864304ca033c155408981121c3401a8071003600b41f986eb11962324590831706ea027c3a686eb11a61ea44648bd51642232c5c88127028e281c27282ef06be087a0a3c70d1f9d049e4e28ffd028d044e7ba8a06813f1c347e78a3a811301c401680350036015c37588c91642022404f81130426259408341238e2a138c0fa84c5237602941a541078a961c5401a810723760f1c0fa897e820f152c38a834b020e0b62089c70b00e200d400d86eb11a61ea44648bd51642232c5c8802d07e612943a78d1d0d16044c50389d71cbe25a43e587d5109a0f941118ef9012e049c10f41138a961c54252871d17be20dc42d8881012a109c7de91bb02de05ec1a58233130902260388057013e00d4089878d138a1c545d4874f063a02244984113806a27146f4878d1751027e38a8071207202743a9874f063a29c4044c2130505015e2a58715006a15e4290810706960bfc8dd83c70d6d00b624e802c807f16fc7de81fc805b00b45008057005a01c401a84a500da006c4de86eb1196234c5c887a9103e27bc01f85290112033c09189f681131c347e78372807f00b4038803500ae01b400d86eb11922c8438689bd11962e344fc83750d16207c5c888d30f52098401f808b0c8607cc4fb89ed217208742078ab1025625d202bc02d00da01c4016854b025e069401a801b0dd6232c5c6805709920eac95b4057806a01c400d854b025e13dc25e80a5176602044de402d80ae152c01a802d003e0d5403cc5c7148900b602b856d0ade152c294871500e200d4386802d053e074c0ca82a506f2125c1b790f704aa084c13485f7228201e426381a511d602240808d2f0a0501e638a81cb029201e40bd831d180d00b602b854b0e1a32d417f85290e2a01c401a84a500361bac59c88cb11a60dd418b8b9110f21ea43a6831d013e044c067802d04260b640808503092e) (ReplayFast.packedGroup 6 0x3cc400c801b14fd015e3288019036500f676a8a7e8033006401e805700d900f6018804d00321c3c0ca803d054a00b40ac852b092a095414f83791b4e22fc34f889110fe02ec72c824d0a0100fe5f185fe80331b9c01f805713da00b4018804d007e08fc3a48f31013e00644658b270a5612c446987a900ae086c54089f311a61ea44648bd521da014c54e87da803300c400c803f00ae13444fb409f805a00fc02b89f081031c3c5e240718e1e353a00cc03d00621c443a4802d007e1b7c106805700321dec09a8579239a3cc42948071141a294c5178a3d1842265414e8d7d0ffa41ac13380310e221dec09a8365086648aa038c03109aa33e202bc117006100fe01887110ef6010401e803f13da00c402684950e1e3e244ea4041a39a0bf40ff84a7176500fe01689f1005a00c43bd8711128100f60d0803080730d1c07140318072065c0168159003e0a94018857f092a015c0204031807201b401e8039003e065c01681590062041c32b403d806200e400f803d11de3594305403d8072095400f870b032e0a9414f8be1032900e601c8a01007200f401881970dce2324590863706a100e601f8031032e00e403886eb003606b40f64071807200f401688bb146d00e601e807100ae02045fc852b0afe1c341e5874f141e1a2c257803912d21bac3f08b7b119630bc4a4408180ae00fc01e8031032e282c538808111de2e0c375887b003606b44d74081832e01ce386837480e300f40cb802d145a015c74a8dfc807f00c401f88cb007a00b438780710b6628da038c03d0e1e00c401f88c91642065c02b809f0afe485201fc1cd0dd500f60388a0100e200fc03980a114d229140168f31032e296c50a84f7006219d4040801b13a61bac46588c911a623545c88bd50f521ec47b18583017a00f44b48aa50f4a18a4694403da0da33cc01e40bd8dd623245ea858311962e447b185870c9e26e44b487cb0f722a943d28d29187a0eb40108956810319d40d6882903da14a42a8852d1a66020402340a1948a13dc01881970dc217cc077815b1daa0962038c073007e00c40cb8637017a006c37588c91642039c050821300e1039e5058a071ffa283a038c6eb11922c8438581f30dd6232c4648b21172225349358cab063a055c18080e71476162403840e78e16469a05ec03100e618dc0cb80bd024a25f45fc80e6824b01cc0188637017a1c2c0cb802d014223bc5c186eb05221f3c3278846817b083401f84f7006219d40cb802d035a20a429485510a5a093c02386311232067c3758b0703ce232c464808b063a2c9c5908d0703f901ce01f803100e6285402b8a6913d634ac4648a9b04f62f544688acd148a02f4a17864d144d02f65348c971c9101ce01f8031032e00b402b870b00e625f45038f41242901ce3858073242a23bc5ec8b830dd634ac31589dd237a4e9a039c7f900e649aa04fca0b13c22954039c27b1672326a02bc637006100fe01f802d146e065c01880571d2a1c2c6fc8eaf1459015e01684f70be6015c4f8403f805a28dc3858a05032e28b44ed827b0dd623245908be1145100c6018801f007e04fc0cb802d0cb100fe018802d02b20d0c04f8031003e1c2c099802d02b2065c152829f032a00fc03990f7220621bc476875d1efa1d3c88e868b00da0c743e28213024a1f7c06780bc807f007c3858f19007d027e018819706f101ce00f870b05ba369c621883911da218478a85f8807f197488e40318dce00c401f89d3032e006c0168a1514b605ec51b8a6311963cc446987a9172229144648bd5044645a467c84ad004500fe0bd802d006228dc0cb8a5b142a085401f86bd013e29145318a6911962c9c78a821b11a61ea472c88d50f6223245ea871d0b061ef4039803d11bd0856465802d14c607b48a9865b11fd05ee018809f032e296c50a802d146e298c6e488cb171a29a46598a4511a61ea44648bd50b0e160c3d38969069e217c5528d16829701cc3e19220813f00c40168a3714c637243208a26807f00b40188d6e807314ac24a870d0e9e1d4c257868b06c213bc2df8b7b112622444328879096230bc80740318dce00c43868233032e00b446588c911a62c9c43c8b210f5200fc5028a0b141a00e415384570b7a205c31c403f80621c340cb823311922c843a788cb10f22c9c01684af007e294c517852b092a1a2c12484b0807f00c4119870d11922c843a788cb10f21394345885b007e0a9c12e88d30f52232c593852b08ae189201fc8c9164212bc386874f0d161f143ef8d1d17be1d4c18e8bd5005a28c44f889db0f6a084c4ed809f145100c6373802d046600c401f88c911962c843858d1d221628fa01fd1dd146100c601882f900621e3c0168a051196442c503403189ee08cc0cb817b0e160854370803119ba1bac4ca801b001a052a018c23304ba00c40bd870b042a2324590911d0e9e103c4fc831d0d161ed44b488c913f2084c5ea823f147a00fc7be80cf16dd085612f873913c505ee373825d006208cc46588d30f5239644648b21171a1c2c3a7840f162a09aa01fc8c917aa049401f898e824b1b847be80b304ca190c155403f91a61ea45528b288063097411986e7005a28a40cb8a2f0e16049438e88cb1192234c5c68b9116422f543d4874f1cba2ea44f8868b0f8a0c743ef87b50036270c58a868b0c36085401f8f9b12ea))))) (q (q (q (ReplayFast.packedGroup 6 0x106537803714c500f6109832d038d00c60148f4c805b272c00c89d1011200da014c075003300640148307006200b449186cd0d9219d432691cf194a081c0cf8e4d04a100a600c8031005a00f419b8031005a00f400c89230d9200a43d6402d80ae01e40188057005a305c3668019060e00a428d8d26805b015c018801923be0104034802d052a261a034c057008200a44d1402d8062015c37488cb0abe00b40208eee80af00640188797007a15944b9806d003200c43cb803d0aca25cc4fc8057007a00a400c80310ae6022400c8b530d9600c43cb85650dd2232c5c68b910c0617fc1d5866b09923a443a34057807a006401887970aca25cc4de403d807a1944018403d807a03ba028c331000a06241c8403d8062414c014803d027626f201ecae113e100c6077807f007a0064018830700a22d4c02086cd00d24a641368056807b00f403fc03100f30104036403d8052014401880ef0032010401e83071bce2bf45d983051dee015e4ea89f717da01fa01ec031008200a44d18031008228040288031008203bc02b827f0079015e4ea804180321e5438a8040806300c409a803100da01e400c87950cea015a03cc079006202ac00c40798062007c01880510266000415280ef04aa05640a780290552347c385852b092a15fc59e88bf166621d443f84b10a02140c20b8195012a07ac1f28c2f0fe6213a018c03100321e5433a805700f206e431b89f7024a03ba03cc05101de021c035c02d1bfd00f610f89f08063014400c803116a61c544fc89bd00322d4c38a803d01de03ac500808700320d6438e857f0dd6232c469916917221ea4035403d8032259c5a94031807a0134028808700320d6438e80a10062298c4e98f31146e1ba455a88cb17220412018c02900a2021c00c83590e3a1bac4658b9100f2014405e8031139502f604386eb11921c2c8f38ccd138902860438a53139228b411086e8807b01440438019005a00f40288087017a014404386eb11962e44014801906b21c7410f8079938628bc4d482c3217101ae314810480a30064028820d053201e438a806d00a2083400c829900f21c4436586c900d2439c04588a3060e1e5413080a10cea067c3a385290c2204f4081864d0882112c1d4863707b203141a2806b148a21a451b40c59476295452d8aff1439028600c879500a20984106829900d200b403c87150e221c0c873808b014219040628131063a246c5318a3719fe289a098c0190532228c18387950052041e1c78207034503165298a2d19fe2872050c9f7140201ae6fe806b1d2901e603480190f2a09845dc85af0ffa113c2ab406980320c1c3ca92991df61432028c0190f2a014433a805700da014400c87950cea015c4de805100d200643ca867500ae03bc014813b018a06e431b80a100f10316028863700d200643ca867500ae03bc0148107067207bc6f380c50cbd01a600c879500d104960508a00820f04ec05080bd95c228da050d3e11bf901a633a89f700af3af400c4051814226f405e8029027600641ac871d13f2268c37488cb217201265c882c28053193c00c805100ae041c014808700920654522806901d63b547988a7e8053006432d91df00520492024c1070032196c02880870262125c0ab806901d63b5453f81330092074c572815882af021c2e3801e8263015c028804d241d041e02b865b00a2113451380ef148a125c321905d14d1015e028801900ae041c0988195148a27744e2804d00d203ac76a8de31451041e00c8819020d00f6034803c826304c402b80870b8e03ba098c0510032007c055c06900d9015e028801904120a840988a4500a2006410482a1026202ac52d834500ae3b5424b864314d22c341ef865b144d04c600c87950e220f2419c8e9b09ad02ae02b87ef00a302ac829805113e5049600c8795060e305c59f869911f210440c48bb3241a2402028c0ef01561d240288131110e0492098c0190f2a055a055c05101561d2400c8107010e03bc38681310e2a2d4c0168a7e826327cc3a48051020e021c05580ef0e1a2442083c01904121e5418382ad167e1a6447c892502ba2ecc32d820480a3015c32189fb0d0e015c4f980510156190c32d80ef03ea015c48789ee81df13dc00c879501dd015e00c82a105ee0cb4877405180320a84055820916a6249438186cd0d8213dc32181070cb615cc028805713f5014600c830700a1015e12086870c3e22b4566887511a223c437480570261041e00c8b530c8613dc1508209124a02ac9f0810682af06441318784815704d40ac8133015600640ca80490d0e38dc32d81d2826b16a400c41258e1a15f208bc13302b20cfc9cb41079bfa27da077c5d70cfa2ecc3078c0c81c70cc41c940bd80da028621a8018813f28fc24b8f868113184c0be40578b1e3dec8a78756806328bc4f1839b147900b624a886c803300642fd8031009a00b404f870f00ae18dc1db40718b0229d42df406f8dd6232c026874900e1006602b809f054a04cc0168159053e00c400c8569009a02f41f080e3112201bc043808880df015c04f803100de01b2044c70f027e14ac24a8c270f9a028463288b507661164058808881c7027c018804d005a0e0205ec031009a015c04f82a5005a056429581950c82075205dc64103a5028604982e30e69027e018804d0e1e015c01680310e92) (ReplayFast.packedGroup 6 0x25344e28e61012600cc89b80ef10be34d2092c01917d100de092803702631ba4096c019009a43c405d404f80521ba44648b2111a22b344658e1711aa1ec402791370646145c46c8108809f00a42158093009e0b9c40591971bb104363cf8785051646fa085c0290dd22324590846b0f7a0b9c6f241038af23eda01bc037004203f637488d1159a006453386fb14dd008600c80290042013407e8a610206294c297847c820703f4010856918e227e45a78719035e00ea07ec03700520064010804d1222290a06bc58f1b9901068bc8a628043006402086430041012627a810c8043006401480d70042298497d81031531008609280190216006401080d7009203f49368a59142600a437488c916421d3c20788d30f52232c5c88b8d1fb225d41438ab081fb16e400884a501fa018c01486e91b7e232c5c68b4f027103f601080110a1e190437488cb171a2e440088603075603f426f8acb099503f600c84c281af190c0088049004203f44d8812d003200a4530806314a60d642528dbf0a86151401487c10fb21f0c40586e911a61ea44648b2111a2200c4658b9114a649840fb90e5012e06f406b8b99114a340a096c019005226c453084a50b72143c3cf8641143e1bb446589f9169e018c6df872505c20ba407b8bf7086e388c4ca8191084217ac2e7817481fb03f4092c06318a503f600c86eb11962e4401080fd02150126321804914c6040c00c802914c21ba46df88c90a7214ec3de8a3d01c72f54590849701c609d48a641038032018c53040498092006401b8a6e809300dc00c810b00c60064024802114261ba44658b8d22261ba44648b2111962e440eb81c48093012401040fd86b20b0a024c0630dd2232c1ac8048805b063c01640e396422c5464840218dd2232c5c689cb004217fa05ec79f0546064426f90810bd6030c00240ab84020012049c029015501fe014901480af124c03f4011803200a402b822902b2004416480bd10420132008c093010e015c04280e300ae004404982a502b20d64043823f003204cc00f82290a7e00040018d93175e162c2c48bd081c700640148093010e1b840088057003e09b41148159054a14fc10b806d11c22db45ec85aa817b006402b801104520b240ac829f003200a400f82a504520de407e81948127015c0ac80110125028673f806c8127053c00c802904520a9429f81330002085c470889d10221814014853f044612ac6f640578022024c4e189f100ae049400d4093803200440498a61139605fc050896e8127038c00880570036024c4e1913f0275028600c8a3d14a6463453040938022015c05e80190ad227444e489d30a7e1b9c465802110e1015e04980571385024e014801101261bac4658b4f00d2369c10b84a9166901a600c802900d1024e00c856913a227244e98063124d008600c92b313a10046050813302b200440e98343005233fa008c0a102660564008800100520764026401181420564099801f00220d0c00c80290452056462188610a7a203446d88991b4e1ffc043823f07e6053c01084b10a52024c164822481271df4048c149051201f632d82a880430064114809301221e9430187b71012209425680211a420a5c0fb81ba80230284008813302b2053c00c80290452040c00f813f032a0c242498bdb11de369c621886f10c21d7403e410380520ba42a48093044d02860508103145d049606a813a8207006409640ef8052166448b81531cc5028600c802901420134077840914c103be00880a101de00a40268569020614d463a8495187a018c0928c2714060644082826d010e04ec1048c30824b262c269898e82070064026849514ce025445391fa81df00a405080ef020504160148103a0460132077c0bd0ad102860508a3d005239f2050c0a101c503ae5c680630bfd038e01486e71196369c2498dc9143102ee04a88ca8143028405d80bd8cb604ea05dc02923ce0282055c42b174902864e589d30022273400c802913a227146f786e717b6232c4648b27169e2c845ea8de10eba2e9203cc40100d9004600881950c8200a40008116802300442008075080227e42b48079006d02560148da6802300444e1807900ad01fe014840d0dd500460088079005201fc0318011012a298c51e84931e4a1bac54c88c905d20e0a04ac03700ff00640089353006201e6321813a806300a453f401193a6004437389c51bde006401489d1119623245c68b4f16422f542f48031042e1d744e085290efa2e844df4011802210040368011080227c402684010ad201d44c38535092a30f203ac01913fd015e00c8a3500c628bc85c89a906360b944f880d5140900c600c89cb13a2018c62e402d85ea038a008c019002200b414f8229029e05640a480010052024414288bc805b00640e8802d00ae00c45028a3505ca0c6a018c1d10dd6232c5a7807500c63b3c4c48a07092600c203ac01900520744034c6eb11964d4c6d3403b803200a450682b714c100b600c802903a21bac4648b2111962d3c4e889bf13a6270c4c189c51bde2c242f48ba0802300440a78159032a124c0a480910266342c05d4011805200641ac85b90c82190c82f8089005a212c00886e711962e343b2802900c61b9c46588d30fd623245ea808915320ba42a3803b0f4a26c44ca8a3d143e1fdc04884931c4a060413c40578032)) (q (ReplayFast.packedGroup 6 0x6a403885c7147d01c60388a3b0dde2872038c6e911a61ea44648a9b11962d3c297847f05ee43443d289dd105e01c4194824282e7167c00e8172830b078c1518191030a1e420b1c02d002601b40168013025d04e646591f113ed00b601086370059038e09f81b30002000c89788e311b622d459081391a3a13ec27f402d805a038c010811d8c9a08440e9410d8c9a04340b1802b023908860e4817a8427075c47040e38042038c5228a690c9a1bbc51340e381c6323c4e6411d83121e7c08b828b0a660472071c02d0352072437588cb11a223245a78acd05ee322c51f80e305a5058e3cf84df022e04340c8828b005646fc08e85cf0cf2081c0b180048393063c0ad815d037b2fb4640402d804218dc01641538a1e126475c4049844e2382016c02d0092056409f801f0042000c0ca81478926193411481d281932d3c4598dc3027214a430b4049805a06f40168049138606b44e28def0dd6232c4648b27169e2c845ea82c3054102f668e837103e101260168c8f031e28c451f84930dd6232c4648b4f16422f5411082a0805b0084326802d009206cc00f813f03a60b240ca800107be399c97888e0809300b40a984a50b7201240bd89d3142a0b946dc86e911962d3c897843b22fa2a1a024c02d02a6008432686eb11a22b3405e8049139a27144e09341179902f60c7815d02b608745e640498c9a193c37588d30fd6232c5a7850f093212942dc8eb9191a28844cb89b3141e36f4897843b150e04a44b5402d82a60084016804900d900b6327802c8093054c01080f7005a193417e86ea805b1934015879f0a1e126427a804901920014100802d06622eec05e8eb904e20e541c781c9237e178c2e983cd028d02f627a80c90a1e126405e832d04260bfc1e6897e85ff46fc23240c98a1e12642438523206e14745dd841b01910bf69fa8a00852f0a5c0ca42d387c61ef429c8dc285430adc4b1418d831a232a0fcc637004107be798809482a7008431b815283cb323c51841bd82f61bac4658f311f610636124809482a7054c010813f054a007c0ca80030ca9054e01086eb11a22b340a98a69148a193495d41538dd6232459081a701ee1bac4688acd03524bac37588c92516063437588d1159a322c46987a911922f5459088d1100649ac5108a3f136607e40f781530b8613641fc81bc82e714bc0b98e8683b3322c51041b591922c8429782d3168506a63268020834f063c10f8d1c831b27149a0890481ef193c010c02101ee199409982fd009905063c3845f06721b342b5869512d903de01081b30266053c07b81b5053d04768bf8191051646fc023818d2492050208bc32d03220a2c15181e482070044086850f0932082419682a1071e040c0d3811c8207084c02484f50352001416f8239021d03de010801f032a0084099800103b2045c3cf8011094a00842dc81330366252c47688a70ffe00041ac850f020601b427a86430552312455b889915860b8454a88e31c5603dc21681390d16386412a81d10d5d040e09f82f31a3a040c0e942fd832a076624b889f03b1045e010811705f3013415281b30a5e00046fa849f0099099e164829f029e00046cf912e836b000413341178042044e1bc801f054a04cc0d9806d1e6604cc0d992f3036604cc8bb814f000213c43de8e8709ea03b4170911d02260c746c382548227324c22181b50b12237a014c029022d034e01480d281bb00a4089401980320372105c02904150276014809c857300a415c418b8032062a17bc02908dd0bd6014859c85df00641dc42e98052245a07cc02901f103c601480f081a300a4068407b805201ea0fcc02903f10b8e014863881cb00a407242d980320d02169c029121103b600c80ec859b00641f742178052085a165c01917cd0b0e0148de085830064244400f8032003a15bc0290eb90ad60148b08855700648c942a78052103a14bc0290de50a1e014846284f30064630427580523972135c0290bd1099e014893484c7006425d42618032372a12fc01915cd097600c851284b300a45d0425380323402128c0290855093600c8ed084970064770424980324d4a005c0190015091e00c8ee6848300642bb4233805231d2114c0291ae1089e0148308844b00a412f42238052145a110c0291c15087e00c926c843b006499842158032126a102c019271907fe00c92e883fb006484341f7803249120fac029223d07ce0148b7483df00a489b41eb80522f6a0f3c02916fd076601487cc83af00a43e741d5805239820e8c0291cbd07360148b0c838f00a428041c5805214220ddc019048d06e600c89e88367006411441af8032284a0d6c01913a1068600c899a832f006451a418f8032299a0c0c01914b105ee00c8a6e82bb0064512415b8032290a09ec01914c104e60148668806f00644db4021806e0084014804d122228f201dc01914c23a1c5294021803200a4010803714ba272c530801114c604e409e884900c600ec47188db13f222d45908669043a347420984990a1e13d4129413d803200dc5308a63004204f4424821d11da00a40318b4f1166085c33484fd1b4d055e01486e919c236fc46584fb049504f609c803700420044014850f0f3e298c37488d1159a212494f810319c104e600c803714a629845318021147a4a244824135805219cc2a18dbe806700a42158e171392) (q (ReplayFast.packedGroup 6 0x6e414081a08223298c12388ff022103de07b813c83634cbc31b807518821b9a0d6d07900f628b20d5c037052a06820d4c1af04f606e20cdc291135106264ca82931419061e0d78291006d06164d289af06b626a20a7c2e10dce232c5a7814e82fb00443d984db012a45fc2b18303209639446b484bf07ce3eb20bac6e711922f540bf81871461028e00884690402081c0b5833501461d7c162416b8a4605d20b3c2e902fe163c51441638dce232c4688b8d159a13aa0a9c9b9052a26720a8c077130e0a044ea414f80c6399a0a1c9af04fe2782048c9af052a264a03bc07500ee18dc04840f580221b8447440a380221e7c1578e4d0322080410385eb072200140b3852701ea0b140518b68827723fc771413180221afc6248a1f136247bc4ca404b946e23fc0258a4480fb14d403e412f802245fc0a18046825b45fc04a412384d6096208bc50f012903fe00884df014e0abc0c8822b01fe00bc01541138a760322075c6df01d5040e579801081ef0b640ae40e987be2c140744091825e0242077c8df05a503ae008829d041a33a435f80a70556429424e84c9078a23aa074c5930a0d038e0f18813036103660bf89f081a3232c5a7801a819301c417540c38dd21cb4465852f0741005e0088bb10672031c106878909422f2c024805b093a03a400b40c181820292055c0110f3e083414c87b31df62eec1ea83cd0ac612742648451048a3eb420c86191ad208c41c8838f031202aa060c0110f660a6410684991df6143c5dd83d5079a114418a84c8817f28a45168e95120902960088299041a126477d83d5079a155432682c680f701c403d40978dde057204ac2bd002102464fd8c8f14010226008819b22fe077a043c529042d01ee297862080ef3104374407184360042035cc8b141d01762bc80c88067171c0ad401b9d0e370c29a8a2c80330adc5e84011803200cc00884dd003200440d58032802300cc00c864302fa004430985b7029d004600c80870066006c321879f04da18dc0c880112102190426f828b005603fc06180a50d2600140238487040e40342f8907109cd006e019801900ba006c26e405d8032021c02e8085006618dc089805d80660064321813b0ad2006401980870c8604ec4e481ad02fa0a5404483590dc226f44e980bf23c623ac2fb83e90c6e00444e586e7093a232c1058b8d083e018c56f85fc8067006404380330ad2004c02e816b00d9017602e80330ad200640438141030a05f409d85b680bb017400c80870066004c2b4864f027601b202ec033009a006402e801b05de01ec4708195092e075a02ec019010e00cc009806d0066006404383390f12004c2b4826d051a04ec1048f3f05c207dc12080490342396c4ca404984121e240f181bf0c4616c2019c01900d6053c024814905120aa4327803300d6053c00c804902920a1414f879f05120aa40ca813f003e021c02e81d315fe040c21c405d829e024400c404980d6007c0a781b30066017414f82c900e201dc0ac800100923b3a03bc0e302a501c6035814f0032017415d82a9032a007c0d981330cb6074c93182f280bb01ac0ca801904da021c019807100ba01dc015809502b2124c09f81d3003e000c11440958f3e064484084df0516030c07f8005014a121c2368bbb043101de326807180661e7c0358019010e004408b806c80d7080c01980190276193c00c828d027605ac02e899518660a344a581a080bb1e7c1048019010e24e43c281911ad2121c327801109be11b42f89071259d00ce0198195054a04fc00f81b300ba074c0018aa880bb19340198195054a04fc00f805d06de074a02ec19502660a9400f80190cb6003c62888588067006402e89cd00d6274c01989cb0c9e0222035c9c513923c444e98019010e08fc067806b00422702035c9d3006619344e54033835a1b9c46588d11192234c5c18acd16421ea401940619476295450e8a710ee5017600c813b0c9e006409d80870cb61b9c465805d14c6091c628405d8dce234456688cb051a08fc01680eb253d00b610f815b031e0574010c0ef07a5006601081b30032099a010c1f9005a04c4016804d00d600b402680210c9a0174327807080bb0174010864d005a00642b4807700c20234362864f012a08cc2948eb8812b283c50389d707a2280a030c021005a00642b4804d276e193403040778042193401680190ad2013400993b700c31bac86d88cb11922d3c5ea82f713f627bc4f983e307be2c14750859111bd017600c802d0ad2013401086eb119604b4091805d0182033c03b82330a5e018202ec6eb11962d3c026812301b20bdc060867100ba05443e087d91722025c04a826f110501f62978a2c80bb03444eb4019805a058c02e819504aa0be403c804d092e432c40d80f702920064352807d03a503de09f804d01ee0faa086c637031d01760108637005a013402e806a81ef06443c4848d09d21df46c1901f20e2169c3c8834d0de90176016804d0042193407b805d00e31ba44658c151432263c8f789aa80bb01c4010802d021a27ec26f849d1c62407c1458567064e06443c4834d0726418402387bb05b601742e48eb880e300b4026802100e2056c0c084970af606a40c7863b17da0b320d4c02d009a056c24b8021024f073432682ca80e300b402680711cfe049a038c02d009a15a40b183590e92) (ReplayFast.packedGroup 6 0x1c00780cf000a0fcc0118a631372121450a81ed14b6232c46888d3026a2e345a7887910061ea4012800b0a5e29141a28353092e014c0e384550161009652d813504f228dc1298db903ea23343db885d03d1008e003802f004a003c53b80cf0dd2232c46488d3169e2c845ea87a9064a01cc3a6809d01ba3a1c297820b092e008a012c04b0c82003c0bf80248097004414e8005041e3e7a01ec0711b8604ac0fd90bb05d500be002800b00b100b60c289aa804b1b9c46588c9164223445668b4f140a28bc0cd8a2d14620a9c09a804b0125002e00884f5014e126427190af098e154c2aa83bd0c01001e0028007001605ec012865b0dce23245ea8011041e00bc0cb84950c86056c2c78204804b0044005817b001e06bc00382b3019e00140c0802516fa0c7412e83211d8e00b2012c025001700440038005041e002c017865b007a01460bf8a36807b0044002820f005e190c0ba400b8022001c1598005041e002c52d852f050e05fc1709067146d002e01e800700a201dc00882b3001e001410790670806149417080050dce0a1c464852f00162c842c7809c80a300f400781bb000e190c04d817f00a228da04dc011000a190c24e8ce90d7e0b8483f81df03ae1b9c143866b11a214bc08c8acd0d0a1b5a003c011001e00141078007035e04f40bd809b0b7200bc0cb865b02ba092c37388cb11922e345908cb3049203349d28178813705ec00781af019e060437388c916422a6c153809b035209740dc910903ce29f204dc02502f6033c11f864300590096008800f004a0634373408f80ea31245068a1f147a09d424990d704b101d62ff8a2e800f0044002820f000e00bc32d86e711962e34321813b00c6058a003c65b000e01d403b81108107034437540778dce232c4648b8d169e2a6c06c82170c0e3bc203ac01105660014107814f20cd001e002800700b31b9c4658b4f042e252c92f40518dce232c4648b2111a22b345a78a05145e285c5168a3122ee3f8c1538ba500972c5c07c4007802213d4053849d0d7e41fc2aa84c9000e0f04087403d8022003c01283f3036e190401e800f0dce232c0f786e71196232459088d1159a2d3c5c180e7042e151c0fe81ff20e607c201eca05146e28bc5168a2914621b9c2c2804f1196232446982e91c2e2c843d4836106460b8c2e1400f802200140ed8011009605ec002941f032e003c157820f05e208dc04586610c9a18dc01e818b0e5607340e4404b8022003c15780052502083c178823701360f0c0458661283e0d6433b864d0c6e00f402581910f3e1cac24585cf00a2106422881750a52291451b8d911a65012e37388cb1706038a01ec011001e0014178820f0cc20abc94082370c6e011411a808f09ea016436a803d028901264688acd03b2289a01ec01105e200f200cc1db0021003e0088005283e0d6402480750236003c0bd8037039a09fc395824902b6087c10a82e911922c845ea81f30031003e008800500ea046c024941f05e2003c015804b0e5639340fc817f0145003e0088071000a01d4024941f06b2020c39586e711962e345a7800f042e031c0ef407580220014a0f865b00ea04f403b86e680eb004400282f10cb6507c1578a8f00ea012e37380eb119501260088005283e012409e804b00ee1bc2025c011000a507c0cb811b02f60d64041823f0c821cac124815b043e063c0f58d73074e0ba2024c011000a012408d941f055e0bc4069802b0dd2232c4648b27164203ac0c8879f1c9a0e4418e80a3009605fc8a68a2881d72d3c5c6835901b1038e0bf81ad146d0366038813b042e390492f822d02560ebc17540d380220014a0f835901061cac03886e911962e345a78063042e436c063d25f03f603ca024c011000a507c15782f10cb62a3c03a80490dd604f403bc8cb171a0b0203ac01104120bc45a483330f124ea2024c00501aa1bac4658b4f171a04ec0318217124e497c34d85fc800b01dc0028115036201dc00280750092013406c8186809301dc002807514ee01240d8863701d501d6327804980ee00140248075033606c4007818705ea013203ac01100ee012400281ce809301dc03a8005035206c402680d9002201d403b80050352018c02480a7093a137c8f684c5098e1a0429483ab05c233b4470889d26de17f42d6404980ee00140d48049036102664708b8301a610c203ac01100ea0834017865b125501d632d81b1009a01d437388cb164e4bbc07b4075802206c435f82e109aa077c67c813c800b00440d88077000a01d477b80c701c606c4002807700ea3bdc136801110a21e2409b809881c700440d8800500ee01d477b80c700ee001403a81b10356024409c804c80eb01dc00283fb002200140d8895500ea214431b80e280eb01d407f81b101b2013207fc011000a06c4081808301fe00140d8810300ee01340a181398a5e1b9c068c8cb169e085a002c65b000a193c495406581a21b9a002c011000a019411e815080cb00140a880750362018c0fb8049809a04e43734005836200142508010802f0b840ef4005802206c45d888eb0022083403286df1c9e001432d83390f12050400b864f0092078c34a876f07ae1b243658eea8337066c50241cf839e29da100c9a9052a26320fcd0dd135107de28f801083bf210437341d78022111c22282c6839b00dc13f81b8837f)))) (q (q (ReplayFast.packedGroup 6 0x151c06440bd8096386204bc0bd009a025c0318007000a004c06592e50e5a232c46485390a762e345ea85ff132a297451e8593160a4c2a05ec09700c602f400392e5119623245c68b210bfe29740868a62817b018c002802b019a02f409686e719f223442858a62817b1b9c67c88c914ba298c59092611a39025e0028019000e001424e805900c6016c04b80eb01fa1b9c4648bd5017a33e44ca8a63147a035c4f140fd800a13d42aa841d0a3a15e43738cf91192297412d8a62817b00140258063065a022408a84f50f3e1b9c4658b8d169e02f2044c00500b200f404c80fd0096001c196840505da047c0e1838f071a39d42f280888223001c53192890312055a086c283141902f62ff803a812f0364088404f8526013a040c22300cd00862aa8553017a0104023401781e60034054849d059e09a2007c05909ea126436a4007801e00140038013002e193c53b8021010210040c7815b0c9a025a040c021002e0434003804d0042056c24b81810af6049c00b40238c9a0572010c0070e920014010801b1e62004c00780170c9e008a010c0170c6e005c0078005000e004c3278a770dd6013401090d1147d008600b864d000a193c0078007002629dc37588c917aa0134097802114760f4450e4021800e01340028013001e005c3278a770dd6234c3d488d1159a232c43c8b4f0e3214bc743847f1b760b8404d81010102281c41d8020825f276421e89e080e301c40a54011833a0042006c00d0021036e06d8010824735d4008411b899a004208cc15f0021045634c80108223119c008410b9cda0042081cee5002103fe728801081fb2f2400840fb9a72004207bc245002103ce35f801081d73eb400840e7a12e0042071c8c500210376038876880b7016c00840d9a1f20042069cc99002103464618010819f05b400840cd88060042063c2c70021030ea0f8010817f4c7400840bd9ace0042058d1fd002102a69018010814f41fc00840a3a0de004204ecf230021026e23a801081333bec00840959cf60042049cd9d0021023e14c8010810f02a40084083814e004203bc22f0021019611d801080c308dc0084059841e004202bc2fb0021012e17880108083067c008403d855a0042015c29b0021009615980108043187c3448272802f001400380130e92003c00b801b1e6200840d48030804729dc0184021800e001400b801b009a1b9c0bf88cb129628ba00dc011011a1b143c38719041e029c98e91ed118645cc64c908f0ece2d9a00bc005000e004c026800f002e06a40194017800e018c00780050026013400d801714ee030a00bc011000a083c00b83108037018c04c801a800f001c31b80070c9e003c010818701f90086003863700460084513800f000e193c0f686e914d22dac5224021800e18dc01080070c9e003c0128a770dd223444648acd1642072c2c79000804b004401280210046001c2678174804b008401180070c9e003c0158a770dd20094464402b802200141be824f0cee05d435f82e102be14a41434021800e18dc01180070c9e0084039800f0dce232c4648bd5164223445668b4f0b7201ac0158e07268650cc0fa8291007a00b651f802d09260ada01ec05712bd00ae37388cb11a22b345a788c9064600b48e48291005500b65908a3f024628c2015c3230dce232c4688acd169e00ac0fa80571432257ca10859f0b3500ae50b8a291d262f32010c00f0dce232401080259642039c0e5928b06421fe2010c01100460014003864f001e08fc12784270cee0084015802d05221b9c4648b2111a22b345c180bf00c20d6c012402b8022093c1be86bf0aaa057a010c00f019e281c4be8a030042283a011c64d000d002e0c181b8800f008c005800f000e061c034400b8022003c0118007030e1ba44648bd5164205ec053800b005600f426f80730082004414e80fb01663dec0ad403d8046003c00381870dd22324590817b0302012c12e910902b5002e0078023000e061c37488c9164205ec002800b007a0164020c25d229a056a01ec00f0046001c0c386e911922c840bd8641034d008e003800f0082019453b86e911962e34011813b0046001c032803c80470044007800700ca29dc37488cb169e008c043849d263901ce008850f09324c72032c0070082003c02586e711962e34028c13b0dce232c4648bd516422d3c5c68063011d0106003800f0082014453b806500e628dc29a808280e7003c53b808314ee14d412689db14521ba41908fca80cb001c0078051004629dc37488cb169e021c04a40518082008c00380050c820164028800f00ca05fc373828702ce28145178a3111962344464832305ce2b34590809280cb14d412685390336042c5184059802233a435f81dd05f604ba01ec00f14ee1bac46588c9169e2e3403190db00c62c840078a7700ea00f450689e3147a05bc091403d9536003c53b8059007a2c844ee826b04ea096202cc03d13ad0106002800b001e190402080538dce232c5a782170dce232c5c688c9164223445668b8300c601d42a3848f005f283405e8a5c804b02f451f4023804600940318064804b008c003800f0dce232c5a7804b14ee085c2978a5b001e14bc50589e106420c92011c0590022001427a80070046003c24c86e7119623245c68b4f1642012c04382c707563f7c031851d0af23b8c2ff82248047) (ReplayFast.packedGroup 6 0x26e45228a1515f200c43268a2707be120c28340318dd223445668af908fe00c400e83df01ca120c03340318062161c19580808063234c3d48b8303aa340a010c00b0c9e005437488c91642234456680070c9a00840188c8f136628fc5108275003a00cc3458597284100ce37488d30fd6234440188cb169e1f1446f87d9038200cc11180dd07c60d9c86d403386ba0d8c6dd80e102520372018c997131e337c4c5402f808a01040734021991e283a00ac6e90042129401586e9000a0084252817f09ea009c46488cb169e2c9c6468a3f13ca0054161826b02de019a015cf310175009e002804b000e0cec07f40218016001404a83590dd223245ea88d117ea02f40138021005600bc326803100de29a2018c8c917aa234456680071916027c2c78a3e805f23245ea8b8300f60c62015c00500160d6404a80bd00421ba40138b830156193402780c500560122010c49901820514007811b01ee0084264402b803a1ba446987eb0f52234456688cb169e2e0c03d80e502e629a2013c8d1159a001ca23899c8017001c017800b032e00140138013037e0412013c02f027a002c0cb80070342009c0d78cdd11962e34659803100561ef2018c031005e05ec01381af000e06841498b1511be50842cb815a8057001c015802f006e00cc00581970342009c0d78cdd11a61fac1498f83003a19040ae4031805e001c0d08027035e33744648b2102f609d40ad402b806600bc0bd8027035e002c0cb8007034233744648b21027a232c5c68cb311aa1ec446987eb052606dc01581e7223a00c446f88070f7a05dc084403182e2055483d8070804f00bc01980070016065c01384950c8606ac0184027805e001c005800509ea009c0df8068806700bc0bd818f043a00bc54b8214804f001402580ae8017001c01781a1004e06bc1498033001500ae18e80a904b9009e0058027005e001c0d080051cfe190c0bd803700be06e469b88c917aa00f2005c027005e0014026817b007606bc37388c911a62a6c3d4802b006e01442878043001501460268007000a0604130825f043e16fc29480428057001c01781a1004e056c01d86e711922a6c0d7804d02f600140158b01037100ee01780070342009c0ad8643035600dc37488d30fd623245ea8b21000a13d404b81b901720d64026817b03a200ec2dc864102ba098c00e82d101be237c09087f500fd00ee017815b000e068437488c917aa2a6c10f8054804f00bc00381a10076009c0d782930065009e01d802f000e00140138013037e00ca013c03b005e001c0d0817b043a014401381b9024a22b443a803d81ae056a013c007031e05ec01e81ab004e023c0be8220807b1e7c002804b000e016401e80d9022a026424e8415065a05740df81bd02b501460178dfd030100ee017818f000e0684026817b043a00ec13b81ae807700bc026817b043a063c003803b035630aa01dc005009600bc026817b043a126427a800700b200f402d80610aaa03ac20e851d011215e40df9420805f0144026802f000e00142008e7f00c6004c01d92e4819b13d404d40af9c32001204bc0050096001c370808f1811017e3708007000a014e025808f065a20fc5b6403b91962d3c4a5803a8057126427a802b008609a40718555014d014602f86e711962e3402980510c8200ba02fc06300a6001c05789190dd21cb446588c9171a2d3c733812b00be14e406487bd012e3124531405f80c6014c00380af12321ba44658b4f1cce0b843968529005e001402c804305620184045805f022e001402c802f00c6014c00380af12321ba44658b4f1cce0b84396852900860ac4030808b11a61fac4a5855a8087126427a80f5021617dc0878042815f190c01740979642139203ac53b05ce36e2029c05300c6077c37388cb169e085c0958b8d06b2033403a4053800a012c1ac802f00c6190c02986410dce077c4658b8d169e04c410b812b015e14a400284f50932017c04584c91fbe040c28e832f02d5017e00386e711962e342ff899500be26c2029c06306b21b9c0ef88cb169e085c09580af005e001c37388cb169e085c29488c916422e3400284f50932014c18e8641034a031c0b483ab0af2496a029c00509ea040a017c05300c600bc003800500263bdc37488cb169e399c17088d30fd622cc026872d0a7614e402c809706b20ac43d28cf900c2265452e89e30116116405a8968812f018c0178007000a014c0098ef70dd2232c5a78e67009a025c39640af8a720322029c05300c602bc67c8110815f014c1ac80630dce077c4658b4f042e025e29c811280a7018c0178007015e025c48c86e90e5a077c46888c911a604ac5668bd50fd6014c51b8a69133a05347988a450a8e12b458587a5094625a2029c097015e014a05ec0070402079451b40af800a13d4031802f000e126404b89190dd2232c4648b8d164217fc0318a5d14c64a2402ec05d1a39025e00284f5005e001c1ac80bd1dee1ba44688acd015e1ba44658b8d00c61cb40ef81fb02560322037c0071372267452280e9144d013e4dc807b135d00be04b802f009e001c0028013019601ba027c019000900be03180d5012e06dc37388cb11a223245c18b4f159a2c8410b804f0a8e0c4c67c802e809f001c4c68a05146e28bc0278a3081ab025c002835901aa018c37381df11962d3c10b8549019b)) (q (ReplayFast.packedGroup 5 0x3600280070016004c152801f053e04cc001849909ea018c0ca800d04aa3394324400d801a03d200ac005000e127400a8073017e000429482b8802b001c00280250026007c001800b002e028c16e82e106f219941cc4013800a030c0364003800a000c0ca8013000e001402681590a6a125c00082131b86001a009c005000601340ca8497027e00ac0a4801904aa02e403680130046000c046871900b21e1c00a848d09b62e1c05391830f22064c2f783471a0a0b7a015c0050006008c00d806c804f00141bc82a516520522011c007000a000c000804d00430a5c1524019800a02140014015800600640054013a276074a001c005000604740094003800a0054009813f000600140ca814702b100560028007001613d40ca8013003e04fc24c8003000219340e98bcd114e2b34478805c80070014001801e80270014003813f0266366c00f401181da1514064400b800a01b2003c1b3000b001c0028015009a002c36e8011034200840d782930dd223245ea80130372056c5ee808d0301002e008815b001600143278011031e005400981b9006e001c0d08977004500460108007000a005400980cb004e1c64026800b00b21ba446588d311aa2c9c5a787eb0f6200ac008808b015a1cec049898d140a276c84780750062114c077402b800e00540108027000a004c06586e911962d3c00582e1014e015c0158787091619340b08db5207900ae00a804d00fa0a1a013c021000a0054009800b0056029c33b80270ac602343618118804f001c06580268057001400580150026001c38c804d00b20044043802b0072026a015c71900b20b5a013c00b000a0b840538db9079a1934294849d018d00860028019002b008400a817b163a049200ac00b000e005401680270c7a3bdc0158918804f00b400a800b004e002c003864f1231009e1368007000a0164025809500c23bdc04e802721421b049cc8122805b005400580070c9e054c77b8919163e08fc0558091014a06d4373402b800a012c00386e1011e027407f825716d9005600a80218c6e002a00ac6e9002a0084252802b0dd2232c25288c917aa2c845a7802f005a1ba44648b2111962d3c0fa88d1159a32ac128832311be25a41f188530e5900c6003800500b205c418f80b506d60b840458010805f2344566806a80431ba44688acd004228c46458a368043005437488c915362344566800b000e00143278021056200bc01a8031133a26e435289ea8063051437488c91642002c00281cb0af200c42c7917f006500d651f895f27f500ce00785f5006900c6647926a804308fc010800b0c9e005437488d1159a2fd40038a69133a) (q (ReplayFast.packedGroup 4 0x9e003831d25e64532012c58f0826105c1d483d907fe3a82011c005000204cc0e28cd710f90086003805900ee0b3c132894b016621bc7bd401981d6006200dc005000e002c00180010266005400f800f032a005c2c7801100b2042c2fb80db003214a48bf85db0bb2364c06980d11bad0066002849d026613248c083ab008a17f40d18ac300ca238c17080ec802f02c45de80a8802b1904001400f800e0014009800b001a05240998003001e095406582dd032a02e44a58e2c8027001c00280110016007c006814902661e7c00981950b1e125c00a82551a62252c43740158096000c321808f065a041c07d40138022002c24c850f0096033427a8059021e08e405b4011800a007c0068149054a004c12a8011053e2f5c0ca4011800a00340a4801304aa000c32182a904fa06541bc8199000a001c152801f00c60d640999177002238a2009c005000e0a94005801f001a04cc0018013053e06541bc80f9001e14bc24b802701e20784447400f8dc213d400780430bee15542a9810f019e011a009c0030dc2014c006c005000e003402680010016006c010400d800a004c14f8133003e0054154800d00e6002c00b8255032a3b247e44017800a001c26f808301e60b840538563099600041d59282801b001400382a5001a14bc0998f33042d) (ReplayFast.packedGroup 3 0xc31b8005000e00040ca801500c600a2000c0030c6e0014000800300f2001c0028009001a002c14f8255000201340a482a50a5e0afa005c005000202840014009800a0214000c0050026000412a800f053e007c006814907460652000c005000e04cc00080090a5231e2004c005000e000c24e8001026600540e9801f0026003c0ca800d002e0aa40a4801d053e0a3c00484c9075617f444c8b21007e4a0c1ae914c80130014099801f0016004c0078195002a074c001800d002e0aa424e801b00b200440008019004e09a40a4801d053e125c15a858f0dc216e4043802105aa0404682800902ca008c01284bd2385))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458062 : (runProg 6 (evenMask 217) (s2458062,get4 s2458062 0) p2458062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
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
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h53 h58 h59 h64 h107 h116 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458062 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 Z1198 120),(R Z4089 u29 29),(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R (R Z1824 u44 44) u52 52),(R (R (R Z2564 u18 18) u49 49) u52 52)⟩,⟨⟨(R u65 Z408 65),Z3742,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1385,(R Z2034 u56 56),Z2797⟩,⟨⟨Z580,Z3908,Z580,Z580⟩,Z1517,Z2297,(R Z3101 u122 122)⟩,⟨⟨Z763,Z4015,Z763,Z763⟩,Z1621,Z2386,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3578,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4107,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R (R Z1901 u69 69) u117 117),(R (R (R (R Z2618 u19 19) u49 49) u52 52) u59 59)⟩,⟨⟨Z457,Z3782,Z457,Z457⟩,Z1406,(R u121 Z2109 121),(R u120 Z2888 120)⟩,⟨⟨(R u6 Z644 6),Z3944,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1541,Z2325,Z3178⟩,⟨⟨(R Z892 u81 81),Z4033,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u65 Z1679 65),Z2410,Z3313⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3632,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1328,(R Z4129 u107 107),Z1328,Z1328⟩,(R u70 Z1940 70),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨Z503,Z3839,Z503,Z503⟩,Z1422,(R Z2164 u122 122),(R u121 Z2935 121)⟩,⟨⟨Z682,Z3979,Z682,Z682⟩,Z1572,Z2342,(R Z3206 u122 122)⟩,⟨⟨(R (R Z977 u18 18) u52 52),Z4051,(R (R Z977 u18 18) u52 52),(R (R Z977 u18 18) u52 52)⟩,Z1724,(R Z2459 u64 64),Z3376⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3707,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1369,Z4151,Z1369,Z1369⟩,(R u7 Z1976 7),(R u53 Z2702 53)⟩,⟨⟨(R Z553 u44 44),Z3876,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1481,Z2263,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z723 71),(R Z3995 u107 107),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1593,Z2365,Z3245⟩,⟨⟨(R u70 Z1103 70),Z4069,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,Z2477,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1207 120),Z4093,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1838,(R u116 Z2570 116)⟩,⟨⟨Z417,Z3754,Z417,Z417⟩,Z1389,Z2048,(R u53 Z2818 53)⟩,⟨⟨Z618,Z3916,Z618,Z618⟩,Z1522,Z2302,(R u57 Z3111 57)⟩,⟨⟨Z775,Z4019,Z775,Z775⟩,Z1625,Z2390,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z189,Z3602,Z189,Z189⟩,⟨Z1296,(R Z4113 u107 107),Z1296,Z1296⟩,(R u6 Z1909 6),(R u116 Z2623 116)⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,Z1410,Z2124,(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u6 Z651 6),(R Z3952 u29 29),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1558 u23 23) u29 29),Z2329,(R Z3182 u64 64)⟩,⟨⟨Z929,Z4037,Z929,Z929⟩,Z1687,Z2418,Z3331⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3642,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1347 u19 19) u59 59),Z4133,(R (R Z1347 u19 19) u59 59),(R (R Z1347 u19 19) u59 59)⟩,(R u70 Z1947 70),(R u116 Z2683 116)⟩,⟨⟨(R Z524 u107 107),Z3858,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1427,(R Z2168 u122 122),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z694 7),Z3983,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1578,Z2348,Z3211⟩,⟨⟨(R u116 Z984 116),Z4055,(R u116 Z984 116),(R u116 Z984 116)⟩,Z1731,Z2463,Z3384⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3713,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1373,Z4157,Z1373,Z1373⟩,(R u71 Z1991 71),(R u53 (R Z2721 u49 49) 53)⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,Z1500,Z2267,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3999,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1609 u64 64),Z2369,Z3256⟩,⟨⟨(R u71 Z1146 71),Z4075,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,Z2483,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3566,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u121 Z1252 121),Z4099,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1847,(R u116 Z2579 116)⟩,⟨⟨Z437,Z3759,Z437,Z437⟩,Z1393,Z2064,(R u120 Z2838 120)⟩,⟨⟨(R Z627 u69 69),Z3924,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1528,Z2306,(R u121 Z3132 121)⟩,⟨⟨Z784,Z4023,Z784,Z784⟩,Z1636,Z2395,Z3303⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3609,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1312,Z4117,Z1312,Z1312⟩,(R u6 Z1918 6),(R u116 Z2630 116)⟩,⟨⟨Z473,Z3801,Z473,Z473⟩,Z1414,(R (R Z2140 u44 44) u58 58),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R u70 Z667 70),(R Z3960 u107 107),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1563,Z2333,Z3192⟩,⟨⟨(R Z947 u81 81),Z4041,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1707,(R Z2430 u107 107),Z3339⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3652,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1354,Z4139,Z1354,Z1354⟩,Z1952,(R u116 Z2687 116)⟩,⟨⟨Z528,Z3862,Z528,Z528⟩,Z1460,Z2188,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z701 7),(R Z3987 u29 29),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1583,Z2356,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u116 Z992 116),Z4061,(R u116 Z992 116),(R u116 Z992 116)⟩,Z1742,Z2467,Z3390⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3719,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1377,(R u71 Z1999 71),(R u53 Z2761 53)⟩,⟨⟨Z566,Z3884,Z566,Z566⟩,Z1508,(R Z2271 u107 107),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z745,Z4003,Z745,Z745⟩,(R Z1613 u64 64),Z2377,Z3260⟩,⟨⟨(R Z1158 u85 85),(R Z4079 u29 29),(R Z1158 u85 85),(R Z1158 u85 85)⟩,(R Z1798 u107 107),Z2487,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3572,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1263 u81 81),(R Z4103 u107 107),(R Z1263 u81 81),(R Z1263 u81 81)⟩,Z1879,(R Z2592 u122 122)⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z3775,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1402,(R u121 Z2096 121),Z2849⟩,⟨⟨(R u6 Z635 6),Z3936,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1532,Z2317,(R u121 Z3144 121)⟩,⟨⟨Z791,Z4029,Z791,Z791⟩,(R u65 Z1670 65),Z2401,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3615,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1319 u122 122),(R Z4123 u107 107),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1924 6),(R u116 Z2675 116)⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,Z1418,Z2154,(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨(R u70 Z674 70),Z3968,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1567,Z2337,Z3199⟩,⟨⟨(R (R (R Z973 u18 18) u19 19) u52 52),Z4047,(R (R (R Z973 u18 18) u19 19) u52 52),(R (R (R Z973 u18 18) u19 19) u52 52)⟩,(R (R Z1718 u2 2) u33 33),Z2435,Z3353⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3658,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1362,Z4145,Z1362,Z1362⟩,(R u7 Z1967 7),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨(R Z549 u44 44),Z3868,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1477,(R (R Z2195 u44 44) u59 59),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z714 71),Z3991,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1587,Z2360,Z3240⟩,⟨⟨(R u70 Z1097 70),Z4065,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,Z2472,Z3417⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3733,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1381,Z2005,(R u120 Z2792 120)⟩,⟨⟨Z576,Z3901,Z576,Z576⟩,Z1512,Z2276,(R u116 Z3095 116)⟩,⟨⟨Z755,Z4011,Z755,Z755⟩,Z1617,Z2382,Z3291⟩,⟨⟨Z1190,(R Z4083 u29 29),Z1190,Z1190⟩,Z1806,(R (R Z2537 u81 81) u117 117),Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1200,Z4090,Z1200,Z1200⟩,(R (R Z1825 u44 44) u52 52),(R (R (R (R Z2565 u18 18) u49 49) u52 52) u58 58)⟩,⟨⟨(R u65 Z409 65),Z3743,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1386,(R Z2035 u56 56),(R Z2804 u117 117)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z3910,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1518,Z2299,Z3105⟩,⟨⟨Z768,Z4016,Z768,Z768⟩,Z1622,Z2387,Z3296⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3579,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z4110,(R (R (R Z1293 u18 18) u25 25) u58 58),(R (R (R Z1293 u18 18) u25 25) u58 58)⟩,(R (R Z1903 u69 69) u117 117),(R (R (R Z2619 u19 19) u52 52) u59 59)⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,Z1407,(R Z2112 u107 107),(R u120 Z2889 120)⟩,⟨⟨(R u6 Z647 6),Z3946,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1544,Z2326,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z894 u81 81),(R Z4034 u29 29),(R Z894 u81 81),(R Z894 u81 81)⟩,(R u65 Z1682 65),Z2411,Z3318⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3633,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),(R Z4130 u107 107),(R (R (R Z1344 u19 19) u25 25) u59 59),(R (R (R Z1344 u19 19) u25 25) u59 59)⟩,(R u70 Z1941 70),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨Z506,Z3840,Z506,Z506⟩,Z1423,Z2165,(R u121 Z2936 121)⟩,⟨⟨Z686,Z3980,Z686,Z686⟩,Z1573,Z2343,(R Z3207 u122 122)⟩,⟨⟨Z978,Z4052,Z978,Z978⟩,Z1725,(R (R Z2460 u44 44) u64 64),Z3378⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3708,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1370,Z4152,Z1370,Z1370⟩,(R u7 Z1977 7),(R u53 Z2703 53)⟩,⟨⟨Z554,Z3877,Z554,Z554⟩,Z1493,Z2264,(R Z3050 u107 107)⟩,⟨⟨(R u71 Z726 71),(R Z3996 u107 107),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1595,Z2366,Z3246⟩,⟨⟨(R Z1105 u85 85),Z4070,(R Z1105 u85 85),(R Z1105 u85 85)⟩,(R (R Z1768 u3 3) u33 33),Z2479,Z3432⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3550,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1210,Z4094,Z1210,Z1210⟩,(R u116 Z1839 116),(R u116 Z2571 116)⟩,⟨⟨Z421,Z3756,Z421,Z421⟩,Z1390,(R u120 Z2051 120),(R u53 Z2820 53)⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,Z1523,Z2303,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z777,Z4020,Z777,Z777⟩,Z1627,Z2392,Z3300⟩⟩,⟨⟨⟨Z190,Z3603,Z190,Z190⟩,⟨Z1301,Z4114,Z1301,Z1301⟩,(R u6 Z1912 6),(R u116 Z2624 116)⟩,⟨⟨Z468,Z3789,Z468,Z468⟩,Z1411,Z2126,(R u120 Z2895 120)⟩,⟨⟨(R u6 Z653 6),Z3954,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1560 u23 23) u29 29),Z2330,(R Z3183 u58 58)⟩,⟨⟨Z933,(R Z4038 u107 107),Z933,Z933⟩,Z1693,Z2422,Z3333⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3644,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1349,Z4134,Z1349,Z1349⟩,(R u70 Z1949 70),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨(R Z525 u107 107),Z3859,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1455,(R Z2169 u122 122),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z695 7),Z3984,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1579,Z2351,Z3227⟩,⟨⟨(R u116 Z986 116),Z4056,(R u116 Z986 116),(R u116 Z986 116)⟩,Z1733,Z2464,Z3385⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3715,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1374,Z4165,Z1374,Z1374⟩,(R u71 Z1993 71),Z2753⟩,⟨⟨Z562,Z3881,Z562,Z562⟩,(R (R Z1502 u22 22) u29 29),Z2268,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4000,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1610 u64 64),Z2371,Z3257⟩,⟨⟨(R u71 Z1153 71),Z4076,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1794 u107 107),Z2484,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3568,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u121 Z1255 121),Z4100,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1852,(R u116 Z2580 116)⟩,⟨⟨Z440,Z3760,Z440,Z440⟩,Z1394,(R u57 Z2067 57),(R u120 Z2839 120)⟩,⟨⟨(R Z628 u69 69),Z3926,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1529,Z2309,(R u121 Z3137 121)⟩,⟨⟨Z786,Z4024,Z786,Z786⟩,Z1637,Z2396,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3610,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,⟨Z1316,Z4120,Z1316,Z1316⟩,(R u6 Z1920 6),Z2636⟩,⟨⟨Z474,Z3803,Z474,Z474⟩,Z1415,(R (R Z2141 u44 44) u58 58),(R u120 Z2901 120)⟩,⟨⟨(R u70 Z668 70),Z3962,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1564,Z2334,Z3193⟩,⟨⟨(R Z948 u81 81),Z4042,(R Z948 u81 81),(R Z948 u81 81)⟩,Z1710,(R Z2431 u107 107),Z3341⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3653,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1355,Z4140,Z1355,Z1355⟩,Z1958,(R u116 Z2688 116)⟩,⟨⟨Z529,Z3863,Z529,Z529⟩,Z1466,(R (R Z2191 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z703 7),(R Z3988 u29 29),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1584,Z2357,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u116 Z993 116),Z4062,(R u116 Z993 116),(R u116 Z993 116)⟩,Z1743,Z2468,Z3412⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3721,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1378,(R u71 Z2000 71),Z2770⟩,⟨⟨Z569,Z3885,Z569,Z569⟩,Z1509,(R Z2272 u107 107),(R u116 Z3083 116)⟩,⟨⟨Z746,Z4004,Z746,Z746⟩,Z1614,Z2379,Z3261⟩,⟨⟨Z1163,(R (R Z4080 u29 29) u107 107),Z1163,Z1163⟩,Z1799,(R u121 Z2516 121),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3574,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1269,Z4104,Z1269,Z1269⟩,Z1880,Z2594⟩,⟨⟨Z450,Z3776,Z450,Z450⟩,Z1403,(R u121 Z2098 121),Z2850⟩,⟨⟨(R u6 Z638 6),Z3938,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1533,Z2320,(R u121 Z3150 121)⟩,⟨⟨Z882,Z4030,Z882,Z882⟩,(R u65 Z1673 65),Z2404,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3616,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1320 u122 122),(R Z4124 u107 107),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1925 6),(R u116 Z2676 116)⟩,⟨⟨Z493,Z3833,Z493,Z493⟩,Z1419,Z2156,(R u120 Z2909 120)⟩,⟨⟨(R u70 Z676 70),Z3974,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1569,Z2339,Z3200⟩,⟨⟨(R (R (R Z974 u18 18) u19 19) u52 52),Z4048,(R (R (R Z974 u18 18) u19 19) u52 52),(R (R (R Z974 u18 18) u19 19) u52 52)⟩,Z1720,Z2437,Z3372⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3689,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1365,Z4146,Z1365,Z1365⟩,(R u7 Z1968 7),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨(R Z550 u44 44),Z3873,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1478 u85 85),Z2260,(R u121 Z3029 121)⟩,⟨⟨(R u71 Z717 71),Z3992,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1588,Z2361,Z3242⟩,⟨⟨(R u70 Z1099 70),Z4066,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,Z2473,Z3424⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3735,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1382,Z2011,(R u120 Z2793 120)⟩,⟨⟨Z577,Z3902,Z577,Z577⟩,Z1513,Z2278,(R u116 Z3096 116)⟩,⟨⟨Z758,Z4012,Z758,Z758⟩,Z1618,Z2383,(R u120 Z3292 120)⟩,⟨⟨Z1191,(R Z4084 u29 29),Z1191,Z1191⟩,Z1812,Z2541,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3515,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u120 Z1202 120),Z4091,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u116 Z1828 116),(R (R (R Z2566 u18 18) u49 49) u58 58)⟩,⟨⟨(R u65 Z411 65),Z3746,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1387,(R u120 Z2040 120),Z2806⟩,⟨⟨Z613,(R Z3912 u29 29),Z613,Z613⟩,Z1519,Z2300,(R u57 Z3106 57)⟩,⟨⟨Z771,Z4017,Z771,Z771⟩,Z1623,Z2388,Z3297⟩⟩,⟨⟨⟨Z187,Z3582,Z187,Z187⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),Z4111,(R (R (R Z1294 u18 18) u25 25) u58 58),(R (R (R Z1294 u18 18) u25 25) u58 58)⟩,(R (R Z1904 u69 69) u117 117),(R (R (R Z2620 u19 19) u49 49) u59 59)⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,Z1408,Z2117,(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨(R u6 Z648 6),Z3948,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1553,Z2327,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z895 u81 81),Z4035,(R Z895 u81 81),(R Z895 u81 81)⟩,(R u65 Z1684 65),Z2412,Z3320⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3635,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4131 u107 107),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1944 70),(R u116 Z2681 116)⟩,⟨⟨Z512,Z3841,Z512,Z512⟩,Z1425,(R Z2166 u122 122),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z688 7),Z3981,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1575,Z2345,(R Z3209 u122 122)⟩,⟨⟨Z980,(R Z4053 u107 107),Z980,Z980⟩,Z1727,(R (R Z2461 u44 44) u64 64),Z3380⟩⟩,⟨⟨⟨Z315,Z3710,Z315,Z315⟩,⟨Z1371,Z4155,Z1371,Z1371⟩,(R u7 Z1978 7),(R u53 (R u21 Z2710 21) 53)⟩,⟨⟨Z557,Z3878,Z557,Z557⟩,Z1494,Z2265,Z3052⟩,⟨⟨(R u71 Z727 71),Z3997,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1599,Z2367,Z3247⟩,⟨⟨(R u71 Z1142 71),Z4071,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1769 u3 3) u33 33),Z2480,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3563,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u121 Z1246 121),Z4095,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u116 Z1841 116),Z2573⟩,⟨⟨Z433,Z3757,Z433,Z433⟩,Z1391,(R u120 Z2054 120),Z2823⟩,⟨⟨Z622,(R Z3920 u107 107),Z622,Z622⟩,Z1525,Z2304,(R u57 Z3117 57)⟩,⟨⟨Z778,Z4021,Z778,Z778⟩,Z1634,Z2393,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3606,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1306,Z4115,Z1306,Z1306⟩,(R u6 Z1914 6),(R u116 Z2627 116)⟩,⟨⟨Z469,Z3791,Z469,Z469⟩,Z1412,Z2135,(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨(R u70 Z661 70),Z3956,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1561,Z2331,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z942,Z4039,Z942,Z942⟩,Z1704,Z2424,Z3335⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3645,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1350,Z4137,Z1350,Z1350⟩,(R u70 Z1950 70),(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨(R Z526 u107 107),Z3860,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1457,Z2183,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z697 7),Z3985,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1581,Z2353,Z3231⟩,⟨⟨(R u116 Z987 116),Z4057,(R u116 Z987 116),(R u116 Z987 116)⟩,Z1736,Z2465,Z3386⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3716,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1375,Z4166,Z1375,Z1375⟩,(R u71 Z1994 71),(R u53 Z2758 53)⟩,⟨⟨Z563,Z3882,Z563,Z563⟩,(R (R Z1505 u22 22) u29 29),Z2269,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z735,Z4001,Z735,Z735⟩,(R Z1611 u64 64),Z2372,Z3258⟩,⟨⟨(R u71 Z1155 71),(R Z4077 u29 29),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1796 u107 107),Z2485,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3569,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1258 121),Z4101,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u53 Z1860 53),(R u116 Z2583 116)⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3762,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1395,(R u57 Z2070 57),(R u120 Z2840 120)⟩,⟨⟨(R Z630 u69 69),Z3928,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1530,Z2311,(R u121 Z3138 121)⟩,⟨⟨Z787,Z4025,Z787,Z787⟩,Z1638,Z2398,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3611,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1317 u122 122),Z4121,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1921 6),Z2646⟩,⟨⟨Z480,Z3806,Z480,Z480⟩,Z1416,(R (R Z2143 u44 44) u58 58),(R u120 (R u116 Z2902 116) 120)⟩,⟨⟨(R u70 Z670 70),Z3964,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1565,Z2335,Z3194⟩,⟨⟨(R Z950 u81 81),Z4045,(R Z950 u81 81),(R Z950 u81 81)⟩,(R (R Z1715 u2 2) u33 33),(R Z2433 u107 107),Z3351⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3654,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1357,Z4141,Z1357,Z1357⟩,(R u7 Z1962 7),(R u116 Z2689 116)⟩,⟨⟨Z532,Z3864,Z532,Z532⟩,(R Z1475 u85 85),(R (R Z2193 u44 44) u59 59),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3989,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1585,Z2358,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z998,(R Z4063 u29 29),Z998,Z998⟩,Z1744,Z2470,Z3413⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3722,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1379,(R u71 Z2002 71),(R u120 Z2790 120)⟩,⟨⟨Z574,Z3886,Z574,Z574⟩,Z1510,(R Z2273 u107 107),(R u116 Z3086 116)⟩,⟨⟨Z749,Z4009,Z749,Z749⟩,Z1615,Z2380,Z3262⟩,⟨⟨(R (R (R Z1186 u22 22) u23 23) u56 56),(R Z4081 u29 29),(R (R (R Z1186 u22 22) u23 23) u56 56),(R (R (R Z1186 u22 22) u23 23) u56 56)⟩,Z1800,(R u121 Z2522 121),Z3469⟩⟩⟩,⟨⟨⟨⟨Z161,Z3575,Z161,Z161⟩,⟨(R (R Z1290 u18 18) u25 25),Z4105,(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,Z1883,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z451,Z3778,Z451,Z451⟩,Z1404,(R u121 Z2100 121),(R Z2858 u117 117)⟩,⟨⟨(R u6 Z641 6),Z3941,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1534,Z2323,Z3158⟩,⟨⟨Z886,Z4031,Z886,Z886⟩,(R u65 Z1675 65),Z2406,Z3309⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3619,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1321 u122 122),(R Z4125 u107 107),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1935 70),(R u116 Z2677 116)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3835,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1420,Z2158,(R u57 Z2924 57)⟩,⟨⟨(R u70 Z677 70),Z3976,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1570,Z2340,Z3204⟩,⟨⟨(R (R (R Z975 u18 18) u19 19) u52 52),(R Z4049 u29 29),(R (R (R Z975 u18 18) u19 19) u52 52),(R (R (R Z975 u18 18) u19 19) u52 52)⟩,Z1721,(R (R Z2456 u44 44) u64 64),Z3373⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3690,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1367,Z4147,Z1367,Z1367⟩,(R u7 Z1971 7),(R u116 Z2693 116)⟩,⟨⟨(R Z551 u44 44),Z3874,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1479 u85 85),Z2261,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z720 71),Z3993,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1589,Z2362,Z3243⟩,⟨⟨(R u70 Z1100 70),(R Z4067 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,Z2474,Z3425⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3737,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1383,Z2016,(R u120 Z2794 120)⟩,⟨⟨Z578,Z3904,Z578,Z578⟩,Z1514,Z2281,Z3097⟩,⟨⟨Z760,Z4013,Z760,Z760⟩,Z1619,Z2384,Z3293⟩,⟨⟨(R u120 Z1193 120),(R Z4087 u29 29),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R (R Z1820 u44 44) u52 52),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u120 Z1204 120),(R Z4092 u107 107),(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u116 Z1837 116),(R u116 Z2568 116)⟩,⟨⟨(R u65 Z412 65),Z3749,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1388,(R u120 Z2045 120),(R u53 Z2817 53)⟩,⟨⟨Z616,Z3914,Z616,Z616⟩,Z1520,Z2301,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z772,(R Z4018 u29 29),Z772,Z772⟩,Z1624,Z2389,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z188,Z3598,Z188,Z188⟩,⟨(R (R Z1295 u18 18) u58 58),Z4112,(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,Z1905,(R u116 Z2621 116)⟩,⟨⟨Z463,Z3786,Z463,Z463⟩,Z1409,Z2122,(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R u6 Z650 6),Z3950,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1555 u23 23) u29 29),Z2328,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z896 u81 81),Z4036,(R Z896 u81 81),(R Z896 u81 81)⟩,(R u65 Z1685 65),Z2416,Z3328⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3641,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),Z4132,(R (R (R Z1346 u19 19) u25 25) u59 59),(R (R (R Z1346 u19 19) u25 25) u59 59)⟩,(R u70 Z1946 70),(R u116 Z2682 116)⟩,⟨⟨(R Z522 u107 107),Z3854,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1426,(R Z2167 u122 122),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z691 7),Z3982,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1576,Z2346,(R Z3210 u122 122)⟩,⟨⟨(R u116 Z981 116),Z4054,(R u116 Z981 116),(R u116 Z981 116)⟩,Z1730,Z2462,Z3382⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3712,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1372,Z4156,Z1372,Z1372⟩,(R u71 Z1988 71),(R u53 (R u21 Z2715 21) 53)⟩,⟨⟨Z558,Z3879,Z558,Z558⟩,Z1497,Z2266,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3998,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1601,Z2368,Z3255⟩,⟨⟨(R u71 Z1144 71),Z4074,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,Z2482,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3564,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u121 Z1249 121),Z4096,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u116 Z1842 116),Z2577⟩,⟨⟨Z434,Z3758,Z434,Z434⟩,Z1392,Z2059,(R u120 Z2837 120)⟩,⟨⟨Z625,Z3922,Z625,Z625⟩,Z1526,Z2305,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z781,(R Z4022 u107 107),Z781,Z781⟩,Z1635,Z2394,Z3302⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3608,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1307,Z4116,Z1307,Z1307⟩,(R u6 Z1915 6),(R u116 Z2629 116)⟩,⟨⟨Z472,Z3792,Z472,Z472⟩,Z1413,(R (R Z2138 u44 44) u58 58),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R u70 Z664 70),Z3958,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1562,Z2332,Z3186⟩,⟨⟨(R Z945 u81 81),Z4040,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1705,(R Z2429 u107 107),Z3337⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3651,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,⟨Z1353,Z4138,Z1353,Z1353⟩,(R u70 Z1951 70),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨Z527,Z3861,Z527,Z527⟩,Z1458,Z2185,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z700 7),Z3986,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1582,Z2354,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u116 Z990 116),Z4060,(R u116 Z990 116),(R u116 Z990 116)⟩,Z1741,Z2466,Z3388⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3718,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1376,Z4167,Z1376,Z1376⟩,(R u71 Z1997 71),(R u53 Z2759 53)⟩,⟨⟨Z565,Z3883,Z565,Z565⟩,(R (R Z1506 u22 22) u29 29),(R Z2270 u107 107),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z739,Z4002,Z739,Z739⟩,(R Z1612 u64 64),Z2374,Z3259⟩,⟨⟨(R u71 Z1156 71),(R Z4078 u29 29),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1797 u107 107),Z2486,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3570,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1261 121),Z4102,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u53 Z1866 53),Z2586⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3763,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1400,(R u57 Z2076 57),(R u120 Z2841 120)⟩,⟨⟨Z633,Z3934,Z633,Z633⟩,Z1531,Z2315,(R u121 Z3143 121)⟩,⟨⟨Z789,Z4026,Z789,Z789⟩,Z1639,Z2399,Z3306⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3613,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1318 u122 122),Z4122,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1923 6),(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,Z1417,Z2144,(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨(R u70 Z673 70),Z3966,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1566,Z2336,Z3198⟩,⟨⟨Z951,Z4046,Z951,Z951⟩,(R (R Z1716 u2 2) u33 33),(R Z2434 u107 107),Z3352⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3656,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1360,Z4144,Z1360,Z1360⟩,(R u7 Z1965 7),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨Z538,Z3866,Z538,Z538⟩,(R Z1476 u85 85),(R (R Z2194 u44 44) u59 59),(R u121 Z3026 121)⟩,⟨⟨(R u7 Z706 7),Z3990,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1586,Z2359,(R Z3237 u59 59)⟩,⟨⟨(R u70 Z1095 70),Z4064,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1745,Z2471,Z3415⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3724,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1380,(R u71 Z2004 71),(R u120 Z2791 120)⟩,⟨⟨Z575,Z3898,Z575,Z575⟩,Z1511,(R Z2274 u107 107),(R u116 Z3087 116)⟩,⟨⟨Z751,Z4010,Z751,Z751⟩,Z1616,Z2381,Z3263⟩,⟨⟨(R (R (R Z1187 u22 22) u23 23) u56 56),(R Z4082 u29 29),(R (R (R Z1187 u22 22) u23 23) u56 56),(R (R (R Z1187 u22 22) u23 23) u56 56)⟩,Z1803,(R u121 Z2528 121),Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3577,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z4106,(R (R (R Z1291 u18 18) u25 25) u58 58),(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,Z1889,(R (R (R (R Z2616 u19 19) u49 49) u52 52) u59 59)⟩,⟨⟨Z454,Z3780,Z454,Z454⟩,Z1405,(R u121 Z2107 121),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R u6 Z642 6),Z3942,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1540,Z2324,Z3167⟩,⟨⟨Z889,Z4032,Z889,Z889⟩,(R u65 Z1676 65),Z2408,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3620,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1322,(R Z4126 u107 107),Z1322,Z1322⟩,(R u70 Z1938 70),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨(R (R Z496 u3 3) u9 9),Z3837,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,Z1421,Z2161,(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3978,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1571,Z2341,(R Z3205 u122 122)⟩,⟨⟨(R (R Z976 u19 19) u52 52),Z4050,(R (R Z976 u19 19) u52 52),(R (R Z976 u19 19) u52 52)⟩,Z1722,(R (R Z2458 u44 44) u64 64),Z3375⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3696,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1368,Z4150,Z1368,Z1368⟩,(R u7 Z1974 7),(R u116 Z2697 116)⟩,⟨⟨(R Z552 u44 44),Z3875,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1480 u85 85),Z2262,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z721 71),Z3994,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1590,Z2363,Z3244⟩,⟨⟨(R u70 Z1102 70),Z4068,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,Z2476,Z3427⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3739,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1384,Z2022,Z2796⟩,⟨⟨Z579,Z3906,Z579,Z579⟩,Z1516,Z2287,(R u116 Z3098 116)⟩,⟨⟨Z761,Z4014,Z761,Z761⟩,Z1620,Z2385,Z3294⟩,⟨⟨(R u120 Z1196 120),(R Z4088 u29 29),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R Z1823 u44 44) u52 52),(R (R (R (R Z2563 u18 18) u49 49) u52 52) u58 58),Z3509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458062 ok2458062)
