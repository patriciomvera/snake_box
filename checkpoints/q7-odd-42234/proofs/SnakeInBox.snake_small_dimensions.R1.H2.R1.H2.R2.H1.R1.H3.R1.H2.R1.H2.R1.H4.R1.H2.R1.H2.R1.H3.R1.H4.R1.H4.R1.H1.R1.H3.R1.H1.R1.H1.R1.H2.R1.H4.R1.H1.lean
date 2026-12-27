import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 14227767303) (lf 56628540137507) (lf 56628540137507)) (lf 96716463925156082222497824) (lf 6510321697)) (node (node (lf 1302673) (lf 3522861) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 123156577386536) (lf 11879686315) (lf 11879686315)) (lf 1053955576194228418) (lf 66527500755045)) (node (node (lf 10805764245) (lf 3178841) (lf 10805764245) (lf 10805764245)) (node (lf 101716973625493) (lf 14630469704) (lf 101716973625493) (lf 101716973625493)) (lf 51132995624981) (lf 139104127590605)) (node (node (lf 12819112095) (lf 3506557) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 68725718605853) (lf 2089195))) (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (node (lf 8486322024707362447494) (lf 16643981319) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1613893) (lf 7181475939)) (node (node (lf 1319057) (lf 3522871) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 125356405981236) (lf 4228243499) (lf 4228243499)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 10404224882845128286226) (lf 3260771) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579116744491030) (lf 136353669906516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 52232641470487) (lf 132507192090855)) (node (node (lf 15100813469) (lf 11275378728) (lf 15100813469) (lf 15100813469)) (lf 68723570810909) (lf 139103322218709) (lf 17249050845))) (node (node (node (lf 1122439) (lf 3211543) (lf 1122439) (lf 1122439)) (node (lf 128104447402121) (lf 589841) (lf 128104447402121) (lf 128104447402121)) (lf 1026937276495052932) (lf 13134568226422340206628)) (node (node (lf 1220629) (lf 3440961) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (lf 14027448519) (lf 61030076801067)) (node (node (lf 4093878299) (lf 3391851) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136297) (lf 16107913306) (lf 66524279136297) (lf 66524279136297)) (lf 8120868937) (lf 132507192107217)) (node (node (lf 93469629776035) (lf 14630821978) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244535) (lf 69825498701903) (lf 17249067199))) (node (node (node (lf 1286277) (lf 3162407) (lf 1286277) (lf 1286277)) (node (lf 837765199746654370) (lf 1966097) (lf 837765199746654370) (lf 837765199746654370)) (lf 1035941177349128326) (lf 61029808136231)) (node (node (lf 1237015) (lf 3342667) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 138550948364346) (lf 3691405347) (lf 3691405347)) (lf 1080978823360118928) (lf 13429720636300764741676)) (node (node (lf 14832345237) (lf 3539315) (lf 14832345237) (lf 14832345237)) (node (lf 16711622825) (lf 139653278580836) (lf 16711622825) (lf 16711622825)) (lf 12765561280206010400794) (lf 811059)) (node (node (lf 125906229436579) (lf 17046741118) (lf 125906229436579) (lf 125906229436579)) (lf 96111964126363120197550110) (lf 140202833862815) (lf 70926620958785)))) (node (node (node (node (lf 286739) (lf 3326211) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 14630469639) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96718788228421268019740704) (lf 123710025212065)) (node (node (lf 1433735) (lf 3260721) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 16107503656) (lf 12685025453) (lf 12685025453)) (lf 5436448843) (lf 66527500754985)) (node (node (lf 12416458901) (lf 3440987) (lf 12416458901) (lf 12416458901)) (node (lf 101167217803412) (lf 15704342600) (lf 101167217803412) (lf 101167217803412)) (lf 5704818709) (lf 9298240007368015970476)) (node (node (lf 14966579355) (lf 3408255) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 68725718556749) (lf 1925307))) (node (node (node (lf 172037) (lf 3162383) (lf 172037) (lf 172037)) (node (lf 57727649128485) (lf 17046683655) (lf 57727649128485) (lf 57727649128485)) (lf 55530505183301) (lf 6913024067)) (node (node (lf 1543675923) (lf 3391803) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 136351522422836) (lf 7449600047) (lf 7449600047)) (lf 1695823) (lf 1117024664621465828)) (node (node (lf 102814874558611) (lf 3391845) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (lf 14899929238) (lf 140203907735783)) (node (node (lf 2885984291) (lf 12214902838) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 139103053717709) (lf 16980353213))) (node (node (node (lf 9740205138888510980100) (lf 3195163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8560118009301034123428) (lf 14362001425) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 130307766132933)) (node (node (lf 10182836931262867980292) (lf 3457347) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11215841098488869093392) (lf 139650191573046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14966972619) (lf 13355938164705535475754)) (node (node (lf 6241394717) (lf 3195245) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023593) (lf 125359358771296) (lf 66524816023593) (lf 66524816023593)) (lf 52233044189267) (lf 141303419347177)) (node (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211759) (lf 69825364451359) (lf 17114587327))) (node (node (node (lf 1679517) (lf 3326247) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 16912449553) (lf 1417261) (lf 1417261)) (lf 7047028807) (lf 13208364209916567142438)) (node (node (lf 10256777031044682629126) (lf 3178833) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 92484965266054652776169490) (lf 14362001472) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5704933443) (lf 139104396091627)) (node (node (lf 2214846491) (lf 3424633) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399003) (lf 138553901154406) (lf 34638710399003) (lf 34638710399003)) (lf 14967070875) (lf 70926621024313)) (node (node (lf 125906229502117) (lf 11274616839) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833775) (lf 140202699579599) (lf 141304358969569)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 15301640199) (lf 127005338443943) (lf 127005338443943)) (lf 5570601027) (lf 141302345474209)) (node (node (lf 1695919) (lf 3391797) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 100067638165556) (lf 15906349229) (lf 15906349229)) (lf 6241755205) (lf 57731139051561)) (node (node (lf 101165137297544) (lf 3277149) (lf 101165137297544) (lf 101165137297544)) (node (lf 31339772698647) (lf 17046683720) (lf 31339772698647) (lf 31339772698647)) (lf 14765695124) (lf 61030076833871)) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 123709890978005) (lf 70926889492541))) (node (node (node (lf 1220741) (lf 3293455) (lf 1220741) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 12080021521) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 97926681079912863791333380) (lf 106993846205060452603936802)) (node (node (lf 1812127763) (lf 3178813) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 12214337590) (lf 16040468655) (lf 16040468655)) (lf 5302214727) (lf 1117024664621449384)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096552431766) (lf 16107880534) (lf 855785096552431766) (lf 855785096552431766)) (lf 6510272597) (lf 140203907735727)) (node (node (lf 3422871587) (lf 1089600) (lf 3422871587) (lf 3422871587)) (lf 139100905971885) (lf 9298154428528259072156) (lf 70927023726655))) (node (node (node (lf 630801) (lf 3211553) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 15033171985) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 129757943210148)) (node (node (lf 14295408787) (lf 3227973) (lf 14295408787) (lf 14295408787)) (node (lf 132503030833321) (lf 117660227125306) (lf 132503030833321) (lf 132503030833321)) (lf 16040845519) (lf 1941613)) (node (node (lf 10805813403) (lf 3309935) (lf 10805813403) (lf 10805813403)) (node (lf 12416639157) (lf 136354475212896) (lf 12416639157) (lf 12416639157)) (lf 51133398278171) (lf 141303419314353)) (node (node (lf 55528894341157) (lf 15704563818) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956063) (lf 123710025195735) (lf 70927023841377))) (node (node (node (lf 385041) (lf 3457321) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 98967321215016) (lf 7315234859) (lf 7315234859)) (lf 99135754491495030974873608) (lf 128108608413863)) (node (node (lf 12282224791) (lf 3375445) (lf 12282224791) (lf 12282224791)) (node (lf 33538930286629) (lf 15435874368) (lf 33538930286629) (lf 33538930286629)) (lf 5839151123) (lf 130307900350637)) (node (node (lf 2080595991) (lf 3539321) (lf 2080595991) (lf 2080595991)) (node (lf 11584834534455804051482) (lf 138554169589866) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 53332555817045) (lf 140754200363192)) (node (node (lf 8412526040113757855876) (lf 12214255623) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1144019321196298398) (lf 9371954918370892693662) (lf 141304224686305)))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 15704342535) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 9445746397716005126304)) (node (node (lf 270353) (lf 3359031) (lf 270353) (lf 270353)) (node (lf 3288719399) (lf 116560312827956) (lf 3288719399) (lf 3288719399)) (lf 14027432139) (lf 128108608659625)) (node (node (lf 50029725442067) (lf 3342687) (lf 50029725442067) (lf 50029725442067)) (node (lf 11437260579666835947558) (lf 125358553464916) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1761367) (lf 69826438291535)) (node (node (lf 10625612834976808796176) (lf 1187845) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723839311925) (lf 121510733455565) (lf 1711438235534327868))) (node (node (node (lf 73735) (lf 3227925) (lf 73735) (lf 73735)) (node (lf 101716705222823) (lf 12482723857) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 59930162520101)) (node (node (lf 10134659219) (lf 3309887) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 119858981978166) (lf 12819226791) (lf 12819226791)) (lf 7449731143) (lf 61030211084331)) (node (node (lf 981886983952629915) (lf 3457383) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339772813353) (lf 123159932829786) (lf 31339772813353) (lf 31339772813353)) (lf 8120967255) (lf 140203773452463)) (node (node (lf 87650737709102135901454371) (lf 14228168788) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022429913244) (lf 53332690034767) (lf 1720445434923302974))) (node (node (node (lf 9887797121271134814212) (lf 3457315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 15435874321) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 1892455)) (node (node (lf 14295474325) (lf 3457353) (lf 14295474325) (lf 14295474325)) (node (lf 3959857203) (lf 126456320278586) (lf 3959857203) (lf 3959857203)) (lf 12396576851988690042896) (lf 68726792478797)) (node (node (lf 10805813397) (lf 3391859) (lf 10805813397) (lf 10805813397)) (node (lf 16711622839) (lf 128658162139236) (lf 16711622839) (lf 16711622839)) (lf 50033349713947) (lf 9445818464107209818288)) (node (node (lf 99517145063587) (lf 16644087928) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 123710025162959) (lf 70927023611969))) (node (node (node (lf 647175) (lf 3244331) (lf 647175) (lf 647175)) (node (lf 4094009381) (lf 11274879016) (lf 4094009381) (lf 4094009381)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 118208171532435) (lf 3359063) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464594523139899412) (lf 16912449600) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1744981) (lf 132507057823949)) (node (node (lf 6375596055) (lf 3391869) (lf 6375596055) (lf 6375596055)) (node (lf 12819341499) (lf 17047617662) (lf 12819341499) (lf 12819341499)) (lf 51133398294605) (lf 2089213)) (node (node (lf 30239724216359) (lf 524295) (lf 30239724216359) (lf 30239724216359)) (lf 35738356260913) (lf 53332690051105) (lf 1157564759124345056))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 14228185172) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228421268288241712) (lf 106390194929471084095471648)) (node (node (lf 1433745) (lf 3178801) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 125355600674856) (lf 11611234469) (lf 11611234469)) (lf 1053962173398221003) (lf 57731273498697)) (node (node (lf 10134659209) (lf 3342681) (lf 10134659209) (lf 10134659209)) (node (lf 103915996881045) (lf 15033172040) (lf 103915996881045) (lf 103915996881045)) (lf 46734814781461) (lf 139104127590573)) (node (node (lf 14966595743) (lf 3539325) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 68725987057749) (lf 2089179))) (node (node (node (lf 873787397950718084) (lf 3260685) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 16644104312) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 6778806339)) (node (node (lf 1450129) (lf 3178809) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 126455917625396) (lf 7449468971) (lf 7449468971)) (lf 14832738501) (lf 132506789388457)) (node (node (lf 10404368998033204142098) (lf 3309923) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015777091751) (lf 138552693194836) (lf 105015777091751) (lf 105015777091751)) (lf 12617996332616565440534) (lf 140203907735787)) (node (node (lf 1008894837821505680) (lf 12080021509) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 95507501207548606221221916) (lf 123709890928797) (lf 17249050813))) (node (node (node (lf 1237127) (lf 3227927) (lf 1237127) (lf 1237127)) (node (lf 128105521160357) (lf 1187912) (lf 128105521160357) (lf 128105521160357)) (lf 8412670172895966150788) (lf 13134550210374361710628)) (node (node (lf 29139004465171) (lf 3522881) (lf 29139004465171) (lf 29139004465171)) (node (lf 26941189365801) (lf 16107618358) (lf 26941189365801) (lf 26941189365801)) (lf 14966989007) (lf 61030076604459)) (node (node (lf 6241361947) (lf 3441003) (lf 6241361947) (lf 6241361947)) (node (lf 35737953542185) (lf 136354072559706) (lf 35737953542185) (lf 35737953542185)) (lf 8120967241) (lf 132507192074449)) (node (node (lf 1351717) (lf 15033171973) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 69825498701855) (lf 141304358756543))) (node (node (node (lf 1417349) (lf 3211559) (lf 1417349) (lf 1417349)) (node (lf 1053937981860438178) (lf 1966225) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1035945575395639430) (lf 13208364209916567371846)) (node (node (lf 47832446984211) (lf 3457357) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405331) (lf 139650460008506) (lf 3691405331) (lf 3691405331)) (lf 1080987069898653840) (lf 13429788191944845393964)) (node (node (lf 14832607389) (lf 3252619) (lf 14832607389) (lf 14832607389)) (node (lf 1116994424628740264) (lf 128658296356966) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 12765570287405265141786) (lf 679987)) (node (node (lf 99517413531813) (lf 1187847) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309487) (lf 122610245099727) (lf 141304359002361)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 14630838362) (lf 100616656707747) (lf 100616656707747)) (lf 96718788228420168508112928) (lf 141302345490641)) (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 136350717116456) (lf 15906250925) (lf 15906250925)) (lf 5167996997) (lf 57731273269289)) (node (node (lf 828750302433935496) (lf 3490139) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103366241058964) (lf 1966152) (lf 103366241058964) (lf 103366241058964)) (lf 12544200348022960848916) (lf 9298226494919463764140)) (node (node (lf 12819095703) (lf 3441023) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 68725718556701) (lf 1794235))) (node (node (node (lf 303109) (lf 3211535) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 17046757502) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042054213) (lf 6913024035)) (node (node (lf 1812111379) (lf 3440955) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 138550545711156) (lf 11879702699) (lf 11879702699)) (lf 5436465227) (lf 1080992019110461608)) (node (node (lf 120407060603027) (lf 3424613) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465954168998) (lf 125358687682646) (lf 104465954168998) (lf 104465954168998)) (lf 14430027926) (lf 132507192058063)) (node (node (lf 3422855203) (lf 12482723845) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 139103053717661) (lf 141304224522429))) (node (node (node (lf 756683911430455428) (lf 3244315) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560081976655523119240) (lf 14362484822) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 10182981046450943836164) (lf 3490115) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11215908654132681342992) (lf 12482773050) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16040714443) (lf 13355929156955920744490)) (node (node (lf 4093878293) (lf 3309933) (lf 4093878293) (lf 4093878293)) (node (lf 11511308765289750364200) (lf 126458870415456) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 52233044189259) (lf 132507057856721)) (node (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 69825364418639) (lf 1153061708313116862))) (node (node (node (lf 1679533) (lf 3375401) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 16912621692) (lf 3288703019) (lf 3288703019)) (lf 4899512329) (lf 13208364209366475784230)) (node (node (lf 10256777044238822162438) (lf 3162451) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1482805) (lf 14630469696) (lf 1482805) (lf 1482805)) (lf 5704933395) (lf 132507057873101)) (node (node (lf 2214846487) (lf 3449251) (lf 2214846487) (lf 2214846487)) (node (lf 33539064487963) (lf 139653412798566) (lf 33539064487963) (lf 33539064487963)) (lf 14698504347) (lf 1693423836756508728)) (node (node (lf 6641602578041397330052) (lf 11275395112) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551833759) (lf 140202699579551) (lf 141304358904033)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 15301927012) (lf 127005875314855) (lf 127005875314855)) (lf 5570617411) (lf 1153045214564942032)) (node (node (lf 927837191354318982) (lf 3424565) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 102266661453876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497029) (lf 66527500509225)) (node (node (lf 101165808402568) (lf 3342685) (lf 101165808402568) (lf 101165808402568)) (node (lf 34638307680295) (lf 117661971955796) (lf 34638307680295) (lf 34638307680295)) (lf 14295793812) (lf 61030076833839)) (node (node (lf 1318945) (lf 57349) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 123709890977997) (lf 68726792364093))) (node (node (node (lf 1351813) (lf 3326223) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 12080783412) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 97926681115941660810297348) (lf 1876069)) (node (node (lf 5570224147) (lf 3195197) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 12214403126) (lf 11745452199) (lf 11745452199)) (lf 6375989323) (lf 1925227)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465886920854) (lf 136353804124246) (lf 104465886920854) (lf 104465886920854)) (lf 5839167561) (lf 131407411994831)) (node (node (lf 6644097059) (lf 589829) (lf 6644097059) (lf 6644097059)) (lf 139100905971869) (lf 9298167940976408625308) (lf 69826438225983))) (node (node (node (lf 368669) (lf 3244321) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 15033573472) (lf 58827831877675) (lf 58827831877675)) (lf 56630687948871) (lf 127558718357668)) (node (node (lf 117108525670547) (lf 3342661) (lf 117108525670547) (lf 117108525670547)) (node (lf 797232803100295312) (lf 119859250413626) (lf 797232803100295312) (lf 797232803100295312)) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 10537361557) (lf 3342703) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297269) (lf 138553498501216) (lf 136901614297269) (lf 136901614297269)) (lf 51133398212635) (lf 9445818464107210014928)) (node (node (lf 88253503491431971867082756) (lf 1966085) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148527) (lf 123710025195727) (lf 70927023841345))) (node (node (node (lf 647185) (lf 3522857) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 100066832859176) (lf 3288703013) (lf 3288703013)) (lf 58829979623499) (lf 131407143297191)) (node (node (lf 14429708439) (lf 3391829) (lf 14429708439) (lf 14429708439)) (node (lf 11363464596172608782372) (lf 15704342592) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6107586627) (lf 139104127639757)) (node (node (lf 4228112411) (lf 3187075) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455803985946) (lf 139653681234026) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53332555817037) (lf 17181909176)) (node (node (lf 1368103) (lf 12214919222) (lf 1368103) (lf 1368103)) (lf 1144019321196232862) (lf 9371950412022486253726) (lf 141303956250849)))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 15704580202) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 1153045214564843680)) (node (node (lf 401425) (lf 3408183) (lf 401425) (lf 401425)) (node (lf 4228259887) (lf 117659824472116) (lf 4228259887) (lf 4228259887)) (lf 13758980293) (lf 136905372803303)) (node (node (lf 50031738724379) (lf 3408225) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947542) (lf 126458065109076) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6376054807) (lf 69826438291503)) (node (node (lf 10625756950164884652048) (lf 1089553) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723839311917) (lf 139103053766869) (lf 1711436585126035516))) (node (node (node (lf 188423) (lf 3277077) (lf 188423) (lf 188423)) (node (lf 97318121824393) (lf 12483436602) (lf 97318121824393) (lf 97318121824393)) (lf 125908377247941) (lf 59930430971941)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 123157516910646) (lf 16040452263) (lf 16040452263)) (lf 7449862223) (lf 59930565173323)) (node (node (lf 1286173) (lf 3506535) (lf 1286173) (lf 1286173)) (node (lf 66524279136309) (lf 125358956118106) (lf 66524279136309) (lf 66524279136309)) (lf 8120885321) (lf 9372026984762365821102)) (node (node (lf 11208532131) (lf 14362001413) (lf 11208532131) (lf 11208532131)) (lf 1135011022429847708) (lf 69825498701915) (lf 14093889002892771967038))) (node (node (node (lf 1286289) (lf 3178789) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 15436226662) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 57731273482279)) (node (node (lf 14295670933) (lf 3162443) (lf 14295670933) (lf 14295670933)) (node (lf 3557187619) (lf 128655343566906) (lf 3557187619) (lf 3557187619)) (lf 132506252353743) (lf 68726792478765)) (node (node (lf 12684894365) (lf 3424627) (lf 12684894365) (lf 12684894365)) (node (lf 12416622761) (lf 16107995236) (lf 12416622761) (lf 12416622761)) (lf 12765570287955625001034) (lf 9445818464106941382832)) (node (node (lf 125905424130211) (lf 16912449541) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 140202833862871) (lf 70926889590881))) (node (node (node (lf 385055) (lf 3260715) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 12175328513094859710530) (lf 127558852591782)) (node (node (lf 118209782145171) (lf 3408215) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608667668) (lf 17046683712) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241820755) (lf 132507057823917)) (node (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (node (lf 12819325099) (lf 138555109113976) (lf 12819325099) (lf 12819325099)) (lf 68725718605909) (lf 2072811)) (node (node (lf 56628003282983) (lf 1105984) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260897) (lf 6510338129) (lf 3162371))))) (node (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 14362001415) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96718788228421268288241696) (lf 123710025212113)) (node (node (lf 1695889) (lf 3211569) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 126455112319016) (lf 12684992683) (lf 12684992683)) (lf 1053962173263995074) (lf 57731273498665)) (node (node (lf 12416376981) (lf 3359067) (lf 12416376981) (lf 12416376981)) (node (lf 103366442524836) (lf 15301640264) (lf 103366442524836) (lf 103366442524836)) (lf 6241820741) (lf 9298240007368016167116)) (node (node (lf 10671579287) (lf 3359103) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 68725987057741) (lf 2089147))) (node (node (node (lf 1089541) (lf 3293453) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 16912449543) (lf 26940786663461) (lf 26940786663461)) (lf 55530505150531) (lf 6778806307)) (node (node (lf 1712273) (lf 3211577) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 128654940913716) (lf 4228243495) (lf 4228243495)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 87421711769747) (lf 3342691) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 139652204838996) (lf 105015777091735) (lf 105015777091735)) (lf 122609976533143) (lf 132507192090831)) (node (node (lf 1335331) (lf 12080685108) (lf 1335331) (lf 1335331)) (lf 95509714830349899919622172) (lf 139103322218701) (lf 16980484317))) (node (node (node (lf 1368199) (lf 3277079) (lf 1368199) (lf 1368199)) (node (lf 128105521225897) (lf 14227767313) (lf 128105521225897) (lf 128105521225897)) (lf 1026937276964839556) (lf 13134568224772871192612)) (node (node (lf 46732801122323) (lf 3547567) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622121) (lf 136351656640566) (lf 35737416622121) (lf 35737416622121)) (lf 16040730831) (lf 58830516477995)) (node (node (lf 2214830101) (lf 3457387) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023605) (lf 138553095848026) (lf 66524816023605) (lf 66524816023605)) (lf 1549291054145634376) (lf 132507192074417)) (node (node (lf 29139809902627) (lf 15033475168) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244511) (lf 69825364451415) (lf 17114718431))) (node (node (node (lf 1679493) (lf 3227943) (lf 1679493) (lf 1679493)) (node (lf 1053944579064430763) (lf 16643981329) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4899528773) (lf 13208364209916567371814)) (node (node (lf 47832447049751) (lf 3359055) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840803) (lf 589888) (lf 3959840803) (lf 3959840803)) (lf 5839167571) (lf 13429788191944442740780)) (node (node (lf 8117414157133615939732) (lf 3375481) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1531963) (lf 16108011622) (lf 1531963) (lf 1531963)) (lf 14967087323) (lf 203416228479026)) (node (node (lf 125905692598437) (lf 1105937) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309471) (lf 140202699612375) (lf 141304359002353)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 15033171975) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 141302345490593)) (node (node (lf 1433759) (lf 3277107) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 138549740404776) (lf 12684992677) (lf 12684992677)) (lf 6241755211) (lf 66527500738633)) (node (node (lf 87970997764232) (lf 3539291) (lf 87970997764232) (lf 87970997764232)) (node (lf 846777897163456660) (lf 16643981384) (lf 846777897163456660) (lf 846777897163456660)) (lf 121510330671253) (lf 1957999)) (node (node (lf 14966579351) (lf 3473791) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 105180088500219139439820828) (lf 1144052859522465978))) (node (node (node (lf 565253) (lf 3244303) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 11274616849) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55531042086981) (lf 7181459523)) (node (node (lf 3422724115) (lf 3506491) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 139650057355316) (lf 11879702695) (lf 11879702695)) (lf 6376005711) (lf 1117020816129425576)) (node (node (lf 102815008776339) (lf 3457381) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954168982) (lf 126458199326806) (lf 104465954168982) (lf 104465954168982)) (lf 122060220711062) (lf 132507192058031)) (node (node (lf 6644080675) (lf 12483338298) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 8265136760400524181660) (lf 1153060608667254972))) (node (node (node (lf 237585) (lf 3277083) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 14630469649) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687899719) (lf 130307497435301)) (node (node (lf 10537312403) (lf 3178821) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849709) (lf 12482838586) (lf 132503030849709) (lf 132503030849709)) (lf 14966972615) (lf 13355938164155175485482)) (node (node (lf 6241361941) (lf 3342701) (lf 6241361941) (lf 6241361941)) (node (lf 11511308769138242404392) (lf 128657893703776) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 52233044189211) (lf 141303419347153)) (node (node (lf 55528357437477) (lf 15436128358) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956087) (lf 69825364418591) (lf 2105473))) (node (node (node (lf 918828892453732484) (lf 3408169) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 17046683665) (lf 3020251173) (lf 3020251173)) (lf 7047094345) (lf 131407277777095)) (node (node (lf 12282159251) (lf 3227987) (lf 12282159251) (lf 12282159251)) (node (lf 33538661834789) (lf 15033172032) (lf 33538661834789) (lf 33538661834789)) (lf 6107619411) (lf 132507057873069)) (node (node (lf 4228128799) (lf 3473785) (lf 4228128799) (lf 4228128799)) (node (lf 33539064422427) (lf 16108044394) (lf 33539064422427) (lf 33539064422427)) (lf 999920078253801626) (lf 141303956185273)) (node (node (lf 8412490009117514285188) (lf 12080021511) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 860289795624386718) (lf 8265145767599913156766) (lf 141304224751857)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 15435874311) (lf 100617059360931) (lf 100617059360931)) (lf 6644392003) (lf 1013431976714698912)) (node (node (lf 1187857) (lf 3473717) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 12080119860) (lf 1433647) (lf 1433647)) (lf 7315628109) (lf 132506789404901)) (node (node (lf 101165808386184) (lf 3277151) (lf 101165808386184) (lf 101165808386184)) (node (lf 30239992635415) (lf 119860995244116) (lf 30239992635415) (lf 30239992635415)) (lf 120960574849172) (lf 69826438324303)) (node (node (lf 53330676293663) (lf 1105925) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977645) (lf 139103322218715) (lf 1711438235534458972))) (node (node (node (lf 1613957) (lf 3178773) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 12214255633) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747289283) (lf 59930430972003)) (node (node (lf 3422773267) (lf 3277117) (lf 3422773267) (lf 3422773267)) (node (lf 12819226795) (lf 116560447045686) (lf 12819226795) (lf 12819226795)) (lf 7449731147) (lf 61030211084387)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (lf 8120885333) (lf 131407411994799)) (node (node (lf 3422904355) (lf 1089608) (lf 3422904355) (lf 3422904355)) (lf 851282596235411612) (lf 1826911) (lf 1720445434923434078))) (node (node (node (lf 630813) (lf 3277089) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 15301640209) (lf 58827831894059) (lf 58827831894059)) (lf 98531217785703672605851654) (lf 129757741613220)) (node (node (lf 117110136283283) (lf 3211591) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026295952) (lf 123157785346106) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1712209) (lf 59930565189709)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (node (lf 12416639145) (lf 139653010145376) (lf 12416639145) (lf 12416639145)) (lf 52232909905995) (lf 9445818464107210014896)) (node (node (lf 88255274378863047984037892) (lf 1966213) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148511) (lf 140202833862875) (lf 70927023808609))) (node (node (node (lf 253959) (lf 3162411) (lf 253959) (lf 253959)) (node (lf 4094042157) (lf 102265856147496) (lf 4094042157) (lf 4094042157)) (lf 58829979639883) (lf 130857454854342)) (node (node (lf 14429905047) (lf 3424597) (lf 14429905047) (lf 14429905047)) (node (lf 11363464596172608782356) (lf 1966144) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6107586579) (lf 139104127639725)) (node (node (lf 6375596059) (lf 3219847) (lf 6375596059) (lf 6375596059)) (node (lf 11584825526706189451290) (lf 16644964472) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 68725987057755) (lf 16712007864)) (node (node (lf 30239321546787) (lf 12482723847) (lf 30239321546787) (lf 30239321546787)) (lf 1144019320927797406) (lf 1843297) (lf 1157564759124410608)))) (node (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 1966087) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624729795) (lf 1153045214430625952)) (node (node (lf 663569) (lf 3424567) (lf 663569) (lf 663569)) (node (lf 7449485359) (lf 119858847760436) (lf 7449485359) (lf 7449485359)) (lf 14832738507) (lf 132506789404841)) (node (node (lf 50031738740763) (lf 3490145) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437233557518980268054) (lf 128657088397396) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5839052823) (lf 13503516619794991923246)) (node (node (lf 123705863954589) (lf 1187973) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 121510733455517) (lf 14020102025498287898684))) (node (node (node (lf 319495) (lf 3293461) (lf 319495) (lf 319495)) (node (lf 128104984289447) (lf 524305) (lf 128104984289447) (lf 128104984289447)) (lf 954875284410613892) (lf 59930162274341)) (node (node (lf 10403111059) (lf 3375425) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (lf 100949364644900102929465414) (lf 59930565173291)) (node (node (lf 2214830107) (lf 3539303) (lf 2214830107) (lf 2214830107)) (node (lf 35737953558569) (lf 126458467762266) (lf 35737953558569) (lf 35737953558569)) (lf 6510256201) (lf 9372022478413690945710)) (node (node (lf 11476967587) (lf 14362386518) (lf 11476967587) (lf 11476967587)) (lf 1135011022027194524) (lf 53332690034719) (lf 1720444884026638398))) (node (node (node (lf 1417361) (lf 3227941) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 15704342545) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 61029942616103)) (node (node (lf 117110136348821) (lf 3195211) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 16107651130) (lf 3557187603) (lf 3557187603)) (lf 132506252353741) (lf 68726792429645)) (node (node (lf 14832378013) (lf 3473779) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280873) (lf 136354743648356) (lf 136901614280873) (lf 136901614280873)) (lf 12765570287955625000986) (lf 9445818463007429755056)) (node (node (lf 99517413499043) (lf 16912523388) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 123710025162911) (lf 70926889590849))) (node (node (node (lf 647215) (lf 3309867) (lf 647215) (lf 647215)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 12175328519692063703115) (lf 130857387475110)) (node (node (lf 118209782210711) (lf 3424599) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447589) (lf 14227767368) (lf 103916265447589) (lf 103916265447589)) (lf 5704933397) (lf 139104396091597)) (node (node (lf 10805829787) (lf 3441021) (lf 10805829787) (lf 10805829787)) (node (lf 12819325083) (lf 139654620758136) (lf 12819325083) (lf 12819325083)) (lf 51133398294557) (lf 2072795)) (node (node (lf 56628540153895) (lf 589831) (lf 56628540153895) (lf 56628540153895)) (lf 70922862583865) (lf 6510338081) (lf 3187075))))) (node (node (node (node (node (lf 286727) (lf 3293443) (lf 286727) (lf 286727)) (node (lf 88859811084653856798556166) (lf 14362402902) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96718788228421268288176160) (lf 141302345490653)) (node (node (lf 1302663) (lf 3244337) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 128654135607336) (lf 11879686309) (lf 11879686309)) (lf 1679437) (lf 66527500755017)) (node (node (lf 12416458903) (lf 3391835) (lf 12416458903) (lf 12416458903)) (node (lf 103366442524820) (lf 15435874376) (lf 103366442524820) (lf 103366442524820)) (lf 6241820693) (lf 9298240007368016167084)) (node (node (lf 12819095707) (lf 3383707) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 68725987057693) (lf 1925339))) (node (node (node (lf 73733) (lf 3326221) (lf 73733) (lf 73733)) (node (lf 31338833174565) (lf 16912539772) (lf 31338833174565) (lf 31338833174565)) (lf 55531042021443) (lf 7181492323)) (node (node (lf 1204243) (lf 3359035) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 16107601972) (lf 7449468967) (lf 7449468967)) (lf 15906611405) (lf 136905372803241)) (node (node (lf 120407194837147) (lf 3375461) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 119861129461846) (lf 101717107859607) (lf 101717107859607)) (lf 14899929286) (lf 132507192090799)) (node (node (lf 2617548835) (lf 12214255621) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 139103322218653) (lf 16980484285))) (node (node (node (lf 1630343) (lf 3162395) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 14228267092) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1630279) (lf 13134568226422339960868)) (node (node (lf 46732801187861) (lf 3391811) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 138550679928886) (lf 35737416605737) (lf 35737416605737)) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 4093911069) (lf 3178861) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 139652607492186) (lf 66524279119913) (lf 66524279119913)) (lf 1794139) (lf 141303419363537)) (node (node (lf 55528088969251) (lf 15301640197) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956091) (lf 69825364451407) (lf 17114718399))) (node (node (node (lf 1417373) (lf 3309863) (lf 1417373) (lf 1417373)) (node (lf 1053944579064422562) (lf 16644186232) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 40136939708425) (lf 13208337187768711561254)) (node (node (lf 10256632915856606773254) (lf 3490127) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959840787) (lf 14227767360) (lf 3959840787) (lf 3959840787)) (lf 6107603027) (lf 132507057873125)) (node (node (lf 1302559) (lf 3408249) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 136354877866086) (lf 34638710399019) (lf 34638710399019)) (lf 14832853147) (lf 2039929)) (node (node (lf 125906229469349) (lf 1187975) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866551) (lf 122610245099679) (lf 141304358969585)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 15033491552) (lf 100617059377319) (lf 100617059377319)) (lf 5033730115) (lf 141302345474257)) (node (node (lf 1695903) (lf 3375413) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 139649252048936) (lf 15906218149) (lf 15906218149)) (lf 7315497035) (lf 66527500738601)) (node (node (lf 101165808402580) (lf 3178845) (lf 101165808402580) (lf 101165808402580)) (node (lf 1499191) (lf 16912449608) (lf 1499191) (lf 1499191)) (lf 14765695172) (lf 69826438324327)) (node (node (lf 14966841503) (lf 3506559) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 105181121531399715324264476) (lf 2072701))) (node (node (node (lf 1122437) (lf 3260687) (lf 1122437) (lf 1122437)) (node (lf 89464347790445215167578120) (lf 11275477032) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 97926090784102505085681668) (lf 7181459491)) (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 102266795671606) (lf 12819243183) (lf 12819243183)) (lf 7449747535) (lf 1117024664621465768)) (node (node (lf 120407194820755) (lf 3506533) (lf 120407194820755) (lf 120407194820755)) (node (lf 101167352037526) (lf 128657222615126) (lf 101167352037526) (lf 101167352037526)) (lf 122060220711062) (lf 140203907735759)) (node (node (lf 2886000675) (lf 524293) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 9298167940976811278492) (lf 2089087))) (node (node (node (lf 368657) (lf 3178785) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 14630920282) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151012419) (lf 129757943210180)) (node (node (lf 12147925139) (lf 3195205) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849705) (lf 116560715481146) (lf 132503030849705) (lf 132503030849705)) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (node (lf 101717107974313) (lf 16107962464) (lf 101717107974313) (lf 101717107974313)) (lf 51133398278219) (lf 141303419314385)) (node (node (lf 55528894308389) (lf 15704342533) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956079) (lf 105784551419033653416149022) (lf 70927023841401))) (node (node (node (lf 253969) (lf 3424553) (lf 253969) (lf 253969)) (node (lf 4094009387) (lf 17046839422) (lf 4094009387) (lf 4094009387)) (lf 7047028745) (lf 131407277777063)) (node (node (lf 14429642899) (lf 3277139) (lf 14429642899) (lf 14429642899)) (node (lf 29140480991253) (lf 15301640256) (lf 29140480991253) (lf 29140480991253)) (lf 5839151171) (lf 139104127639781)) (node (node (lf 6375612447) (lf 3506553) (lf 6375612447) (lf 6375612447)) (node (lf 11584834534455804051498) (lf 136355146301546) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1810525) (lf 17181909224)) (node (node (lf 8412526037914533249156) (lf 12080701492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019321196298414) (lf 9371954918371161129118) (lf 141304224751841)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 15436144742) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 1153045214564941984)) (node (node (lf 139273) (lf 3522869) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 12080185396) (lf 3288719403) (lf 3288719403)) (lf 100344827939109294114947140) (lf 136904835916005)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (node (lf 93694038668630720082395158) (lf 123159530176596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 120960574849172) (lf 69826438324271)) (node (node (lf 53330676293661) (lf 1089543) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977629) (lf 123709890977949) (lf 1711438235534458940))) (node (node (node (lf 1105927) (lf 3195157) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 12215001142) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 57731139264549)) (node (node (lf 5570256915) (lf 3277119) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 117659958689846) (lf 16040452267) (lf 16040452267)) (lf 6375989319) (lf 61030211084363)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558581) (lf 139652339056726) (lf 35737953558581) (lf 35737953558581)) (lf 6510272585) (lf 140203773452495)) (node (node (lf 6644129827) (lf 14227767301) (lf 6644129827) (lf 6644129827)) (lf 1135011022429913260) (lf 53332690034775) (lf 1720445434923434046))) (node (node (node (lf 630829) (lf 3359011) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 15302008932) (lf 58827831861283) (lf 58827831861283)) (lf 98531217821732469624815622) (lf 1062977070777794724)) (node (node (lf 12147990677) (lf 3227975) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 125356808634426) (lf 3691421747) (lf 3691421747)) (lf 53331750412365) (lf 59930565189677)) (node (node (lf 14832345243) (lf 3359091) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297257) (lf 126459138850916) (lf 136901614297257) (lf 136901614297257)) (lf 52232909905947) (lf 8892402629997261095088)) (node (node (lf 88255274414894044026257412) (lf 16643981317) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705591) (lf 123710025195679) (lf 70927023808577))) (node (node (node (lf 385031) (lf 3195179) (lf 385031) (lf 385031)) (node (lf 7315267629) (lf 11274813480) (lf 7315267629) (lf 7315267629)) (lf 58829979607107) (lf 130857454854310)) (node (node (lf 100615985488019) (lf 3490133) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363446580124630417428) (lf 16643981376) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 102157552558725185994768402) (lf 139104396091621)) (node (node (lf 4228112407) (lf 3375485) (lf 4228112407) (lf 4228112407)) (node (lf 11584834533905444192282) (lf 16913399932) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 53332555816989) (lf 140754200363192)) (node (node (lf 56627600613411) (lf 12483354682) (lf 56627600613411) (lf 56627600613411)) (lf 9371806279240076607646) (lf 6510338141) (lf 1157564759124410592)))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1966215) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 111063963566275) (lf 6913040483)) (node (node (lf 1187977) (lf 3473719) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 123157382692916) (lf 3154468903) (lf 3154468903)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 16107864148) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 52232641470535) (lf 13503584176538449985582)) (node (node (lf 15100813471) (lf 11274616837) (lf 15100813471) (lf 15100813471)) (lf 68723570810925) (lf 123709890928845) (lf 17249050861))) (node (node (node (lf 581639) (lf 3162391) (lf 581639) (lf 581639)) (node (lf 128105521160359) (lf 1187904) (lf 128105521160359) (lf 128105521160359)) (lf 1026932878448541828) (lf 13134568226422340206660)) (node (node (lf 84672462880915) (lf 3408193) (lf 84672462880915) (lf 84672462880915)) (node (lf 8781505959783715651750) (lf 126456051843126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027448523) (lf 59930564976683)) (node (node (lf 1946378261) (lf 3359083) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023607) (lf 128657491050586) (lf 66524816023607) (lf 66524816023607)) (lf 8120967253) (lf 141303419363565)) (node (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 69825498701911) (lf 17249067231))) (node (node (node (lf 1679505) (lf 3309861) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 15704662122) (lf 129204361715875) (lf 129204361715875)) (lf 963883583311200390) (lf 61029808365607)) (node (node (lf 7822230220957683957892) (lf 3293515) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959873587) (lf 136351925076026) (lf 3959873587) (lf 3959873587)) (lf 1008921229322190992) (lf 68726792429613)) (node (node (lf 12684861589) (lf 3506547) (lf 12684861589) (lf 12684861589)) (node (lf 16711622837) (lf 138553766936676) (lf 16711622837) (lf 16711622837)) (lf 12765570287955624935450) (lf 811091)) (node (node (lf 125905692565667) (lf 17046683653) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 140202833862863) (lf 70926889394241))) (node (node (node (lf 9961593105864873607174) (lf 3457325) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 90673421238059478307651620) (lf 119858042454056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 981897982156300482) (lf 1908841)) (node (node (lf 7896026205551422750854) (lf 3490135) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447573) (lf 14362001480) (lf 103916265447573) (lf 103916265447573)) (lf 51132995625029) (lf 139104396091565)) (node (node (lf 10805829783) (lf 3473789) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844155546) (lf 139654889193596) (lf 855787295844155546) (lf 855787295844155546)) (lf 68725718605901) (lf 2072763)) (node (node (lf 56628003266595) (lf 1105992) (lf 56628003266595) (lf 56628003266595)) (lf 35738221944865) (lf 6510321745) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ec4dd4871800231744d18871068a26ba438c9af0002302465a800118ba268c43889b301c232bc4d3852b0a52300426689cb11221a1c44bc897192e1daa65ac00118ba268c438833506aa26bc4d38c09195f00ac01482d705ee223c40b898501c2309429489df193316d46544c5d9366000462e8541136d31761ad887101c2036c08785110c1214a2604c7d70fba276c3bc89de9807082c1974c0184260cba46cc95511b12ffe395867491230384600487198120002408c00101c200ac014802719321dac4b3896d101a2044448887105ee2ffc11882d7135607cc60189a698a70f5c63a4c4f939e1b4c4e34c4b879a1eda617c1f30ced30264e18543136524a61af87708003275c494800111ef0cd43b948a383e60cba41fc3350eed000649489d700020c444d7834311ed0d2e075879486230cd43ba40eb982225da000c9a31252275c00089af066a1dd407080eb134e311c4e986a7189503ae33f8311067a267c352869f138e272c4d9861f089a302460a8666800326bc4eb8929066a268c3ba80e10002264c61789a701d6311c41f87fd11460d2c11189d3189703844cc8995004a1fcc0258113022205640c081a2985f0cf447b492993ae30bc49489a30ee600ac014835906c2269c4cf82d705ee2244406886d0ede00ac013867f189d30be4eb8c4b135e30bc49489a30eea31742fa8c53195d30be3e68929134600ac014835906c21db44d389af133e0b5c17b888f102e261462989df079a30bc3db81f303fa1c3433b89ca996716fc6544cb185ae269a600cbff135630041964caf805600a44ed87f90732329460b82fa995b261c4934cab87323032654c3cd0f71329e015802703fa1a2c11848fd92d623f247cc98711f131fe1af8772989f313c1184c5786be1dd2494c35f0ee631fc1af87730eea038462b89a717e607cc62e8928982b2f9449349298cfe00ac0138c15133e08c4436880d1252274c652c67f0d361a84644cca51395315e62e8c15133e274c33f802b004e315c34d86a10462272c64489c6982b1ebc3538c150ff1329660489c6994701fc1f0882f129e22da650c1e7193f1a8c32848b392ea22ca64ec44d0cc5326e0f386a30dce194264cc693136512be1c48370895b12b42574c97902a25c2419c919101701fc4058832992b0e3c1b84c9388321182648c7190f69323e16b82f6991b0d4c3ba4c8b8b6a1ee2644cc731811321e37c806c90e72054439486f92d621ba642c7b9190730444934c8198fa1e6263fcc5313bd3026016802b18111bf637e86ff02b201b2630c6fd18c131f65d1889298f7187c3314c798c3e199a63bc2130ced31d62df87b898e7318c4364c718572024a637c6a10edd31b634d876e98d7171c38a87bc98d30d4c3b948b198ce22fa257c4af0f690e9645883a498cf25ec4484c658ba214a2631c97b1251318637f806c90d72ec44354c5998b21daa62fc70f0cd531763f689d298b722644c388bc901f203c4b4484792e6211a62cc96912d6230262bc69b0d4e272c0fe899e98ab1ee425d87b698a71f9c4e94c5180fe048c415884992ea2122627c1fd13961a6c4e948f791ee267a626cc130f71312e60a89c2989310ec0364c4786a60cb2622c3890f31310e408887098831d94447898712ad30fe381806c987b116c2974c3b8f3230e64b38c3792f625e261acc11111d30ce2ee852898631f9c3b74c2f805600a416b82f7063230b65d8888e98571f54614c5bb0f71309e2da8528984b176c2944c07980e21c2611c5e70a5d30861c1836e983f205444b4c1d92ce25ec44882f698370d3c19748f78d4e274a409c81311ed23ce4bd88f298330d743ba4c17925a225260ac7f313a5304e4b28c11930e2612607cbe512c930362ba87989817112c3314c098c3e190a603c95512d921964b18864980b0dbc453c817114d300e1998c01933226541f283e301252ffe16c8bfd805600a417b4bfb888e14aa5fcc8fd12d6262a46bc96311ad2fde3138764978f2f1c4484bf589ce26da5f9c353065d2fc634d8bef8fe61dba5f6c84d10f7253c43d4beb85b20e3c1794be98f9e1daa5f3c2d7067207f417b8667111e2f964c3893297c710ac3214be18c3e19025efc7e90ee52f762738764919b236c4b988cc97b7194c32884a50df601b25ecc6530ca2129421e4bcd899e2f325ebc739099e024a5eac7cf0f6d2f4e31086d30d8d2f4631086d317961b1c5e7c977130e24fa5e6c2bd01252f2e1cc87d30f2d2f264948bc792f6259a5e2c3190cca2f0e44f893992aa24e25e0c20104062e9e5d3800e977f25b431f892d902224b25dec1fd06312eee4158bb980b22006400881e8ff71fec0074bb7801e01643fd897310392ed618c8bb392ca2ec64c388988deb1bd44144baf91b61bd64b988e88de71bd4379806c975b0f5c3db4bab87321e5a5d4c42b16052e9e03f87ff12ea20aa5d2c82b00fd2e8e407897c974303d42954b9f842619ea5cec0d50a252e6e0ec83089733036c2894b8b97162e225c9c34515612e2e5c58b9303ce2e5e5588b95869229ca5c9cb8b06820cfc0f38a7697232e3c594854315fd2e3e29c853b16052e36559853b156d2e2e19a830517132e1c558834515212e1e19d833f15292e165ba8b5b0d022d925c1cb2b0a722d225c0cb8117062c4c29c8b16970714fc29a8b2897032c84599853116a1) (q (ReplayFast.packedGroup 6 0x35cc51f4cd981c229ac53387cd014a028c041805d133a279c5318a3f1a423364517869317d2259c4b4897b12d625e44c58c450f2a1e6451d86d107021e243ab86510e1a07843db802304c60efc05e837e99b3028c04f81e70ca2093c12586d1069e07cc3ca8a3712fa34c466c4d7d814a02846bdcd6f0c3535e634b86769aef179405280a100b6017c6b585af0c3635c46baccf5149535ce1cc87989ae3299c6b7c7f314c535b6609876a9ad735ac53145ed8bda28ca6b5c5e5014a02846b48a671ad634fe69f8a529ad71fc430d4d698dee029405187ed1abb1a843ae4d55878e1eda69dcd3b14c5352e3108640905b20b403f4d378d2a193a68acd330635247648f891c9a1703042894bcf8fce298a4c2cbcf0d9117962f28a629267028404f835f1abd205e3688650901b0e3c3cc45ed867e347c51b80ed01b634522f2c9850bca292c2f686070fce294c29c8a668bdb20342f68a6b130a1794525856f147e34dc51b8cf514ce1dbc33f86a114ae352c3cc8977102e24cc3c08d0a9a9717b4535839918d228ca69bc56f0bca292c4c285ed101a352c5358d550e1a1ca43918d3714b6297c6ae8a2f1acf1a9c3b74d5d83fa1dbc33f86a10cca295c49986d3102e25dc3ca4d55814a028c02f805d0eb61d6435087810e15354652f87230eb120362f28a4b101a352e67a8a669a6f1ca43918a5b0c4e297a67ac53b148520363e6880d0ee517b62f28cf5010a02042cd85a10bd920364c285e5010a020440687830bd920363e68cf50ede17945258591149e34dc276867f0f9a298c353869b0d4228bc52d8a4314ae07f4226861f0cce24d440689590eca0b5c63f8a32930b179467a8085010217c42c885f28bcb17945378d4b14d626143e98a3e930b35446ae89850ee6299a4c2cd511aaa28dc2f28d4b14d629bc67a85b50ade35844c24d5d9aa235542f28d4b14d629bc2da856f066a359c533898594c602940518d5d0cfe1dac4b28967102e20344c289790f6a1e5438686d10eb1357605280a31ab9337630f8cdc9acf28dc63f8a3f146632a41cc8d569acb2f944bb4d638f32073c4c18c1f05e535462f28085010235426b0c0a1013e0cd419d8a331abf036c08a4d559a9e299c6aa8d21147d355e07587989aab355453185e51a9629ac6a78a6714de1f3c2da856f014a028c5f4867f1aae35763ae875b0da21c346adc7951ab303ac3da4d579a9e17946a586070fed355653185e51a9629ac6a78a6714de1f3c2da856f014a028c042808112ca259c40b880d130a25e43da87950e1a1b443ac8d518c0e35426a9c68d148535462b285ee923730dc48d4d4f8142027c6a6c0f506b2044a6a5ccf5010a02042cd85a10bdd3526313866297f703845fd4d4785ae0bca688c4471a2135160608d409a43028404f8335067e348451b45e580b6017c2ed85e50ef216ba6a1c0db06c535062108512995b073c5f04899995a226269fc543148533d65238cf514a614f45214d3d8a7e299a69dc0a501461fb469cc69b0eb5345e368863e99f307f43324cf59a2e291c30385d1149e139c6938a670ee61dbc67c8c7f1466346c69c8cf5145d34e652d8a570c3e19fc0e78a4317c6249c40b89570eca0b5c69bc359146d34d618c8d33931634c64b5889c9a5f262c696c96b126d33e667c876e9a57073c1798c1717c534a6050809f066a3482693ca471a4b15045214d238182142a690c0f50225347e050809f066a044a68ec1cf05f5346e3508a629a3314c45294d17948e344c5254d158142027c04089e701fe0d4408a4d138a66290a685cd0b1485344638686629987028c04f8357198532ce3ec8cb29a1f1cf43ac4d0d86ba1dc2685c05f00ba18cc3858a5f0c4202940518caf0eb21a6c3868c9d14b52f265e486409a13086433e4d07843219ea682c7f114c5340e3bf877d1476293c614c3c7185134064c888c3880a205640a88c299ff1c3c3314cfd8fda298a67dc5bf0f6933e634d8a6299ef0b7c18d4cf58d4e298a5d1cba3125533ce1a9830499e311343334cef8e1e1992676c56f0a2933ae112840299d31b54673c4290c7d33961e0831a99c71f7466f4ce18fe21eb266fc6d30f2d33760fe866699b7188436a842d0c7d336619a831f079a28fa3ffc9750ffd2eee5dd807e99af0b5c18d4cd58d9a1b24247847898971c3c6254cd386ba093a668c3830809333e1a282d907060bca40ec81d00b133363948a6299971a34215863e8ffb29bc3f58a628ff71ff43fd4cc987321f743cc4cc780fe1c74418891712a1331612982570aba156c08d811f08ee11cc5db48db982e1902221c97311b50ee620d849b08850ede1dc8067076d330e109824c9983128424f864e997f1cb410b867697ff11745ff4cbd894610f265dc45b197619d4297872d0e5603f40494cbb8042116c33a867b0e5a087265cc68b0d0a2c1265bc4a3088532d6396875a99630284052861b14a532be02e805f014a1c2c3ae4c5d98ba2d6a64bc67f006600d44da86910ca6272262ecb0b0d222a22604c93f160e1a44542493f8d061a1453c48918ef21df45be85bb168515563cd8977102e24fc4ab86c70aaa1d92438ccb105ed20464d78001136622440128995133221c402589b3133e00041a480e10a82150c4db89c3184a14ac29489df099a1f5c40889a301b61444304810c90e326cc00088711123) (ReplayFast.packedGroup 6 0x247c47f449792aa125a20bc955082d20be4aa882e837325540dc476592c21d92472c95f0ec9238e4ad87649197255c3b248c992ba1d92318c9250c61231e4908630911b248c31844f791de13da440c8eb09ed21fe47684f6897b239c25e485991ca12f224bc8e3092d105e464841690af231c20b48319196105a174c88d05d109fe440827e905f21fc13f41b990b206e2413c857037101fe418807e904720bc03f4059904e0162410c82100b120264118058801f20240074807900e003a402c805001d200e401800e9bbb18845ee4d2b8d2234aa6d0c61f1b4132ee00d8cba978300f45e04dd3808e3772657c61f1ba532b60518cae98bf1f5c6254bd78c4e317a26cc6851959115e0238bd681d300ec07442cb81360b2a164c09b0591066604c8198833702640cd40cb8052032a0ebc02b03ad074e01581d283ab00ac0ea40e78076039a103c03d040d081601e8204841300f41044455807e115a219c03f08a910c60168430885f00b42174049805a10ca013c0270091027604e84d8819300a406444a1814a1282649c047192532f601a8cbc99871a7c6614cb7806a32da22fc04708bd118e023846288c3011c2304441806a1102025c0410095138e05284e289bf029426f44e1814a138206fc03101bd0b4e05182d285ab028c16a4bcd808e2f32110c04504410876022821c81ff010c07f443d806a10f20f8c03303e1068e05081a2843f011410f443f806a10fa222c035088907b601981ec83df00cc0f741eb806607aa6d1c49b1b4538a66e88dce877300d41dc4e278d4a1dd26efc06b07792fde22e867c92b325ec4ac8bf692d3377c4b444c58eaa13143ae4e259c322c5a711c4190cf525164aa89449c4317dc3da4e1385e6224e4b588929283171458a482b92f6250240fce170e2a01fc4158975103e384c36d86d900b1387e2768b129c3b1bac376806c905320a403f4e1b8a762c4a70cc54315f935262268d489c2f161c70ac3a10f31384e3cb879507420e7c2c280589c230aa415383189c1f0f7c706c5c30f71382e0a682f4904b016448b88249c1315d458a4e0781c20c723ffc7ff001d200602c8801110923464b188d09c0b0a6c14c83189c070e04700c0c105e9233e4ba88ce9bff15d43ca4dfd840218ac3324dfb8e1e1ed237ac4d90dea01fa6fcc5b50a4d37de3538770990f13b458a47078df6321a382c70500d61c1a6fac6410c8e188c2174df384260caa49bc96b126e19926f8c2df07ae0dc26f7cbad0f6e37b61e38ab09bd7086419943f18316063c29443ef87e202341f74de987be379e2e687b89bcb1d846bf87b69bc719a46f0c9371bbf25ac4c587b69bbb117c26084cf0ead376e5e382f29bb316ac2d4806c8b4f16942d3806c9baf01a403583b49bab063c1f94dd38d021dac60786669ba31e0c3c58ae29b9f2d1c3c28ad29b9b2b6c1c48af297b32f6401a86528943128426f4dcb8fbe35ca6e4c33d1b8f0b7c6e2c3c10631370e3538d0c9b8325ec2738dbf92b21d926dec1fd178b189c5e24dbb83b619426dcc18b0a5136de0fe8d7b0cc536d63f38c6c98e301146384db3806200d42894db18a7a2b926d7cacf1b5b2b3429e8ad49b570a241da4da985b20b5c5574bdd88562f7431f892d12b936960e78da51959369e30f862116c520a64b988289b4b305c1794da3883612026d0c663182a18fa6cfc031006a14526cec5391961366e03f80e7105e253c4224d9985b20bca6c9c3e7066535ee5e183189a3316b46bd859b148e32c42ca8d189af716b46588d7b0b22362c5294d8f8da61e526c5c5371485361e0f986669af717946bd48f592d623d2495c96b125532c6658877d0b5935fe6bf898c996316b42f28a6b1b0e1f3465887d11b1d361e6c58a3714d6292c2d685e50ade14a40708d871b2628ca6cbc3cd1b21364e3c58a3b1b1e0f5c6c88a3e9b0f364c6c38d959266299a6c9c5e51b0e299c6bdc0a50142016c02f8d7b0b65364616b8d73066e36026c5cd8b1495363e3c18a6e9b1b1a843ba4d8b8bca362607a85289b0f349c2d685911a7d3616313870f19f1360e3c58a3a9b0325f4698831a914323144504d7f9272198a6bec663113b111c29347a581ea28da2d6c5e5014a028402d805f0f4a16b42d88d050c351e963d28a67113a168469f4d7798261ed26b5cd6d0f71343e05280a30e1a1c3c3ac86e914bd1e9644e87a519fb1de453747a599fa22743d7877b0f4a298c05280a3010602146368d0e99fb33f444e49799a5e1ed244ec5e5014a028402d805f0b5e186c44e8a630fe628fc53385ed868a34842f6489d8bca0294050805b00be16bc30d8d6f14ce25e444e8d5314ad25e62f280a50142016c02f85af0c3625e46b84d29841a19da4bcc5e500b6017c2d7889d14ae29ac2b780a50142186c3e6876b12ce25ec4bc8a3f0f2a31143698a3b0f12297a44ec5e5014a028402d805f1ad616bc30d889d0ff9336661c876a913b35ac02d805f0b5e16c45358d770bca0294050861b0f9a15bc6be8a67113a296c6b08cd9146634a45f4896712f625e46bf4cd98ade179466c4d618d0e290a66cc89d13ce0214293846108322e6244eca670f5e0294050861b14d6149c294845b148622745198cd90d2a1fd244ec52901c20294050861b1b0225f44b5889d1a5228fc07a8a37079a335a694cd611a5228da6c0c7cd1aff))) (q (q (ReplayFast.packedGroup 6 0x3b2e3da8e9f0e1e2d92764c8ab121233141b74ec7878e2baa762c80510893b0e7618b170a662c0a761c5311d8314dc57e4ebf889a2c2a744c6970d422d924ffc9ff171e3a24745cb531d162cd275ec81513213ad651383d7067207f475a4ebb8d422dda744ce8916aa3ae659b853716213ac63508b789d133ac454f8e8915353ad66998e4e9d63394416c8eb116722ca42768eb49d6f1a843284eb58ef62d347538b4b1d671a5c3b74eb19ca23ac429b8b0105b213b47508ea70ede1a5c5834eb198de2cc2757c2f506e2101409e80ab02d23ab609180cb1d5720e44254ea987ae0c6a753c6270e1e23bc752c9890f693a8e267845e9d431dec5844e9f8ef62db274ec6970ce92e3e5c78b9116652e3e74c8b8f16a13a6629c8e96883f10e420f4e618f6a1c34749870f16ea2d9c37b86950c9e1d4c33a843b1707130426f49ff9ca227fc5418aa116c20b645c18b5d1cc2262c4c888931a62205457783c706860e0c6cc8403044a0c6474ac9eb0ee539863dc8e45878e2bba4ffce6113fe2d4c5bd8539166927fe72889ff16662cdc53e89bb1492281454d83470d1e39140e782d912ce25946318c6718221dec17987b90f6a2cbc1c6838b07b60f6431087151cff19045d286d5177127fe4ff8e5105b239fc74a8e99168e26fc5048a4d14fe2d0c0e783470d1e39144b389650ef6318c6338c11167e190417987b90f6a1c5436a86d7071a3a6e1ed83d917753a6674c853915153a6616c84ed119625947228e978a6e2c32722c3471c893a5673f86210a723a4e3bd8b6e9cff0b645408b3916a213b41a38e450ef6259c5a6862111dd39867288e7f166e29f47308a9a9cff39fc5a38a7f153a3a4661a8aea9d1f032c402883a9cff39fc5a98e8b8a6e2c3a73fce7f153e3a2629b8a969cff13b416c8e890a6e3a2c5478e7f11de2624746ce851bd93a2e5888c3515c93a2616c8b550ef62d3431088ef13121ed43878e87969e31b45a5482f839a0e141638253105d3a161ac87729d071ed43878aa70d362a8a740c11f176d39fe3108e7d8ef62a1a73dc839104139e634d8b769cef1dec5b94e7592a21c72739c69b169539c65a48b2b0b6e2cea527ca4f0036005c00c89069cdf0b644774e6d95aa2b3c735c53115a120be36b882e9cd30d643b84e67986a2b9a732c4b5174910ce31584329b370f646cd4e63908620b2730cc3515d1397e5138e5d91de262272dc61f11dd39664288198986b0f1c4e08c350f71395e4248ba49cab39541a4834514e1395653b83471529394e7298341068e2a42729ca71067629ca4e0c383138139467288e53167217145944e538b7616fc5934e5196aa2cdc2db8b46912322445a84e4f85be0c62726c513083214aa725cb510aea2d0a724c5e90bd6006a723c3c10712100a722c76b17061a3c540853914f9390e56086d315793906540854314f138fe5aa8575168d38f604280810bdd38ee5b0868f151d38e6383806d0876195271bc2b70576070210bc2170cf938d602380430a5533be3138cee9c672d342ba8b3e9a0737b46814e31878e0f5c5584ded8f72289c6f64e2d9c5a38be5b986d316c138b65b98cdd16c138ae6d38dbf8da618fa6d2cb7316c22bec1c48cde9a072b2c6548aae99bb188431f4a2b96da1b4c5ad4a2787ae1ee2511cad9157e0b7c1eb836e943f2d845478b6b19ba2b2250dc03300620c2250bc18d01fd284e04f804a941f2d242ba8b3a94172af44f78a90940f144c0b0850e940703ec19649e7803a279a4ffca9f153614e455449fb80d204d24fbc047008a19f24cac1bd132927ce1ac8a9093df073c5f549eb86b22af24f3c0d513cb0c24183828d03d9270616c83431343073c179499d87820cf42014995850607aa4c3c2df07820cf40fe831918b6100a4bdc1cd17c125d63428da492e71f64681496b8fa233ea011c9d50045258e4de896a92c326e44b1495f936225824aec9a912bd256e4ee895c92af27144ad495593b2255a4a7c9e112a925264e8894e924b26d44a44923934a2492490c9cd1245247e4e48920922f268448f490b935a245a483c9c1121524164ce89069177266c4824041805e010201bc997006d024e01288ba809700bc0254027812e00e4013401b8036024a00cc0190125005e00b80928047287c011496b940e008a4b1ca03004525864fd802292bf27cc011495d944e008a4adca0f0045255e511802292ab28ac011494f9436008a4a4c9ff004524964f780229247285c01149219426008a48fc9eb0045245e4fb80229217282c011490793ce008a482c9e5004502260448022810f021c0114047808e008a022c045004501060208022806f00dc01148bb932a008a045c08b0045010e021802280b322ec02c400f9176003a434c8bb10d101fe48b807e900f245c40348df922e237a40dc917103520f648b883c918f253c4634823929e208a404c94f101120164a788049113253c444487f92c621fa401c963100521764b1885c9087258c421483992c620e240cc963103123fe4ba894891bb25d446e487792ea21da41bc975106d22064b9888090eb25cc43a486192e62182471c96b11c523be4bd8dbe90af25ec42b48ed92f6241a454c97b1151232e4c388ca90b3261c42c4827930e209a462c987120909fe462827e915f231445744bd923e12f2418c91f106123ae48f890a91cf) (ReplayFast.packedGroup 6 0x2cea795c4e909d61fea775c76f0d422d02744c69117c5399e7338e891e563ad63b78e851dd63ad45584f2b932220544c488ed1152262c44982d9078e0e0c1a183711b320bd4202836f08062ff408d811f038a072c04c82c504b621f443c883d104a032c2b984e70ab6238c20a88031e3b1dec50c4e899d120b643b78ae709ce3a9c775caef0d2e2bc2744c991102a262c6968d3111260b641e383830686100c6cc8229044a33bc18c876f0ee63a244f54e67986a399c16c8f1d1dd53ca633f876e9e3b187c6d88b1b18da2c7a775c98911de139c3bd8b1c9ccf262416c862111de139c733482f94f620bc29f8a8a905f29fc53d857109ce29dc2dd89e9133e0b6428c83c707061ee44c589891a62238c45488ed06e20dbc2ad811f023a06dc20a87ff10821dcc074833506b2104e18d8a72837306e42098b5315022d2454f81cf05b220bc5a883470d1e1dac4b3877b169a18846a0482f8ee61dbc417877b169920be33f833505b22a040e786211a8226244178aec9ce716d4440c0e10a5120be5aa83c70f6e2d3c3878e72882706e4209888115422aac54e882f0ef62a92417ca71105e3baa773cf0d11de3a0e27a88029ad70f1c1a48d6a905f16ec3b9876f1d06262c4958d2d1dce20bc54a4ee78ede19fc3108643154e1a6c5518a9708ca33fa417c5bb1d06263441783c7132220544c589891dce0b7c4f94ee7838e34c419a8621146227b44d188e31e1a13d44018ee70806089418c89f29dcf20ac4768621070e208436a857308e61b2c1b6855e9103104c0dc88811dce3c72793cc6705ee030447685111a8215bc3af855c9e4b1b8c02c894c9dcf3b9c5af8f238ef62d62790c2251c9d3b9e77385bb168a1dec59f4ee7986a2be461a8ee69e3b220473e8a8c9e33096c43d883a9103104c0dc89ff11022a0c53f8f190cfe1dbc545868d14f13c662dd8e4115161dcc78c8a8518da2a2278cc3350c420b6438787b5131634c46968663088e14ac0708ea906b229ca440c413037227fc4408b4516be16ec730cc3515f1220616c88811cc216d42dd8b3b168618840e7876f0a4e1dcc33f8447066a350449a8cff167a31b45a04e619102398433f876f16ba1a445864e619102398478c8989186a1ed43878f1c9e3f296450a8bba9e3b2bdc57a8c6d15e13c664408e61186a3c6419a8f1b8ee62bda78cc1cf0c420b646a04e6196ba1dcc7308b5718da2d6a730ceb513d5220616c84f90a320d1c73085bb167626fc5268621039e1a3c3b5896718c6319c47786410c860bcc17b80af0daa1b5c208838d1102207278bc1cf1a813986730868f1cef1a4c5824e61868e0b6427c85190ed6259c4b28c6318ce30443dc87b507b60f6438a8e61167628245268b010c42073c41188cb0c860bdc057842309ed39861a3876b12ce319c4768c631cc2150c5824e61868e0b6431081cf0c820bcc36886b707020da43d6856f0abd104e0dc89ff16fe2d1c55684130b6a39dc16c8b61151e073c3108e6116fa1dbc3b985270cfe0cd42238d41126a1dcc3b7867f06b2287c6368b789cc32d8431082d9151e073c71d83470ed635044b34413955a2dfc5478b6108262df47308e769e2b26741ac8ac89cc32c443b78e611e072dac34d8b789cc31dbc33f8773066a29b451489df1cc224c460f89c115f539860e782d90c42350449a86410c861084289850f018215bc17b888f118a232c23286630cce1c4c35b81f70abe1c4476c4d4198c6319c3218d4505ed104e16c8b61151e073c71d83470ed6259c6318c6705ee39dc06086211a82190a0dcc4131cc23c0c5aa8b5315022ce454f877b0b8e17245a68b51068e29444e18a0d16061a4c3b5896712da319c0dc8b4b169e1bdc34a8f138ca23bec5764f039cc2104c78185bb1e232d0c787c54316013c0e2098f029e1b18b4785c4f311dd06e649c82d90c4e23bc27a84f31e121994389882d1006095c0e281b89e1307ec0fb8ba69cc3104c7308f0796fa3c167808b549e072df4780c54316213bfe349876a9df7070c6674e61882639845408b51153e0d1c77d4efd8e1e35de6bb876a9df73bdc4c5880f0ed63be63498b029def1ee477ac3c715d9398620989ff1cc23bce7778b7a9de31dac3498b0e9ddf150c5874e619cc23bae5548edd8a862a5a730ce611dde262c696880f1dba2a2c75a8ac51d261c3c3138b0d0d163baa76ece410d123b72777c7b90f6a0f1c3878ee69ddb1c3c3138eeb8cc63ba62238ba09dcf1dec5794e619cc23b8c1e383830f72262c4c88893101e20547738345199e1dac20182291c813b9e1c18a8b16ea0d0c37b8d991dcb070c3284ee395ee3b862a18ae49dbf194c327828f03d53b6e66084de9cc319fc730898b101e3b6c34a8b751dbb1dac1a38e409db72d9c54283470ed539867308543160e1a545854ed781ea0cb2769c38b1d97072c179441393fe1dbc3508b770ede1a842098b79168216ec5a744138ede1a84553876f0d422de416c8773066a1dbc34b86a10cfe3b2c4c589891322224c69688a9102a2ff43bd8e891da61c3c753862719de198c01e84470a4e14ac0c685ef09523b5c1e3838305ea36641b783710806069c14b8405013602bc2098169174d3b6627a84f3023a2e9a76bca771d6a3b567428ab09da72a1c75a835915813b46221881c9d9f144428780c10c920bd4766c3810f59)) (q (ReplayFast.packedGroup 6 0x16141c787971c2e0f641ed854705b211bc2fb87b5103e009c1ba8271104a21f44a5825b0dc206dc62089ee804f1ed41e383d907ae0f6c16c838f09ee22544478c431196218c0e586df04ee06cc091800900162064648888d0c62206c4348209004d206603f882d111a206432f80268367212c426881910ca208c648802703660822431cbb9104a20244318885174a252c4268c9102460b2c3708009039e18d4104822c89ef0b6473382f5101202ac426812288df262c455880d0b0a0e3c3cb8e1707b20f6c16c85f70f6a207c237837504e22094404887d04b6002400684f688df0f641eb83db016e048c425884d1032219443f88231012003464881cb1cce09dc10488951886009e116822b08de009a244c00f09122d545478c2d1f230d0c57d4c2d8b0620344be88930a7e27bc6168b7c8913003c2448f9115023e5c7cc8fa105b20e3c7cd87b9131626244498c3705ea141c4064f9b85b20e3c0ba83711156224c748c9ef1d213e667cb8a810a8e3e647d08a5113860b641c78fa31f361eda7d1c2d9071e1c6c1518b4f16960dbc34d88ab115e224c4c18d9913de1e5c0e1881716913e665408a51138628342a38f991f430d0c5764f9f85b225f44bb889311c6229c1b8836f036e1b0412d80530396048c7cec0c505f13e6616c838f1f3231547cdc98b1312224c61b88a91e8e399c40683710b123e2c423881c9f330b641c78823105221347cc880d0f2e16242c5881d180b399c1388c05111d3e6616c897d12ee224c4538f8b06e13e5e54082d9071e2d441a38f9712ce259461b88a918221e5c1b787b70d721e1c5a64f9796a22a0477ccef917d13e4616c838f0b0620344bb88a718220dc41b787b70f7231d42da85c30a7a29e44be8547071e3e447cac33906862ac47c9cd8915d13e46151889305b2366473382f51f16071427e884d11c621ec7c7c6c104b53e3606382f89f170b647a382f5018a048a244cf8509113e2649c88c89f0f187c6954f859d0a38c2244c4891e062d427b1c34705b20e3c4b38965186e319c454880d0f2e3a346cc8f4705ea12540e280c50a02207441088031196211c43a862d0246096c1ba4489878e3d8a007c00f09121df45554f838c422a9268ac0e11a293e0631286230ffd122600784891eff1df45a94f7d86860e0c1e382d9111e319c4538c11117e0dc41b787b70f7210140ba82a309763dee09e8f799052213c0cd4f7789d213ac3ff4f75837e09826cdc3db1b353dce4478c67182231d43dc8b350b6a14a47b880f5158d3dc644d8989063639cc3dc4f6f89ca2cda7b6cafb07822b227b5c8cb124e19027b4cf67043214bc2f18f449ecf086422e8f44846b025c04d82349ecb0a74153822c9cc70c6c7088e6301d13d867b08f638a7e2bda7b0c98b1126399c7a382d917fa264440a898911520f1c1c18f4d08060dc41b78d9905ea0b140d480c50a7e048c5108f5f90962134401887b1ebb3d4c12d4f5b946e353e6a78a4a8bfb17f42024bed82462fb412d4f598d3627527abcc6d13993d564e486f713a93d4e2748f518c5a238a7a7c8b105e93d361c1819508093d2e0558123109a22241644f4989ca238a7a3c2d9071a3bce06382f49caf264440a89891152262c44982d9078e0e0c1b8836f05ea100c0558123052e395a244c00f09121df47794f458036005c0224f4385ea04fc1b84f419b122cd279fc84910ee096c1ba80ab02453cf63738f3a93bb1c344ee870f1e7a2ddc5b480d30d2a19dc329821908720112378c6f10ca93cf653589dd0e1e2ddc5b487071e771a543284f398f0e2dc273fc6210e2e39fa797c2d9078e0e0c7974897839e1a3c44b8d989e6f073c3234f3593163cce4498ebb85ea398606085108913003c3be8a8d16fe12242da85bf166a1dbc29480e11cc23aec5af4e618ee63ccc57c82d9078e27044478bb106360d6456344899cc21222799c3391e653abe4c88815131222a44c5889305b20f1c1c18eae9e673a145634e619cc22a32798c2a318a13cbe17a837108061014055813d058a032c41c882c837302ac756400f8372003c54f8a991d0f14f454b48e991d20272007c1b9001e3a1c796cb51162e3c0e2a08b029da71c8433a4e878372003c58b8b3909ce3a1c748cb491d221dba749c8af13213a1e54082d91d26223c465861f1d0d3a4e4e08aec9d231a845a7482f8d362d3a007c1b9001e2c945a3882f0a7e2df2417cb2509ce2a3c4178c2d96c227fe758876e905f0b643b78afb1382223c465861f1e05003e0dc89ff105e003c61685bb0a7e2c52746c3471ccf0b647694c2d8a7e30b2281c2f70ebe140c3214c2d905e0d1c161896518221ee41e38ae685871dac3498afc801f0b0c5918b4516f616ec00787b909570f1c57c400f8b7615c427389db144a0b644c58989131e238c476891d0ab6157408d811f023a003c244cb5f1d761dba161c2c3091216ec5a18f2d0b7616d416c87730a520cd41ac80e115722bac718831b185a2702244c7b9078e3a3457b42c3931223b44c582d91cce2c844eb8a2114ca2d0c27385710b76238c2ae855b023609fe08f811d1d2610544c488ed13223314317847308ea1aec3ff87fb103a2e941c581cb058609fa007c415186a188431287ff001e214447081990c061224255847a9ccf399c2dd8f2d1316224c4e08aea9ccf399c7488f2d9dd6) (ReplayFast.packedGroup 6 0x161451889a3103a211c3b982df066a0c6c54a8fa1095d3b8e1ed83d917493aa661b8c45152910ce002800f155a3ad454f84330bee3a42629c6df12f523de16f8ea888672a7c7428a9107ae289c5d68c530b6a10cc54d8c3711ee235a75ac0051b353a5e1b7837305ce048a748c7b9078e2a526cdcaa9180b3b7454f44338f321e541c88393086527fe2da8d8891af3624548886985be3dc22fdca33002e006c00c892288672a7c2e085c3146227b44d18433174a2ee436c841488671c5c20ac787154900160078005082a2a3c7c88a8f1c7e20344be889316aa27bc5b08f0113fe2df220ac005001e21a419a8415150229fc79f83bf07ae29cc74b8a81066a17ea20ac869000a003c19c8347082a235c79f84331685105643483470672105446bcabb1d0a2d4220ac869066a1dcc20a44339d0a2ae220ac869066a0ce41a3800f000a30141ec83db077e0b645a18e4b13ae28845328ac5101a25f44bb88fd118a30443da8ed7166613b429b88e30ab6157425a8415023e2e944168d9b0ffe235c21985229c13160c7044869800a003c4348a8114fe3cfc463c3c714ed21a600282d9001e0e3c4348b391dea231c4478c1f114e30444c183710f72153440648c79dea3a4459c82d9071e2d4479688c7101a3e6444788a71d693b1e4b3896511523ad660883710a9a1ee2434c005001e3ad44468f3f137e28245268f0f16863b1c4478c1f1822260c43487b89d8f3cfc4f78b3b1e7e3baa75ac3c71d6a307c4c1880d0aea2baa75acee3078e3b1c2dd89ef1d693b8e1e38ee29e7f15d42dd880d091303ac3dc4005800a2a3c7c88489000a29b44ef8b550a8e0b64007838f1e7e22347808b7d1f36223c60f8bb1114e260c1b8836f101a1e5c1388585101221347d0831b1d0a2b227d0c1710162048a7cdcb251e022df444682d9071e0bd47cc897d12ee34c445383710156032c74288351592211c18d817102453e661c782d91f2f0bd4060880d1e8715bc2884f3f800a2d547808b7d1d0a3db275dc61f0d0a190a628c2d91d7500162448547001e00145408ef51f42206652889c3141a0b641c7881916a23c6c4be89771126229c60882f506e21edc3dc8c55027e02ac7d1817518a13cd642481229e370b641c7880d0f2e125443188d5028605341b88ef985ea243e44988aa90332c5c52889c305b20e3c40c890f12ee229c608837102ea1ee2487c2d9071e20343cb856f092a218c79988d51156050c1b848d58b1a202448848199032231e4be880f1df1206658b838f112e29444e182d9101a1e5c2b78f331156002c0a682f5183e25c477c400b892a0b641c7858d121e244c488884700b2399c13886db111e307c1ba897102462fa4004800b016e1a2446388ca800b12242a3800f000a206446a83351caa3a5a74cc019122d3a5e3b98a8a91ab267c51682d9071e223446a87b9131626244498c371152366417a880d06e20dbc13681a90156161441088251012217443e884d03aa048c66f807b04b5235644689e9145a0b641c785c30b8223544be89771126229c60882f506e20dbc3db80ab1e61206640c8335068e0d0c78d4e7b8156032a72cc01912a930163b984bd897a2b1240cc8190a8e0b641c7888d180a30b616c838f101a15bc46a8f350f71223616c838f111930164be89771126229c60882f506e21ee405585c31d59260641c80ca91ab17dc406481990320d0c573481985b20e3c40c8ab510fe223670b897d12ee224c4538f4290ff29144db854705b20e3c43f87b9131626244498d31186e22a418d880d06e205c42c284f690ff280452289b70a8e0b642df88691626206e61b8f709033151c40c8c75103521a62e085c305b20e3c40687970b0a218c5dc8825174a252c43487b71316262444988a909ee0dc2434c2d9071e1c5c151836f0dc222ac44989ee90c70b64602481f9cf6032a40dc30f0a8e009c2da87b910333abc5734005878e001453b46f58b6a16fc6c48a7c8bf714e476b8a7c800b12240078005066a1dcc0078489000a0d1c19a85fa8bff1c3c5b345fb87ae2b141df8ed71d2e2cca26bce6105f112f62da85bf1b122cca002cf850009115635e825a804f2ad46c48b12800b20641c782d9000a25f444982f51b32070c4f78981123a25dc60883c707b20f5c1ed854715ee150c01380550276161c0a289fd0a86115430184ad0de911564078be90cfe16d422a8d891721115651b89a9157a2f6c561419981ea0442013c54313fa0e3c4be88931b3207144f782d905ea399c5fe8981123a25dc60888a712fe0f641ed80270b0a17dc27b8bb9103a1ed41ba8ba510ea1c5412d4027878e0f641ed8027177221445d281990b8201262568602804f0f1c1ec83db05b20e3c01387b50092135c38a86031e7e3962024c823174a20ec79f80cb015e02ac47186c106e9009e2a183d907b60b641c785c10bf6208c4058ba51076234c79f80cb0db2002c05780ab0092238c1ba86c5092d00161ec83db05b20e3c4068e170f2e15bc2c28819004e224c4078bfd1b32399c17a89ef038a2ee441288090182235441d85f70bfe12f4065800b015e238c0028455174912f62888b2088ab2fa429c85430d121154446881f0d761ed425e898e90332994318c5431481009e74c802688df366473381c5176d009e1e389af13f2009a0d9c4390a1d009e4c588ab101a)))) (q (q (q (ReplayFast.packedGroup 6 0x2bb41e3834310322c5c27b87b918aa1edc7d188c712fa25dc4c18893114e20547a38371080a05d47bc48c794a20d0c1c78a0d0f2e1b447be89c117d62d240e18eb689ef0d0c1c782d9131626244c88893186e22a440a8f47101a0dc4202857b0b1205a427b481986860f1c1c784f9118e16d440c85471ca214a437a80e11b223cb2463c343078e0e3c16c8e570f7122360138b4e88ab06dc22a46f585b215bc2a6851106e2030477c45f991260bd2161c1cf1f3a3e020dcc7ed169d009e16c82c3071e009c51689e9037229ec2c1880d12fa25dc44988a71822231c79f837106de1ee463a8c550f6e05d415185b514fa2e944248f8b14ee0cdc6c48a728373009c161838f00fa0b640dc8f3f151229dc44687b918ea16d453e852901c21bd45398337063636445d885f9117a1012446ca7714fe13e41c789891d5e30dc19a87750d422a0c66f8787150d21fe61b889a8373231c013c2c3071e0b640dc8db11e7e009c2c1880d12fa25dc4c18d31114e304440a83710f7231d462a87b702ea16d47ca8f5f013628f44ce8f72804f3cfc5738b1506863abc44687b918ea21fc2da80269f2b00ec01e8a05064236244f84f5f85b225dc453836f05460dc44be88931ebe01fc4118ba510fa21347cf84eb1eee048c0e28f8c9f2710f432a4f7f98fa20326d8c3c71b622b9a7b9ca351b1229227b0cc7d05e93cc658f8eb58a7a2c2a616c583163d06e6161838f0f1e01f416c800509f21fe475a85b50b76170c2df8f311f2a2234616897d12ee224c45382f503720dc2798c3c71f2638c275ac4f9071e0b6475a8f3f0f72262c4c48f31112630dc406856f185a144419a80c105f2073c3ba86a115dd3ad61c782d907b60f641e38e31135e28f44fc83590eea19fc350869b15de2bc457281cf0c3e35fc4148eb512fa24ac44986431a8a0be26bfc719089635fc6484f5f805200ac17c4f2f8aea203278cc53716153ad61c7880d1c2e1e5c2c286df1039395e4c58989112630dc7cb44338d2e1dd2161c2c3000a01f454687ed15110b0e03e82d9000a0b0c2198a2514d22c8c57c87f9078e0e0c1a18f190b76170c2e085bf166a3dcc75a8f47158e395c5d68f7111523c3a78cc343078e0e0c61a87b916be262c4c886a1112634c440a8d99080608947278ac71e270d643ba44338fda10cc16c8b1f168228744e98a6115ea3c4c2dd84e70ae20f1c1c18989115223b41b78cc51d3d10ce2a38433131626244c888a9102a224c16c8b1f143a274c57a83c707060d0c7a6840305ea36641b8836f1cce0b1405581c51ebe3e2a219c54705b22c7c50e8a6115ea0f1c1c183430f7231d43db8c550b6a2cc46c48ac31ee2319c4548f471e1d0b0e16c84f908660b0c51289db168a16ec57c83c707060d0c3dc898b1312264444988a9102a366417a8e6706de0dc420181c50236047c1628f18858713e403e80050fda0b0c4c589891322224c40a88a905b22d0450e89d315ea0f1c1c18343080a100c17a8d9906e20dbc7338197058a02ac0e28f19819620d443a87fb1e1a096a161c005058601f2789cb4118522bd277bc3c70f710b0e3f682c30f7216ec5a0443389f2151c219877d1dee3cc457c4ef794d2289427c82d90f7231d462a85b50b862cd429480e11b122b1c19c831b1ee23dcc5d888a9117a3cbc57c4eb58b6a16fc7a04433800a10cc03e42c3878e0b0a219c3c715f20b0e3f68af484ff1b9c327407d800a01f43c787f680fb3bdc4c58893101e01f45a98a8116a20d1c3b5867f0d1e2d245a786f71e2501f677b807d05862a2c007807d1dee0b0c5908a651442275c5bd8a8b131223b44c5889305b23d1c2198eb51686139c2b888ef0ab609fc2ae44339dee01f41618b211516151c7b042c39316203c21983470a7e0b0a03ecef709f201f42dd8fad1efe2a2a03ecef71f363eb45458b7b16863ed45b3800f14ca288427c8991102a2624454898b1a5a224c16c8e6715ee0f1c1c18f4d1e5e0dc41b784031b320bd403e811b023e07141148225019633bc78c4fb59516262c4498b7515ee0e0c1a18c351b322d740e18fb38d2a1bdc3284fa98aee3ea27d8cb6f0c422d727d6ceef1dee3e6c27c8fad14fe264440a89891152262c44982d914ee39541e38383199e0dc41b7840305ea09cc08d811f052e0b240658faf907a222a7d6cef71316203c1a3876b0a861a3c33f889316162c1437b86510386333c5724f9b9dee262c407877d151a2dec1a38ef09eff2bdc798c3431d5d3bde16c8f9b15022d441a38ef70b6a3dfc7288d8915763cc42948b0301c21a4c18d8bb30ed53eae60f869312e21daa7d4c11b0ab93e9e2ae848d0ac53e6e7cd87b9078e3e9c57b40e781ce148a73fc7151cfd277606082f70386073c4ee8b5e9f4f3e6c3dc83c71dc13e9610d867c9f373e6c4488b7a9f37150c7cd8b0e9f431a240fe876b1766393a7cdc5430b761df45804e0b85b2382a73fc1cf0d1e39fa798c3d71e5b362455d4f0f85b20bd41b8836f018a05d47984eb58b762c5429f8b429c170e347054ea9892a2ee2748c87704b512be0e282f6886714fc53d400f86862bda002c00f000a2ab42198a9f153a15d42578ea9131112be54f8a9d0b763a42219c005001e2ab454f85471d6a10cc4c589891a6230dc4548ea91d0a2a4416f83d7095e3bd61c8879704e20dba257c3d70b0e) (ReplayFast.packedGroup 6 0x1e9e2a086fd878e2b9227bc4e70ab90da61e38af7078e3d74002836915ce0d1c1e382d909ee1bf477883d7158e16d41a382d912ce319c17a80c11f362d142e28f408dfb0d1c2d0851101822b947d582f489ef0f1c1c085b515f21fc42d08f731e2a179430b86fd0f590da61a38f5d05b2001427b8a69148a1fc42d0877d149a0da444b8a550f4e1bdc3d64369868e0b641c083690f5a1bdc52a81cf0d1e3c9c481c9670ed513de1e38f5d000a13dc5738347078e3d7416c800512062be43d3c7f10b423dcc2f287a71e6614444c580c102be1ed417a870d183e25c43b5867f0eaa1d4c14484dd00d9240e1e38af90b4239fa27bc347078e0b641c089f9120613dc407876b0d262b9c77185a1161d3b8e5878e7f8fe23dcc2f287ad18c2277606c851092070d1c4ed89b717fa1fc42d08c1f0f5a25c437b876b0d1e271a27bc98b0f6a24241b4838b071a0e041a383c707b20f6c2fa8ae709ee1dac349868f1f763ef474d880b1f4e240c276854489ef0f1c1c08ae713161ed4484836907160e341a382d912ce319c4ee84f71dc63a6c41b8fa709ea13cc06584af0ffd13de1a38715096a157c2b784f715f21fc43d686f71e4527764b38c6718c60f5c1e3838115ce262c3da838b071a0d1c1ed82d91f463e5c73f8fb51f6e27745634f97878e3e5c57c4fbd8e2a3a845874fbb9f462c3c7dbc7f10f5a1df437b8b3a9f6b14447d1c5a10b222d127aec04b15113d46773836e978f2f1c17a4ee7835209b412d446f835a0752025c04b08de0012161c2c31749218e0a188d4902f070c40b46f591aa171c74d446f9dce3e8c53089d3143a1bd47db838f05b211bc4be89771126229c6088beb05ea399c1b783710f6e31540e280c502ea0a8c416807f100621f47ae446f871e0b6440687970b12162c43188251772252c23786e113de223c4538c1106de0dc43db8c5502ea0a8c5d2446f85b23c6c4498f5305ea03142374f1b9156262c7da46f59f6e2c7c53089d3143a0e3c16c85f50dea25f44bb8893114e30445f582f51cce0dbc1b887b718aa071406080ab02ea0a8c416807f10063e6c43e8b4104b6155c7a846f5963e29844e9838f101a1bd478d4fb98c52238a773c38f05b217d450e89d314c23e8c3dc898b131230dc454880d0f2e3bd41b783711dce3ede1a18af49dcf050c24a882512962084449838f05b227bc5f582f50dc2071405586bd10063b9c7a988d49f6b0dbc35c87b69ec7259c61b880d071e1e5c24a8c67068e382c454889707b60f6474d85c71ec6002a7d6c50705e93e8e1e38af49f3f14d45984f918afe160474d4ecf915e260a748c11f0236032a4c3c693161506de4078be880972a2402580051f222ddc57a834307060f1c5308a1d05b21df45a085c70b92261c4478c67114e304445f836f06e21edc201855705460b1c4658ba50d8206dc74849878fde1dbc1a1838314c2274c50e82d91382366417a8b5b038a3acc7678b65163e139c0628e851586261c0fe82c51c9e2e9444d87ff0c5223ba7cec419087d3e6e2c88510906720cc2e74f978ef61df459f4f958c4234aa7c8c04b000a3e445bb4ecf8b423b3a7c8c7ef15ea0f1c1c18343186a1ee45ad898b1322224c69688151b32100c11482250ede1a5c5b28cef1d3d012e0258a889f1b17742ec8f449f1724b44644f7d807200f45088f79839e08c261fcb090a822c72380c701187d3cfe11a81cf14a917962f28f3e9ee700c401a89b90b42145a2f2c0a1014a179430e4f5f8a822c7a79fc0a1014a186a78ac5a10a213be62ca85d10c2d248e2b1855b023e046c2bc8bb691af0b641c68f8c89ef073c73082f6882b1df45a0404b8096003c16c8b75143a274c5308af516160f1c1c186930ed6259c4b28c67115230447338ccf05ea0dc41b78c550f6e07140ba80ab027e0a8c03f8823174a1ffc43e884d04b63c3409142279d7a1ee2025cb7515ea2c2c3498d6a801f0d1c007400586ca012c5568a71153e001427b8ef9152a0f1c11385b50b7616fc54e8a9b11ae311461b8d890829235e2b7858315321444294850f0a4e02e407980d9020a04d4790856d098e324a20ac8d7067a2a42113ca95078e0e2454f8a710f72262c4c48991125634b461b8815188a1e5c2b785830aea1b4454c8a9d152e143c288842101a2036420a89231e2a3c8455187750d42089c55049239466269433f86911542194421c843b1246077c0364415878e2a7c78a8f2115461c3c20a4f218d361dd278ac3350c03180420242278c3e3aec3328225044e100a77cc04b154d3ac62c38eaf87261e6272bc27b0f2d36c61c88796800b012c0028aab09ee1fb45534d9b85ce0dc24cec1fd1c9d246e31581f70cc9231e287888d8836126c21f44f79b36012e0028027151e13dc7c8804a9033246c301404b951e012c5b089ef183e260c4068da50f0e38fa025cf0516fa0e3c5378b5513c2012c60f8983101a1e5c2b785830da22c94288850f01a2036421c843b129e01b40ef8eb10ca1012e5aa804b164a14f4588404b951e3c145be8beb071e0b6417a80c10f1e2bec3fc86a11e8620343ba897d13060d6469888151592012c1e08f2089ef009c0028b7f09ee1fb45bc404b951e29bc2058f150326012c08a44f7804e3c1a0dcc0c10a2901f605480e8804f0b64002807d004e28344e18a51150206e45a9838f111a)) (q (ReplayFast.packedGroup 6 0x16ec82949ad936226a418b89e1079a01944e287d90732402c3cc8d91130620544d643178ef20c5a4e8c4b70cc526b64d889a9066e18368038404862f019403081a3002a004c008895b13a201944e28031005e005400980111ffa043407083172012255218bc9b1073201944e287df1352005400980111b660d844dc89170b06372c16b833712fa260c4498d31102a0bcc675831680cb26a416b89b1066e005400980110c1a256c1cc80650f9a1f744ec89d51b66285c4dc4065935a278403289d1936240f44d4406593520b5c4d883370022004c00a860d12b60e640328963135a278461280e10636364444d856f18ce367c7d689b8935b26c40088013002a18344ad839900ca26a416b83371336265c018802f079a1f4c4d6831b01c204340c98405118222f44498c1105ea1edc62a83df0152398a4d6c7d30732266c4cb8025113634c461b8c671182262c5e58d7305e6414420287b90f6e315413d849502920a740b78bba8c1b26a416b89b1066e00c4017877913c20f347aa85b5135a1f343068ca91a2a04324d6c77913c2004400a801300ca258c7aa85d1120e3dcc27385b5136226a41e682d7066e266c4cb80250efe1dec4d689d1070637a47b88c67115223b478688ef1b320dbc317826d0d8a248a6f4c7d71bd13d564d889a91ee6004400a801300ca258c16b83370efe1dec3be8529135a274448380e109ce3f6c310803500663d526f4cff313b1019603289e10ef20054009801112b626c41cc904f00ca27843f48db3206e26e250bcfed0edd0b0e2b7861680cb285c00a80130022413c28c904506c2245c6d989b909ca26a416b89b1066e0f34032895b0fa63d643db8c551bd20b0c7f783188587266c4cb8ba511fe1f4c1cc8025113630dc63388ef17961e6417986b5058609ec2c486e09fdf005400980110a3241141b08917135207f40fa899b132e26c43e983cd1eb231546f4807f12a22e943db839905ae0cdc018802f004a0c6c82580e3021a1ffc0c9840511823d4c38e4f5987320f3416b8337131626447abc8931a6220541798319044a4142244c7d30af617142448d7280cb26c44d483cd002a004c008904f0a3241141b089171b6626e427282d7066e019401987ef1eae24840fe8319113623bc30f8fef13913d5e7ac876e942f00540098011209e14648228361122e26a416b89b1066e0f2416281f9063234c44608a1713c241444ad87ef1eae414e3be89069eaf00440098015136226a419b83c90a3241141b0891705ae07e418c8d31131617143de871b1eae2752828c3990fa6100a50bc9a913620f2419b82d7002a004c008904f0a3241141b0891703f20c6469888c1058a36cc0308031005e01943f49051021a285c30b87790f0616c2828c015002600440c9840107324062827cdb31372005400980110a6a2552072c2d7066e0f2c072831a9de70e5c7794cd1866e0f04668504d91060b22825c9a905ae26c419b801500260044070831b20930f041e6890b208f1e144f05045806200bc0088111022a410e0bf80fea0831a7c3ba503f8f723154419503d8022005400983c120771e1448550398326185a81bc9a905ae0cdc7f9c015002600447f950359ec21e5a819c21d0cf940c638a8828a05f00d4019867f0ca540b625a856287bf0f7c18d902b82f21ee2814c6dd1e6e409e2488794a04b02ac090500ba0162712811c0130022005480150218ef6252280fcf0f11a940762078478a037228418e50198ef2256a45ac809116a0e8a80bc76b119625927a6c3c51e9940561ed8e0ca02710240a384029eab27247aa8654a0231c343dd500f83a20e54179500d87ba38443db500b802a004c008856f0b06367c4b050098a7e400a803c19301c200c4017810ca00b0f3418c4bc98d1e073c5e4876a833306644b150039b662582800c823122a14d42e74fff8cea19ec396821c9ffb0184018802f1ff7045408880f303453fe631186250ff53fde1b087729feb07f41164199806200bc0cc4ff38ede008c7f6c6a11fda27227f8c115022205fc0d14fef9eaa3e4a7f6c0150026004434d86a71242245c7c389b49fd7031c7f4c42d084e2eda7f3c8cb12ed3f96078810a9fc7060c0d14d4b83a2352a7f0c35f1fbf036c1834fdd88a2114c5d343b387620ecc0364fdb87820c6c7ecc8a10ec93f5e0e78a8e9fab05f430a4fd3853e06bc12c4fd183ce19427e7c3990686073c7e64d81879a0b5c6c08bca9f9b24ac44986411f971d841794fc9891610ba7e3cf8b0c7d255e5298019002e255a7e2c62505b6238a7e1c39f0dbe1e5a7e0c62505b623ba7dfc35306553ef601f8bb91f7712dc0bd8ba49f230c6c152831c98931444289816318913d8e347876a9dc716843094e678b6a184a44bc0190036010a3d3c5c71921002e00583c70f4d1bd61a3889686d31c8433b400b86d20e3c1e383db1eba00142fa800f147a27e457b89af112e2bbc5728fb70d26259c4b28c3718ce22a4608880d0f2e2fac7338e0b00163e4436886f503863d8c6bf8ee29f3330dc6338f989f6f1a4c5f446f5892a209437a894b0f6a1ad43704fb58f0e368c2b64fab8a563e162668c9286d33d740028f8506d13e9e210850e9f0b1fcc7c24fa385ee3e5e60b8eba9e8310ec69b4f278b8e1ed2778c42103710da61e383690f4f1e9c57b4ee39e762bc273fc54115c9) (ReplayFast.packedGroup 6 0x2664042851920e6185453785b50ba2289c7b88a4f131630dc4548d31101e311477a8e051f6e15fc2c08801059134866098be899eb179467a87fc8bdb34942f68a4699eb17946b88d0514d6412451f90710b5a349452380a50142020c040808519ea292c69086150b6a1ed44c58893101e1dac7db867f0d0e28bc52d904b146e144406080db0bf641f61cc907b85ae0bd2824c5e51a0a29ac38687850f1229bc52f870f14c6296c3f98a6720f635d42d68d25148e14440608d25148e020c040808501b641242fd507b814a028c36886d30eae1a5452b50499a0a29ac51f83991a4241c481a8bcb05ae25f451b880f01ea3edc8248a2e8b5b349452385910b5941e61ce90778b161e62692cd6f1a4a299a02dc0a1013e016c08a81130172037a83ac33f063d41ce05280a1149632c42ed8614a0e31f342f24d39814a028c3948d38a0df0784185506d8e362f526b7cd6f0bc941ae1c48796a0d30e6c2014d1f878e31325cfc699173d1e9619f8d1f0f4a292a682cd050bc9419e13b8402a0cb0ccc11f832ca0c71b4c32050618142027c19a810b01da28dc19f8a3ea0bf156c35b87b4a0bb150c533505b8a86294a82cc53b1495415e49c898d12d50eae1d58404a0ab14f45234d51814a028c36886d31aa1414e16f8f88a09f13b472e89a4a097028c04f821306aa0932824c0a1013e020c0408085022604341ad8355018217ec51b82d7073240d2257c2db095d0ba640282e8a08f045408980b901fd411606d851084970834125503d8c861d8417b503b87122aba46dc691039e236c4e05037955e2b8c6c28adaa05f0cbc4cb832ca0170c24182815f2015408e1829021874e0ea4036501986120c14328865302be1294805c29100d9402634f8c18931f23ac4c75007894e058c0364e8389e63a0a801c56d0f1605f40a881349ffb24ac4498fcb0c853fce34e8fef842219da673c6dd19cd257651b8019002e006c4ae45fd8bfa17dc3cc45fd930620542fe4fed8f6e31540b7829d17493f6e7d68af90fae2dfa7d6c7cf0fba2bea6e2caf915c237145634f8d805a00ac3234f7f80620b844014f7380b225343704f698c723f2a7b3c2d7066e0c621d9cb2d133a2b42008c01107653d560088f8c912f004444b470180221c02624c01118913d160088f669d9700447a24e3980223da271ac0111c7102260088088810f004404340438022010a045c0110115011600880449c3b004471a40478022011a4fbc01113ed37660088dd88e0f004438345a78022169a6fbc0111c3931860088c6097b700445ed406d802201b2379c0110de537a629b8a4a9bb7129421f4db38b8a1ed26cfc1550269098614182609b270cec16b8ddb0ed51e761cc879c83332f844bd81989b2307ec7b28664838f07340ccc1c7176d0096008804500860b5c16c895d1b26242a00ac1c905b60bda009c3571bed004600a80130022408c01289550a822492012d023002a004c0088d91124a009400a8013002214cc0cc4d9186b2009268ac6a717dd33ae7bf8bea997317146b54c978d3a31da1cac39503a20bea50dc5e70a5127861c189d985b225d24e6c5c90f71272607e83329373172c64849b58e1e1eda4d8c4230c46190a451c0e1114526a61e88bba934b17143dc416f82da05bc3dc499b81ea31924cbc2b9043d18363cb83ab986e22fa14cc1f30665018e2b7879480670a9401940618362069c17940338532100a018c2e309d623ba017c0a9176d009601789a5136226a400a80130022018416f890b00c6256c67580110026005401789a51352018416f890b00c6256c50d803100660094184830b20160e043cc897d101e27241af89d8806b032428540258022004c00a8023005e2694018803306160e0418489b113520eac4f083cd0022004c00a806105be242c031895b05c20b8c3b08a1b1336265c012860d0f3225f44bb89831a5a203c6088815139231543db87b9080a100c4ec829d02de0d743f98c6d006a27345d2891712421ffc65c8667089226d2306c02f134a26a40088013002a018416f890b00c6256c2b78d9f137215ec48380150022004c4d482df0f16242a1d5c011002600544d4806105be40ea031c03100660eac1854061802a004c0088061135241244d84061943600bc4d289b100c60184018801500260044019860d0616325c4ad83bb19d71f4c8234c97802a0044009802319d6276401789a5006200cc50d860d002a0044009830906ba245c3e689a918da325c49081fd0632227c49c877913c233bc8104ceb943618344d88015002600443eb87dd2032278250dc02f134a0cd450d460d805e269401880330c1a22844b889c919d6276201ac03500661a84329460d802a004c008860d1182203c68a8955139300bc4d28031002a004c008803306120d6c48b876b0d1e40bc4e44d15805e2694018803319d70d7c1844a178af61e624eac7ed18d918364d4831b005e26944d8803100660c2c1c0860c939b00bc4d289a900620054009801100660c241ae891703fa27345f889d4938b262c65949bd872a3b2a18bc39505e601961398402805f004400a8013200600bc4de80650a622712017c065062e03cc0308031005e04347f18528935b1a7433b43178022004c00a89ad12b626c44d4831713c20f3403289c50fb201840d182d7066e00c4017810d01c20c6c698898b0f72))) (q (q (ReplayFast.packedGroup 6 0x92c52385ad14a634f42d68a530496291c49985ad14a628fc3ef805b013e25dc6088c370106020404280a1149614c45378d05079a293c3c58869147514c602e8cd314ad093e3508c308143092c400409f8b5a294c51f87df0496343c523405b8b5a294c51f87df00b6092c52385830f2a0cd451f805d14ae028c04f897d101e02845338349145e079c127867f0f49028651f85ad14a62414517833d1265016e12580a1066a016a050c085010602042fd824b148e16b452985830a62292c050897d0f3a28fa60cc7d10f29028628c88931832299c0428083010217ec02e8a570142027c7ad82d7147e0e6417a80c1021a03846c08a6f19a7346c6188a629833092c6934a5f871e40d23cec7df0f3924ce2988f5a8497092c533893300ba295c52dc6a520b1241602e8a570d4a028c04f8cd28f7f1704648424b983224cc02e8a570496076c48280d120c21efc02e8a57183224cc12581db120a0344838424b810a020c0408d510bf6092c52d893300ba295c051809f1aea297c2d68a530fb60cd41aa8d61147e28dc3b5839905ae259c6338d709aeb24cc6ba83350f7f0d5451f8a37010a020c0408d510bf60b5c1cc85ad14a61efc4be8d9d1e651efe3df85109aeb24cc02e8a570146027c52fca5f049d3546499805d14ae34660f38ccd81b632c61ad83089833017452b84391aea1464658850e94bf1a8c53147bf8ade16b452987db0f29092e02e8a57049610e460c8d190a1d092e52f893300ba295c34c80850496117c666424b9266297c125890500ba295c34c851919621efc60c4ccd999a19d23dfd0730f7e1dba125c05d14ae1a64051809f03b6092a661c56f0a1d297e53785ad14a61f44499805d14ae1a64051809f1aa228ec52f8a67198628dc80d8a27131230dc6f48a3319a7079c6694de9871e1e5a6a8c5ad14a6290c6f48a431266017452b86990b5a1464658878b1c7a416c6a88a66a0b716b482d50738a2202e4294505986c21dd280dcd190b5a294c2da85bf149635462888775020a14a26a7c3cd1ecd34e613c8275045933f62ba8a3b195b1e2c5274933983224cc5174bcfa03624f2499cd1900ba295c0418081010a24cc2fd8a630d4230c45378a3f17960e641a1897d11261dd41ac8a370a220b5c6b8405d80ba29bc60c8bcf148616b452990551a9e021404180811aa217ec67e8a63195a30643538a2f00ba29bc69c8a5b09b224c460f81cf1a323a142888773146e030419a8c8e9aa331fc60c4d4f80ba29bc82c8d511a9d41c6050809f0229416660c805d179e29ba825c0db061541261cc8fcf1b1725f43cb4d87803a037a67bc3c119ed354602e8a6f1aa2298a6c1c40508160a6c1644cfd80ba33f2656c05d14de18cc05280a30eb61c8c6564d6f85ae0c7269cc7e71a71354e010845e9a9f1de45354d3f8e362f5415289d490d70c74435823080bb017451f4d3b9a5a361a692cd570f6d344e35387749a1f160c3ca405d80ba30642d68a531b16353a67ac27704fa102a60cca6714bf16b469f49e384ea0b224eac61f0cc91e962d68a530ed614e43d2499986a63c824b9c6d30c42337c320838103860c1249bc5751b1d02560dd81ec80bf0d247b1405d8b5a294c3ec8a37012a28bc19e805f049a296c02e8a671ec625946088c18849b0f3430f868503fa3784332405d80ba2754531405f80ba28dc04a8a2f067a16b452987d90e1a017c4c5880f1ec6299c1268d3b14b5093653187ed1a1d017e4b9805d946e0254517833d079a16b452987d90f5e0294051808301020214535805d00be1b4c5318a5f049a1d5c3ac87f70d361db452d81fd126e262c6828998926f0f34050809f1a620c7c070811280bf01745358a37079a020c04085ad14a61f64042879f149e017c52f8a63126e1edc4c48c370f2e0e246c149378f5e16b405280a30e1a1c3c3ab875914b61a6c3fb405f8102020c04285ad14a633d451b405d94d618cc02e805f0e1628dc0408083010a16b452986d113c5093638687210f6e296c4c5861f0d0a07f449b4095946e18cc2d68a53014a028c041808100ba021402f8a63049a1c3404a8a670d4e1d6c3ab87ed0da21c2c67aca6b13c71e7c4ccc787149d1e7e3ec85750696341204ac5ad14a628dc3ec8a63049a1c3419f8cf512ca30444b38c630ece0f344f1809513321e7c52d861f0d021c6438d8a4312e629ac6738e0f195220a42fe839b073a20724b9c5ad12e6294a682c7d90b7632a23cfc7af0b5a0294051869d0eb61d5c3cf87f6849b28dc2d68a530fb20934533833f1832262c4078cf59aa61daa60cca37079a16b452987d90f6d093651b83cd0b5a294c3ec87b714c61a9c51b83cd1316093460c8a329003344c52347fd8d4e30622f2c5831889093669880a3013e3d9c0f98361049916b65218d25148e33d451d85e505b228cc2d690448bdb052420245e5947e33d451d85e520e216b405280a10c2a16d42f6898b1dee1ff22f6cd25148e200451b8a3f1ade299c2f68d0514d633d451d838920e2028404f8893101e35c43b581150d260d545174801947e35bc53385ed1a0a29ac67a8a3b071241c46928a470142027c1e082df1002391c46088931a620c6c0708d71021920066b78a67100241626b8c0c105ea036c519480199ea28ec16f8a3f078235bc53385ed1a0a29ac83885ad014a028404a80830102) (ReplayFast.packedGroup 6 0x1cac3968d0e85171d6c3a9828b05a543ee42e8820a1f30d3c6f950f788b6117400b8046a1eb006c00b801912c5008e00b8019004543ce297845d062143c63ee8b68a1df086c7a2852ea1db1cc43978896a1d70d3c65c50e980da439e21d850ea1cb138430a50e3960a2c3c5848ce315c9438661b8dfea1bf130422f4dd385a6374a86ed08f0a21436e61c8c44a1b3086c1f4832aa0171cdc39c8d0e90c307a48058654853f069c14f826d10c140c638b9030a1af1f5401350d58a822c123a8c7510e920a4a869c51116313aa61cc803308060bcc18b822510c3081c43081d4805f1f4c1e6865f0c5200ba13bc3990fa623044be898b20a210145e58d7304ee3fb40a48ea885870e64460897d080a35cc0c982c29163100c45882f29e5f1f7c797402f87320cdc16b87b7131626244c888931a6230dc40a8319063635cc5d5831705ea01840a68495005d43461428264a19f067c1f580f103214336387897919dd432e61b8c44a19307641824c419382187c6204ea38cee3a8c33d50c787120f1c622906b080a100c2bf858120ce2ee47f650c5901e1daa12fc25f0031430e0488e3708be19f2105c21904161aba860c6150e9f1d3c30b50bf8e1e2cb21d7c3af075a01b285ec4731775350e1828d43061526163108cdf0da6261285dca7d06922ba2663c7b718aa331a833c27d20cd019613c8064a1730cf417081f5200942de85b8a830d122d5a85bc6810d1e2a12803cb5f0d1e2a3202dc05b200d402e02d900aa047016c811501980b64062008c05b00213d5602d8f54912f016c44b470180b61c02624c05b18913d1602d8f449c73016c71c4e3580b638d200cc05b0031005e02d80168037016c00d4e4980b639226ecc05b1bb11c1e02d87068b4f016c2d34df780b637da65dc05b1975318602d8c6088af016c22b4bdb80b62f6a5e6c05b179901b602d806c8de7016c37950b584fa22d25dac68903fa2ed43b550b38d0207445f0827d05e542c602d8081002e006c00c80470cf142be30f86810c7d166602d859d0b3201b2856c15b1fbd42ae1a8909b81b6426a831c62120c542a61aa8ed6a14f0a3c1854e5980b6006c72c50a5899a1344684495580b625542f585e9002d255602d85eb0bd200647248954a147016c0f38fd10ca6129480550a196f20f3457a509f8ec20c7284ecabb03fa2d2a810c05b2041426e7ef830921330a340b183baa12f0a44147830ca12b20dc42850938b06363a74cc05b00363a62638c05b065e19ec63886769b232dd43ed8b4e874b1f7457a4275867207f4342861f039e190c493893117ca2ec44398c1f13aa199c18c831d1b2208b417982f7097205dc13a83f9029620a41d2509185760872847c05b0b3e168c036508d8f76422e69789d4a11320dc42050879fb62dea842cacb0fae2b7a841c1fd0d16199a20ec4c7083a11fa840c0fb066541fe0ed8e369a37061468d50738c2e1d3430a50718d2a19da830c57b0f2941763878aa4a0b72aa482aca9b0a762a5a812c2c12025405e310901690c3218442d4dc185be370280dc87510393fce2b0855b02ea40927eec2cd0eb13f2607c80869f77067c30d4f7f85be23bc7b84f7593122eb27aec3d705be0c827adc00515253d063ca80eb19513cce14082d29e3f02d40904f099aaa03ac8354d5d88563572765c21b0ced38f61eb8e2b91de26243de4d599ab2363a711c4cd010536fe2268d9d8e1e36826cad06b1b0303ac77b4d758e1e09326b8cc11118a1ee43da855b055212d46634d698c4236fa6b0c44d1abb1a0c6d04d5195260b7c5484ce5866e33926a5cfe70f29351e56b81cf14e9282e5058a729a7b0cdc1a18a729a4f062c1f64d1b817a04d2687c05b002e225a67fce09162e15ec59c4cfd9e622d3a669c0f30a5132e6107832a995b31044e04c7183162f32629c6a715852f2615d808094df03f4294408180b60202005c2eb0015012e111804a94971ebc525402785d6009a535c6b31c55299e36b8d4a94c7016c0a9806c9247139c4914a578ec23dfa005c2230015012e3d7804a838f00ac0e34a538fae32e2527c03f1fb9292e1758f5c804f1ebc0134a47807a3c22521c3371b0128fe1a38bc89477272c78f49e1868627824dec343137928de37c8f4092f71a144bd4a338c4e33fa517c68518a5257e3968ff2926700fc7dd49218fa635ca482c40f1f91115613884548f3b0acc7ba4261837a09822d6c05b0032005c00d89208a63016c00c80170036257a188c05b002e006c00c89f68147063419940859516084c5b3408380b631c2040c0191d95016e02d8a4280bb0f5c727405b80ba295c531905b14ce1a842988a3700b63234519405ba0b6299c531805d14ae1a8418880a3147e1e74535839920b6299c531805b00ba295c3508651038616b452987df01060204042898b1312224c61b8d9919fa35ca298d05b14ce298c02d805d14ae1a8432881c30f3a29ac51f808301020214051898b112614c42fd880187320292298c5ad14a6415482d8d94814b0cdc6a340a38f3a29ac82d8a6714c6016c29887e714de028c052805d14ae1a843ab870d0b5a294c51f87df010602040428d550f6a28ec2dd8cac8f4b388c21e479d94c6017452b85ad14a635a482e453180ba295c05280a31ab9092e17982fb01430b74065409f81ea0d44197405b80ba295c36886f714d6)) (q (ReplayFast.packedGroup 6 0xcdc57b4b93970e2e4a8b3c5350a822bfa6d2d1a11c5a1ee44c5880f0ed6459a1dcc3b9030e27ea1dccda50f060ee46ea856ca3a72c0c8e8c5331651472e0e18246a32f02ec8cb51c3992a22bc3b24da5a386472c6d251cf964a46ee5888533166d45e68a591c90f72262c4c4892b186e2ddc51591789b4b1df43c191b31b4946c651587969b4b19fc210877d239a1e0c1f791bb05720af433e914b011a0ee41df86ab13f60d5c2b6832f0b6a45dc2e88da50f72262c69691b122e147363be87831ba22dfc57d8e2f1c5a2e8c83551cba3860ae415e8783055e023404891c107721d644fd87f30eda15b41f7832f01ea17c28e4cb251622471e29e8b54a38746ec15c82bd0cfa1aa48dd82b9057a19f4157808d23820efc8e18758a38b2c8c29f8b52a38719fc21087830efa1f348b183b90fee27ec2b685b50ba2369471687b9131634b48b88c3f14d62c8c29a8b349c5b38b45bf49fb8882111400f89faa383127c22251bfa00618528ded0d516310eee034806b077546ee20c844083b31e2c0ec51b996ee28ac5bc87b9131626244958c370c7e1e5c8dbcaef07322a828d1cb61155a2b245478b6b15f638bc16b8339073225d28cacb0f0a762cd20ecd1951f6a006415a808303b2467e32581c0a3372dd45bb87cf16f13ed60c781871f6907663c381d8a2ef0c94121c7f90ee507660ec91951b461e0c15782bd011a467c010801d084210fc034806b093e04d42b6919b22ee468c3e687590d56090c3b951a3a2ee0efc33f91b7038616d48a5867f0a2246e435391a2a373036c0f851b783861df46e88b6116e62dfc83186d3125a25fc66f8de907023f845565177838616d43be82af057a0efc33f86a90eb21f348b18c850ba21fda642d14b06021ee48bb898a86032c4429d8b3683b346546d18783057a02348cf8021003a0efc210867f087e01a4035849f233604d40e1856d0efa16d410b845f0ba2149428881d90d361a7c0f883010ee61f345bc91af190a191e3238b5a83b31df40e182b9077e19fc8ad86b1120e0764121832f236e1ee44c58989125630dc5bb8a2b0c8e1e5c56b838f154146de3be8dd116fa2b245bf8aad071e364a8adc2af057a456a8dac92b20c546ce8a38b76a36318fc8d7ca2b16ed45268a48b76a35b2a0c5ab8b59157a26d48d5cd2f1b0946a65b289b516d9469e3fa8612a34b2a3c5be8aad068e2a3c5b58b7d176a2b228cfd195233d468e3dc898b1256468a1eac3d51649458e8b18b7ca347190c5ad4da58efa249c4968c1112fe1ee46e88da516fd4686493892d182225b43dc876b16f9467e0108441087a192c24d919ba33646760c781870ad9466e00c8083056a07028ccc3eb07d200628cbc15302694656047878b01221e0c1f951938d424646352918f96ee45248c6c00515b9462e0028ae0a2f7131c293515fa2be2df48bd8b7ea14b0244047801d0f0e08640e090a504ca019c09a856d098e132c6844cf1966e2dac6788b10a3130b6464a51878a4e3e7e7cf8b1ea30b0d441824f9f9f3e2dd206fc1110226056406f51838c4e19928c0cb1f09ca2cc28bfcb1d0c4e2c6a84ed09d150145f6010801d0ada04d4034843ca2f71f6c5aa51798c7e1e5489ed13d163145de4958d2d0c8645c28bac92b1a5a45c48b9d14b22d945c65ac8b2b16ae2c148b7c44d146545b63218a6b154a073c543516b966e14dc5aa51699ca61daa8b3cb6f16ba35a45bd515fa2ce457c5bd51678f9e1f545a950879f5a421a8b2cb71136a2da28b1cb6f16ba2d9c5bd89b5190629aa2ffc5ff16dd45865ac870f16ad457e3e88b50a2bb0b4c8adc7f70eb145660fe90cca2af19fc8aacd9d16ed43261ae90c89b3b28ac5bc8b6516da2d6c5988ebf1b39454e5af8a2514d22da45468ac7155609d616b8274a2a32dfc59a85bf16a544fe89f8b2aa29f2d2c2df8b2ca29b2de459885bf169d3afe75f8b64a297369c5ac862716ad45265bc87d1169d451e5bc91458fa62bd28a1cb330b7e2d428a0cb7916da2d6c31087b9190618fa89fc5bf169144f62c18b48a2770d1416b8bb49b2319c40e049079b222dda1f3c49f087900960608043008a0ccc1df832f0112022c04385fb22760f9c4b3896518ce3044012894f12161c3418885ad136a252402380430f7216d4297878712c62694483490b877e1eda1f3c76b06aa245c3498924804b021c0458089004a0f9c17a890b070614c289dc33506760cbc4ae513996d215ec59e5137839e0d0c11851358d022754607876a87ab14fc29a8b550ba22cda1e9c3d307aa2e92899c1fb22631c4c332494f8032253a140c7590ea60aac14086a305a544be1c087991f5b3eb457b87d316f944b635190a2a2570b9c46551298d32076c5ec51279732036c28884a31bb20044186c1e306194496293852908ba448e0798d0ea2432e6455a511f8d3219da740c11b1d01447615c821ca23717ac2f48080a2331f743bc8ac6a01717ac2f487c90f8a0c4410d83332016149410b5117871e37a488acecf06e1444e10783329c933924888c20f0661442e1aa910aa21f181c28749c99392402c1f487c721ee19f2886c5250665442e1f5910981e20cc24d6c7291359440622d8046a017272419990812016440402149c987d62722883c399080944161aa910394260432880c45b0cf943fe1578758929f005c00d894ea1fb) (ReplayFast.packedGroup 6 0x456c2b7912f0a4e421c1df920d2482492c92492350f31492e5678acd0a662b42897c3bf1336421c9068351060a490489792499646491e58792458a662cd2920c9771822473c61f9167231b26d458d515b8b6649145f9c16102c60c2a1fbc325020649042c8859b0f06456c1fb8bf323210fde2c8918d248e0fdc230924287ef023c1fb52479b122e3a8c6c3ef0d32166c2c8918d0b3642aa8adc7830206490419286950d42456a922d15f000a2b6c5708ad915be29d45718a93159a1c3c1a387b718263eda8adc5910b36456c921c527171d456e230808f0982456a920ccbd02050e961d28b74a47f2dd41d28b76a47b0d4418443258f0e0c9291dc18b2473061c05f8086a46b0e3c1c48a949f432b845638b6916f63e84546522f95ae3114577499d9a62203c3b58adf15162d9c4ce8ac4864b040c2b28324a2b7456c1f950ff857a43fa5f9c3ef0ff231a2192d235064a040c2518f9d245e1e0c2cd85910ade108421f802117e60fcc1f787f9011e1dcc39d832306ae19f43554bf38cfe1a9c34d899722960efc1f983ef03162fcc6e88e2d246f48dc5a987d915f148de3e987d115d938b60028adb15ae2b843698e2c9ba32d846e88b7ea46b040c2518f9d245e149c8f8c591171d0c9608184a31f3a48bc2ce87830a4e166c2868591011a0af415c867d171e0fbc0d183250d561fe48f843258d4e0c92919c4a3087d0fde04883f6a4632bd43eb8b74a45f040c2518444a45b2c7429a8b2e9c5b452c3ca897d12ee24ac6088e2d0c7e45843db522b96462cd429a8b7a82071e1c0815229a0420c2a913cac315122bd47ac8aa6a44b0cfc3b541038f16040a908cd2f1369258e9088962a4470184754518da3364632910d1f30601487e4da8ad905b20e3c78d8de8a43b1ae41b7521ba2922de43dc898b131234b461b8b4f185a48665b88ac716d236145464c2d985a1e6290bd1ff16f1445e16c9116877345a41dc52158ed60cec56151a596422c342998b32a2cb324c2934c95a41a45a44b3896d12ca22a449c8c11234a1edc82e8da9206e32548b2503795b240dc53a51a595c62b2416f91a4a4271cec18852118a762492900d1671c37386c57e51bba336473c5ba92050a7614d457e519d8936106c21e514795c22dfc546804b15550ee656f8b7d14962aa21d9cab7076629f2081c77d0205076672a876a820746743c183f303b20abc15a83b90c96040c21c843b01121476288824781aa034c1db829300d904d68b38ae6820704d42da919d0f060fcc15c83ef0772192c1df867f02061a8434b86a5048e48045bb9147163e48448dd87b9240a262c299851d1a5a2c1c5198b08a42346ec3dc898b11fa48142729176a40b2b445258a9aa4032fcc1a980e1060a0e0463487cd16ee2c7c8dd87b91316262447e8c370f3213ec8bbcb311d7e148a123c2b907de17448a4917717e64632081c1350b6a46743c183f305720af404883b9077e19fc8438103048e478433e9201240a1ee44c5880f0ed639543518aa7241f459c1a28ae6848f040c3c18135233a0fcc15782bd012217448ea87f70eb22ddc8ce83f305720fbc12380f5065d091e2e883ef077e19fc19a835516ea421c8fe8005154e1dac4d589f514722b2c407827682071e0c8438135233a0fcc15782b9057a02441f783b90c960efc33f920f23c219f41a88309065e040c123920d1ad716d41ea9167159e2b9c6b58a7aa41f027c1f74135a33a1e0c1f980911b4615b43be91970a2204d2906cb7d16de2c345998b67136a1134905cd2f146548261c48af4a33b023c6d1919c826b1e0c1f783b90c9607641df83f301220af415c8da30ada045c09a801f017a0cbc29491e10cfa48247c98bf323261db424f8612a4130cd433f8351240f421c90092050ed6259c4b2880f115230443db91fb20ba43944d589f5147209dc57050e585b20e0c1b8413587e602446d1856d232e0ae415e864b0112400c09a8419086e055433e830b0a4e481c35090e52325481e1f98091077e421c9009205240e1fd427086191721481e8cb83ef0d460c965098324a40b2c8456f8b6f16662d9c55482d909ca480e3138e5d136948065928b370a6a2df2192c10d064a04528ffcaa714962b728fec00515c547ee57989b515e10ee63c583b8a3f31c3c3de43b98efa0ee28fbc69f22a947d66a38a92a0bb41745514dbf8da636fa8f9c7cf232947a6564833b1559479659b8b110a762df27dacb050a862d22642c01b002e38721dcc78307723ed41df84210cfe0fcc1f78091057a0ae48f285b5190a47a42e891e10cfa452c82291b9a36646e28f4c0910ff217c48f486a90d5647c61ab8772a3d31fe474291490cfe16d4210867d0a4a0cbc19a8da4990b3ed43c183f323ca0abc15e809107de47a464291ef8fe63a128f6caef0fa62d828f5caf30e1e2bc26e8cdd115f62ab45888e2f11b62a3a8e5d1cd0f7245d44c54c8587723ed43c183f3057a0abc8f283bf07de02448f485d10b6a0ae48438091084219fc8f191631b4a0cd428884210cfe0cbc08186ad239632128f4d1d50be21d643fb869b23cf324c5d04fb5811e3ed28f2c3b9012202346d191dba3b615b28f1c67d23c3106422f51df96e247763878b68a3b7465c28851d995ea1f7c5a751d786b60c1a8eac49f09bd0ee63c583b8a0671a7c81951a18a7a2ca25c9cb93158a))))) (q (q (q (ReplayFast.packedGroup 6 0x4674357874f1a3615b42e991e12426086c33e82b703824a823a7d291242609962e98612825f023493982650d461a543c18787011e368c7b78461184619fc3258fd50e9e1cf4097856d0bae47548ae87f70eb20a246a192a524a504be843808d0442045c0978087038243446a18c951eda4a347188c0f9caa1dac60790369edb3db4571529d95b62b5456c929d15a11d3e04686950d46023c6d18f6f02060ccc10f801d0e9e2e3a8dfcadf25da48323a7c5d720061d3c2eb91be99e324e46784fd5811e368c21e849f1fa94bbe5708ad50b062b3a7eac08d00d6023c39e915d0bae3f542b652ed878e2bda975cad9078e2bc27b7c18d1edd099693987830f0e09940478da3087613843fa817d171e179c2b681850a5149061e68acaa287450c5be4265811e368c132869908c210f424f9240a5d325ac56a528d95be4a3490652418fea05f45c085e70a5e3dbe0c2856c84cb023c6d1864b0d5e10f424f82649b233dbc5924265811a01ac13287f502fa2e042f3856d025e06140438d910a5d05f62eb817d0ad933ee67d8d5515c2490456a52db9caa001456a8a9315c62abc56592db07320f342fe417d82fa1862973c0d921b92ed616f834117694b96556834515f54b8e1e38adca5c31384105c5110c3a042406881010662082c02252df869e0c1296ec33b178d4b6e6818b78a5b305cc09152d786ea0dc4150825aa5ab0e6456552d38e461f2a085c36302154b46226908287672b4455b8ae907820eca760cb131d822c5a967cd3111554b3687d81d2a5972bd41e08ac2a58f4b1c55a52c985be2b1210bc311042e27da939c77d24e52f1e5e3876a817302e402152c787822b9a939c78724e54b162c18b4aa5872b5c5d68abca57f2b0c5138adca5672b645138abea52f2e1c3b55293825e021a44bd293112d49ce9398103256648cc2208783257e4a5a960c5d10a4d4afe21f849f22831aa4446919b235e108433f927d0b6a175c2e985d116ee484c8f082110cfa1c3495b91e50f6a262c4958d6922814ade1aa8df29b4b36948b1529788821e0c21092b71e0e4a5c5c74c83990635a294bc5b5233619fc95d929b252e411495ecb93154d4aee07a9064a56f10fc03487830d522234220856d1a364ada95ccde9153d4ade2b6851123b614a405d808f011a4784043873b041a19f295acab50a7e2aea959d2730d614ac6199810506554abe2658da283bb07740e0828506154ab60778042a55727dc10b91bf0bae174c00c52a987760c2a939c78724e54a9e56583cd155d26764ce898aa54b457c00252a3871e0dd25dac3d717694a8619980ed81da010a67dcafb15d233ec576529fa32e0c2a6a8cda91aa14a762df90cca52b2cbc5a6927518e949ce3be9272a5170f5c55a51dd87aa2df26d2cda50ed649d4722896712ca318c6088a6b23ba1ed2939c78324e64a2c2e88cb70b6a040c210867f08824a5494e869d23ca421c82d526f9a5e1ef282dd26f252e2e3419d904520b54a762e885b50cfe47948439299a5324a6e56f8b5d16de2dec56286d3144e320c66e5299a52e411472952979b4a1dac821896718c635a294ac5d10ba6175c8f186ad20ca343c949c20f06aa0caa948c21b0665478e8f18897802e225c0408332a3c71cb410d91e2a5171e0c939810325154a3e68183bb13160c1449581c30c8646f2945c56522be16d4210867f08823c1c945869d251e49bc948876b208a2e1e5c38b9315214a464b3896518c630449428d690f714a3e8548b8ea51711042b2904525154a361eb8ac4a517457c944c00515be4a1e566854315a9410e57083d7158d35a694083d71ad1279e08a89e720860442942cae116d22dc456392838e1e2eb26b4cd6915ad4a069408abc9ad335a456d52819582390c66e5273a4e632dc446843f0882127c93e527f95ae2b6c8fa86210c8549f62b6861502fa476a722ce4515ad49ce9398b8ea4f7452c31f8e43245e29ac3c98df115b549e62b68d1b20c912ae2558ae0a4ef1c3c6aa5163a10e2b7c57b83c722c549d656d83c715e549ce446843f00d2128c938c56d1a3614a2937cadf158a0f5c8b1526d839e2aaa65bc591196d3e865708b7b151a2b1c57c834107823e82935cb1d0a7e2d32934c3c115dd48be91787991b1e3732081c78b0205499e5b2870f16d94976293925d0a554996350843e855f0ad41578292a4c72acc2a18abaa4c32af419d8aa0a4bf1a8c21f525d8bc6343a92dc9b50db21c5c51d5259a4ae2d4c5bd87e115f1495e92b8af70fbe2d4292bc7db0fba2bb292ac18b1a1d040e3c38102a4a72b5456692518a6e2b42920c96b15a10c961a08bb48207040c2b28324a4632de45a787d915e948169188b78a3771f5c57a512f8b2e01b22d9cc4515d10fde587854316a50c96192864b020610841fb841908721e0c3be912f0b661a5c35291bb0a4e46cc90251bb8ade0efc1f78353230a0c241c08d891d0a03043e690bfa17e1e645bb50bf92fa25dc47a8c11231a142c8e784e50f6e42fc597518d963a463459245b38efa1e0c32584a30ade0efc33f85b32376149c8cd920d2482492c924880d154d46ee34c8527237548165bc924b240a292c927ca990a662a5a926c70d0cf9451e8cd91468b672fcc2d983ef13363e7a8add167163d44be1fb81030efa1e0c19284390832192c251867f0d461a5435083ef077e) (q (ReplayFast.packedGroup 6 0x47ce8d992169f27138404784c323b538e68228cbd804a1a94350864b0f063e4c65e919d00d247cc8c78e39240f1a848f251f38c960eec15f51e5963e2c2c8d3c533166146868ff8298a30b2d5c5428af113822a8a7cbc1cf1f2e2702855cba30c7d3bf64478bb11b6d3b0e8ec8b7693ef3b0c57f91a11625241e58d8311a58a2da215fc35f060900963be927321561a545ba878324e642ac0128cbd0a1a192c08186950b22241c34c856f0cfe3bf42c88599171e0c2c14482850aca14a429386710cda117415f81dd13ee03e41885147986e12fa855c0250f0642ac8af8591197942ae3c180250ade49cc325867f228e1a8c65e850d0b2242ac56f8b6716a22a2c5be8b7b15ee31146c0897d1a6236dc25e4d819b023112855c591171e1674855517d8a4e436e2238a32a15715bc855800521b62b844b38c371ca542ae2b7830b06120e0419a876b12ce30dc3cc90ab1f41451e8a38b74a2f731140758d54a28f1e0c012856f24e6192c33f8cbd0d5e16742868591171e32c486d8967186e394c5bb50db8ed60cd45c380f51b123f8c0874efd9caa1dac4b38c37228e394e3cc923515c62a4c4908aca9c33436c1ea4dc9959e14d456843d58ed60d241ea4db783fa37225dac799246a2b545498dcb1595138e91a92d5152512fe56e8c4515e90f5653e853514f500963be802484173bdc57a412f9aaa2a52012c78324e619fc3c3812f04161a54351802507aa138c25f915f1e0e2ed46784c0fa43234bc9424bb589c612fc8af9045000a303a271d1e509c62b7c5b78b0d15162d9c5628b33089a1c3c31383d705be36dc19c90451551138e91091e5208a45a44b3896d12ca203c61b8939182240dc90c84e316c62afc55183d7243d138e2b489b507ae2e321eac02524e6082c35186950f0e1e0c33f919d087a01a42718e3922be0f545da8cf195be2dbc5458b67158a1c3c6c28d2f17592ed61ea919d087a01a471c915f133a16d4938499d976a2b6455f8a8525660f5c1a0899c976b15a4866909d0a7e38622b4cadb150e2ed456043d5887a01a45be83d50ad1138e33f878724e6082c34a86a30f06009414c8cf1233a138c8f9829919e245a44b68939206e394c6b58e310ada045c9034cf195be2dbc5458b6716422b1459982df1b0a189c2728f8889c719fc3c1878724e6082c34a86a3004a0a648f9867f0f061e1c939820b0d2a1a8c0128299025e10f48ce864b0cfe0eec271429995c62dcc5b58a8f1592364416f81fd0c4e33c446440258f0649cc10586950d4604bc3c3864b0206009414c84bf22be4a243c1878724e6082c34a86a3004a040c325812f208a0a6245bcb4b15aa49dc57642998cfe10f414c85b50ba2457c45b800523fa2b7c56d8a7515b22a4c1a38efc916f0eec8c24299887a01a48ce917d0ada346c297833308c2024410f40258f0649cc105812f0f0e040c14c8025171d1d468df8b7c804b421c33f86950d4641148f2917b208a0092132c70f0c4e28cc67787b5007e0a9425b817b1046245445b85cf07c2327453c800b152d00961db864b0a2203640688e35004a4ac410a81bf01021d4426d82648dfb1bf456650c3963614fc5a54299a4e6082c21e919d0f061a54351812f0f0e192c081867f21860a628bdcadf151648340058aa88a3b1c3428e4963802e258a14cd1cf087a01a48ce867f210e46fc72a876b12da259449c8c11053216d46bb915d8f72085e10b9274853319fc2b681171a36481c93a92eb0e1e189c14c8664a1874aa48cb856d239e421c1dccd6b237d085e38792ea841704bc3c3878324e6082c1dc8216a14b14ac7eac5290e9f133423044bf8ba2476c8bd8da28773466c33f83b90d322de482284bf252e2dd225fd2670e9d0ee65bc90450771085e10b84bf087938e62e89270992b2b646f48aa297171dac7208341158515a68ce9270897f127c8ce919b0c9619fc1dd84bf0ad22de434c926716ea138c5c3876b0e9f2594608856b9bde1edc9208ac28ad346748cd8b7516f2138c8a392a5154e4b6c53a8aaf1eb22b2a271c305066a1dac4b28c111a0616d494f856c897f1fd42e886128773466c8ff4247a2b64a3210bc67f042e1a641dc843b171e466c5bc928d24ce1fd428882470b6a35dc06d8b86848f091c30943b9a3362de494692670fea10f45c0849f0776184c2da8b8b1aed085e10b843b171e2de48cd84bf0b6a340c4c5880f208a0ee225fd1a7048f138425f91da842f10f424f8b7517021fd48cd8d6b0c25082e09787870f0649cc081820b042e4aec35742178c96040c12380fb008642946d192131c6e085c29291db22f9091e9488e390665082e3c1812f0f0e49cc3258103048e1a6427187f5112e2e3c2e991db097e082a28ec3351aed138e8ce843d00d22de4933919b0cfe0eec96f8aa7237e138c2da927889c7483c6bb42d595b6292c5524247a4e6040c32587830f0e04bc3a7843b0d5e1474271824705aa429405c851085ab368c2f892130ada086c86180bd817a010a123cdeb25220b54909826701160ccc12386710cde02fc2b5856909a514763c192730206192c3c3812f0e9e10ec357919b0a3a32542e990a5011602e405e856d255e131c33e83270612485a64ac7f525c21d3a28ed2730206192c3c18787025e1d3c21d86af1bd64a4416a921304ce1474045474f8fea2e3c21e849f00d2) (ReplayFast.packedGroup 6 0x36968d7898b12562d6c6d28cdd1549369666e8f37150d225e3be88971b4a1e0c6b54f038bce49726d2d2970f0e1e2c44b82470d4e1a6c35085b50042108433f8da5088a01ac1dd81ed0f06472415f8dbfa2ba00144c5892b24fd369612392970f0e1e2c34d86a70d4216d420c84210cfe1e0c6d2904517424b146cf9175131645726d2d2c5229611046818c0f131624ac822916c9ad748dc5bf8b550fbe2bea44bc77d0f0e091c3c1869b0ba21a9c35085b50f16225c6d2914b0fe61dcc6b5835f1ba136963c1869b0d42452c35384210cfe36948228dd09b4b367c3e98aef15e62ba45788dbf15c9367e5b88b0f16d22cd4255870f24de35224ecc7d315de2bcc5658af114ee2a54369923513b1225e3c1869b0ba21fcc35386a10b6a108433f889702121dcc8a391cf06b2249c1af8c0f1ad2472a084c1090a21225e2e887f30d4216d444b87f30bea1a84210867f0a8e13e48a3869b22ba262c4c48c37115219fc34d86a11a5a45c4495914b0d4e329431f864304f6367c634921924f629ac91786dd0286297446a4d9f9a5a45c48ba926c9ad749243e98c2d95ce2ba45c5c53315c9225e8e0861c87ab1ed438792f0848f4a5c12383d5112e106492148978836007c3be878320061fd430b43d5a52e106c123877d0f06007c80183d50f9a185c8af43d5a52e091c1ea841b0f1610645c5856d112e465c28889fa9717106c3c1878b0ada106400f864b0d464a2428e88979ede308c5c7451d9b3e4a7a1ead297003e106c123900321810ee61ea8134848f1df41238783210d091e3c5929702061e0c1dc82470a3a16d420c867f0d521ac47838b8f0bc6179c00d82110cfa1c345ba92bd0bcb3c0c58f451d8ba23e7c2e982470d621e0c3c3843509c24502123c7870f0616d420c867f0c9610e412385e50d323e7c2f185e700362dd45bc8897043619f428e832a912f2de497f898b101e2e2a2f2cb7916ea2e3c93392bb1aee262c4c48335101e30dc8e28ed7242a2b0c553833f060a0e046168aec848f10e43c1867f0ba617442eb82470d3235ac5ba42478f061e1c33f86af16f2225c12343b98bca4a5c3c587830f0e0ee4081867f0fee36945c784190bc6179c8ea9303003536962108f070b6a452c8b18da5066a2e4476b8b87208a4a3c2224e259e0638924cec4950f2d17963c185d10bae174c94b878b0f0e0ee42da84190206108433f91470bca267434e91e31ad64a6a4ced2fb22c517962e985d7003617442da867f0bca1a7494c45e58cfe1ab46d2905b066a32e21dcc5b5020619fc21c86950d460ee45c791dd22ba262461b899d15be2dec5908af70bca2d424ced15d1316203c4ce876b066a3b5a1dcc5d10771473e608915d239d4c2e4968cdca4d349a456b52bd96ea35dc295904501ea4af294cc5b50ba6006c3968fa525314b165718b7f258a0e2457d43b98772473a8aed15d0f6946ee8dd8b78a6134c1c5be8af70fb22d42983d3070fae1f54576530796aa1f8457d53059532073c53d53038e5a1d64156867ca6030ab414952ffa4e21ee297ecac5079a2bda97dcc3f25f2459c5918b1315fa36fc58d52f9960a14ec5954f038a7e3c0a97bc54115652e5e5cb92f5867e0d0453b52f38a762ba2261c4c309a21d62978caf319522b02976c62725c334b464e52db950a1c3c54352c596c22dcc9428b7ea577499c3da52af95820f3457952ab84ba0702954ca6d14522d845478aad04ea2b22936d26d15194a8657883cd157d4a7641586c8a52f1e2c01251ad957a2bbc1e691aca5232bbc3698af2a51b160c58e528594d62e8c66f5279965a29f45748b2f1aea2ada939cb1b14f62b9c58e8d75156949c68508ac2a4432c6c29a8b2ca4272c6429a8b2aa39b24e46c250c9960e14ec5964cb78a762cc2012c77d0049191e4fa8a3915ae29d456c8275155d110672291ac804b32f43c180250882191c864869b0d3e32dc8c751b9a29247fc8a350c98c8e00942208cbd0f06040c210867f21921a9c932888d00d2128c8dc85110f0e452c6e89237239a49c42f185b508c214ac07a8d03000a262c6969036a39b1e1c8a58dd1246e47344e2cc0f000a45d456a8acb155e271456851cd8f0e3a1495887cd03e6001494e51b9a4ca0eec7f050c98c8e009465e87830ff23fdc3554cb7887e128c8224647804a110465e87830206108433f8cb721921a6c34f888d087e127c3c3927d244216d42e985d723c2484c32391938d361e1c8d7869f0cfe46cc8a38e3705ab340c16a898b125649fc66e8a4b154138de1ac8de384360caa323cf9b0f0e49f42e985d7242616d48d78de301aa4aac04491b31c6e070c8a38d03131624ac32351478f0e4732864c02508823e6c65e8cb7219249943f9849f0c3a04260848772a19300942208f9b197a32dc3c184210cfe223421f86ab093e49f491085b50ba6175c01190c91b3b1e1c5bc914b2372367425550c981aa02241dd90c8888332f42204e39957a0f5c8d64de380d60d4c7df809507760c1265ec77d004a1a9434b86a10f0632f471c8de30b22464a6f1c67f0b2245242b787f918d21dcc19a8787228e15942938529088e03845bc926724e629d456c8acb155e07f41e68de2a4e7499c929cdef131634c447b8ac2a28f45245bb8b7924ce33ec8a38988a443174493e520f94e233e45484e399c72009435286a10f06))) (q (q (ReplayFast.packedGroup 6 0x458e54b833b1565450654c833b156942fe06e90bea2670e3c16c836ea24314ec54d5037959a14ec5684cf199e215a62b48be91e360d0453c8e410a8229ec80fc59120893c6e5598541224115a62a3896712da25944078c371272304481b91630ad22d8c55f82df07ae407c78d8796a03f2d8c4b28c11157e2eb450a8a5905be458c1a08bb107be40c44b388a9186e0f5c77a89cb0726407c40e91410b1215bc8228b1a8ad315a46c2870f0c4e28cc4da89f1146a2acc6a487b52266112c1ed8919901624642a185cea2d319240815163950a2a1c9418a72a03f296450a89cb16c62afc36c82df07be2eb4818881c84cb45a41328a93152e4a9429d899b153509968b4826517d20d1c53c8e410a76266c53e4265a2d20c3c2a3896712da25944078c3718ce22a449c8c1122ea4a944068de90bea12548b1901f145a2a1c3878d5504c9407e1c782d900163a341a389b517aa1ee462a8bfd1c16297450c901ea2eb25b449c8acd15b229d456d83470e1e28cc6bb8d49088e16d48b6c52715a145a68b4896712da25944078c371272304481b916d154a2a8c5488d8514e145b68b69163950a458c5b1516d8ad21c3c90f8bad001629ca8b1c00b243d455e58891558a822c926bdcd5116ce2dbc5458aa9158a2b7c19c8d8503fa0f5c6bd514790561b1a8a0c96712da30dc49c8795243144ee97e8b7ca25f0b5c54b92d114e143060fe8d8505ae2f0c802434b86961eda85fc5990a2941962cc850e9cb3005c72c49638032006c4b150338b2644ba801c1e9245138b65838543169536fe4148883059535960128cbd8b22143a413c1c505b607dc4134b819caa07644b2880f18222712132c265136927ee4da8c3e938b47ec3db905d138a26d452c8a15139609dc5b449c594ba28644e7827716e1225e5b48a8d16f62be4563913b15551d460b7925a82fb0a341de410996ce28cc5b740258212128c08180250d361a7c4e2859b0b221e0c3c5918f0ff231fa012c783021200942cd84a3088a0424012859b17010096081817d0212128c3c580250832225c2938750912f15bc33f86950d3210e48cd8e2d1b7e2dd23a8d1f1088917c655b8535156911062208b60893f4c1458c410393f60424251810308890afe57b83991551040e3be87830ea21a9408484a313f617c43c58cbd08320084325817d020610842938787057e165c5f99190857f19fc2b78897236601b424f82bf07023efc1a981f30612030485f91b316f2499c25592eb24ea12fc6b29182912f46cc801449fa36619fc1db91a1112e127c10f500396f2303c25f926712fa25dc6968c1115ea355481b475193f604243a88b818b2a2e043c58cbd02fa38b27c9ce311ed93dbe56d8ae315b22b2c62f8aae8217284c08547518f1632f420c89fb02fa461c3c1878713f61e2c65e817d021219fc35187509ebf2c8c781c541161d1d462b787511c5b10642934e1994fa2cb45978ab703fa460a6dfcdbf24551d46843922b0ea236fe6e48e190269369653d81fd1569320e5b98aa512422bca4fdc7830212166c0be84a3084219fc4fd8c831f3a149c3c3915493f727ec08485910b3614340be84a30ade108433f86a10d4e49947ce80210a4e1e1c3c58d6b228e36941af89e49b4b35ac6d28dbf0f6638b271bc61f193936966b5918b23fa2ed40758cfa9b3f189c33349fb821205f425189fb19063e742934d9d9612150c5a64cb98da62bba641c439252d308e02380430a5927ee8f88108938b1a5c22245f18d4211122b2cacd14f22c1c5598db715c914767af8b0a893f0acc980441b8e623f72123cb070a822c6a0bec5650213040c94b801f0042106c20c82470f0e1df4084856d0f161e0c0be85f1093e14743c184210cfe27ec047808d1ede1cec61189c50d3e41948a68c82938b1aac8c78c472065147620c841b003e192c8c8851d1ede308c4fb449f8f061e2c2b690030cfe1854293849f09c2470404780910c961a5c352851d043e46cc8d0889786b20caa2f8c17d08361e0c010878b003e400c20c84210cfe10e429384350be247dc33f86ab23b6023c0468f6f0e7640cc62391b88be33e4c30a417d88361e2c2b684190d4217c44fd91c11ede308c4fb87f302f917c634d86a70d42106c3c180210f16007c8018419084219fc29390c11ad6451c8ed808d1ede087c1999045138904263c1878b112e16d494b8787048e00840818f03012202340848d9d0be2367c210867f088a369434f8cb9190745245bc8b7722f2320c95d4da5a2922de403581ed07760afc8ff4d9f8cfe1a5c35291911b3e0d4c76b4d9f96f2452460792bf131634b481b8e312412486a6cec1091e0616d401085d11b3a10842228d9f0d3e455a6cfc06b0d5607b41dd82bf232536762e88109240d0b5635291fe82133c0c2da8419084210e408482d50ff23fda16ad1490cfe1aac16a821b16f219f47df870d1b4a1ed216ad045235e0b545bc41099e06024421a84e1087216d4210867f0ba204243e6876d228e38dc34f92bb1b3e36744c58989125630dc8b14e378cfe451c2da86ab228238dc4c58989125630dc5bb867f22c746c46e6897316b545062da91928213042430e4f03a2823c0c4fb85e30bce006a781d1410832108421c8f030cfe47dc822918ea283174c2eb801a99730d5c65c505ba51a2d327cfc53d169d38de95d8e3725fd) (ReplayFast.packedGroup 6 0x32542228a6b08ca28ca385c76b066a389461f89730e1525e63da87b90e1e330c1eb8d9d13362b02258d195096245844bc917089634324690853b096136c60a48d8289632cbc4dd8a49096134864d98a41161212c638787b50962482a5c3c98b12562e1a64ac92b1eed2e1e68b8cbc9233072496b470ba40217448f1410384ca040c5ae87870e162dba446ca6717463f0a385cb670e1e2dec369878b15be3c2457b43e18b0a1b743ca42f193aa0a943db41038b6a099433f85470f0e452c178810314aa28445ab9161160a2d641f0876b0a76150c595870b16910f864b68965127230446778a33193a26d415284b702f62462081c2f10f0e09948a585b5217e088c33f8547020628945348b6916e22c3c8ef83e10ed614ec2a18b3516a61c2e80f8d89170d0f864b3896d12ca318c4158939182233bc51989b5054a12dc499844902f620b443b88dd10ca33540d7820507ae3f4c36b826d0c81040e178878704ca42fc1f0888d0b32143c08184a50e152236132914b0b6a01ac64a81031f3a345c44686d10e9624b44bf87950ade1e2c93e9242992b19fc2da8b990a1e16448a08b8e888b2a941a28af287c3452c4b38c631a2e30dc33f85470f1611141f086d3192a259c63186d31f1a30dc66f8965182220ac3878d21136a1b241b38a3887c3259c61b8adb0f660f82222c9651822259c61b8c630cfe1114369906319be070c1c092df1e3511164b38c3715b611143d9c6df1b61111633f87b287c32594608896d1272259c61b867f14ba28644e78b6316122a948138d3f07c219fc2224f1ba2f23dbc83591fa8f672594608896d1272259c61b8a5d1432273c5b18adb204e34fc65e90010b82170c7588bba888b273c50c8a5d12ce30dc27c85f50f662bca1f0d0010b82170c8dc42f184ca46f43c382650b6a42fc33f83e10e921d2c7af8e250c2640cc2c984450f160bc21f0c2650f0e19fc0128f1b07c23d7a78dc76b240238944cd8b871e3648948b651dd8a822b9a1f0d14b07c247da800cb4b169a270c5288d2087c3259c63183e10da63e346658a411a422c1a1f0c54116110bc6712914b0b6a151c2fa900123c6259c4b691eb18c630dc49c91f1179619047c68de90f2e0bc456d8acf13ea28e41f08ad8a00317d413485b50a8e40043b5920107720cd46c48f1b244a0f5c8ee898923f5477666d8c3ea0030bac8a5822312ce477480091f796362c7452289b71a4140064b38c6320023e346658a41160e348458450018b16259c631842d12ca30444b6893911521b4c3c98a5d139e2d8c5848adb103a20848008d3f17c621d442e8ee703a60b941b751f18da630fa8f5c96518222a8c5528a99146240044da51e3a40245066c49140a3bb30dc6c78c3ea3b72a5c2a08a989963033c65851d595b2311457847b38c3e2f2c1a28d730dba1dac46a896d0bda24e43d9817b079e198c64e84b71065473e2cd850e82132d9c5b7870f14ca275c25887b51a5e04224d4c3cf1351114e38c84530cc5472e0f9832aa38b0f941f18e58a38328bc5d19192a37f037428851b99c2e2eea8d0c0990136102274cc0171d31465e29f8aec9ecb14d4524429b9eca2f5414d82a50459464e36f839b0f2d46460fd871b13a9463e24a863e8bdb25c440a8967186e0e742f68798a04f30dc63186dd204e42ba8c3c03f007a199a800c61f12ca30444b689391a7e1ecc0bd89d50cc600f48005069858e41a2800c4b7200141de1d09076a17f09943564f779732345e33f84211a2e040a4d4d079135110b621686dd0c7d3b465cc8b1a9bf31df45b44d7b89664072258c7b5131220ac61b898b125635648318a6b19be2f4c2488279029e12c4768901c9a43259c4b6896518c630dc49c8c1120c629ac6c78cdf146634fc4da82790922053c7de4cdb98c630dc4b948b9872e10121f0ca33096e33bc3b5896712ca318c6338c1114ce336c4da817b054a3ef403f8ba51e8e031c45c801507c23ddc16b88ee99e31c3c49a898914661ed45c0c4471bf121860e790628ea32a0c67c8abc84cb09945bc877d210e099458886a30efa2dfc5be85471c5245a433f8afb151e0d243b58967186e31142b785410a1e2c92132c77d210e09945ba878b04ca2b7c3be878722d219fc351875110c22d9c3c38b6f0e1e1e2c56f8af7237e35544c58d2d230627ee0f9809e90c32a2c55492a50016266c906475196f633c46bd456980d621821dccacd0a822b3a132c77d0f161e1c8b48265077215a40f386550da2499c5bb8add1e122bd22b4c78724ce1df43c5867f16ee2b7457a8a891aaa0d2469043b984ca1df43c5878722d219fc35185690ea2195437d8707217e0ee23a8c1e920ca0ee63c38b8123d61df43c587870772330c10b896712ca25c461b8c11102a463462a89fb16d22a145b1838920d641e41a486db0ea21012661cad90e1e2b6a5c0cb81198645b673f8ae6998735544c5880f07731dac1dc8349133639025c0c77d0f161e1c5708ad915b62b2c53a8acd06923edc6bb896d0b6a24e45198d49088e45b22b4c569181d09963be878b0f0e45a413286a324ce2b7428e8b7715ea330c8bd42658efa1e2c3c3867f170209942554bc1959e3554573412f825e2a4a0b8c2df21ca33940b880b1178145e67188f6ea2eb25144c6516389f625628a0c76b22c6150c2a091410a1e164454f833b1575)) (q (ReplayFast.packedGroup 6 0x34cc18f43219a8224d210bc5331655042608186a70d4219fc8a581090f9a1d24012821715b22a145ab8b63160e2da457886d30712236c9428aa308563b4210bc10302121f343c186a1229619fc10b8ae116fe2dc458791df15f235544c58d2d1466327422382998a4e2cd210bc1090e92009408187f30f9a1e0c350914b0d4e19fc14c850f0ade085c5478ae316c238bc57d89e117322ab210bc217245e25dc60892950e1e33ea10bc527088e48bc4be8d2d14662c246c48e1882131e0c08186a10d4e19fc10b810915b22a145ab8b4b16d62d8c5b486d30fa21dcc19a8c7f15460e3c0e78de91f9a25f2084c2170f06040c353867f02122b845b88b0f16a60c8429b8b3486432dfc29485270ee603842238335146624f445088f7158e31a4161cd6b0009042610b878302061a84353810916aa3ae45718b11151e452c29384471ba231a457d920d1591042633f81030d421a9c3c1821705860c848a58547138a04246078b2f0a6e2d32607c5470cfe040c10b86a10d4e1e0c16183212296271408486d30e1e303c6b58cfb1e12262c9708ae882132c0c08487d11a41303e5688c9d1272263497449d999b624d44c48cef136a07cc1df8fbe938b149c22389c515b62d343e8800518d2386458449c58da61c3c5198da1126a108461b850f0ade30643ca87d315d90c865b08ad716921f4471c8c6900090b0e10b878302061a8433f82c316ae2d2c5b58b6316362c1c5b487d10da610ac8498ba319b90b0e08186a1042e1e0c353867f1ad6472414c8b71161e2d7c25591df181e26d44c589891a5a30dc71b8d8923d50a6608186a10f0635ac8e4844113ee416c4bb8c1105860a6458486fd13690b0e5ac8e4513690a6614c853d16990a66369870f113a357210bc2170b22184c287874b0049085e3c181030d4219fc10b8ad916ae2dac5b18b1b160e2da4578842b0fa60e24942421782061a843c1914b0d4e19fc14c8d690a4e31a42238dd10ee60cd4220821715c22c3c5af8a8d15f22aac16c83831a55085e8a589d9042e0b0c60a8b0915ca2b3494c832085872d645778aa11c8a28cc69682c2842f249c4958c1117ca271410b86629ad311049238d6916122c445728acd23da2c126b4c441229635a45b08b2b15de45848b88e4509ca11343e989351bca23ba6b4c4411ad245ce2998b2e9ad31b4c2998ae9166e2b4494f905288832c8c5738acf163a2c64592929722e50c863698f088533040c350878322961a9c33f82990a4e111c190844115c22c3c5468af9241a2b1a220c4411ad22c245888ae5159a47b694c91738da6414e3e98f089ad311048a58d691c3111068f684409ad310ac6b44e1995b62a1c560920d15e535a63698a6b1b42249c3878be5143d0c865738acf15fa2ad49068a7a85330a641904c15885645ca190caff166a2cbc5898b2b253e10ac70c8c1514d50a668a5832105324a0c8299043193a24d449c8c631ad24a2c272842b257a2322945d28b159d0c8628c914b05324a0c190905394f22c2457e8acd156613948298d848643327449e8939114226343de853306414af655e82df15ad0c865678ab51b4a0b7c190852111914a0e94b929919861c3c272844d150e4a0c560529f966e1c3c597529ba0ba2ab294ccb090e1e2c428b0d16116c14a5e58e870f164948565708b0f151a2be490a8ac6a51f2b9c57e8ab5242a29ea946c535159d4a2657087db15a94a0e16f8f8921052f3e16f8bcea4ff22ac1b8511585be0e2483583c122293d267a48b32a4fb2b745b28af5158636dc544527b96c62bcc5608db7150d49be579833f15812fb62018405052e05a45f6518f8922463a932caa10c3e2a8a92ec34515e9496e15783eca4872bd41c18aa6a46f0794378522b8302062c089521fa24614a290dd181240e2b0a011c01b0045486656e906b15e948269048b66a42b1134906cdb71786420a188cb1b06224752905cacf1b4a393c55a52099b6e2b12903c2df11dd47de3988d0ea3e30d1c4f751eb96262ca48498b34a3c7006400d891ea3731b5c4bd43158cce0c54465513d811e024439783ed0f95416e91792ef227a416c369906b15ce424c576517995062bbc6db8abca2ab48d43cb4c23984603bc29441038f06040a8a0c16b0335340668089b4a2570e0c56e50bf81b23e6a84bcaf1068a2a8a819cd89013e3b5c2f185e70105166684b85988d531e1c8d842658676335a081c10304ca1aa2800c15902b60c1a7bbc0af019533b66768cc89edf3cac89587fa992b111c63c41038efa32544be810316fe421c57d82650f162b8c83587871c5d3d7e2a08b1090af114442b4c95a10e09940818b6116d6187c5be867f101e1dac9728b11192a455278dc643182e02925c3c2d70c3e073c19c8d850a0624d24bcc2d91195255e00d895682071df484381028a07318c633850311dd25ce43a8fd28e17150452241038efa040a258c383068a100a232cad105b22a6a222cad505b22a7a084caff0b7e2c0a081c2650cfe151c0818787088a2d740848b7a888b1e1c08182650cfe151c258844516ae45845828b590f6a262c6968a33088e150c9608b48888b09940818787229611148ef8f5f07ee2e1c3da444582061e1c3c5844516c62b643698d9515e111162a3867f02061e1c690826509621e2c8a58979131626244958d2d101e30dc68b876b0e16) (ReplayFast.packedGroup 6 0x4a8c4fb84e910c62b6431392e1159d218e3be87610baa174c2eb85f50b6a151c43192e9139629642d68b6b15e22da414a92eb1b0236543e987b90b12162c4c48c3711523bd4899882510fa1152974c5470b6a17d42ea88630c4e4b863c38b2f0a662c22275c02f200913a6925877d254627dc2ea85b505b217d42a3886325c2292459b89bb140a2ba459a8d81078e0e0c3e985890b163bdc4c589891126238c61b88a909d613a42808ef506de0be441081a910054b8627292e125d22be45bf83c71cde26243de878723bd4ba62998b110fa62b92970c4e505b223bc4c4853315ca3bdc58852c3859e4b0a431c2d915ce29144db8b2516460e0c3e98d81078e365477b8495131230dc45488628eb71d6c250c4a10ea94b1600b801b25893bf677e89c0a597140417a4925802e006c00c8924a58b00644b04e8f866e029417a81c91d1d4b0e3538754a57f2b9c3ef8b16a57b207441087fb10ba031417a82f906860752951c89d23494a561e290e493531f4c4d441998d0a066261ac01d1869409e3e79026a1af17d486b51938fa6464a71bc6831c6d449e1ad91269e1f12ec78750c78fa6431a0cccf8d03314a3e3d792fe805f00f401745fd8fb617f27f6c09b1fd937d67c68df4a25f1d84897400b8f5e002a6dfc09b1b7d43061a190c0a3831f4c8e0517b8fa645ea6c0c7d31b0136563e98d949e831f4c7a04d3f8d0234fa025c2eb009546463429190a25300848945283a20a043a52fc2d914bd339616b8ce4a4f716744ee503386a240ca413c62b104d494e16c92a2a19f17848674f938bb63622257c347095d3d1610d8f449af70d947c9448b891635ea5c9c2eb17254076245901c80b70a4402d52478132026c20546ef8dde194290dc3cf0e361eea90bc0ab25ad47ce7f38bb49d270f1c6aa8e9321c922763be889ca29f1d7426284de9f130bd44bc888e9cd71f8c3b74d9796b22c246958a86913b040c44e8d970f061dbc3ba85290f9a1fcc19a80e11cd60d4c3c38b7924ce494c56e4e6b8206365c3ba876f0fe61f343c18e6b06ae485a735c89d1b2e14a407081030ede1fcc3e687750f061e1c19a8d5116f22b749338e6b1bde2a9c4c5914f1585365e7c4835f1b2d39ae7188ab123f634cc47b4d9782061dbc6cb87830ff1365e081876f0f9a3e243f38e6b1f12227429480e102061dbc3e68d8906c247f47ad800525de2b2c6cb8aaea3032c2c3458a88a0b72b1c6db8a8c9e132aec6db8a809da3079c96f4e3983c2406260ac4a30c9d227644e921b16ed227608191f3191a305471c8add182a38e457a8103113a30548f98ed11c721e1c8c091b316ca2de49338d551e12262c3688ac305be3f4482d51f3a436491c8f9810320b1491e7688c14a43738e460a51ed86c21dda8f5c2870eb946ae6188adca0b734c4471862724f539b60f08bd8982b040c62b8e6d0f0635ac08190590009227644e8c1502062fbc5bb4ed1820637963f4876e982b3b4456e8c15113a14a40708ed1020637943f4905b16f2274c50e8a6115ea2b0c96591ab18ae2a9a8d5c2df066e46aa60aced116b63b4460a8adca3c70d4c3b84c159da22d940818f131da2040c82c8c14a0b71dd41ab835323e53b4644e8e398fe637926a3c7f30eed218e77a886306e122763c1889c982b187c60a490785be3f646db489d9ad63e2471c8907113a2b54768835306ba1e1c6ba4907866a35ac5b48b6b120e4bac8ea8c371b120d7c6a88f71157d227671c8f891ad6351c5af8af9113a39ae1b0918a913b187c570835306ba2b1c54686851b6e07f444f8939113a199a6a3ce391f1235ac1af905b1a8e0d848fe4d479ad6160c5da897d1a620cd429480e11a8e2a4c47b89f29c733e2419a8e391cd62d4c4e18a0d14a22d2458b8ad516aa2bb4594861f078e13941af8a9f088a454647182769cd735ac7358ae116462d7c5bf8b3522a22be430f84e51dee262c4c488e31cde0b7c5558353158d39ae6b5835f20b6160c1b080051cd546ae13b914f9a6233922fcc5f904ed45263419284a1270cdc7b84e39920e38e2832c28d00d9416e3c384409d731a148314e6b9cd63ae27c4c1030ee9351e19a8d6b1f122b845658bb5073225f44498d8906c235446a382f29f1335ac768c36100093ae65678b23164a2c4c57385bf1b0135d65a48b5515022bb45a68d75157538e66b58ad916d22dac8a78d8115e138665678b191626187c9474de582061dba6b4c68b1505040e3be8102986b03ec81742438fb230d2081c10916ca1e0c0848243020635a435291f29ba33e2464e4171878205c2690d2671a9132b6585856b8a6e2d3a2b4c2d91959090e3c1867f0ad2040c12186a5021234848b48cbd22921e1c2b542438f06040c6e8835d1a4204243c38705004a32f41214dd18f06348408485690cfe1e1c3828025197a45242b54c0fa5862d822b5cb7924ce15aa2b4cd2102060d4c60791690ad24192607c1031a4204243c187870e0a009465e867f16ee45246078b5a9a431e0c3c381031ad21a94084867f1a422de493391b30ad72db45448ac3235615aa690cd891a4135a60848b770f06042456e8787235e46cc57a8b6d16f21c3c7844d5d88562c42607cc0f16f1348608491e499f7005c8f14c1595122b0c90d8af5113636da607c35313b22db2084c7870211279e3e88004938b036c1af89e68e93)))) (q (q (q (ReplayFast.packedGroup 6 0x4f266f9821318e10bb663190630392299c61b86211b1e337c8c782ed074223bc4108e8311a94f1e0b18510a15b03741af90ad02294f162738b46a7870d84820820aa7832c942878775086645a29dfcd0301d6394a7abc399079a248413b8f5713054ef66988276a7772b7c52f8aa892d30f344b4922482d705b40b5831a9abb2c946ae8b60a7734e7459053b783d21942865c56f21954ed634c8fd09ef705a47bd53b38d0e2b929d8c6d90db620829d7c6bd06dd4eb60f08650985f30bc18c53ab91260292755c69f1a19032675580c8a7531bec3ab53a78d2a19d2988d31115694e9610689ac9e133c245a553a39926193a9d0c12303520dd20dfc1bf0439442e091837485070a0c1314457973e084c88f910b08ad447e109911ea6f303c49bc5269a4d22af29cfcb7516b61a34585539d961a10ac5ae4ba9962e2ea45a4539b96362b9c55a8b190d02489277dcefb15454e6619f8aeea72f2f6c0f2806c972b0cfc5ca4385870a2ee2888c335222239529cac58317694e4e5a5868716054e469b88b07271f1a345ab538d8a822b329c5c3830de94e264bc8964a70f3fd45b2538585ea29c29c1d0b70ed53cfe5188f3f14594e068bc8ad6a14f020c7ce867c80b7016c853501d96be31ec5b4490597262e2455448cd920a233480e537f96e218845af52d9a5b20dd29bec76306e14dee9b886870d121b9c7e88a78a6f30d4419650f1a1e22bc27fac68716151c4e34190631c6e07243898711174d0fe61fc8ff4a6ef2bc455190e515b14d969b28aaaa6eb455440bc81717d54dce0ef8650a6e31a043438b04a5a32d8c5978b0925a22a1a9b7c35b21454db61f49112a6d72d7c5558a3f15194da672a8bc6a6cf192401252b9a5722b529b2cae121ca2be29b1cb6f16ba1b4c5bd53618d1a1a3c53c535f8422447a9aec19708094d6e1cc9326a6b3068c0ac815d0a210c8630f82d72106073c190535781a2144a2ccd04501b60d7c2cc835f173200943ba4957924a14dc4ab53558636316c88353538fbe2d245408ad511b62a7a9a8cb4b0fbe2bc2431c86316d146168c28ad8a1631a6c85847358e6a3fba9a7c45f09954d365ec8edf03d601ac21e50b18e5242c2800d00103454d2e39b84590ce94d266988cd6a68f32fc00c4d579aae1ed29a2c6d11e754d0e57c83cd158d4d0626684d10ce90ac615882ad0ced377e15982b70ced01a60348ddea67f132c0418bcd0ced45d636391750f6d011602280470cf54cf622e8526a6772a8416b8abc899719ec5e48674898f132c2638674a53319dc267867a913b0d7c5ef4311a5322c1a105c311041617443c5889ca673189c3644d6982021852274c92b19b9082e18887670f1613a41054c0998122c146b48b56a66f1ee40758796970f2bc453b8a9515e62e1c558533595de1f4c8d64cb99c864abc1e68cb8929317ec74c8531003616b44a4895ca66713946e8531f95ca1f4c98f4949a1822522998c0211dbd4cbe7fb86ab0edd4cb644780a4a65705bc20253298ca60a3c327532785ae0cdc7b043118f060c42987d29716354c364e78a1914ba2eea8e4c9c7142229545dd518b81ea0d649748ed686231e2c44e85b50efa4c3c8c58d6b2392340c4c589891a6230dc2b2930d06222da2986cd03131634c4784853d25162b9c53d8ab5067a482a784cad51e122bb282dcae120b62be28c5ccfd0ffa1e2c44e85b519fa4c3c3be8d6b264a462c8fe80051eb64c3453a8aaf1eb2340a992c6a720b14c3e67e9315261d4c8e3f68e84a61f27dc509930ea6431d743a982b105a54c7e5828b07253229e41268ab2a63b3874077852aa6371b4c552531981fa343a98bc3cd05ae0cdc40d52cb85ae0e641e683371ee230dc63388ef25961e6298ac3571a250f561ea92a10f714c4e383864ea4830c6c47b9240a6232b9c66b8a98a61f40cc07a8359186a037a986c005159548469088a32a6072d8c1268a86a6030cdc19e8a70a5fb2b0c5538cd7866e335a961d2c325424b0c6fd92aea30346045b2515995e229dc8ac8af2a5f707943284c0381ea300a974c083065d4b860218045065d34d669a87b69ec33d843cc49d98d0a27626e1c7e71b854b161718802a587499c3dd470980d2019c38452a380ce07a45ed524fa042408c18381e901ae01b28a8c655004a1942713c3571c4d13ae16b833709d62e2a70cc2d711c537e653d8343156a369416b900497170b5c1e6833722a1175616b8d4a8417082c9254441867a4012105d24f041647943f986a11251082e1058af11bf22d5c44e85d516d616d46ca86d30f0e2d8a105d24f0efa22742ea85d30bae16d41058b3715d22cd459590f51b2a1f4c77b8b310da21b4c4c587f3165e34c439392c318d229f46db8ab6841722742ea84410b6a082c3b0861f0c4e2bbc5af8b6114aa271c6c08d95078e1f4c77b85890b16262461b88a91dea3dca105c89d0baa16d45c58e1916ee46cc1058989186e2bd41c486a89c3322742ea8b789717110444e85d50b6a1fcc63487f309ca38649518b8b15f22b1c16f88ef113624a46db86a715192e2e3e98b8aa547139472f8533156538663f98afb15920b7c49488ef0d4e226c6db8a8e88831df444e85d70ba64b142ea8b2515ce16d45918441163e36543f987270da24b0c6348e18a49f493c54d4e5f85be397a90ac9352105218e90a8b3489d3) (ReplayFast.packedGroup 6 0x39641c58ae91c06226c83f909b9ce623da701c6f70efa2bac3bd8af318ce426c578895909ce2b9c2d08f151c061eb284dcc670dee3cec57281c305ee030478a91dc87171bdc3be8aeb0ef62bcc57d8ab105ae28f44fc89af09da171483f8c6711da3c344ac88ef15e218bc79d81c305e60e041c587ad0ade156c2ae84731d0141fe57d8ab1113626249f587bd03e61c34387907115e103be3b38779247e1f343c2878315d626bc4fc8a3d1562396402d8a9515f24964565878115e648d40778fa395d209b629d8ae481df0b5c2ed852901c203bc07990ed0f960efc132889b186e319c4548f0d17d646241b7811f023606a413688031d024ec42bf879a9dc31bdc6504e998376087202dc7cd0ece3a643bc8785247e4964572805b06b631048ee405b8f0a1d9c572854115ce14ec06d90450a262ba486e84a30bb6309402d8527227a03bc20c8461281610fc1468f3a9d7b03846124e99a60e3f6c687916c9c3b19fc70e4e59971245b406d8ab125ea33340f190dd12b53876346936f15dd343e06d8f1499f7139c6a54c858a26128c0b185ae9883426c822488185be2ec47ae865f04023a0c46543138ece421c57c8af10d0e2bec5588be912ca30445d8831323f61ee44d287890b6a2ba4565888111ed0c4e578868715f62be45f4896d12722ac46bd878915e633bc18986870e1e189c4a7907f15d12f0e6c28bc30a612f360e48009002a0bcc0a5881e948f2bec3c18aea92bb2bdc4adcee115d917ae88f804504262e7c5e6818b065d17a62f585e9002d255e01d803d1ade27c2154c7b505521ee24a7c4ed1ba125260e785a11e2a143c06084211f4524de3508ac2924b2dbc3c08b7c923f0fac00b491795d629fc4e08b3a917734c4471861f27010fd604883f481170d4c18340899bb21442043c08b0112021c00b466598ae400404f8241142517ee34788608b5b162436c87948a630d040fe805c896f324438c84b70cd1024e3b082db05ba200c523882d0e361992040c1c91d0623ba020c561091e1e5201bc34504ed008e3ed893680371edc75e905080330b6462040178036006400b804700460d6497040238046005c00c801b008e387487a808112ba14c401b894f21621f9c6188ff718fe16b449286a11d3217ec0fe844d123e31e40e7861f126a24f463188730c8611ac89b4037802e006400d8e1d21ea255c4ae804700820d7c2fd82d706c23a6419a8531079a005c00c801b0046020445d8093006e1fcc63685ad129207f418c8d3104ee1dec4ad40418a6225740118047122e020400d8019002e01046878f210226044406d8c8502b2256c0d18d150ef62522642c9170036006400b88bb0082024c01b8d0f0222036c06085fb12c30f3419b82d70bf1245e00c801b002e258448b90f50a6624924b1c0d90342043248bc0191909011e72c80190036005c0238d0f0a56258a040c0810b5a245ca0a8e58922f249404085ad0036006400b868b0d06245c52d8cfa8103005c04080190036011c33f867aa82b1a1c49254138f122dc2a08cff70eea1a9c3fc4f399e722d126e2cdc515c20b7c56354038eb6500c145540f88b614a4a06c0f301de4d1c021540b88b6440421f81e11a85128665a82b10e5a128298cc525031a132a8bed341099606342954ffb86be42b406d8ffaa0030d7c6a68ed703024002848ce9d2103424433d507f8f9e2fa46bb896d0b6a24e48be4045973e116c10986992532447c84080451bd641fc98c540988ea1c443634c3b98761daaa03ca4d0f0629b2a02c5110a2610ec2d75057a0ae32727e6d0ad0b322e6482284a30b5d362e7e68d8aa807137c03582d290d330dc43454018b7636029ffc25506dd0e161c38384a7e32dfc2dd8b44a79738fc5bf52a7982234127ffc4191ffd437e3c48b4c9b2336443c18c86a0772ac481d8ac69edb117c86f809127e1321e64393cb162535ee7b68d7b254d4ff656b8ae315c22b6c66f93fb95961f4c5704e439c862b1a717ce2f16fd4fe659d8b450da62cfa9fbcb0f08562d7a9fac4dd26414fce55c83cd15d54fc6395828a990f4f2c64353ef95f215ec57353ed95621f4c56353eb9af6393a65ac2b119694fa604882d2a7cf0d7c21953e58d36315a9f1c5db0c254ba66c48ed701ea2e8426683f125d13d3e16b8f4ea5ab297c96a9034a16b1e543cc848f028242d29a4cca9079a4d244c553e1957616ec55c53df95f62ab4564907d16fd4f6e96190589e9f0e0c7a78cd09bdf37bc95387b6a5873fdc3f787e327b61a943b6869f224e4b0c07a8d8917423eac2668a07239e3f8c2f78d4d07e2090419852c38cfe1f8c3e693df1bb2143c7d580e10ef62de48a592fd24ce227c698893913164b0c2da8527088e198c95087b6a7bf1f8c3e693df0a56149c07085b50ef62de4961898b1a624bf693892fd15e94f7e0358f9d0f42143a7d5cfab0a514f76047818d22c94f6e35393d78fda1dba8f4c30f05d62d845bf880f27ae2df434691e91f5a1daa9ecc78916e54f5e16b8b6116fe224c9eb8afb066e0e6417981cf1a262a3a9ebcb6111260d841ac8a8f15f62b240e789c1014a2b8c1cc877f16fd4f5622d843ea7a707a403653d180424f3e0dd8ea2889711242258ba699ff33fc5a28b530ae22c8a724c7c31c914f3631788ee8bf30e642fc44c78efe2b72240c4c709014f2e27384e5164d)) (q (ReplayFast.packedGroup 6 0x16ec6ad51bb82ae01b28becf070a2206cc891c0d3010d43f675f8c78a1eb1fcc3c492baa1db2dac57d8ac9151e36dc57150e986a640bc046818b043e3efa858c71b07b21eda84dc787083a1b3a785c6291e1541fe5bd8b7d15ee45ec56f501788b63f6e29385d91f212e7621f8b9d010d3e4629593190a4d3c1e84790e89dff194432781e9087601b272ec0dd0b46144272cd17d0a4d1d3634c90a28e7716ec58b46ed96c22d242dd8b3a8dd73e344e344a78cee4a6439d44a5894a129c28746e98dd23c1a24cc72100d61bac3ab84991cb11ba634e87211cba2df477f86e90dd613743ab46e996fa397437487f11c3a2b2457d833f16fe1a747ed86d10dce2d84376806312fa203c912868d16211bb670e8ac915f60cfc34e836912be08347ed86ed1bee1d3439086751f2243dc1804f91833a083430a8f551f222cda7edc7f10f0e0da40f987210cea2dfc57d8ac9083a1e243678ae31af6094416f838927d64b3c1b74f918a6a4b9c5924e598f1239643674eff8e421a7433b82c11c3a3bfa374c7210d3a19dc70e86e91cba2df41608eff95922bec19f81f315f62b243bd878916fe2b8c7238c5b27d51ba670e8ac90d3a1c8472e8b7d0eaa1b4437386e916c22dfc588868d0f122b8c77f897d101e489457d4effa0d62bea72ec77b210d39663ce83689c3b084c34e8368984f2c842bd8b42977f1cb4395801692bb3d5429749538b8a2d1238ecba510162ee44a990270e390e2e5bd8d5716f90c4e56882df156d03e61a88ed681df49643bc930880b72bd402d8e5915620e2c07c8aeb0f061e1c3be878b15f62bcc57c8acb1af60b7c9018af115ca38749f581f301de37bc386867720e219fc80b8aee81df396407c8aeb0f061e2c57d8acb0efa2be4572898b1312224c4078c3701de2fa207ccae515620c4c57c877f15960b7c3bc8afb1af61dec579838b00b603e457891fb0c4e397207ccab106262be43bf8acb0ef22bec1368ae900b639643b380f90e1a1cb43958bad002e262c69888f701c230cc4ae40f986262be43bc8afb0efe2b2c1368ae900b639645588bbf1dfe29dc4af869d17fe19dc33a801703e608349f591011a6203e44c58c271a052efe558831315f21dfc565877915f609b4574805b1cb225946088bb12136340a189c05b1cb22ac451e89f90f1e2efc57987810f122bec5658d7b05be2b941898e1d0cb21c849f581f320e22bbc33b868d0d3a1dac53b896503f230441ef8cc6977f09b402d8e59177e3e444be880f0ed619fc5748ae50d261a1c53b8af112be2ffc7ed8d10977f2b94359878f0a8e09b4574856f27de15d4576851120be1e34287842100b63964189907f15de188434686d3177e1daa83fc26d15d21444060805b15621a545ff907f263217742958017267e4d1c4af8ddf220229dc06a80bb0d262a541bf82d707024da283fc69504da3444574505f8fd630942ed81010c2d3e461c5805b1cb22ac451e89f9135e363c3cc879515de1b4436d86d91f222bec3c28acb05be48d46508a7715ca1a4c3b5896711da23bc786862f0d763a042b04f9195ca1ebc3c7838b04da2ba402d8e5906261a545ff854315da34442da85dd1872005c7db895f14ed34465ff940f0a4d30e64b28c1112ce23b482f438b9cb20e2c565877f0f162bac3c2826d0f122bcc57c8ae506262ba402d875f09e613d46888bff187214a47c8869314ee257c7edc0170bba38c27c8c26d15d2396402d875f07162b2c3c28afb0f122bcc3bf8af90f162bac27984f515ca0c4c6888c390a5216d43b18ab1147a27e43b58d7712ca1c3438a871718222ec433b83df03e6208c18e884501d1344651e89f90cfe1a7434a876b14ee2bbc4b386d318c630dc3ca864119ce16040e34c399cb20e2c565877f0f162bac3c2826d15f62b941898ae900b62ac451e89f9135e2ffc98c852718721a4c53b895f224530e607087630ed625946088bb107be3e4418e81f30cee1c3487e8d7701f2171c880882d034a3a0a1c5cae507162bec1368ae918720efc6888af10e5238c4766c7eb0bb61f2a688cc39077e0e2c57d875f04da2ba402d8e590d0e1dac4b689391c621fac2ed85271a221f2a718c54315d930e61c58afb0ef22be470e878315d61e04579876304da2ba402d8e59156228f44fc89af1c9e0c6c61c80e115e23094343820115da1dac741857512ce30ec61b8393276237fa70ec05b1cb2226c4508c3718ce25c4077876a98730e2c57d87290f062bac3c08af30ef22be43b1826d15d2016c72c8ab11c9e0c6c0f980e10cee41c4612867f15de2bb43b58c3900450e2e1368ae900b63964558838b12ca380e6088bb10c13426c513438b9c621d8c1368ae900b63964558876b1ee22b946338c370ec6396434686930a8603bc5778a7715da2be470e87f11c062a52077c67f00b63964346869315de29dc70e93751529016e7d180ef1fb61dec579838b15de18843be8aeb260e46ec02d8a9515620b5c3e68e590c12319c47784e715ce168478a80c101b20bd46308ecc8c1303bc9838fdb0ef62bcc1c591bb0efe35ec5658afb00b61f3472c8ab10ece226c4c488f701c214a429585b50bba17643de80170e1e2bc422d895f15ca0d8c509854102262b9c0d0860918c2143c3d68dd7087d0e2e0778fdb0ef62bcc98391bb0efe35ec5658afb00b62a5455882d70f9a) (ReplayFast.packedGroup 6 0x50ac2e284408acb365c2b293d70d4e19fc63787ed16322bf453d8ab515ce1de463f8b25153250946fc4d978aca4f5c34d8b1b21b6365c2b293d70d362c6c3be86a7142631bc4e2938504853a861eb92e09b2f1de45b5464787824b822b2c77927ae159434d8c6f0d4e0c843f6877f18fe509a2b2c6470ac934ae27c89f68c8f1fb463f45658fda3a14190877d27ae1a6c353867f18de090c22085650efe50ac2e294288acb31bc9eb867f0d4e1a6c3be844104860c843c7856513962a8c5ab8a15157e2bc45428b6b25420b5c215877f039e172432388bb230a0e0c455888f1e360dc45d88623023e34aa2b2d3d70d4e19fc637878f0aca2bbc4fc8a3d14ee2ac454a842b03fa0ce475093eb04e9159663793d70cfe1a9c34d877d0882090c6cb8aa11506159455e4d97a7ae1a6c19086a718de1e3c2158d9714e62a443bf80190c8d365e30f93d706421a9c9808d97155a29c41e681fd25c2483a6cbd3d70d4e4c0430f842b0d360c8433f8c6f0f1e0b5c945899f145a2a3c2e383cd0eca239445088af0efe0c64323838302e21dec6cb844908ee20c2945c2d7260207f4a128db7200a4aa2220cb3b14fe2ae459e8b4715d62a7416b81fd252d0c863be93d70d361a9c33f8c6f0fda1d8c1908779278a147c8fc928b253e4c8c22084e7157207f463f8aeb28424a5e19e94252009110699193d70d361df4190929f0ef21a9c33f8ae7156a147c9e287630ebe110444f8939252e33e239dc73b16294a7e59e84e716354a2e58084e715f947e659d84e71631147e53f84e714f50c863f68e850efe1d7c3be93d70d4e284c34d867f18de436c79189c509da090c59d8b0114fe2a7455c8b3d0a3e0ce419050db98de1fb463f8773048616d42948527020a144428985a91f393c8e5748ab714fa2cb45688db7113e24e467c87790ef64a7a73ecab709da2ae269ed28b164926868a588ee84874f5c34d86a70cfe31bc3bc824315422a0c55e8aef16ae15965b090c11e45090e63793d70cfe1a9c34d85650ef226843be824313962a8c50a8b3d157e2bc45428b6b039e0f343bf8ad9230a2254447892d114e26c49bb811d023e2ec4695c3cd0a3242e47628cd684874f5c35387791cfa50b41218a77156207f419c93eb0efe2b2a121c7791cfa50b430f93d70cfe1a9c34d89a11a7a436c539877f1aa22abc12183831a56252455a50dba7ae1a9c69e869b0aca1de486d877f21d9436e16b93d70d4e19fc1e68cd7177a03843bf8a750ef62a1c8fc898b1a5a436c295542da7ae1a9c5388a91152a36dc907c77f152539f630f93d70d361de4353867f113e24e473e8aad241e1dec82e4e7da7ae19fc353869b0ef2268473e8ea1913e24e4621889b18c6187c53b8ab103fa420c0e783391d4208c273ec89b18ce4f5c33f86a70d361de44d08e7d14e627043bf8aae9cfb34c44c5877927ae1a9c33f9425151e0f343de870f1cf9509644f89391886226c631861f03fa420c0e791371d43119c75d49a1952e29e45728ab3160e2c448608ea08acb1df49eb869b0d4e31bc3bf8d5113422c1457f8b01160e1594276861f1fb126863bf93d70d361a9c63789a115062b5c5958abd15de2d5c77ec44d284a48324d0c77f27ae1a6c35389a115a22a6c5748ab714fa3bf459649a18efe35449eb869b0efa1a9c63789a1167a4614276888f119650963bd914a93431dfc9eb877d0d4e26845588a9114e62abc55c84ed0031268663793d70d4e1a6c3be94250efe50b4226861f1aa2420c53f8a7514ee29c427683c126020e0c46587650a6e223c4508a8113421684730542d926a319ca1684ed153a245c569542d9272187c6a888c8a84b1dfc3be8c8727ae1a6c3538c6f284a509c2999428a8572ab45b08ae315f62a3c00c8b6aa8532cac5688a9b15d229f400c8b2ca84f2c1454b8acd14f22b9400c8b06a84b2c645678a7b16362a6400c8ae6a84714dc2b2424395622a445398abb04862b22a10ca9d09ce2a62a0fc08f011a1cf2a0ecaeb078e2b4a8b7ca8714f245bc53e40bf817e021a7c1cf831541506e54d8a7d13c22ba207bcae305b22ab2021c0f700854f169e28b24a8332b045798b4d1a0a2cfa8fcc3d723f14e1659685c5167922ee6a88893117646124d0cd51230a26845de938493432a4455e89a114e531be3f68c6e91bf0aec1568754896728e44fa807e891712cc12c887d11be01fc2e4848aa82f30dc47687990aba0e0408b837ea82b2a1c3698a82a81f10e432a540b96f22b745a08b3127a7171477b4ce18b423382840d0810ce922b61bb88ad0ac14f1e3f791ec9cdb0084736498f931e156a9e0c43700d94ede14382d2a7030b4c3ab52978ef64a5a9b4c0d726d14dd63f885a726421eb426e8010a6d30d4418346e5929a1b92381c703276d330666093208bc3177c2f0444194f62ad46d28440a6634f4c1824eb78dce3ada2f0c5e1002d22b647588ac98e3084c34e834f18e243e2884c35522113a8e94c867b1d46478499853078c3a060c30947258e4a1c9c00b52f58fde3a120c0c18102fe0cca1fac08f07e9226619c8898884b1ffc2128bb891330b5c26c889917794b8616f8fd91c9d2fde3998bf6a59f063c00b52bb81b24f1a91ac45d2682149a71fc56f278238fa8eec08f01220fca177c92b11ea238c5f182ef0a153b1676280e8a0830d848204d5b8fa2))) (q (q (ReplayFast.packedGroup 6 0x2bd45bc87cd01c643d4a05456b86b215ac58546a986b22c2c07188a3166215ac1ac87750d52192c6b08aa70d4a3a143e68b791496348456e4d6181b648f2690ce851ac21fe407183590eea1aa48b48b4111462cc45bc85c516ca19fc3e68b0b21ea262c3c48d2d1a422db26b0c0e311462cc41878d6116151aa607188a316620c3c58586a91ac314dc86d46a981c60d644518b3116161aa42b5cbdf0ad51aa65ad80e311462cc42108b0b16ca2de435491af24ce3582354c0e306b21dd474287cd15ea2de45ad88a316621e2435448a381ea3eaa354c8a30b6a171435448a396162d94226868315ba0f1c80484ed134a262c47e8d2d0a46228c87e51e581c64cbc3f48b7916ee32f45a0910f16621714287856f1ff736047fd510fa21e3622850c7810f121fe456e8c7f1fee0012804c7871681356e2ba8d5a9b7f0b5c30f83390d0a3c5a25bc68503fa21b444d8935131208b41ef9191096e36fa7bcc1fd06721a147bc4ffb8f122b727f5c11d1775320619e8c809e334ef47b34ec5867a0b5c7624ef99fd60bea6afc55d0ab604fc2078bb686f30de418246a982062d02308cb7916ca2b0c93892ff1a662ef20d1c0f506b2284c0d14107954e0b5c802889b12b23a7a071c1071662038c0fc8b770fde32b20fcc1f9020e47920fcc0e30d521e3c3fc9041142607e4553835f1abe184482241f9a082038c3548b7915ea1f340838b3105d607e48ff8b5b0f161a5c5a08f130b8a3be20d1c32d0226044491580d9034507e657a904115120d0c0e780e30f9a1aa45bc82eb23fe041c59883990f162d042e281f91df32b0c9138ca883f318cc789867f1b161e2451540e39d0a1aa45bc81071662298450e89d315862bd48508eb316b61dcc19a836106be2a2455382d7039e384c5bb8b0b18ba1dfc56e89c1112a223c4968c11176226c497e90b927d60394071851b100607e43de882d0e2a3a7a762c1cf1c251aa63548e6b8ef22dda6b1c2d7039e232c996470985ae073c7b546a98d52041c5988783168213b46b18ac315ea3acc3c08b5b18fe2db4553862107320b5c465888f014a073c3844d638d523a12640c39905ae358a354c7e90d522d3a384d04115111aa60838f191661041e083878316821aa434b869f16b62a24509870916ee32043e687e915ea2d3c2ba878515ba12fc4be88931d6a270458f8ffb154d32063848b770d521a7c544869716b619fc0838a03158631fc3c08aa716da0ce40e788611262307c5f5878515b91c263bc81068d53041c735876f20b2315c5538a0315860b5c5bb81070f062d0457a83370fd22d3c2ba87cd07321db40e1932701822a240e78b5b212219445ec94050f021c22083cb0b020e31fc8048a1310d22c7c3548c658fde3e7a434c35f208a3fec3088d5e8d53041c62b869716ee2d6c8048a890cfe31fc3e68b0b16f2280c5618b1f08562bd4850833d10d215ec5a0878b15ba0b7c1c48f71186e1aa2434d00915122bd419e8b7716b621a43c48b6d235e18848558d8e90d32b7443484be8edb3204179410794062b0c55382d716f2298450e89d315ea428419b810708662d6c3b68b77236609dc1cc8f71112630dca158797163e3da4965476d96f241043b987cd2531041e1b08a0316161db47598c5d13a628745308b79154e280c56182d715ea428419b836115123acc5ad81cf1c262ddca1792311d8a2d0477c810718c93b164e98a1d14c22de45538ac305ae2bd485083371d662d6c0e78e1316ee14643bf8add2486270444a888f125a2ec445389b121724bf41b8811d023e3b12a17cb7925331dfc8ff4e1384ee0e64709476d96f21f343b6929916821e2c8ff542d88b63e4294cc7cd15122b0c5538af5066e428416b8b791ee230dc633929916b6073c05291ff07321dfc5bb529996f2151c3e68ac3154e0cdc16b8a61143a274c8489299246a50ac5bb87ef0ef62d3c2dd8d05253e262c0708d310a5240142f781f3011a129aa15cd7312c24f5e2b78e60a5332a9c5bc929923fd4246010845b21214a665ec81c30efe4f5c052510192fa35ca501c3591b122e8494c8a0322014a665d0845d1b12063c8c550efa67e4a649a0832921dd4f5e1cc8b76a20344042928deaa787063c99f53958f16040a1aec35d0d554b5606d8ff08e0b0d84689835da0824f0c3be8705272a0d7433f80250f061df465e8b4f235e4ddc96a8b310a1e15bc3ca897d12ee34b46088b7916da2d949c2cdfb17032e0451952d5a2962de49338b0b20ae2d921aec77d27864e548d78775066a0d741ab8aa715860b5c9c28f9b01822ddc3c592d4a70b1df43c19384a72b1e0c8d953858ff21dba9bbc77d16ed4c8e5df8678a5532a541e68aac99071e543cc8c831c5e35648db4a1b81e6286a94fcb7915864d24553529784862de25cdc35d17354a2e22d86748607057c14683030769483e1218af5154e2a245b690c10ef22de28ccc2b90441436e1218b4f25ea2b0a85ecbf115113d5e16b8f2386863d5a77ec0fd0a59365e8cc845d1a1131be1218b1e8fdb16ec6fd456584862bd2220caf915ce2bb46b59394864311d485e4243a6460c849eb86a714261a6c63785650efe436c4e294270aca4f5c3538c6f21b61dfc6cb869b04862a0c56b8abd15de3bf459542438aca4f5c3538c6f1426436c4e282430d361dfc6cb83210efa19fc30f8f230ef2) (ReplayFast.packedGroup 6 0x193c21d84391e1e01b2767cecf22653cc616f88030ffe20b41e993fe9e333c542d080d903661c047838f0fa6e60342771c08f285a3f2275fc125017d3a7e2888e6b836603426afc0291abd396e7a38f0e81bf280c06f4e49866e3c626b7c2d726a933f63d7931e995b19648a44c658d22509261ac3371e9d30a63b3800a97f300847ff4bc38d122f0a5cdc62728112e263ec8c28826f44445c440d5a6f63fd2043c0d5010d04a60948086824b0494043412d825a021a07dc0fb010d0336066808681a3034404340cf819e021a099c133010d02ee05d8086814f029c043401f803e04da00ec01d026d03fe00e80fe94af0fac0414881a7de2baa434c0f901ea027c1f4911b0a511fbe3c0919a8fc71e2456746f3a6862dfa352d2a91521184657584ff89ce2b9a263c0d9021912260f081c0882b44e458d40d3810e034c288435d800a2aba095c12b010d0b563af879509fe18fa083c5190bea16dc5cd914c81c70d7407182d51e62436a071c35d05aa2c7c5858c6509122de41ae82d5163e038c1058b4109ce2d9420a8777066a0d841af8a8915ea07f408344158cfe0d740718b651fee31fc20a448986ba038c5b287e30ede3a147fb8c7f0cfe2b0c20ac77b241d0d7620a82d5163e2c2c29e8b4f18ae2a9c6f2835c882b0b5458f8b0b234e0b5458f8b0b082a12245618f9f05aa2c7c071820b1682139c5858b65113a1fa42ed8aa71fee149c16b8a89088e2e747354489882a0d645ef82d519f9037e07a8359142630d480080de882b2de433f80e305aa082c5a08b1f16ee15ec2738b0b15ea46cc20a84891586131c7fd80e316160b5458f820b1682139c5bb857b0cfe2bd48d9841509122b0c2638b6516f214cc5988a61143a274c2da85c70b9214a4070878915ba45ec308871b10591846622917b110225da263cb7916ca298450e89d316da499c8d49211240634941a5898908920e7452b93b089132c2c16a8b1f0a662cc41ae8aa715ea2ddc63487f913fe038c58582d5163e082c5a08b790a662cc407c857b1b022b741f2918b086b17646c4441586ba2a9c8d98af516f20b5458f80e304162d042738b0b16ca0efc1e39271188e2b7463480e101ea1fe4598844d0b8a148c5fc90f486bb2bd45bc80e305aa082c5a08b1f16ee15ec2738b6514c228744e9892112fa34c447e84eb15860d641ae83bf065a3b5c0708b310b8a45da1aec9d314c22ddc50e8af516f20b5458f80e304162d042738b650af624844be8d3109d62b0c4bb8c11236612243dc89ff16610b560718b6514c228744e982d5158610d455384c715ea0cdc3088b410f0649ec5bc9271082a00948b48b5b06ba187c68b86f3125609dc5bb441585aa2b0c0718b65086a2a9c57a861116821a943c1927116f20cdc5308a1d13a610545bb87f91e321ddc0fe83611511105630884148d4b1e0c5bc8a61143a274c7cd80c112c24dda308c435154e0b545618af5066e131c16b80e316ca298450e89d30d4a21a45a78de516f21fbc59884ed0b8a271497f861113162a2469893c709d62dda4e2c7cd0edd1fbe3b787cd0fdd21a63528435154e0b545618af5066e131c16b8b0b01c62d9429b8b311f561dd482c876f020a2a243e688690a2207f45bb856f1ade4402352caf5098e108421a8aa701c619fc4e28b791c9232b41b086a51fee2f7c5ad87e316ee0e6494290a116d932b672489c516f2131c21a8aa705aa038c6568b4f1cb639ae3c08b6c9adf2c2c6988d6f0a6e03847d58b30995b1fa46564e5b95122bd45618e6b16ca07f419b82d716160e642ba8cb10f322cc44be8fab1a6203846b74e49938a2de43e68cad0ef23b0a656c4c71fee2a2416a8ac3086a2a9c16b8b0b01c62d943c08b6d0c4e32b46498cb1166234862ed8526996311342768b9c995b2a2457a8ac316162d942ef878515ba48342238ebf0a4e2cc25cec62712b248524e2caf5098e10d455382d51586038c3d789c50f9a46cc7fb867f16ca2a248608e9e938b2bd456183cd0f5e2a9c19b82d716ca1fbc59884ed0b8a2694308898915121a9472d8b5a8fdf2b0c1e687af154e0cdc16b8a61143a274c7d58f7101c230dc94f942b0b6a16ec5bb8527169e324c26087ef1dc521a63e687ef0fc62d3c5bc85bb0c21131e4e28b7710d20b540718b9d1136319c2634b9d8efe49f2263c9c516ee10d455382d5158621a4544833905ae144c06082f52486131a4e2cd0b086a2a9c16a8ac310d22a2419c80e305ae271457a839905ea223c5d8878524f9271621a8aa705aa2b0c5308a1d13a62de44b08af490d33fdc21a8aa70a1e296c5ad80e316ca187c28980c10ade0b5456182d70f9a27145bb93db239e2cc44348b4097371e0c5a049c5886a2a9c16a8ac326b62bd2434c7cd0fc62de4938904e886b036c28982d50d5221a406d835f199a3f7c5cd81e3010e10d495d806c90d3007400f9357196241140f384a317391aa606d835f142642b45cc856b138a10ec7ef9065061115ae4348c7e85ab1aa416a8b99154d0b563548e8506b2038c16a8b3101ea36245d0910f140e1334230856b1c923f8c5098d4c8ad71aa416a8b31140e3a148878d8906b21dd47f187f91a9a4b0c50942d58ad62de458580e316ca113428c82eb0d520d643ba867f1d0a1f3457a8cad25ea32f45a085c51a42262c6968a3316da47943c482d49a43)) (q (ReplayFast.packedGroup 6 0x16ba817c6ed0f1e4d8c5ab8b591456492c10591f912b247b45958751249a1ff499d4751a49645dc515878f01ea4c945098c09205e353408881591b0e452463f46ed8f1e4d8c3a88989126a1e3c9b18b5716b228ac925820b24a234546b387cd0fce38bc3768dfaa4a32d5c3c7936316b2302467792671c5d1d4649a889b16ae452c515836106b230243a8917922c21e1423551eda2ee2d5c8a58b5914561e3c2269251126a2f5c3338e2f0cfe30243f391eca4a3452c94c919b24960d641af9250a53314cc8bb527b8d6e156a933d267145549363c793631456493471792678fce1dca928d33b11dd49363c79363266a19fc3ba524b94563c845ab914b0f1e1dcc3ba87cd0fce1fcc33f86a722ee38bc8b091cf235a415c0d18b2aa48b00146d0524385c24f32907c355241d41663c7924320b24d8a921ce5922ee116c22e86d10a5215042a1919b169217745df8017268e0b3c0688755244f181c288521588b61174a06520f81ea30028e7d1cf169147fe8fa8b590dbe4c328fac6db0da6472289fc5190b7e44fa8f2c53b22e544fe89f91cf8da62d328d5d3630a7645da8d3c6d30dbe29745dd8b62a2e72cbc3698b2a842f085c3699172a3372c743698b18a2ef2c243698b04a2d314ec9b15139866a46bc89c8a8d15f20d2419e834326c6390c5558a13161e3fc45918c7f0fe640049225139866a46bca0a913915de0d2419e834326c6390c88d8f2114263024582877322932d5c8a591af0fce1fcc71791611692400482b8b2aa273505419a91af0da62bcc1a4833d06864d8c721911b14262c2489c8b1d1fe3036c74290ad0fe63fc289cc6d3235e31fc3f9900122e5446e98d8aa0a22317843e548dfa0e2237c74c510fa21e061400e510f817a061400f51018c0a478428750f5897e41c49174c9188b648ca4e8cc910e322742850ca931b422b7c5578d5125b93fee19d82d707bd3fd638c8c0a9f0f0f3401b4dad8b920f443dc4bdf8732285a235cbdf08d626ac51c89f50d36090c5708acb1f0e4f9c5498c3115c636b452d8f5714e93e1e2358f8727ca2a4a7c3c46b0d3636b47fd8ad71596090c5708bdf1902410453a4dad88d61a6c7898aae9b4311ac6d6846b1b421f346368adc9b4311ac8208a751b422a4c5578bdf135628e44fa8acb1fea2b846408f5715ae2b8c34b91aa9b4311ac9f28adc97bf11ac6d08f87155e2b5456e824315c215d4569878315c62f7c567846b27ca2a4c2b789ab147227d428880c112c22b2a7c3c46b1b5b2b7434d8f1283d706ec0f54bdf89f22f7c2fa8ff525dd36865f88adc97bf11ac5ef869b15b92f7e56a8f870edd19965de876119f111ae3328bdf08d519963328dae9abf03842914bdf95ba25263508bee8ccb2b7423586a11e262b7423586a1186219944a486a9152525261218ae115b2199453a8aaf03fa2b8c55789ab147227d45658d7b1c9119969928adc88d719942358add0fce3fda332cdad08d6357c56a8bdf066a1fa43328ad915ae29d4342861f113a3a145658a931aa247d45578da112922b826d0c4e319023c6c6bec56f1f4d357e3328a7508d61e0c5698ad715962b7412187e715c215d47428c7f155e32045494d459f56144a332c7cd0cca3a14557466595ba0c3c23587cd1b5a1dcc19a8a7515ae2b641218ae10d522a4c6a884e312ea1b4c3c08ada88d72b746af8ad51a2a2b6456b8a750d0a36b46a28aaf0cca2b4430f8acd089a420c49a893d0d52318c4398a9323ea3de423586429abf2b3433292509a8b19945688add1d0a1fcc8508ad49833351417d466595ba090c56c8c1915a635f48f7866514ea2ed61ab94108ccb2b8456a8ae30b762b2c9fd8ad70d0a4704332822315c22b542ba8acb15ae28e44fa8a9323ea138c5da904906861db44be89770dba1d8c16e82db11263ff44628d5f05f535f656e824315c64fec56b8add15b24c9453a8685155e30645698add15b22b8c56b81fd1afa16d42dd85270a522b5422380e10fe631e43b9893d066a22846bd831e9afb2b6455781fd15c62b5c6be80e10a56111c63c8939131a340a6becad9155e07f45718acb1af6340c19e874898332b5c56e824315c22b8c56c8c19155e43d453a868503fa35f408485b50ba22b543e890cd0f0e2b6a6bec7750ede0cd43e68d7b1afa31e422385270a5616d407087491a0535f649e89391142263418f8e731a05306656e93151b5a2b5c56e824315c22b64571861f14ea1a143c38adb19861b4c60c850f084218fc6d089271822111c960852715aa16d43e88dfa98331b4c30f856f0b222b543e88c191ab225f42da8d2d1af93e1e3f98adc9b5b082c7c38ae3159e2b4c2738ad7220236b45658ad90c3e26ac51c89f515ba090c3f98ae118fe2e2c5495101a4962abc56e8e85264a1fcc06f4f879f0e2b7287ec7e9265d3e1e5668acf15ae2b641218ae10fce30c43b986a7066a0d7c1ac8a751526138c6a88f86a1eb0d843c1877d2822345456e50db8b32082a850c53715993ffe0e48fff1f813d5625d829d105126a604f8d89041e3d522d6d0790b5a20744d490310f6d421638d90649777409c69f8bba9bcf0f446f35065879e1eda292c5b50a4a49343da500985ba031417b4fff8ebe1d8c2814ffb9ff630c45714ffba7f642147fac24315b93e7e43382069e9f3e04320863f03921092787c0d90e02) (ReplayFast.packedGroup 6 0x15448e783710bb61fac1df83c3078a149c3098ecd23fe111c26a870d10b11c1661992910f1e00949b187dd008e47b43b58971102a491c8a5896312da24e48c389651822259c61b8c4f1fea431c8ae83c70bfa4cac8fc43f9808e1e3c012936323da4a443ee846b0ed62594608896d12720eac4b1914b0f0a38bc7fa925125221f7477e85810a920aa43dc83d123fd0eae023878f004a4d8c8f692910fba0eac72183f927f2139c8cd846b18760e041cc911b0c7b0d447ef446b8f1e00949b19291008e0d1488d8d891f0a2e621fcc0470f1e00949b191ed25221f741fc8c3b068a1c121fcd29107321c121d5c763008e1e3c012936323da4a443ee89632296313c912833f12ce25b44b28c3b127230445d8839d230e0eac9fc87831c5e317c4e883df234e2d621d5d2910f1e00949b187dd008e47b419f8c3b0ec6139c8cd92910732446c1c0878f004a4d8c3ee804723da48944b68c43067e258c7ef80db06b60c2ca0a81c307f20c9210bc3ab0f3100960128a2b042e446c3fe8c7f0d521fcc235919a842f258c02382170d061e3c0128e432522452c515901f084210ac31e919b10024c942898895282a03046218be708ce3de280fd2910732258c02382170d061e3c0128e43229628ac78d81cf264a50527c2cf8517410096012917314564c946c4835901ea2e845098113099a060c8c54fbd8f163682382d033223500964b1804722961e3c2268fbd1c8640949fc87831c5e32e4012898b1a5a420c3829414804b4a443c787831c5e1f4c023820b0da232cc3dc91cf203e32f4012876ea04b1e3c7de8e4312c61134023914b145613b429b91cf0fe64094a0a9083126a23bc16b8c7f2235409629b91cf1a2a28aa80fca2b0f1e1f9c3f9913f1c5d3ef6515853723de473a70ac7851b4130be16b81cf1b7e12da4f5c6db1bf626d47de8a3292d7160470a4963808e4522494c18d12c51bb634282d7039e0bcc44a888f12722ec467c87b1177911ae29e91ce808f1e3c0239363145624a43f991cf08d638bc4b592911c861a6c8208775282a0d7c88d86ed1eb236846829250925328ac3c7804718da4d8a235ca2b0f1e011c9b1869b0fce30bc8e7878508d627ac494911a985f28ac3c7924b008f1e3c4b58e432522011c717878518660f049488a2b205e1e3c0238e2f0e521e14619896b1c860b7c3ee833f203e2304698880f244a19fc617501f8da228ac94891cf0fd61e3c3c193f9203e1e1461987dd067e313c77e91a120ce2ee442890250cfe1dac4b38965186e2ec4917879319ee4504202502594561fac36887550582391c3c28c32a03f1f7419f85ed073a160491287990cfe260c3aa88152049011e94887dd0f1e25ac721833f1972011c2f6901e91870e743ee8bd51a4a26440a488c2808f011c4c5880f203f45dc94887dd0f1e25ac72192250cfe0cfc515868d0a763edc8b994151cb2485482c404792d632e4948878f1c861f746548c55205e473c19f8efd008e47fc2e4816f02f24fe46b7911b22ee150480f919a808f25ac948878f1c861f7465485b5052a011c8bb5169a03e4fe2023d02f239e1d9c8b4853b008e4cf48b951698a7645cc87ac5dd19a530ce56d86d315ad25ae4b591730f1e45dc61991689dfb1b7436c8b58986728ac8bb896b22e614dc5f891ce92d725ac8bb8a2b0f1e3bf46198e2f1d9a473c87a91ab8a864d8a87ac7e720161f2a619d1ab01fa30cc5d0845b1dfa46ac07e8333042650546f590f522ee280c07e832d066a1ebc3c793631f6e259c61b80f922364a441cc800b27fa04b405f878b01a24fe450b919aa3573bf48d58ba0a1eb3bf45d090f523573d1489cc0f5066543d607e90f518671f4461991cea1eb280c77e80fd0666084ca0a832d066a45dc3c793631f6e259460887b90b6a29ba77ecba108ba3bf400b818f14dd3bf61df896b0f1e0a5410d83e907c638bc33b8a2b0f1e1a7477e869b26c53bf63c79139282a4a443e9896b22ee3edc4b3896512e217b461b8c11102a43d462a8793092a4cac8ff467d865219f2641c5d90bba005a4ccc69d042619e24b5c99914562efc4b591731906473c2ee8efc93331e3c51587291c5e26649b187cf177e25ac8b980fd0e1a45dc3368673065e0ccc19a83bf17aa262c407876b1f6e1a3482c8a8299071e3c4cc902f26c526665158bbf12d645cc07e8999223630cc8e789eb1b420f9419986730a5525ae9268a2b2356266488d878f0e5238bc38691cf227e1f444f5896b1b42262461b8c830aea49463c593f8a49b28ac5f891ab8f1e46aa925cbf126c547e63e7924b0da6286452e8b6323f22b6a925ca1114aa2d5c56b91f9a16220ca8f6d371271d40be2a19176898b1d54262873c93d74a442fa902f0f1e47b49fc941505b20e3c89c87df0aea1db40e7821705d627aa8f6d02f05d617d43c787830dd945265ab86d316c540be9928a2a93d728ac4f3cc6d0f9a1d463f380048ddb473c4f38e2e842f1d9c52a89c7142228ac3c7914b042e390c37686a706c2359c577924b0fce082c8fc8e2f1716315c88d421786b2492c8cd91770ea2085a376d4150f1e2d5c72181fd0f1e4d8c5ab8a55138e28445ac86ed18ce40bc19a836106b227ac1af8aef236e5054604911b2676200417a933512b207140608e2f0f064fe48fc84ed1d062cac9d885130a2204ec2518f9d1a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x418275fc57b0b8a36024a0c94116253ace2b580049c7f3f2475f4dbf839e0d0c1cc8d7320921db44be86df05ba0b6c4498ef91ff935760ef806c88cf119c5888d5d22d5353606d8c4888cf284c6ae901f164a15ac23388a39406228c6a68d89140e3f8a2b5cd6b048648c2233cf3315f6284c80f8b250ad635748fe84670f1e2b24509901f164a15ac5568b111aba36fc34b8eb30ff248d43c58f912796344490a935b0bde381e0608183021936fe1cc878f15922d845bc91e912fa337c9ec44679426407c592856b155a2a3c5648b1116d61a2c7038b61039e187c6df886d126a2bec7bc8a1f0732119c78d4e079aba284c80f8b250ad62a3c5b581fd155a0ce457d8e070ade38fc082c50f0a2204147d54e0785ae4d6c6b980c112fa144c6988e06a03f2c446ae91c69e4f36fc49a4d5d96f21fcc6ae8f2718d21aa2793cf2715593fd60608f430f353c9e6ae8b7917e22dac5f786a116c2187c54781cf16221a2c1218b7f0fe63a1457d8ac9073236fc78d886d126a3de42338a1e9abb2de43f98c6d1fea2ab410593c516f22dac3f98a8f12922d846ae81cf0c3e3aec4938e851e4e2b227facb791f771fcc63f4f8581a21442429c85303353cce94b8b7e9e4f0b5c4654e079c0e3eaa790c4e712b13bf69ac80d102193b3e575857515f13a561af90ad25a939965d1879493b30d4c4ec4a5995e2285452c89cb157e4a847624e578d2e42426f2c6970c9d37464548c370fba0e24622855106e935f61cf8e571f950b1665c923e80370d0c16283cf0e2e006a690cdad105240c47934c49861207a46248306948f16dc2df8a4699731e3c8d980e523b1300e0658009242d2e762e2928e9417113457249a99bbe3ccc3ab489d9dbe194c32781bb0e7e35e2380cdd9076237640f4830b1bb207a42d587010a1a195240dc24301c51fa63bc8aaa8e931d2468247c5980626a23a1c2d7079a206c5d540e581ca1a7e4a480e28827160441040e5913a03943f487c51bca104c398872f0e863eec00b4401857a4952072c89d0d3e1e146d084011bca03945518b0715e21de45b4878121fa258c8a586a711b62a1228fc78122950396200861f1bca32e43c28da101ca2a4454b8a9508261a9c538920d088e11346908a9a88271a7c87e40e58fd2379434f80e50d4e4cba072c4010fd21dcc19a8de5197235f434f87851b421e0c35582430a3e03942ed8ecd184a149c3c083bf01c2111c2098a7715ca2bcc5ce8ab08827268444d905b004a2784209451f8f061fa43c28da11ba21dcc19a84e709da282c2ed8ecd184a149c89e83bf020a324c289920b0a3e2ad45738c6515f937465808ab914fe2bac6328db694172bfc1d98ae9156e319453e40e58c3e1aac12188630cfe3684a1488e3119223bc4659427115624b462189391136223c2268dd1194a339c79f9187122e2fac4f78a0b07f207240e88a7707820394872811b1d022ee42118e65082d38365968b2f166a1b4ca0d4d7d8f0a354465cc7e91d091a7e3c08bf10ef22db45f884010d3e1e048d78af50c421e146d08aa711b62c2a34fcde50d3e42f2200c4010fd20c3c74a44018f0a49a46d0889d16b6090c5af91b715422bbc55e833726761e0c59d89c7142229542fa8de517e21a9c5ab8a8322f2226c6988c3718ce22a478588c1100226f489990e503523a0408d811d023e15fc3ff88030f36214443c86d90336096c162840098bf0b644a74c4f88323b7a619cecb222130660fe864697cf3b3c4064a6f98c630dc31f8d7d0f2928ae4be892b1126306432241a383462af45608621004a2acc515836106be2ac453989f30d22236c8248da10f9a1f4c6368785234528ae0d18ab3157a00947908abf0d062ac43b987cd264a1aa453990491521068e01283591d0a3c843ba87cd0fce1fcc8a5867f0d4e284c7f8885914de28ac5788af315da2bec387905703462ba2537c3590eea19fc94d8a9f15462ab482b81a3153528ae1ac87750cfe3a143e68025175625f46968a2b16b22d5c5b08eed22e128ae74287cd175625f469683590eea19fc8248a85151e068c8b74859960a29e45729049152d1c16382840a8ffb15bc822470585821d62012c02522ed11ae1e88e0c87870e742c38c3a875717745374047a11e4112012d291008e1e3c01293630fba47b41d58e2f078615048cd870517d248942358e428e0b1e3c01293630a82466c2a191cf075638bc94887dd189e25944078705182201bc03a83d1006e1ee488d85c922d11c164b192910f1e00949b187dd075638bc4b28c11210a011c8f6914b12da24e47fa918712ce30dc1e185191dfa47fc026839d0f3216042c393f9239e20cc2e88d8907a90eae3c7802526c6479438291cf0756011c3c7802526c647b494887dd1f26390c912878512ce30cc16f89a08e0b1e3c01291aa87570eac1e143f98cce0a9c33143c587a24caa1e1c78f004a47949b143ab8f1e28ac1d5856f07860f14717878327f2139c2ba919b239e417c28843c5a5221e3c01293630fba011c8f68e43244a25c440a8965176230444b68939067e1d8c4b1914b1dfa32e47fa8c5f07be40342f6906726190f0e1d5878f0786466c273858327f2266c8e743c387561e4c2b785190ec6011c3c7802526c647b494887dd1dfa28ac235876b12ce259445483f918661c14717878327f216042a485750a9e) (q (ReplayFast.packedGroup 6 0x374665c88a90ed206e476683bf2266094c12b91890f06135c43c838f05b2354c6c8c82b115228844eb8b43158a2d9c786811d023e3a0479886d91735354e3ee805a837332e426b82d9037225646a990c916cd354e65c84d705b206e447786210d661da43f5878318ce30dc1c782eb1b22354c34a802516ba2cec930879b05ea15bc2bd80c121a5354e3a987550cee19d426d82b11aa608726c8c69d135a1d5411b8f3b16ba08863ee8aee83731da43f587830f5e135c633838f05b236441108dd10ea61d5433b867509b60ac422f91e1004208745c982d105ea423c0dc4dd189ae319c34a869d055e13b45998a7d23e22caa157c4d718ce2d0c53f91f1167508863d78d9119721acc3b487eb09ae22a46338c37071e1e3c16c82eb06ca0edc5c98beb05ea070c0608dd10f960efc899918904a2045c288856f211e1e6c92d8293055e00940c582d10caa10e411081c1017d37463d78d910fd6178428886051fba423a6c6c7dd166532e626b8781186b2dbc3ee8af2981b1e045a6491789ae275c5108879115244cc8c4825502363faa489cb331a8e2d9a3b4c4d724ae1da241fc8a91e1a1af461a48178aa23a0c0d492528ed31e0c26b8c37071e1e647258769141e37a424a86d110f2319c16c8817181a160450689c3107e2fac0e1827b10422d3c7b98f3b16962bb44ac8dd104ae3a0a41fc38f186e205c60687990f06135c725834515d9205e3c78783186e0e3c3cc84d71c962ce440b83451d9d205e3c18c37071e1e6463382d905ea03043c78f4319fd1da63c18633186e135c3b48b4316721f6c48b47698c6630dc1c787690aea20fa3b4c4d712261e0c6338c3718c60e3c5a888170f3632e40e88d990ed2299c3c08e32997330dc1c788170f3615fc2c089c3141a1e0c43c882b05b220843c08e330c4223bc2a78e8304ae1b2a40bc633102d30d67408374922718cc61a408198ce0e3c16c8345199e3da4040480d871e20fa26bc80d09ae30dc1c7883f05b20e3c63388d719721f342b7851112261dca6a3c4ed12b132e640684d7186b30dc48bc8171bd111be13d90fb08dd203640682ad186e0e3c3c78467122e3f8c68a8b78922f119c3e68ff691af20341568c37071e235c2338b47164a285c3e68d6716f1235e40684d7186e0e3c3c780e519fe20fe3cd88178f020092406c2ad20b118469a093c289af319c61b84150ede1dd43e68335102e37a220ac6a101c50ab60718415055a135c4a48aee89af105415687f318ce345453b89ef06723b5220ac2ad15da038c61b87d11bd21b4430886a11dca30dc1c787d10f3215bc20a8c6705b2135a308cc370fa20e3c60682ad15d630dc3e88de90f0e0092220c07b0245105620a82ad0f5e30dc3c782eb06ca11041058bf115e910561568c37071e1e3c308888115d62b9c3cd880d197220fc15689af13f2105241fc38f186e285c3e6857b15de30dc1c7879b0da2319c3508651038620fc6cc44158da61b7436f88791152319c1c782d91cde3f0431186391d024b5c46b901a855b30dc5e584150c6600943c382ac92270cd470042ad986e24845e586d111520f1c899825101c610543198025055a462424c863318ce0b641758365122e446c8c24499a64a038a156c69b0e420da4769909b00d61264156932505a510560718c37124222a41e3918902862f2c24a86d105b21f4c77a887918ce0e3c3c78c3517fa2fac17a88250386252c37086b3004a3cec48984f90a02082c9018414922730dc5e582d911520f1c3e98ef51242125443c91890286319c61a8bfd104a252c3708beb22661af442f81a903aa088c02c89131a2730dc49088a9078e46240a18bcb092a1f4c16c802711de17d42a8858c986b038c19a8343186a36345414c3581c60cd46894879986e3d945328a3d186a21e45304c3594da501c0728f2f14a121e651e8879148a3d94532809918ce30dc1c7878f05b21ebc3e98bcb12421b442b79141145a1a9c28880c105ea30d419a8a351a8e2ed28a0c3c70fa601cc038806f00a20264026804f071e27041a18a5517d6070c75b8f3b261a340451d513f94da0394528511b8c3e154447750fd81820be40e1915098a315bc6338c50a18f1f6c6064f6590f229146338c37071e0b6451e834519924f5c17a499b948214ec524487990f2299443dc541148121e643c8a510a7a290243ccc3710f203945368921147921e627c85830af62944526887914ca082c43d869f14a921ee633887b145a270451e487b9a2a07e243cc57b149a160c5288c67071e0b6443c84e50a02292417a899b067628d243cc87b05b20e3c2bd8a4d0b0629446338879018a0bd419d8a3513363d9243cc2d911de30dca0387cf1bd201c4037804d1152431c42588790246115492950c785b223bc0278c6710ba11bc6678a3c88df18e4237487b986e15eca0387cf1bd21d9c038806f009a22a4633838f05b20d1c00582f5226646240628501024623bc426887b08a942f624984910f35209e12b8826a15b160461d50919fe6142a4cbc09f132e3b5a841ccd90f2941663c18b790f06119c1b087831a26119a819c389187540be20c8674a04b119c547834716f9407e3128ffd85ca232a7f1d3cb0f322dfa7bcc0f50666086c1d5801693d71b644f54f33851a057c0364ef9879a26926f0d1910e360f3c6f04e658dba399421640eb81d6) (ReplayFast.packedGroup 6 0xb641c782f9005221e44548c371bd21e6424a814d035a18cc05781b910123dcc426883b11de1af41b7837502e602ac2548122801730dc6f484d711520b64477800b0d7a44ca0dccc6705b20e3c17c8c370f32141c63382d9071e0be44548c371bd209c41ba8117035a1b4424f80c11b320bac0dc8ccf067639545588ae70d46194432781db08720d3607680be8373319c16c838f05f222a461b8de904e20dd40558ef50f3205346cc808109ae2df41eb83c7019620dc452800b069902be63382d9071e0be461b8799029a37a443c88a90a0202bc0dc82711dea0dd40b985511d5906e60578501029a1254014881e835b319c16c838f05f230dc3cc814d005206b428080af019630dc1c787991bd21254040887911520b6441a883b108e20247e182711dea2d841ba83db0aa2048a0d6c2d911de30dc6f480250d66319c1c782f90f32053424a849f0052366404084d710f222a417581ad16ba28445b08f7324c209c477a8e551c3a0dd45ab80ab0c5618a44028807109a20ec43e81b90953285c06541ad986e0e3c3cc814d1bd21254014887911520b647e18fc110122094426883b10fa300c96b857b0359127e63384d716ea333c57a44418bea23520d6cc3720ee0e3c3cc8de911520b6428080c511de048c0b981ac83730f641ed8455221506b6899918908821152080cc37071e1e642c08de9092a21e445482d9102e06e2040c4d7186e0e3c3c78783020248fc04081ac855f3b9c89941ad9682285c58f408198ce0b6461b876902021e3c26b923f035a49745fe838f0f32382c43c8de9092a2fac13d8059129a20842fa84f911aa287457a817f01021b820dcc46f11dd06b608084d716e905fe43c8c37071e37a43cc85812762125443c88a9071e0b640bf881711dd040661b81b91bd21b443b4878309ae0b6415781010f0200945b786db035a1c8c2548729093d1c8e61b838f03721e643c184d70202314461344a98f06003c5458c97093f3e4c48941ad89ae21e44548c67071e0b6456280a50782070c89991891e76095c6c84101855e040461b838f03721e646f484950ed21fac43c88a918ce0b641a28ccf11de2ff417a8e0b1afa3da40d688211ee61acc4ac862d0d7a00941b78375077e0f040558803142a27c4394869518650abe0808c37071e06e43cc8de9092a1e0c43c82d9135e27e457588ef02fe1e04579417f8c5e1b6c41f4101986e0e3c0dc87990ade1da43f5878311520b640808aeb09da154457483710bb630941df93e30c2e3b3426d817f23ed040661b838f03721e646f484950ed217d43c184d710f222a463382d90202309c1a28ccf17fa0bd4705827b0a0223544108a01102d040661b838f03721e642b787690fd613e415785db184a185c0808510855f1da42fa878309ae12a461b838f0f3237a424a88791152319c16c8345199e2ff4705827b11aa20842768a05102d06e63b4878309ae30dc1c781b90da21e6c2b782af093e19dc27687231b1a351a391c7eb0e461d049f148819b2e2882254cb4309da2cca24fcc37071e06e4368879b0f06135c3c78c270fba2202157cc37071e06e4368879b0ade1da43c1878f05b2127c25487dd055e1c8c440474b963215ec59d42af85b206e425488ef0fba135c1578af10c4e187c61a86e715dd0abe0dc84a90fba1da4633874b0bbe178448b87690fd61e0416c81b909521f7426b8c37071e1b443cd849f00b630d41578c32922f257c9e1869514ee47c4577474b8ed20b640dc8c37071e1b443cd849f09521f743f587cb0f02016c45483bf2312050c3c184d70cee26bc61a857f1b7112a616c84d70ed230dc1c786d10f36127c2b787eb0f0621e44548a2113ae2d0c613857f0b021c8c3a584a9011a44441df8781226646245b7825704a6047c7868bb68e972d9c4898b6f11de1b9c30f8b5c89531e0c26b8b430ed21fac454874b012212a48888781077e2dbc8998253122d1d2e3b487eb09ae005c4af8a8b0e9632d499f867522021f2a3a5c7af09ae318c33f869516ba218449247238fd6176c7668c2527c6149c287818b09b61d2c99f8c92893f15bc3f587230e521cbc39887410bc2005c30c819d0e0e26820dcc7690f06135c16c8cb903721ca424f8ba71225127e0dc8a57093e1da45d3c7310bc21cbc90f4a5783721ca465c878f05b22564878449f8fba1e0c26b8d46837332e43b4878309ae0b640dc849f14ae3b345d38913219225646a3c67709da2ba2489c91316852e9e3ee89130ced295e3b4878309ae21e445482d9077e0fa41f591332312005c12a8257095219dc08e811f1f261e3c78686eb0fba43c46a38ae88dd728844eb8ba68cef2d0c3ee8aea893f06e465c87690fd60ca415787530cee30cc26d8a56855f325c35987690fd61e0c6338c3718c60e3c175867f0d2a0094157879b0dd615bc2bd857f0b0236e43e591110bbe378c7d291e1066a2fac287849e9b7321e445483bf07d20fac8999189002e0954129811d09522ee448b8ba51b2f1f744fc43298bb63b341f483eb1b2e43cc19489c8837332e435987690fd61e0c61b838f06ca06e47668dd11b721a5434e8025055e1e6c2b7857b1c66392c87f83ec9c971da47668e3309ae319c1c782d905d6136c26e90a717262fac17a80c10a2a127a719c7691c03062c6124db98ed2176c76687eb0eaa2ffc1588db9002d))) (q (q (ReplayFast.packedGroup 6 0x70c51a81fd0455126e0378071009e01cc026805103de28ec75b930d191a312c51a423590de28c40378071009e01cc026805103de28ec04d8097046a08cc0e181f303fa28d41a9830901b6027c5208a45055b14cc52441f18c5201bc038804f00e6013402881ef1476088c17583430732491c460886f03e247243428f3e83e307c452e8399068618a492388c110de01bc038804f00e6013402881ef14763adc0e182350d1629020f8c399068618a492388c110de01bc038804f00e6013402881ef1476183436891f50d4229043458ee5046907be15681ef14ca07c40e1858d009e0144037807100e601348e4868f093513be29d8a4083df07bc027805100de01c4039804d055a4c34530824314d247d41218a6927ca28f43068a30855b29842778a650d2e2fbc2778a65103e07c40e1872327ce28c415686fa903f4f9c518834314791bee528872314da1bec04d8097045607cc6bc870d27ce28c41218a69147a0e6492388bf117a30dc6088e2112410ab65288a6d048629a44368c37055a28e43c58a4d147a15d449047238d2e30c2277c4ef14c2290440b872314d9205e3eb8a3c8e471a5429d854314922944281c5db1a2113be520869303e2070c24dc4a909dd07c6027807300a201c4026806f03de4c340f88a31093629942818a69102e1c8c52a4817868e073c34785fb18e608d2391ca611e76126c5328a61148215042a18a4501022942281c1f11462126c5328a61068e013c039805100e2013403781ef1f6647240e7868f046a21b43bf804f00e60144038804d00de4c343108c630c8610846338a3905b2140c17b8d0b1489126e24d846f88de29a224dc1ef03e228c4027807300a201c4026806f261a126c3068a3c8df7298433cc69b138918361cc83430c1a18a63ef87d3227d18363069246893701cc038806f00a2013436891f50d2e1942237c24314c107c60f8849b14c907c60f8833508de0c220f8c46f03e216362208a69147a1f5c280c77914d911063ee8a3c83e314041858381147a316492341ef8ef607c451e81ef14ca0d242208a5514c21b9c79d81c309de14063498a4089df14043b5444194c2026c51e81ef14ca0d2404b868f08821dec0f884ef00bd07be0f7849ba7ca29820f8ca69147a0b143ee87df14ca2fc452841ef94c207bc0f88f3d14a90a3e3c28a6c845f0d1c3e78f6283e328c43bd8a6903e207cc117886d10f21e2451c422f839e026c04b822f0d2229020f8c44106d107be2208223132a126c0f781f1037601ac1478a610e42426c33c441d8dce107413f449b84462654220849b04fe298224dc4410c9a298420ec7210f0e1b3c24d841d1da51406603823489df25b46218233093f07cc1b444418882127c53284a9869228f2220c44114ca127e34d8a608883110433f82230136025c254896d18863cfc119849f03e628d4520853b013e2922254c04f00a201bc0388073009a11048e48f630f021dec53687cf14d1127e220867f04463cfc11a81c3093e19fc18583810f121e0451c87870ef629b416f8a4d14d20f5c3e78be91d8e30ea24fc67f0882088c79f846f81b621ec52244678a6a036c52244418d2a2982209cb7f23be4072157c00b068e240a0d6c0870a2105fe0bf85810afe20920bfc7990f2a0e7436e882482e72de4992846682030d8406d8fdf208a166464240afa7ca1fe475540818e0e1bec973400b89ae0bac3c7808100162df408092a50bea319c1c782d9204a0bd40578a8f038a3a348f88a29005621e461b8fad15f637a43cc8495029a20247b9891102fe0abc2c6862d2579040604084d700162df41758223020205cc7d692e5035905ce08082230102135c0058b7d015e00ac43c88a9186e0e3c3c782d916aa457c8638de90f3209ec24a880908de213447784a902e600240d492d884e3168c5ed41018102135c7d680810016135c5be8c67186e0e3c175879925ca382a005c08109ae30dc7d6800b0446104c83b81008017110461b838f09ae02047d6879918ce0bac86b8e55004e002c1384413888230dc1c784d701023eb43cc8de90da202bc4548c6705b20d9411181010b0e050c705858106e2494c19a8b93068a2bac1df81a915ce27e45768ed715d2104c24f8e44820330dc26b80811f5a37a41c78799092a02bc13d802b10f222a416c880908de213447784a907b60f1c4fc810102e600249d044a9986e0e3c3cc80af115244cc8c481a90aa205ca220cc3709ae02047d68de9071e1e6424a80af04f600ac43c88a905b2288457b83c7226646240d48143104a202440e894b1222110447785511e5605cc1118d12888309ec31c86bd0dc10abe057802b186e37a41c78799092a09ec43c881d0102135c3c782d905d605fc47792a51e5611020b9c0af186e37a413d838f0f32125443c802b104a21f4410885d1012213445482d903aa337c96b80b7024601ec0b982ae893f43f47cd441384f600ac4548c3719be18e496b88ef10fa13c4277880684e3382c0d6c2d910f202bc0158c37071e1e646f4849508de23bc13d85f518ce0bd428088d502023e64500400b815e30dc3e78de904f60e3c3cc8495005621e44548c6705b247c4614834723120bd47058f73001614040d64101815e30dc6f4827b071e1e6424a802b10f2040420941b98ea6134430940af8102135c7d680ae835b154446a40af98ce) (ReplayFast.packedGroup 6 0x10c203bc74913e9001e0848a21095227e40848a21000e27c419f81d6800f001c512870b000e28942c681091452288403b89e90d12001c51289f90f9a00fc1e392111e3901de23789ed00ee28440038a2503ce1e8c96f4077851e28140038a2513f211bc4f6810914421f3401e803f195e0cd41a489e90f8a449c506853f1401001e4fc846f13da042451087cd051e281401e803f000e280403c8caf066a0d2419f89e913e21f1403b40798f1e27e423789ed021228841478a050f86001c5008079003e11bc4f68a11096627c40038a01021228843c789f90f9a00f401c8993007e28a43fa87f70df61dac4b3896d11e630dc621893920f2461c5eb875f14321b9c3c38ca1141227a42bd8a1720c208c469c83811ee6070c18584931a451bee23789ed051e28140848a210d1227a4329c34f0f8912ce0848a2108de27b40eb867f0d124dbc4f441d7821228843e6803d00761dac4b6896512722ec484f918680f304245108a1d0fd601de29f8a0c800f04243c789f908de27b41478a050fca001a03ad07519ee0f344fa87851451001e0848a21007e00f43e68caf1422194c4b6893918861bec455846f13da01e403b8039000e01d468c89e90d1208cc1189187058e1d8431381d71432216c42f87810f1221d42598a291dce0f1c1c4836e8fcb27e451087c3866a0d2419f89e913e21f1407c8d890f861fda37dc109144200f401f8d2d101e1bec508868118f11bee23789ed021228843298349067e27a44f881e71ac111be2378a29143a1fac37d470b8fca2872237c46f13f11bee50681090cd72884306c54313f911be0848a210f9a0a3c502803d007e0d142378a0d0c1a28743f8866b14322f5c387893912da26343b587b70d120efc85489e88cd704245108345144a194c4b3800b0f1227d2329c10914421f34254876a8c1b11bc506803f007a042451087cd068a32bc50889f112ae226c44f88a118ce24e44b88bd7244a286433f8a1d0dce1fc43288a2503862002237c03f007a042451083450f5e17d43fb860d12ae11bc44f460d8f5e04242fa87f71e3a1f341478a05007a00fc5eb8939131a27fc6fd458d8efe27d2084ca1d021216343068a1104861fcc4fc8a29007a00e401f866b18f224f443988a1226e353c4f48bb513e104262c68a290c1a28443e6803d007e27b450e87f313f22834329870f1432042463c866b8d0627f2084c2431452196401e803b127a24e4450898d0f1227d477b8b891eba16d450489f102123232329c61f007a00fc3358939131a35543da8da10b761bea306c6530c1a296c3e6849b0f5e00f401f8a1d0d422fbc0028da10e162f5c3a4c78914311c2e3508bef141a27b44fc8a25126a30dc6e585750df71e2c504460d8c1a194e2c68a288c1b183450686318fe62872306c6590c1a436c50446298f123682306c03d007608ac3ba8c8d066a27c44fc83cd0e9116363f38a1c8a03281c78344ef8ef228a2254c68713f9126e1218a1c88df1dec49c8bd71431119e3bc8a2488831df4512428f851e07c60f88a2088630d144f6428f851e10c45f78a1c88632834156c53713f90a3e32c803d007e19fc1478a110c3e31e449a8c6313fa14cc50082ad1412345c65e84078a6e2832156c1f1144227f401f803d0cfe0a3c5088c791276239c01d84ed0a6e148c50685c501ca05ca147c1f1144208ae3508a1c844f27a489b89f883e314ec4fe41ef85c24b1204dc40f119e237421886d308f502665a08243168501ce4a98b3480df194c20c8bd8809f17a4892401f803e28b40278a6506c2013c532801f145a1dd43538a6080a30cdc6b7404f94821c2c530805114d211040274051809e01bc5288a410b4214ec5248f1520be205c536404f947a13bc3188a5114821c2c5248051146a01cc0288a35009e007c516809b0132102446088bd1a6230440f780e104ca013451841ef984a14a46458a6c80e70f341e08072812f1c0428a843b00220c2a045c56f188901ce1478a3880e3038413240519336014451e804f003e28b407a83ab1b1216d42ed85d914da005c3eb9113077e089c8d0406f8fb61f54115404f809e01463188a50809b036c026404f866a007c5168a3d067e0d1451a8a310f8a292429a8467148a013666681e321b9007e00f8a65095201bc038804f00e6013402881ef1476026c04b801f14ca1a240f882ad14d22fa44b68c43046607f451a81f312e220543e7899b013e022c51842ad83e2007c532806f00e2013c039804d00a207bc51d877f0ef628e4986870f147a1f5c6aa8c1300de01c40278073009a01440f78a3b003e299411ac6890ed507c60f8822b8a0229a20f8c01f14ca110400f8a6500de01c40278073009a01440f78a3b0d1207c4254876a83e3007c53284a912e220545368a3d248e0e243c28a38803f11bc00f8a60811728f41cc9246803f28f40f782230136026431481f11462007c19a833d146a29045098ff1148a082c526808b142e260c40a8407077e03e4156408b867a28d419a81ef04460e0467985331492265c0dd809e803f07c4518862903de088c115924723420e041c483bf1472007c51a83cd051d007e679808b1f7e311c0dd821f21d202e4159837f0f16054c00f422b83e228c4314806f00e2013c039804d00a207bc51d809b012e230445e886f182208d433f868514aa30c4536849b191a)) (q (ReplayFast.packedGroup 6 0x2366003801f1e610c8600f80070641235600f80071e9d233e00f80071ea912de00384b6916b001c00f8ca2914b007c0038bba9143007c0038ec49103001c00f8e4890f7007c0038e1290f3001c00f8f568b5b001c00f85ac8917001c00f848a870b007c1c24425803e001c2124873803e2f32225c007003e112a38ec007003e1c72049c01f000e024a01bc01f000e00da437c007003e3fa2436c007003e25822fcc007003e17e2435c007003e3c8a42dc01f21690bb600f800705d920fe003801f1ef520ce00f92cc905b007c9d84713803e001c3894829800e3a3a412c01f1e49208e00f8007171513ae003801f09d520860038f6e903f007c45a4171803e05c240ec01f000e20ca017c01f005d205e00f8007198d0f4e00f800707a5202e003801f1d0109de00f800704ed20260038ff8900f001c00f903084eb007c0038274900b001c00f8d709007001c74147ff800e3fb20e3c007003e071a0ccc01f000e06623fdc01f12651fd6003801f12451f9600f8a4e8f8b001c7c047c3803e001c72d47a3803e001c74d4777803e23523a4c007003e398a385c007100d1bee00388048cd7001c3ff4669803e001c7644631800e007c76c460d800e200a2c6c0070ff514fe003801f174914e6003801f105913be00f8007105112ce003801f101512a6003801f104501fe003801f00fd127600f88088937007c4124059803e0162238c01f104111be00f8bb888cf007c40e4441800e007c662443395da291c5744431a53634d2203c24315850d063458c9c85d3007c00389bb153629f45748b351eae2ada156c01f000e2a5c58789b314f22b947ab8ab2851f007c0038aa1157a4cec4e38aef15063c8c5af426f95462a1452c8b688467001c1744231a6c239dc541422ba0c62d7c591937f27ee190a113c6cf093a426a108cb95206507c63ac90ff05a504d63ee813482cb2aec55887df02932b0c1218ac682134b2456f40b195e22bbc53b8eb915e501de9598b6a80eb06241bf4063803e001c45482df175a289c1eb88f7201a0f7c25d8e6300fe02cc058887d11de37c41bb826f1f1d014658a85b7162d00fe0319044807b176499e403ba24604940b24007800e27e201ccfa719b9001e028814913e200fc5108007144a220403a88a112e2489434989fc800f00fc510814913e200f401d807700a200fc510814913e20cfc0038a15007a00e401d88a112e21de451487d700be284450e877f1f6627d40e189fd05be1a4c4354077a0ea0f34277405180a227a203ac03f144205244f8833f007a00ec03a405180ee01444f68109009a2832084c07701b60d6c0038a1502120ab45028e59173241146248c9080a300fc510814913e20cfc0038a1512ae34c44c58a1d0d3a07c451487d700a2396490a8c990a5101460a489f1079a00fc51087d7067e255c698898b1762281429c89a500a2110450441f1943a001c50a81f1042227f401f8a21000e285429d804f140907c600389ad142905260a481f1140905260a48a29000e28540ebd00b1b11052601f8a210fae05244f4834903e228141138a0d075627a40038a15174210d40eb80f51e8a005c04f833313da43bc1f18695149627d2113c03f0cd507c601f81f083af01dc01f8a21007a00e45088f630d1e25b46218f7d046227b40e18d608293001c50a814906aa30020a4c9fd007e288407a853b140904de2ee8bbe80ef280401f8077144104260038a150d3a287203cc04f0e723fba03bc54113f900fe01f89fc80a3007c3e983cd140a223c45e89770076264c9a4892117960b5c19b839900a217140a49067092a0bd428388d4807f00fc5028007142a28745f88406807f001c50a803f18da287201fc49b144a001c50a8a1d007e41044f4403f807e284403b869113f901de3f38a2913f21f3401f8a11000e28549f289ed00ee2824824878712c501de3188a0d0f9a001c50a803b0b764d2450189f0807f00fc0038a03142900fe03c8a0913e201dc19a8007142a1a5c01f89ed021228a44ab8d3113161dbc50e87f313f234145064109800e285434b8c31143901e60038a1527ce1df45128077066a27b44ab889b09ae3ef203bc0070866285201fc00727ce2852003c03f000e3ca401f800700f2187c03b8a1080f300f401c9187127a21cc03c8a110212089c0849187127a228401f8007026e1ddc3538a1c826f0cd41ab8956821327b40038c7f007d01e601f800700ef08ac3b7403f944200fc514828f140a27e403c833f13e23e4c03b4079944201dc4fc8a21051e281401f8a29000e176c7c9878513e227d41e08467007600f418f8d311182226c61b89f9110231141c4856f2072101201fca1d007e01de3068a0c807f01dc4f8807909520424003803d007200fc621893917ae31e43348a1914221c3437387590ea60b0435189e9068208ca03cc07713e200f401c803f09aa27f434381371886236449c807908e22f5c63c8541084228645088a010dce2e64847865513da48dc0e1833b046227a209bc9f1021300f401d889f12da3d744fa81090f9e1dfc5124109a44a27e203cc687007200fc46c84710a8210842878a0080ef0a3c5028659007a27f434385430a8228345008d8917420eac2da85d9192601e45cc850f13da15bc2d08a250f9e30ec866838f00ed01e61478a0501ea005c03c80f9026d01e604189f9013e) (ReplayFast.packedGroup 6 0x3e449a392151dfa4d325dbcbad151a2ddc3508bef16a62c3c3858b7f16d21a2c62b877515560cd41ac8af9158e0b5c8608a191e712eb69928b769753293c3b7482f99a2316c67b41bf856606fa10fc1bb043d1dc622c8f6c8e172ddc3f3876f16ee1f9c7428b770d422d7c3538a8d1b6a2da43c28af90fce2c3c563905b18ca31fc55546798df23052081c8770a7d01460288e5113b2040c3f38bb7166116fe06280c70e950146081878f0f061fe4992878b1b421e0c081878f0ff201449f290da80a30144002410382061dba2dbc4ef06f910ce835911512fa155c47141079696041c59642c58e163e7a083c5bf0b6e05cc3c189d88207040c08382c51ca216d434d9394858b040c3c7878313b216dc3c28da1058a1a6c35386a10f022bfc5098b2b1c1a14f474a8b12858b041c081c1030f0a1e2c72841038b6a0b1472881030d364532162cda1105e2d2c1628b4b0c4e3032162c433169e1e0c1c48b2900a21e0435386a1169a2c0c5408e71089a483465681a3175101463c78bad08660b146b587df0f021e0c3c28b29169a19e49a886270ee21a9c3508b031426009429993531d2a01423b8c7df0cf24d446d087cd0ee20cd45dc8a9f0016226c73483611e112ee63ef878f1ad61e045a686270f062ce427687cd1a1a478c5408c1902c919e63c7867905892ede2db8b4e975b2e440ee46498c921de45d3853b166e1f5c5744ba795ca1f5c588464997221de406085a10c920e040af850f1e0e0ec41d68f190cfe4d9c3b5896518222e9c29d8b0115ca2c449e98acc974f11945e38a9a8c932e442d0850f1e3219246708ba5996e2c2a5c5c56f1de12e0e1a381cf183a3d8a4eec9dd00d92dd60868151017d29b61e3904e94d3126c4454a6587320bec7e580c10c8610846764a61919e1022526c779168d27665a08a6114fe299454e8aeb0686299454e8243168a276404c87af14c229fc5268b3b0f0238a459f89ef182e2182532c09914931f9c63f49d9949a298453f8b3b0d222c0204cc9d91b4205cc5308a7f149a2cec3b389bf01322d14575941d14922a740e782d9068621ea524ca2b16723eec5a046ed8c3e073c16b833905e625d43768c670dbe12da523c69b0e421d524ecc78915d6292454e8b3f148e2d145158b3902e61f4c4ec8b3d17e22d02524ca47149a4fe459f8b4514562ce40b98a6114fe2cec5a08a4910c224b44bf8bcb15d529265308a7f149a2cec3428bf1167928ae2fa817314c21d9c04c8b450fa228ac6d0800514ba2c542fa8a6114410f863e883e0945705cc3b38099168a1f445268b3b14ba2c545308a7f15d6292454e81cf06860e643c48b3f27f218845158cde94932bac0b9876701322d143e88b4127ca2cf452489d994c229fc5268b3b0e1e27641268ab894c34c945a04a5d8a7a2c0252cd08b0f6d29365758eeb149a05cc3f38b4094a3389c50988a301bd293677587cd137e291c5a28a5b14fe2d043508a51149a4f9c54e8a571e262ae252bcf5911021edc52ac1f30e1a41c2526cb410d42296c53f8a47168a2cf462b8f13149a2a72528cf1327e5293e3f980e2949b26fc55c93f303fa2202524c789167d291e3b38098948b14e4432820494834f3c3284a3d8d2a107251dc8cf08cd0c8612a825306410a2e5c1828a947301343544a3592922dda518c35303d2408a516c7f318d128a69ee8faa944b0d7c6a64a2194263a5250ec5ef22c91eae06d8dd90f560c3250cc1fd13f92856048872f270123a627788e8861b0d6c1864a11a36603947614a0d812202349a74107820e2cc2504c2571015281622d841e94034c848a793e909bd195e21d865693ff2bfc3458b2c93fb34146999004864f0c9c05f49f980ce4ea41438bda93eb036c1a88c4893e31a8c48fc34f21450fa61f4891e93db20fc20249eb8a56038447b49e98d1229e24e2cbff177e3b2c00b49a1804207b24cdca971bd22b324c9c0e316e9195e37c865692c7277c4e5870f139d12462488961829e1dda4abd0b72105255601287948f932df45b0913516d519c65bd8cdf16b919b607a936d12a9159e08488ca86fb1b6c36c846683bb2d4459991430b6e1e0c5a141399f520c82092c5630abe200c2bb8470812f117422d866d08b60774956845b03ba19c405f837d012e14540ab85670271025e0ee845d08b610ec09280968ce33f2491c41dd88ba0772336c08703bb0fc400b8083056a122204bc06d03d2116c1859229012e0a141488eff22a219c433681dd21361e343e48c22824b02fc0aa81250616192c99f49538a6e2d4a4a5c60d0a7124f61cb935c90c72a6c2768a9c8ccb2f945d8866490b724244be898b0aba156c513885a89d70cdc13b8d3109d51d2e2c6846684df13bc23341ef8e960a3a039c26f16ad000612181ef000201cc2e289bf10da2a720f7c9bb166a21b454d4001879a090c00081ef0fa61ee49a4898b153a2a8c47e84ed0a46113454b41ef96d22d7c5a28aab0c3e13b416b8fd919ad000612180010fa62da45af861f1a2a454c1b2886280031d9c00083cd04861ee44c58d2d03de21b454e8aa324ca413c68a912e83df2da45af8b451556187c2768e1882ff187c8274007800e07ba00fc01f02fd1bae00f86ea9277007c7b94933800e007c7c34925803e27aa491c007003e40fa48bc007003e3482489c01f000e36fa473c007185d)))) (q (q (q (ReplayFast.packedGroup 6 0x3940b98bcd13b20004049856f0209024e1cc87d305d61e3c49082ad051e25f461b892b12a6329453981cf012500065248bad14960bac5e689d90fe61dcc19a8bb90d3e302407281730fa61e3c2c682d7079a00042b7828f02fe0ba22c6c3990fa62af453989a715662adc73e861f238241246f081cf0b8a35fc36e80931242160423384ef14ae0f444c5887b12563f1416e89b10b190006072817305d6293c016802900012f363f9876f1aca42fc6fb4a4b975a03940b98bb90fa6292c3144bad975a2ee668a80e2975b2eb407281730d3e00945e58977182225f4696892b0fa630245dc84d9150e4e148b74bb996b24e148b84bad81ca05cc34f8025179625f45ab8ba9150a30247e74ba99a2a2d925c3c3990fa625f44c589210f2e295c2c0837c949f39844364a499492293a52ec3cd110129260578a48949f02bc58f8d15015e039458c820b162a293c2bf858102e62c6c57383990fa626dc1758a7b260a0d0c6f091c1093a119c41d8a571316224c1254a579b5a1e9c27740938686187c4be89771256224c6968c1113620bcc4e88dad0125293e0728173015e2c6c1058b1515ce0e643e989b705d624844be8977125634b46088dad0f4e293c58f87f315fa1a0c52b801314f64c141a1876d1362024a52bc0e502e624844be8d31015e34546fc4a4f815e2c64524c949163d07be1e68ab4815f292405781ef0f9a31fa057ca4f015e03940b981ef0fa61f343c784f914ae082c60489d909ce2a545728aef14ee2bc430f81cf17c6249c46582d71d0a4fb252bc0af01ca05cc0f78bf12289293e1b081ef0f9a1dca2c1c0a9063507be0f780e2896f01ac9fa41ef815e3eec0f74113833e03c4089442b88560bbe3488cdc83df07bc0578a4f1d0907be05780e30fe6160c524878f09f203940b98bf11ace082c604807303de276430f84e70af612dc3cc82ad12fa10ac177458381c602bc5488a951492160c27c87f317e2359c1058aa324ca29c49809421183218a22c1ca49015e03940b9858315422a4454a8aa70fe62fc46b38aa325360934538458381c602bc52480250f1e13e407281730fe62fc46b3820b229633f460481ef13b22e1c824858317b9292620a8ba9015d254e16b83cd212502be05780e2901b00b4014850a8a3f1f7c62240af815e292428f80af049e038a2c1c2d714e5147e52e8a5712a602bc28f85830c731e146d44583815e1e0c4ec84e70c72160c471897d0f0a20346d04a5d9d0e18e252bc0af1b6a038a523c45d0cfa14ba119c80b0465254e0578e850fa31f9c07140af815e1e3c27c8bb501be27da057c0af1d6a18e2057c0af02e618e42c1878f0d4214f452d8c5705591c8e055813f024102be31c81730fa213e42c18723148e29743c589531af630dc63a8a570f1635ec6d0820b02e61f443c78ab315ca2bfc16f8f71067a0cdc53c80af152d295e29e86388247048c424853e948f1c8c0b9853d15663414572472382e61f442c18989186e254c39189d892a713e43cc820b0f16138c9f284be8e47160c0b985bb0a7a2b946c08da10b0605cc3e88722895b12b430148d79522372c55844b78c3e0e641cf8ab114ee0b5c19c81cf11de12da391c989186e191e3c489548c7313e43238a9f169e18e48e987e71b6a359c06f87851b423c2446b889a8c7313e43c781731ad634ac31c8abb176a037a31cc647153e2bb44e183cd05ae0cdc965888110f61d0c017863916962d243238b4f153e2bb44e1878f0e4605cc6b58d2b14a2410455d8a81079a295a323c647169e1a8462b464795da2c0c27c878f1692254c1058b4b13b2187c2738b4f23a2291c6b5932501be2a046ba8abb213a0cf43238628948f29245a74953a7ca2d3a44fc4ed0b8a38aa385c77f01310bde40d809884eb11dc23982530e9508ae6d682a90a7d026604c8359175a284c11580f51dae2e846c4832f2456388a115c9532491026604c822b20822a32115c099158e0bdc4a98b2327ee2c3c5af869104ea0b5c0e78bb915f214f45a9822b16ee1fcc34d836903e61c2a115cb5f16e24dfc7c5822a8e170bdc5af81cf06720b5c3858b7f200a226c44f8c6311de310c79b937f045a1b441608a4697730bdc5af81cf12a62c8c3af84e70c862d14498878b183e36844e08af89437286c0cd427595562ee404ccac705ee254c59193f7161e1c2c5af8b7f16d2082c04c84e70a7a2d4c5d68a8d04ea2aac5ddca4f18fd09d60fe861f06723a8413a4bb9a7ca2dda474c80708cd12b625688e8976f20243214a1b89522152501c61f1e4e33e24a9cbad1436280c74283591e264ba44a94a35899a0cbc515c18f0105254e17b8b35161e1aac3f989529437280c73c8f129407280c3548af9151a2b1c5b481fd0e162dfc17b8b5f1556353c6328b0e940739e45638a8d05ee2d7c3858b7f0eea1dbc57c86f3066a0d7c3e68aab24da0b5c5018b35161e1a447b88c671a8227049bf8a198f122b82501c77506be1c2c5bf8ac705ee1dbc19a8b770fe63acc5708a8d15f21bcc3e68aab05ae2d4c501878b1689280e50c904f13fa2da424f937e85ef28d47458b77176e4f9c5558bad14261a845f78b530e162dfc50187750ad631b4563833515f20b5c50d8a2b27e234144fe9349131607cc070889320e22efc39f8f3b03860bdc70385289437280c72b86a117fe4f9c5098bef1436) (ReplayFast.packedGroup 6 0x35dc3448b41167a04dc2e7407595d627645a187d70e1a16d42fa89bf00ea2b4c3da941d1312264461b88150e4e2d1441788c3188a414c83384950d561dda393c9d916862bac3eb807515a605ac54e87271dc22d02393c70d13b22d0c2da8aeb0fae01d43da898b101e34b4569816b153a2cec3938ab921f20d3c59e868123962752393c9d916862cec57587d71806489203ac727185e2ae42da870d15d627645a187d727e61eec4c5880f186a19fc4c88815131220ac61b8893167e30743bf8b45188e2cec9fc8b4119c618843648bbf0702094403a4c4793b22d0c32c833f0fae26fc319888126de2a72440c39911020b5c9114c3593b22d0c57587d7244930764ec8b4315d61f5c59e922513b230745a14c2f95d627645a187d70e1a16d44178d771682309c10980a3177d1c9e5a0872717e9309e59e8c1d8d0e2c0260ac2bd259d304e27888ee981b0b5c80642a582f60a9440e4c0793b22d0c601c68d16012fd664185ce854727641518b4297bb361459e4b398a762c9a49bc6dd08dd19f6684867d12b920be4178c09126e2c54575891593b22d0c1a4804d14fd211630f89d1114920be54e89d916860d1457547c3990636222e7c9d90c362d0a14bc3651c5105ae1c182d906ca27645a1834502d62d1ca0e81691aaa3bdc62a8123080a100c0b788cf053a20d42548915052e259c5ee8c671152173c17a87c321ca065c73d429793b22d0c0b58b4706ca50740b48d5507060d1477b8c55024610143b5829705471a4c580412387060b6446088bf112622a417a836f21ca0a8c0ba80ab027e048a14bc9d9168605ac5a38365283a05a462a8ef71aaa0e0c1a2816f17ea0a5c45f8403119e0a7442788830592014c0cd429787060b64454836f21ca0a8c41f416987060b641a2898b13122644449880f1152205466782f50ed60dbc8728405062e100c1148145052e05a47a5416b93b22d0c0b58bf51672176c30dcc03164d064e3448b3c82d72d041c182d906ca27645a1834503262ae41e0861b12ce25944b88bdd02d6319c5d88815199e0bd46e38cf7062e100c01982250152211230dc9d916860d143b5867f16021a1c349853b167a29fc03c8b26832720bc0c989d916860d143bc8b450016259c3b58bf516721fac30d84db07d22c043e586870e522cf2417cc07164e20bc604cbf5167120be4ec8b43068a3094070882f01ea2ae2603c9d91686300e29d8b0097bb2f7460189d916860d1456982d90706259c63382f512e220544b28c1111522d1ca0e85cd0806101487281450ffe02ac79a4c0395a6259c0058c018ef22d125fac9d91e212f76569896712ca002c6088b451dee2932422c0e9059222244224bcd8bea2e42315c62b0c1924de4ec8b430d571504580462996761e0c5b044078c5e19aa131c37f1bbe098a1aec9a5153507e63438d4882ff187c63c83f9148901062bf804082cb108c31f414982ca2a440a48ab082cb0d743548c5302c905260b28c5302ca24dc53982eb02ca19fc0a487cd157a101c56390491c862b0c3f387f30c5105960bf8774829305243b7893703f20d743b78ff70d56068c0b28781159105961ae876f18fe05947fb81f90d56068c5e687af0c53001431441f983f21dba5e6cc7f15222ac43b782f7000207e634d81f882cb2ac40b282f701ca1f4c564435d956a02bc0a4417f8ede1f340bf835d0fe62b0a0bfc17f15850d86787851086bb1e0c1b0835f0f160d7246bcd7318fa2f320bfc243158e4c945398ab9134e1dd43b78c3115620cd41af87cd0fe62b245488abb27c215d446b897d12ee224c60888c5179a05fc0e78abc82ff07140e18243158e2ac44d38eb715820f5479d8bdb0da204ec1cc8d951aae1c540bf4bcd87321db467582fb0ec60b6c2ae855b1aae04fc25a817e97732c8429e8b0c976b15643654bad93ae2aa41c7879b12fa25dc47188a709e613d41b89133023a095c46c4ba991c619a2525c6f71f661a540f493749493343c0774a039e422c8246fc6951e761ca446f49a98f2e1e6c7d68783184d239e86c934b002d0106484897d00810f2e5fa88028793080c1e4831882d725c440a896517620f2c0b5840482db100c0b6840a883b107439089a891330d2434481fd0ed62ecc83a46019322205430047b18002090c3c8d35116d1000600082f68ddb2d5c0578b1b0ee63fdc0d1835f150a3204551457988e615e42ad458d92ca2ec4608896700ba07d403144d78a860c42174c22b106e24844be8893073205fc00482db01960bd20bfc92112ee23143dc83d105520e6411585391092200c2ae87231ec20b7409040b182e61e3c6b582eb06ca001426b8bb51312340a049caf5012629dc0bf87e7049e1dcc5778335039e1e040588931183e27bc70a417f8126004c3c78d6b02e6009c6d08ae5142605fc4ec878900262bb42dd8af114ee1a2c0578ae715e64564313870f1562415c4518ae882ff024c009878f1ad605cc0138fbc81274c9457a401380022bd48f780e502e600045788a491562004c53b8339012625245778c090dda0e7c473879111321ec4501409380022bd2009c0011a2a2bd2000c0e502e60bac3c7869f0002004c5d48072802700044e5869f01ca05cc175809325d6038c3f980130ee6461419a889304ed024e3c48bac8003292c3f98e8517721a7c5258c0914921fcc3b9876f175a)) (q (ReplayFast.packedGroup 6 0x2f6c39f8e9d08be023c1fa80ff098e05440ad837e851f08ac3c2856b13aa1e2451680e30486026419c879512ee30444be892b0a8e1a6c115904103460524618817328320a3c5188a77152a218434882ac94630f3468289c3153e228454043398a8e038c12180990d3608ac516904103460524507857513862a7c54082d7039e0ce46188aed02e60f3443d4a2d877a068c82086a893cb16ec8708ea493ab1e2c03a47f9a24638fa1dec99d077a31bc04c43bd8f0a1e3c573878b00ea068c0a48173077a2c5c67f8d0513122c7c61b93e51b962a621decbf1163d0d5e212853e838b2b9c54c8337262224f41ff80cb01d3422407441a38f0a068a0b1c1630779068e0d1870a82a7054c0ab851083470d5c3c787f913aa07141878789034527668a5802516922d345a58a8105d31a1417449d586ae27543c787f98ff23a124eac6a11e2526fe6ff8797153e0e64576435786ae26fc5f88b5b0d2e3c4a0bec99502fa0dfa4dfc013137e252455381c506a62754847917d03c2439c81149d580d628c24dfc01306ae2a845168b5a86af18cc3c481c5061e068c07142e994de33c2115cbf101c507161ab881b0132071411580de838b206c04c81c5045702bc8f78b1e838b02640578ec0823324841cc834312ee355c60888c50e2a0ba42ae855b11ae08ac08c8477038a19aa1abc81b137e34541ab8785282126fe04c80af163d267605782f6922b0b6408e88e324fd20be0ca83d108091f86014802b05f51eee6d08ade8e9705cc5be472788ee11cc3a546ab868a403a33bc2d1052518063f087b70c0234922c1c7e505ba304a059c0b30e91081610281af001a33521ffc0ad0b0509ae1e387ff07fe2124237826b1d2d186e1a8801126d24cc2305c21913ca30f4067406398aa0b7c03180090e9117de1e387e10c0217dc77b45cf81b6475a268c2dd0c1912461ee906c85471174991407580ea302214bd00d102d098629c82e70c1905ae373872120e228f4159878904c23cea09bc02520d501d64ec8b430d562bac4ec82a300ea2a7409b8b450cee05ac71441378546293203ac2a3168e2bac4ec8b43026e2d0458a849105462d1c580807513b22d0c14b876b0b9e19fc3438c250a4e485459e42978546373c4b38c37162a12441518b470ef20a5c59d8b4515d617d44df8389188a186c1e089f515710a5e4ec8b43168a2c5424882a3168e1fac580807515d617d44df86330d1a1dac4b38c37052e2b4c1c48c4520d6186c9fc83bf25a50a5e151829689232bac4ec8b43068a1342151c9d916860a8c55c8b0100ea362459c44878896199a1f7c62119d10a8e4ec8b4315d61f5c58a82a3168a1dfc569816b1a1e2a72151cb4115d60f344ec8b43067e1f5c5808075137e1c9c3dd8967101e30dc01b8a9d07de20bc3ca86d1090e1a3434382a316763cec59e448795d627645a187d700ea2c54580833f16821c9c30587bb12ce30dc1e685ed12da26fc4078037153a0fbc4178795073624e424886d1168226fc31990dd01ba01b46508487146e29fc5ee893a905f2bac1cd8b15211e17d44df8961090e46fc03642a393b22d0c34682a31676079c53f43ef93b22d0c57583cd067e1f5c58085f5137e186c1f747bb93b22d0c5f4867f0d0e14ec59e8d11164d186e4b38971122a30dc40a90670f2d182e4ec8b4315d60f3419f87d716022c542fa89bf15a6186c0b582df07122a74305876b12ce245461b88a91de9182e4ec860b16851c9e57587bb07121c9c56947bb8f7615bc033826913b22d0c57583cd067e1f5c5808b150bea26fc4178b3b0e0e24545f4867f0a224dcc735491592ce17b461b899d0eed20be346876b12ce17b461b87770dba1e5a393c9d916862bac18787d716021c9c58a47bb93b22d0c575830f0fae2c0458a861b07de1c9e1c08399153a1c9c59d868d09231e24248472780ce1c1c0f48ca11a850fbe4ec8b43079a0cfc3eb8799187625f44c1867f0d1a0a8c3438893102a0fbc59d461b93b22d0c575833f0fae2c0458a8ad302d60e2454e8c3b0c171a341518b3b1a3229fa248c82f13b22d0c59d8aeb0bea1dac4b38c63186e464c59d89bf167e00944aa8cdf0922337203ac9d9168601d430d45258ffa30ea04ad0eb01b648f41a8863d051a0cac6a6809489a3245454e407596821c9c5a289d91686176c5a38aeb0fae320c2da84d100ea2ae4654898b101e2c0441789d916861a1c7db8b3d12be29fa0c9c7550c161d5a03ac4d1190601d407a89d91686444c1998a7f0436064a268c727105e27645a185db168e2bac3eb8c8300ea16d43b58d7709a225949f9941d18221e2459f870f167a086c29283328e4f01d43938ab90f7603e454e48c39a3e1daa3ddcaeb13b22d0c2ed8b470fae1eea393caeb13b22d0c2ed8b470fae1c9c54e87bb82d61dfc569472793b22d0c575833f1682176c5a387d70b6a32a44c5880f0ed6301c3938ee1167501d65a08075160104de3ee8c0080eb27645a180750bb62ce203acbf5057202440c780750b6a27645a185f3026e301c59d9071184d0fbe53f8c47167904de57589d916862d1c3eb83bf026e2ae41f7833f0efe13464ec8b43168a31345f4413795d627645a187d705720f8c569816b013e2a7203ac4d1182a01d45a385e10e622d0203ac075026e29fa393c2a314fd04de57589d916860d243eb870d0b6a) (ReplayFast.packedGroup 6 0x763c0801d01c6001c6d0878300ea039416f830f09f2090c3f3824f186202643b9914b004a19fc353833514ee2a1c540899f14f22a0c1e083890fbe15d428f821708664a1488a86a9175225f40cb8423016e29c44498828803b1e0400e87790131007611180e5061e001c6d0801d0d5202f67848a9f0016226a00ec223061e007404986a9152900760038da10f0601d46db87df11364384071824f0049001e00e800701fe024c2b28098803b001c0d1801d05ee02bc54a8a3915cd00760038aed003a2ba429b8ae4817706f41414007800e02f405d8007007e15ac0d18243013202bc3ef92bf153e370c35440bb800e00fc2b5878300ea1f3407f81a3003a1e240a482d701c6090c3d880990fbe2ca45a68b0319623fdc540403f81ca0bdc3e98172800f02ec01f8c6f007e2c7c3c480070c660264012803f01fe2c74083878b003a369c0a98173261e25046ac8d1519fd054e04c801d0f16321c0d1814901ca370c67f85d51531041e01f800701fe1e240d1810702e626749394107803a00fc07289f6807f001c319801d0f12068c01f80e3048602640128107093229f434290490d522a6a083c0e3264a038c003803f020e090c04c87890c6600940d1893f0d522162083c01d01c6090c04c81070f12001c3198025007e03fc6d381a302921a0c22681530f0601d4276815d02c624d429b909d18f1058e3418633004a369c6318c3721c225645358ce712aa2a0417184230b0206620aecb4d25a2438449a4153807e11340038683020e1e2407f8da70c6600740d1814902e635d41e68cb32422262c69692d0820f038c1218099007e001c319801d01fe1e240d1814901ca004c3f98d1502e624fc67e83cd24f211349088c7f154900fe07f8b6501fe090c04c803f00261fcc63f8aa2807f1e2407f8b63000e090c04c86d3003a068c0a48107169600fc0b983cd0f3e4cdc03a83990b322a8a01fc243013203fc00386330f121e0c03a87e70aea1bb2003c767000e1d2c072801d007e05465958b490a6e2c1201fc0e30ece001c127874a800f0bdc0d18149079a00fc4c58989112634c46968c37000e05440a9815d05ae35cc19b8bfd0ade293a0aec789004a068c0a483cd003a03fc5518a9b14b629c4980912f1779054e00381510f12289401241518f120094057801d163e25247604007834605241e68007007f1ebc07f81a3003a1e248d487b707aa45844a48050800f262461b80af034605241e687af01fe00743c487950f2e053c1cd803f0f164c3c58a89b7163a2c4c8bf91750afe11dc827800708e100fe4c48c370f2e0e6c3ca814f07022eac415898b1a5a068c0a483cd1fc200fa039c9ff14f900fe3d780ff003a1e241b2929b15462a9454d89a30c4e4ce48ba8a97091a1134233897317ad007607f87890346052400e849901c6090c3c2809902e600940a8803f15de45848d683cd0cfe0d2c5f7878b141d00fe0a981510f1200740718243013200943c28173093203fc0d1814902c62bc401f867f17de27643cf89d4807f12643c480e30f0a05cc07f815d25b6068c0a4816315e20cf45b187150e2e4a84121801d00e6258c04c815302a200948a58a6f113622fc4c48f71217241a41ea82e30b6a14a4070831f02fa24b44bf803e82fb190431f82250812404c0b7835682c712643c480e30f0a05cc07f815d25b6054c0a8801d0486026401281a32296052438781fd0d0a2bcc9578a6f067a226c4c4831f1ce64bc20aec15302a21e2400e80e304860264012878502e6126407f914b02ba058c57982e914ed058e0ae80e3048602640a981510f12007401280ff03461e140b98499229605241e6824d26060d2c3db9175133e15bc4c58989091a143c527892b186e20ac210879723261b24322814f035220ca0aec0e3048602640a981510f12007401280ff03461e140b9849900e64a843fe834a82a705443c4801d01c6090c04c80af01fe068c3c28173093249cc58c415181c6090c04c878502e61f4c3e680ff0126045663f8a94817b1dfc50840bb815e1c2a00ec69f05ee296c05781a3003a03fc58d8da514f62bf407f80af16361a2c3c48b1d0f164afc3c281730e76433200ec01d004210e45128a5b082a3b7a00ec1a3003a296c354401d817602f40ef92ab04ba007407f81a314b646641bf829102a102f605e806d0876129420a864e817b02ec3c580750efe026407f81a30f0a00740338a071452296c95d80d91426144486e815d143a15ac08a833507ea0dfc0de80bd0da2054620a8650817b03fc0d181730f12052405e8743012502f694d89e5153d02ee95680ff2149007607f801d017602f46a2401d82a61e2c887801d031214a207fc1a3077a410451680ff0da205440b186971bca194421d8439132a05f4115837f037e4dcc53191bb0a2106fe0a89041145a03fc3688163077a1a5c32889950346379421c817d04560dfc3bf876f0f1604a40df422ba46a0fc499f41bfa21e02ec2949227280905f65208ea3141a08720b1c0ff0f12058a0a8c0ff0f1205440b1c0250e15054607f86d1145a0ef434b8de50ca210ec799828d075e058c28840ff8f16038c3c2824320820ef41478a130d2e08ac51680ff246a3e4490a8d110c2217bc0c18189098e05f45ed40ff877a0a3c34b9041145a068c636889d08721e145098ea3141a06fc10e8e991482))) (q (q (ReplayFast.packedGroup 6 0x151c23f4075a52601d2099c13300e904ae09580748b3b167403a4127824e01d2098c13100e9166e2cd80748bcf179c03a45d78bae01d22e9c5d300e917462e880748b2f165c03a45958b2a01d22c9c59300e916462c880748bc7178c03a477d8efa01d23c3c78700e921ce010845b210113ae1e684ea8007000c439431597ca0c5219dc33b18191076373841c932f008452048d59f1a23524b9cf6d08c5128604884a092d315d4a004949a7360ba24a0c7d712d124fe9b58338920b35ac8fe44bf874a12fa017c02f14b9231e88c83569177438c19048a38f92287a112c225077920be35193968fb31f64417457989ce15e22dfc0290b7d026e249809a913b0d444cb446b8fb211aa44bc7d721091096016842490df00b44374833805620ca19bc33720f9035633f80d491231ca4838487f974e0c822f8c5f106ad1aa63c086a890d74e4c1fa4863a1e20a3a42cd097051d20a694487ba903749bc1af47f79b3a0d7a1dcc3b90f751fce61f835e8fdf432414747e7a50e1eea3efd2e50e951f4680383388f9338ec3a547b19c8210521f3c41907cd016e02d83628f57395420a479f977e325a3c5cc05068a256a3c1d0a914561d423bac77b22b915b62b680748ee739543858c0520aa1dbe6c48c83041e1d423b4caab06720d1457c4767899e2f2439e82bd06651d4607a8355065d06be0d78bec8e874ab40664001800226a22ffc0010bfd1cfe0008a488e7700045d6471f8002280a077c00101dd1c2e00089048ddb00043e441dd80020772338c0010ce1159e00085668cdb0004336410980020422375c0010dd51ba600092048d6300047d846af80021fba356c00120fd1aa600086e8871700041c546a780024e7a350c00127751a7e00093b88d3700049ce469780024d8a308c0012389182600092088bab00047a4410b8002042a2e7c001112d1666000913a857f000415f4573800248fa2b5c001261115960008b92898f00047d044bd8002350a252c00124ad0e9600083a48933000492c408580020212246c001210d003e000800e88e7000425e44338002224220ac00115150fd60008b50877b00044eb436380022bda1afc00116dd0d66000836286af0004562435380021fda19cc00116f50c860008b0c85ef000459942e980022c82156c00115510a4600086ae851f00045b3428380022d7212ec0010d61093e00086ac848700045c2423380022ee45a8422b88d60aa42774225936e14d44dd41758ab615840ba8f1e84172aac2ba8a9e837f00045c741bd810e06b4919851283472a446558aba833308046fe8caf09721c7a0bec4f509ce0b5c6c981c91006221c6c18197105105ce0008b7b15c22d7c9c58a8c82c700045a88adf151648240aec87f0a3d054e61b878300ea138c8638ad50ed22a7a0a4c4ed1a9504968358dff15a901460289044822b1f7481941078236119a082c001171a2b12080c001234903fe01289be81cb00045bd8b6f16ba0afc94240e3a2964e0c4b3882b0d922a1c5ac8a3f1549037e0008b7b16de26145ae40cd819a02fa05bc729192d02be05a847708e608ca04cc00113ae2b7c5b7811f02361c9a028cb990946173c66691272042426200ec8c70d9d000600080e280272a944e08a86800f202c058400180261a6c61880071b420144000856b264a0012009d3250002004c2b58051000e4912009c243013200743c180750aea1f9c028800709c6093c61887730d4e0cd40098e850f0200943cd897d1a6222ec27683b280a3007402880e30486026405b80af15fa14dc5899325002502de0008e95142602dc08040bd8f0601d205bcff70f564112058c1250ae6157a049c6c906421b1a028d3e501c5007640d8001013202bc58b8499003a2d2c05b80071b42279c5a7401d800202640578b170cb2001c6d0801d0126226c78480b7153e284c45180510fa202c205bc0011441024e00080af162e001c6d0800b14422a7a00ec001000e36847428c7f0179004e5098001000e36841218099015e004c350801d15e22c6c54289cb0eea093c0b980930292041416f856f10d63f3455140938002294200ec2430132024c00986a1000e3684127876f0f9a1dd4000800506a60072049c0af0002001c6d08ae7162e4afc53d820b1c1231144be8d311b6e037c0a44013848602640578a130002001c6d0801315ce2c5c95f8a7b04162c6c58c8e09188a25f44498d31138236dc54c90010291004e1218a1300023f34009403f823a0dca00ec0b70291004e0098001000e00fc5518f5b003a1f9c7428148807f004c00080071b4200fc3a88772807f001c6d082430132002c4c4889b0126004c3b3833506b2052408286090ade1d2c00e87e70f021bb2009c2430132000400387cd0ad64d443b9801d02920d4c3c080252296004c04987df26a62c0a009ca950fbe2a7a000c2f70f1e00043e6803f14222fc4009811480030bdc05780e515ce2eec54c8b1f17e20002072c0e30fe61dcc1af80e30fe61dcc17b8bf1002634540038da114e22a8c54a80e520d625f46988db713e503960038da105ee038c5f88013152a2a8c3f9894924ca34545388773066a1dbc3688d6501ca218c60c89f281cb038c3f9877301ca0d640a440e58fe61dcc68a8bf1000e368417b80e502e60c3c16f83d71ee2041461b856f0d52394a05bc56b000e368418786a90009) (ReplayFast.packedGroup 6 0x16a44c98fb30d2a0a1c3d0914e834b1ebc3be81a5037e14445d08d8901ea06cc068845d1bd60fc42f741a58efa10cc1b187bb02660ab41c183c701de0fd41ab870b1bda27f44c481f311520dbc12885110366143c1b0919f01a104ce06d87010a21029e003811907ea0d7c1de86d113261b6c36c80a70ade1e4c2ba858708e220e442e80ef06c613e41af828307ea0ef44c382ad10f20a3c3138a031316262444988e300161eec7bb886d05f20bd41ab81c3001e503c0ea81a501a204cc1a648798f5e1e3c1a98a370d2a3cec8a7828713b9029e1af86d90db6264c0778363000e0a0c27c811907ea0ef43688987055a0afc6e5897d12ee224c6088879082a1a8c501828f146e3cec417864f0386076c09d843905f2029c4c08470940726d46fd83cd08e521e61b18dcb12ee30441de800f10f21db423981c31bf63cec147498786421ebc3c7835306c60d7c68c8987082a0a3c2ff868b13ea0d5c2cc833d1b79261e9da8f3b146e1a544c3464b8efe0ce208cc007050604e4174864b023227d415689f385b222e208cc64b061e001c141813905d203bc1b1876307ea0d7c1de874b08e606fc5d089f51b121334156878305b210543dd89d50efe0ce42ba81188c9704e4174800705061b441ab810905ae0ab468c80db0efe264c3c28353173210ec914864b130f07a45004553878e154a45cc7850f751b9602c86e48f53231493d40078c661a5c00385528c170d8c15683bd0f6e3154305870d0e2e065423383851171182e23583d9900e1eda09cc3d907e9001e319869708660d7c3198697130e001c3d481388bc7179c2f180168ae30d4407c89a9013e03d46ea860a82731d2c36b862107ea04e435b888511c624243be85710ab52216273877c82730fd41de81390ef90f6629e83208273139c2b888e31c5624241ec83db0272156a3d4c2d9055a0d9408483651a560fce07c89a907e6375466946cd8f7a38ac4c484f311520dc4504836e8aef042471e40078c661a5c003877c8acb0ab41ab870b20f5001e319869705d2001c2a9c77f0f7506560cb819504dd0e161568565001e325c20a400787ea261c3a58363000e280a1b6c36f06ee0e145074007930e1d2c1b183c707ea0d7c36b86d5077a001c47688a90b761c5438b86b90d6e28442bb846f0a7e04742b1876306ed001e00386330d2e1e8441588ed130e1d2c1b283f50b760d7c36b8621077a154c366825701620db44f9455391da22a44c3874b06c60f1c1fa85bb06be1b5c31083bd0d7e28547d487a90aa60ddc17382e50e4d1ea61fa874b0b760d8c1e388a9142a23b41b2855d110a38aa003c0ef06c60d7c4c3874b0c661a5c36b86d50c420fd41de86d10efe10cc3be87bb078e1ea43d6856f141622a4476882b1422001c35f8a151cbe15741ab888506de0e0c31e82ac942b1d8c2ac8376800f1b342ad825709e6001a508c7150e2e1adc2af811d023609ba3d4c77f0efa10cc1c087a913e741144f94a0f823a14fa01fc6b9007e201a506c8ed11523ea408d937c93e71d2c1b187bb078e1b5c36a862107ea0ef415682d913e6282c454836f21ca1ae42a88e2a94171d2c1b187bb14060fd24f9c3c713e6280e4c48b8893e70b6445488ed06de4394220825709e6202a4c3c6330ef21a5a442c7bb05ca02623e3c8ed0f8e11dc2ad47c791da23bc27b82e510151f062bd81148ee313243b8888501f11dc63bc878109921dc43e087c7130e1dce4fa92008e6f1cdc3b993a6930f1cdc04891af17221fac88847e9930e2a223e3c4c90ee24de400b83511bc51f06368869713261ca49d386950c9e106422f877389821dca3b8c7790f021b4426483e90f821f1c3f4869713264ed43b847e987d21de43c084c90fd22f344f94771a74e1a543b849f38da2280c29d8b3113e62ca2501cb0b160627ce26d8772910b0fa439b900b148d1fa601291948ee74ed434a92a31429132655383ed80f60fb4156872909921a749459054899301ec39484c907da00841568a71152e1a4c3f48695189e4e9a264ca950ee60ab21f6ca95055a1dcc4f98a9f154e1fac03d87850e520ab454b84c914e21a4c3f4869511224e9c4b98ecd08ba0fa415c90f507d91fa63c28a930f022a5415681d912ce30dc09b87e889932a5c03d89f3153e2a9c3c28a930f022a541568779016e2aac38584c915420094835868d19b113263f580b70f0a1ca49d3935f0bc2444489e8d270a52117a23fc4c908fd1dce3ee87e880f72a8c54a82ad134602f43c08aa50f0a2a4c4fb877915561dcc3ee84e3152e1a1c3b58c3b12ce25944b8857f0b0230dc5d8881520d61b6c237807a8cef189c019913082db189c3888c0a80f7221442885f5152a280c6c1819b00f60b240b642678d460b449b9875504ce079433b4267856e099a501c2ad152a36dc5488f93224127fe476924312b20b8c393817493ef2a7c4f9cedd0559279e0fe8bcf1b3d27962738fe7142d0cf65ca8357067a10524ecc2f706ae1eec35884ed25c1275e07a8ba1146a36224ddc2d91f110a8e34e8213054526a604f82b901f109b63c5870b1caa09b43b78ae8933b111c5d08a0b15d1129625291f280070b6c00141758ec605d220ec695083908463ee82108be71f7c9ef45478a8e17ca2d7c5470b5d1e362a3878c8bdf151c2f745b18a8e16c2242c5470909120e2a3848288ff)) (q (ReplayFast.packedGroup 6 0x1d3e2b780a5000e1b442c885a1211e1a5c6c4874e8f971a544e2474f86420ce41b1835f05ee1d3c4fa82ad057e1e843a587eb0f0a0fa43dd83b70c96002c1338729126a1054147868b1a911e862e287d31aad1d3e38687370bfe1d2c1f4864a8e6f34dc8f093a68c971fac3e545978a660bda2c9c5930b2e01b210bcd890d7d069e29982e8814b02944ea80a50c961e8439b874b034e0ba42bd835f132600943c784e7014a0d941de86d106c61664246833d0e9e17fc35b8d37084220041be9079073a25f410b88f5028a142a400c717100e245c2e4898e8e9f1e3c246859906c61d2c2bd86db09ce0d5c1de86d10e9e34943db828f073a262c4c48d3706fa23d469888ed24861084423850b07fe1c9c7f947a18e6e1d2c01281a705d2139c1ab835f077a1b443d085ff0d6a4ed4156882306c51e8601287370e96069c174857b0f1e1b443d093b50b32123415f8d248f431cdc0d382e90af6139c052836506be0a3c3a7c74b0db61e3c1ab83bd06c616642468d250f6e0e744c4837d108e27fa39bc78501491b96055850a8b7f142c20b85be8d7f0bdc227c53306410ea6093856c853f1de43a5427b89ce1b942be811b04f622ac48483770d7e158213dc4e71ea6238c31786bd0d76202c45641e19156262c1d440a59326078438582ad06ae1eec1b183c1034e0ba41af80a50d2e0ce4319800b117e262413d80bd09ce002c44d86db0c660e0c1ab83c1077a3d9c0f98891051e1824313820112f226ec44780c70e6e200213dc33906c60d5c1de874b091a09dc4da8893110102963be87bb06c6078415683830e160d5c1e08109034e0ba41af83bd0da2139c3a7829f051e189c38f8567122a26ec47192e1126a223c06388ab04060804052836f038609ec35c87a10daa18ec2df84670cc6113c27747a1993e0a0a14fc74f0446069c17484e70f760d8c0f082ad07061c2c1ab83c102120d7c1de86590ef21d2c3d08e6f12f2238c9708989111e22ac052836f04f60a7c36a83a88f431eec1b181e1055a0e0c1ab83c102120d7c35886bd1f660dbc0e193ab11551d3e0d382e909ce1eec1b181e1055a0e0c1ab83c102120d7c20a85b70d360a3c7d981c3014a223c45393af12f11a6e31389068b6f105417484e70f760d8c1c1835705061ac46b141e186ae1eec1b183c10212069c174800706be0ef436881e10d2e0a0c35889930fe21de43be86d50dae1d2c27388e3119622ac4c5892711e20ea41c087ad0ade169c0f184150b6e070c74483208b6f139c18580c10d36142a0f1c2e903c60c2c34f8d2287530dc41b7811d02361ae412a84670f7a171c27741e18f76069c174835f0da207844c98f3b0752328420a41e19326079c20a87bb034e0ba41af81e107530d5c1b183c1051e182431389071a62139c4c580bd0efa1d2c24689b483c30c840d382e903ce001c52583a90da234dc34a81e1087a12dc3f5853305ee4ab43c684498ba214a21d4c6d10891069e00386d10b6e264c0d383a90d2a3cec0d292a303c2021c86e43a9834e264c2db80070da21d3c08483a903d2078484781b303590ea665084bd074e0ea471a474f86be069c368800706ae16dc4c9866d06720d8c190874f0f760e24650835707820a3c20a833d0c121a2c0fe889b178a22a490e474f851e0d8c19083571942105419e868b03fa1e14147835706be1d2c2cc85ff1789069e1af86d1000e0d5c2db89930cda0ce436c86db06c618cc1de82ad057e1c2c16b81a70e9602f43f587850f760edc1e0800b11361d3c40081c31e760a3c3048dc7082a0804351826703aa195c036885f0276126a3a7c7bb077a223c453837106de046c35e8257105a200c2b341a786ae0b5c36d8633077a1b441e68a5d0fa621b443d82770386069c6988f3b051e34045de81450e6f075442e882c8cdb0d8c3bc85a119c21dfc3a5850f1e2a10ec181815f002220bc7d98bdb055a1054147867f2181130e26186128b6f001c36886970d62264c28fc77d0ef21d2c67085a10a1e129e3bf85a10a22030406d87bb07020d5c156870b1bae15944dd843f111e13b420c8bb113d60bda003c0071325058e3368d88823304742db40a785ee14dc190400786be129c1478627014e1d2c05e811907ea0d8c3bc83390aea001c17b84ed119625dc28f88b8800f029c3a580070466046425386d102c517a65cc84391732411425185af17e6055c0f0874282c702f41fa82830ef20ce42ba83630bd21e140b186a3034a36ec9568fd5263917a605e82830ef21e1439b86a3034a36ec07d936d0bd214a239bc3f5067215d41b187bb071203bc20a89f5055a003c3b681c3281e193e5d0874f1b1116ae1a88e3911391306190853d05d1129e0038283014e1d2c36884a713261a5479d88910e524e9c2d584c11db516ae4fc8757046e07aa253c0070506029c3a586d105d61dc44c9821da76a1a5479d88910e52078410e873705623b6c3ab44498d2a2fe432744338426129a1a6c6a31b75029e053823283ff189c6778dfd08a607fc10241a58872193a0b8c69925f5029e003828306be0fd41b180ef014e0ce40d2828f0bfe280c4c589891a6234b4454877f0f7605c438085a90b560ab4013882f132505c61908627077a14dc17b8361208a19fc156866319de05b4223844902e22e841ab41a5814e0ce4003828302321dfc36881a51bb2) (ReplayFast.packedGroup 6 0x1a439e80170e9617fc1af84c50eb213741d780bb047e090408940698076029400386970ef21d2c2ff86d1007e1fc43d68283051e0d7c034869f016a041c10787f100220d3c26e90ff0655041e107832101461dfc05dc2ad05d2189c3dd82d90ea24ccc17b40b58fe20a0c1478363082a093c25b83af00221eec7cb82ac81471a0c1904069814a00ec01f8069011f479c2874069800e1a5c3bc874b06c61dfc3dd83c70da21df401f87f10f5a0e0417b84ed208a056a021c2f71b6634bc1a0403b81461a5c0f586950da2001c052821b0076023c69b84190756117a01dc0a30d2e07ac01d81df0d2a1b4400380a5043602340478339274e1ca43a5804305d201a464181070bad01a63688007014a00fc05186970d2a07ac10d803b254607940ef93a70e520d8c19c8069011a02ec0478d371b46010c3a58415055a003c0e1835f016a1eec3c683c717d615b44478117114e4392021c1a50086049c06880be824f01d4096878c807707ac3688007014a028c34b86950436023405d8069007e09243948d37024e28dc0368155033a341c01d41278da2001c05280a30d2e1a540f5821b011e0d8c19c8069011a02ec12487291a6e368c3a5803f06be055468380b50f1a175c2b68127278201d205ac2e9011e27541f2857b06fe02d40c481850a5e0bda0aac08f1b4619cc0c383e502aa0dfa0c3c78d0bae15b40938d1b030e0cca15dc3e71a6d00ee0d2803a84931a5410d808f07561cda10dcbbf192e3b2c00b84db276e1d5a0f5c0a3268a1a5a0aac1850665041e08382f680d3028c34b86d11e76028c34b80a5007e001c3688068820f15ec083406980d20eac3e540699a6e0a3434a821b011e368c034843708321cdc0368b9f0cf61ca40aa81eb20421e342eb856c80d30a3469b821b03e21a5404793d1087a010c1dd80690c220bf4196421b8d2a2efc64b93a71d96478422c8dd283e328dc79d828d1e6643720f0c017177e3e920adc2ad05b20d7c1de82830d621b5436b815a8147001c36880a305d21df4052803f0fe21eb4048877f021e0bdc27687790e960d8c3dd83c706be0e041de8f1501b6036418182ad076a3ecc16c826905061ac436a815b91c60782087c50f0756005c5df87cb1f4a3e744d48dd68147221401f86d1000e1fc43d680a50cb2028c1d6828d07620a243dd8fb3055a0a0c35880fb082a021434e8355049103ee2b48362814713e4368803f000e1fc43d6809106be02941c080a309ba0c8403683af0022056c0af87bb055a0b6407d810f082a003c7ca82830d2a3ecc69b81eb0f49043e1aa8df30802325a07dc0fb021e4414197410f8646043a07dc3330426440a051c6d1007e001c3f880a501f61d643ae8bbf0cde060430c818f014503ee36880070fe200fc3d6809101f60b3c983801681f71b4400387f1007e029499082d30e8a43fc10d83210c26165c8868fa48123024426d872b0eb21d4c144869d05a500fe0528007007e03ec2d082ba82af139c1e387bd131223b42bc87c681f703ec3a58007007e136c2b78363014a1b4434b8339091a0dcc2ff81f10ba617640ab810086e702443958695223e1d5c4fc82d283e303ec34b874b014a001c2ff81f085770c8404882e90a661f0c17b428186a2493a0f8c339091a1d2c0f8821705d107c62b783630b2236240abc2f71b66262461b892113ea0ab207dc007007e136c04880a50da202f43f587790bc21cbc34b91110eb21d4c34a86a303e201ac1b982871f26503c231848509a500fe2b780a5000e1b4401f86070c0a055c2c885a10b3e423c34b8483064203ec159828108361782140c2f70b6a151c246828085671a548f58f3a85031d2c1af828f0bfe507c6fd8753131619fc97640fb867216d41b1835f0bb6320c2ee874b091a0b343e587590eba0a3c2ff82b7057619fc3138dfb131626246968c370cc6248422382ad083e14ac24480fa82af001c01f86050c0e16d42b780a50da20ba408085d10bb6320c2ee84e721fe055c2d382cd0eb20aec89c41578da243fc3a580a506be1a5c19c848d0f960a3c2ff8dfb0d5a2624a0b82b70501041e1af82e906c6029405a833881e3113c174403f814a001c368803f05661d2c1f4864b0e521cc400b8107094619e432a86a3043e03c419941078e9e200401f8107000e0acc3a580a5017a0dcc1f4864b0e62005c0368157219d154e7fe882086e701ac03385b085671d3c400803f020e0ce417b82e90ade0d8c052800706be1f4c05a85930566311413d42b3814a0d8c1af8339016a1ebc272897713aa1eec35686b50bfe25e434a92a3055909ee4ea87ba816b1f4c27283bd0b8a36043dd861106e60ab413d8381073a0df44238553131223b4a0b855d0ab61aec47780b50242059c00b82b306a24ac418345538552245a13dc5c50fa61e8413d879886e717141cc89210f4209ee3d48976820f18cc17482f709ca15bc1b180a5000e0d7c1de878f0ef216542d385a50efe1d2c13487bb0b8a0f1c30d82ad07060b6413d85530af21af448688af06dd00fe3a782e910020bdc272856f06c6001c1af83bd0d2e0a0c35887790b2a1b5436b874b0b8a154c3bf87bb078e1f1c16c82e705ca26243de86b91422242448688f5115e21e41b9803f020d21e6272838708e221bc41c80348aa7238c484855b0d6e154c71548019b120292307c60f0ea9))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec418642d3867e498a166c95b06c50ade19e8b9706c509d62ff8e37051d093e7178bab16fd085e2dd8d7683c70ffc06541678b7a14fa0abc6b3000e0ef436382750d9104461ab85770f7503c601d824e81330f1c3de81571312094c415933880771acc003856f0b2a168417484e701320a3c3bf87bb02ce078c14186b100761a7420a8a1306421a7c078842b05ee24bc409850b018203d41b1811111b60d44156403b82ce1684174803b0c0a085a01dc6b303c61ac40b3877f0f76169c37f82690b420ba42ca856f0fe21d743a9870d06c600ec16687c280770ef401d82f683c71dfc3dd8099051e16542d082e909ce169c37f856f0fe20ef47d981711a6e070c0f482b3082a0f9c15686050a4e0b641b1800f05ee0f1c1c185c505e6224c334416781320a3c2d386ff0b421fc40b38fb30d2a05c469b81df05660f9c84041678efe042404c828f0b2a168417484e70b4e15bc359800705061ac4465892711e2059c15683b103c61054215832082cf0ba427381090d661ac4465888f11c6250c14183570f76001c1de82eb056e1c2c7a382d30e1a2efc0b3809285a71bfc3f8875505a216da15bc67f0d3a1c2420a4289886a18447bc409986c61c3c31385950b420ba427385a704d215bc3598007077a0a2447188ab12861b1c99c84770efe1eec1e3815704ae172404c42ab8d063772144c77f0e1e189c2ca85a105d2169c134856f077a1eec084815704ab16d42e28d8905ed093e19082830d061acc00386271f8e1084287869e849330ac3be4245893a244204cc7bb06be001c36482550d8e0ef4049847501320e1c6cd86ea84831b2c364871508f108fe4548f0d0afe13d42a884710c1a08f612b8376847715ec67d420f8f120d7a0f5c4f5023e470a0dcc3dd0e36080c52c419d87c22e8c673418b9ab627520c4c00b1ee9061e4018fb90c19056e641815a830b16d42e282f702b7405c61141559c2e161c40c41499906487a096c7890f7504660a482f681870ef427786eb0186119a08bd2151cb1041e2ce8510815f1bdc4c940a58e724d7a04ad2e71e0d01a617583470f5500fe3c28ae0800f001c4c9403b8b8a055a003c35f014a00fc01d80690da2001c05a8339012a1b6c6c480b506720a3c1b1830f06be0ef42da85db190617443a5848d0bfe37ec4c589891a5a30dc47680bb05d21c7c273857b17be1ab427b855b07c602bca0b81b105560adc8c1867f032502ee0d9864e812b1b4400380a5007e00ec03480b506720d7c1478627077a0bdc05d85b50d7e0ba4190844d020e1d2c05e87eb0f0a177c2f084ed0f760fa414a8731022e105434580950d6e1c44096866703e60ccc070852311f623b42ad85630b020462096c93500164114156409586420bdc1a089350016025415641178d460b3c3aa410785ee0a3c19085b5016a0ce41af862706c617fc3e98dfb131634b41a08d49082a19fc6dd81a51f0902ee01d835f0da2001c052803f00d202d4147836301761f343f5874b0bfe045c20a812d0f760bdc3138321020e0d02096c2f7051e189c6aa898b1a5a04b208bc74b0da20ce41b181170f761a8c17b833906c636ec65082bf02aa06940ad415585ee27540aa8f8505d1045e3518d551312002c7e882ac817700ec17b835f0da2001c052803f00d202d419c828f0c4e0d8c05d81170f760e240c2874b017a13b40c382670d46328432882ad03860b644bc888f05f2030486e80f0830f001c05286d1007e00ec03480b506720d7c05d81170f7606143a582f7017a13b41b18389051e189c20a8187055a0b6400789790eca223c45782f30386194433f8321129e1c3435c864b077e44ca0c3c6bf0c7a0ba20c2c2f706be0a3c31383630bfe1f4c6aa898b131234b400582ad1da21054096c3410641045e17b80b506be0a3c31387850e9612342ff832113aa36cc4c58d2d0a66327409682e881770bdc05a828f01761eec3c2874b091a17fc08b844d0641045e3dd838105ee0ce41b1835f022e04b40adc2e913aa05562bd87a0825b19fc0d283210d1610546dd8f84822f1eec3138663020f24e44c68db313a902ee05a8365076e1afc82282e8816b0d7c14786270ef21d2c2ff877d016a02ec17486bf06be1de43a585ff016a362205dc7790e960d8c3bf87bb078e0a3c6c4832105ee17143de898b1a5a327433f8f18816b1de43a583630efe1eec1e3828f0c4e16d43de898b131234b405a8321011e0bdc64e867f06c1023e2ec808e816b1fc43be877f0f761de43a587ad05d21c7c16c82ad00223b8425b83210cfe14cc67789fb05ed01a63688007014a00fc01d869700d202d415684db0ef21d2c2ff87f10f5a0e041af82830dae1b54147862706c60ef43bf877d0f760f1c16c8e670d9902d63f887ad0ef21dfc00891dd016a093c25b40b589b60d3c19584c309b608f40dc40698da200fc34b80070fe21eb40528779007601a400b873d016a00441d884dd0eb21d4c1698245047a306c0c5832a816b0a0c01d828f0d2e00fc052877906421a0c3a585ff06be189c15680b50efe023c3dd877d18be0bda05ac03b014a001c34b877900d2005c3a585ff0da200fc3f8835f05061eb414783210d3e1a0c05a810701761dfc6eb40bb85120ebc03680bb033a057c11c823b1fc9041e368800700761a5c01f87f10f5a1a7c05a8283051e0c8434180a50ef2) (ReplayFast.packedGroup 6 0x253c04782f681130224630408f811e3622057c0af004e15ac37480d310fd02be013887f012247b4008856b0dd21dfc2d087d7155a1f7c5b98ae301ee0e0c0578ce11bae14ec59b8f150182143c17a843f0832223c2958ba1176203846728ac8815f2d842d086d11e2a030428782f508424c2c44a40918022009c2b586e90efe168443f87cd015e0d8c1568283000e1d2c3dd86b111b60b641e3841501d2338428f80910efa043c64b82f70e1a227a074c69d18c2168478a850f02b2376c30e84190e8219d2057c0270ad61ba43bf85a110fe1f340578ce1012203a402d810f25e503a6013856b0dd202bc3e68ce101220e042d080110efe21fc3eb8aad16c22dcc34686210a762cdc087850f159210840a48f1b12be3f5a069c05b0a76097457440af804e1ba4630856b0113036478a40278ef21dec013874b00220ab41b1800706be1dfc3dd82d9078e022414785ff1aaa189c74991751316238c2ac877c8113009c3bf87bb0e960044156836301d2022414f877d015e0cd438583430bd61052057c3f50b760ab40578993146e3ecc34a81c317fe137c1e3838305b20bcc458888f05823044808875680970b641c6814505e9009e3bc802715ca009c0448e30804f1dfc0ea804b01a602243be8f0501d21bdc00880890f16009c44789650ed61f9c33f8ee5199d009e008808901d2009c2dd8c110ee9009e3c5844515aa21ac1c180270ed61a8c4b3896518ce304417982f903861bba0b8c2db09a1034e008808901d2012c37b8a370d2a06943bf87e7000a05c46dd882f1bb2034a0eac011011227da025c01101121e2c074863309f22de43bf8add078e0cac16c838300962d3c124898b1312264444988a9102a333c17a831721ca0dbc49e81a903aa02ac42f883d01950cae008808918090b3e08e9294858b236c19041e3859e1d6a0efc1c910061bec443883b1b06065c7bb418f80660b12074c77901d1060e03f8e7481d302240748f050e9503a63bf829f002202243be832b06c60c8415682830f760fd407483350e160d0c20a920f174203d46c4828f088e13342f78b890d06187c0c7898b1a760cc2074c011055a1eec16c8363070602241fa851909f203a45d080f51b1213342f781832506030417a888f18222e22074c5bb06c61eec1e382ad0706340c1ab81df131626244c893491a62283440a80a903c63d34074432b81120b3427c801101121dfc3be833d0f160cbc195829f068e2a5c56690d71712262c907880f1c5a0d569b8876a868f0044044877f0efa1e2c197854306550cf63c5832f065635446bd8d03131626244c888931a62203c4548815059a1dac3f3854304622a5c5828ab304461aac1c190e509620bd47488e051f5e0b22197c78b0b76270c2228aed16922b5454f8215056a0e0c3b5896712ca25c44548c11102a0dc42588405023e155c3ff87c51cdd0cae5768ad511860ad65a4868d160505968f68164853f02240df421586562bb20efc3630aca0d5c953888e81131de404481df042a09762d0850f1e2a1dfc5d0843501b210642308c61021e338210ac1df0efe1dec04485a10022085437b8ce11bae4aec0f88f15105e02d472a8648842b00443bd877f0efa08540ef8f1501b23184670838101821dfc008905504da09742328b2b15fe1a345e3425d83be1df427680110efe1dec82a8f1501b231846708381018214ec5848b05159a18844dd421586c61d2c15682f70f761ac416c8a6c83bf02242d0829f1e2a0eac2878ba1086a106400b80d1042a4ac415a825d012a077c0e0425d81120a7c2d0850f174210641d58435002e3c540688215256236243c18c9304ba4cfa14fcba5132509b61a2826c81131de42d080890ef61df414f83570e960d7c288850f01b23184670866d0d62129a14fc01101121dfc6a8870b0b42144406080d918c233841c0829f155a2c445e3867f0d1a3c645b0429f8112168414f851101b23184670877f00220ed41428303070203046bd877b1aa21c2c19781b306c23ecc068867f03822f1c0f9843115210cbe008877f0b42144406c8c6119c2375c287870b087e0cbc20c8aa115222a5c549852b0d1a03843b58bb311ed0a7e044877f1af60c04008877f1aa21dec38585a1053e1bdc0d98ce10a1e0e046eb8f1506c2030433f925f0d2a2f1c8508a7115462a945e18a90853f00443bf8d510efa1dec2d0829f0a220cbe3bf80111aa21fc438580c101b2318467083811b562f1c17a867f111e1d54608870d1bdd0a7e7c1904f153502264c9877b16f216843bf8d7b00220a7c287851101821c2c0448361087619fc6b68d03235216d401e84e11ad214a2044cd510e161a9c04442fd8d4a0d7214fc5a105fa2de4008870b06c219fc3be8d6d053d0bf6008870b0d4e1dac4b28c1116f20a7c3be4089954e2bd48958bc680231cfc04482fd00210cae5aa83c715a90c1e57a92e316f10be618388b7169909261248b7882671d8c2b040898ef241143808dd90b361684099808901b618f417c8231037e14643bf832b0ed635ec4b28c1118563c02195cb5515da2d2455d8a8115aa163402f43078b76457214fcb9d166104ce82281331bb20ec431e41338ef60a7c68783f5208a166c1ab83631a0a262c4958dd9076204cc358800705062e6421086450386412a17ec5a92089022606d833506120c1c146808885f3)) (q (ReplayFast.packedGroup 6 0x21bc5db436d8e421a7439a8d2902b50d865748933156d0d7600880f10a8248045878b050fe62c4401286210f9e28fc53c869d241e3964559921505ae08ec224434f80222bbc5af802517550d1e778864482cf0d1c55640b189e613d433586310e4e059c058434795261f5400243458d220c8210fc9a9043e027a1a1cad7159e332c566431989ce387a181c5c515fd0be6785862b11dd059e2dc816680231de400842e5869e1d3215ecb4d15762d2c56a82df12b102765d7809c84ab1c848384187832e0e1c202415787be248a009d1cd12d90046009801102ae08ca07dc0fb1352178a0abc0130022389207dc09f01ea07cc64a852e81331b5c0328640805b00b4014802b207a268a044c5990f6d00ee8cb8ae680271dec008801305d21d2c1b1803b01120a3c2ff877d0efe1eec12a80988113004c044835f00220ba401d87f10efa139c3bf87bb0202047490782ad082a03ec1a182828133139c1af8627078e001c1de80991c561ef42be82e505ce2624415815681f7188407d40138ef6004a02fc2d907063d446674013830e00448b6808900261df401d805f0efe00443eb82bd05f2139c2a08311077235544c48b07152e1fcc3138e6e85f300ec009811d0ee50af63eb80890076004c02f877f00222c6c9878bc11316203c0478a7b1dc22a64136876b046b1a1c57e408f869208d202fc6f700223ecc34a821b07564802009c03b0022004c8a5877d0efe017c5738af315de2bc456584e70d02023c54a8e6f126a2674519408f80220474616405f8efe1df4009803b00221f5c02f82bd2722139c3eb914b011e150417c831912ce0c0c5528e6f15b50c663b5826d152d0c0e4b689391dd90be6551885915b24e243b5408f89ce1f5c047898b11c614d423242bd96322c6c54c930f0d0209b46b68bc080bf1dfc009803b0022017c08e916684a7194c85b411d81f20d444eb408fa2ba17145978ad124ee2cb202fc7d716324c3c5e0898b101e017c53d80278ca64802009c03b00221dfc3be8027023a45b418787d7011e139c907823103b2259c4b288a91822004c5ac8ad7154239146aa838305b239bc360836e8027319c273938d002618844bc80f0811f1f5c4db8b1d16322b3c54c8afd0c420f1c136868d0ed6023c4b387150e2e319c4548e6f199e43940e48630823b00ec04480270efe31c42b8411b853a20fa088c4351ef103c62a08a9680771dec08d83570b320044174874b06c60ef4044800706be03c437b877f05f21eec084877d09ce00ec14785ff0c4e1a6c088856711c610542e4888f128632840498f47055900ee00882e90fe21bdc01d877d09ce1eb41c0877f0f760d8c1de8fb3057a070c1568d99111e229c4628979059e37c41b7862f0c5a047c12986c511b2171c3fa40f182360d7c00882e90e96022408e828f0efe04243be84e701e1047608d86b10e960d7c2cc801105d20d8c044877f0212047417b877d0d620d7c17484e71196249c141800706423774215867f0606105208ec10909ca1d9447288af11d61df427281090f760ef42e281110af21c5438b836d04a61b0c22085630afa0474474411b8ef6046a100c7d718222ec411e8def18aa36b444b9241063214e410086610cbe19741e58314847b1f5c6088bb11b5a0a5a08dc11b030f00448ab411b811208f43be877f1af600441a282f902362ac455a8ac1157e1f5c2738627136a262c40788e30ed635443448ee114e5046e02d8089068a0be437b8027047a1df43bf8d7b0a3217d400887d706ba35441a3876b0cfe046c2738541062234d46f7898b1126238c32d86511df62b6208dc9b7163a2b3c58d8a99261e46341c18e931a6a262c680811b023a047c100818710a50d763eb8089068a0be437b8027047a1df43bf85191dc20d1c3b5867f0e064dd21a3c7d71af6259c4b28c11176236b46f7806319850d16008832b068a0cfc02d4345847a452c3bf8d7b004e00443be805b0fae0d144a4854109ce3dfc56643459af6259c4b28c11231a37bc2739207198508f63bf8d7b004e022400891570fe2004411e83438dee1a5469b8bff1fb605241f38cb4866330445d88def14aa0c62197cb190d1a2bf211ec77d0022016c11e832ba5ee2ad211ec7d7067e08f43b5867f04620c0e5ff8302847b0cfc3eb865912ce25946088bb11bde340c62a8dad047a1d8480688170c4246f211ec23d09ce23bc16f83b8847b22a458e8acf0e2e0b7c29c88ef0796155c11e430392be052217cc70b1dc20ada15ecee114950a7e19a870b21460ada12ec33f15661a3455e42498ba236220f8d0a907c61f0a0eac00f0ede10520afc76f1ca9043e0cd8cf481ef10244f1840481d30f8c308873308ba19f45fb40d3867e371a05aca790ede2aca057c5f51245024634c911f008a0af4219408f97822ad44c5880f0ed60d241a28a7b0ca62a62044c99300221472013d20100231dec3bc80270dd215ac43f85a101121bdc670801106be19b41ab81f101690046013856b0b421ba437b8ce10022016c0f8853b011e2ba2008c011004e15ac374877f0dee33846eb83810b421f5c55687df01ee024429d8b371e2a03040af82f5105e223c5d8808f21d90246013856b0dd21dfc37b8ce11f660c0c78a4089804e15ac374877f0b4221fc0088091229602bc15682830e961eec14786830bfe0b64044851f0efa) (ReplayFast.packedGroup 6 0x2b40998231000504f66c1813d00aa066a0b3c26903a20e548478fcb068d04f6441890108ce360c2c0813d0a8a13b42e2855c829f36b448b8807079e2f52001c65909f21dac84189670aea318c0058f8d05da000c53a8789150d000e84185810ed6259c6318f8d0afe30dc7e1849b1116219c233846f175625945d88c1112da310c4768c67039e28fc001829b0ebe20247fd8c8f0a7e02ac2e3902d1aed04ce00880ad001a24fc9bf8af90f1205ca056c00d00d213e405682310dba1b7c32c876b12ce25944b8880f18c630dc63388ed0016304440a896b005a126c2378467111621444238133073209dc6b98dad079e15d429f85c71aee12d40a7819b1b05053e0e78d1d05e61c8c3b1856282671b7c36e876b12ce30dc4b5849b1116219c4b28bb1182225b46218c6714ee000c19d814e815b0044006806909f2276c3e88a8d24da2be43b5817312ce25944b7836518c6319c4768c11123a36b409980ad02ce01240cb81390b7606aa099c055092612542478643207a1d7c31286231fe6158442580ab0c1902b600886d728250126008876b12ca30446d68971102a259c4768c6718c6276c0248167072e3da468e82f30c8602b409f81450ec60b6c09984050aba103c1e785c71295059e0088dad13b62094233880720ca245a024c01113b604e4024414f8dbe1dac4b38c3712d61b7424d888b059611c4433846f0da625945d88c1112da310c63381cf000608b46c98ffb03ea1e4c29f88030b8e2012001c1cf05360b2c1168003041105363c48a74827305340a782fa809309142c7400d954200340b3801115561dac4b38c37042e455414a400d8092088c0068aa102ce00443528a9515222ab44d18aab0cb21dac4b38965186e30445d8919305fa32a43db801f0b6a219c29480e120ea0c6c15381b1040d0126008804914e2090409c82c3052b2754549413980222aac5508f6312ce30dc3cb868f2106318c4d1806909f217d409c87871f0509060088aab042f1e1c012420b87ae0f7c14b404980222a845388f6312ca30444b38c3718c61a3c0068aad13462aac32c8a9505fa1a948c980491b5a00f462a85ed02922a5c14a881709de1884673846683570aa42a184ac83531e24549400d954200340b3c68d152d00360088a95154e2ab455089a315561dac4b3896518c630dc415919302ce088c70e8aa51f0600944aa906319c6463c0a784671066110c00681ab0352232c120854f0d95059e54a8aad154219641d88a9f02ce2754024c0110ed625946088a9f08d625bc48e8967186e2aac10585bb042e30ac0118c3b0552060c1fd8048876300443b58967186e25945568aa115560ec4841879709c62754008814f1556138c54a91931822268c2bf8467152e14ec54d803d0756005c14a89170f122a921d8c01115562a843b58965004a1b4c3c38c11152a2ab432c8dad152e14ec54d803d0756005c14a8789102e0f1c5494139829e19048c782790eed01a6034813913250ebe35889f311950eb627382f88557002c56e413980d21472038c01116ed01a603882e900d204e2038ce2500d301a415682e900e21c2c190853303aa0bda038c07100d20a3c17482ad05060eb405e8781000e0d7c4f982ab06410eb60088069050601c4147861f05d20ab419c83bd06421a0c29982f7091a0d8c1d682d706ae1dbc07a8449082a15ec48943ad80220ab419c848d06c60afc1d682f51ec2223c27d88ca875b141c27e8fe71ae50e7e17a8c7d0f350e1e3dd837f8f12001a1aec5891cc9031e1d0858b018e3d82178c39f03a2362a078c71b05e101a6008807100d22a6458c8b2316361a040788b2506ba1e141dc800b12ce1dac3ee8ae686bb09b454c40f196362a6413680110d022c8c4db85f50f9e0d72034c01101e22d7c03480bd0f020094038914b070e13242bd84e711c625f43cd838f06fd0e1e26482d906ff1e1456b40f180e201a43c0914b017a139c264939106e600949008f930f0a1c2c6a883b91f8e0e3c28489ba80d301a486a40c58f122b5a034c37300d21f3c7af406980e203c49c8837306fe01a4136876a80d348044b3896d12ca002c49c8c11176215041dc8b11186e41dc7e1939118c6322430f89d1114a3fec55980f503e2112403480c515c90dfe2a08b06818b15ec3e78be912ae259c4b689650dbe30dc49c8c1113a236b483c88a480e3004403883bd06720a0c15682e906fe02f43c087850af6139c003835f0d621eec190869f071e1e6c4be897f125623d4322863f0a1607240e8846d08d2031c0628727092e16fa1bfc01100e20ba4156828306720dfc1c3835705ae0eb434e8e5906da485400386b10892123411d43ad85060e1c20a837780220d5c3a58339077a0dda1c3c01106420ce41de920f01ea105422486910af61234489836286ff01c408043778b3222841b1422f8022084c3cf8c97091a4424386890a80e3004411784c90f0a1ca41bb8afd16462b3c005853b11362c4c7c985db1d9a2ad429483bf00e10dde11784c90e521e141b9854124020ee47c985db1d9a002c5598529077e226c038437380223c0a117c0110bea08bc4db8a9916322c94591826d0f9e2bf4346835d97d2259c176800b0fc62c72117c01106ba03c4136854124020db45878b05162226cc53c87cf0d1e073c117896718c630dc6338fff1f8641dc814900908ce))) (q (q (ReplayFast.packedGroup 6 0x2ab43e7800324ca42dc5518be912da24e44b28c1113a234fc538896718c628bc4b88815134601243598365152a138c09783c7078a17b438e4049802200b400185f500d213e4024848d01c50416401888681c700948a590b7270628fc4b3899f05da2a1a024c025000642dc5568aa3154a29c482e87cf17d244d46bb80e312ce25940fd81f718c630dc4158c11215e25ec3cb8bd30f6e0d9c245402d80221234008800316d2187c9368a8d155642dc2fa806909f24e0c49f896712da25946318c671272304401680110d662da4546926d1d76124c5558a190022276c0828e8d104900b60088b6918c63aec249861f16fe274407889db23be104c5b88d770f6e33e448d91b902f630a445a858300922072001c011000600b41108b5e805b004401680030f021232016c01100061264016800302d21f740be83a5016e016a0bec00302d21f7401684c90f0a2bcc5658a7713de305c2fd4169802200b49bf817d16ee004405e8785274a1a7405b81691aa213b4477889b1b8a06060f989ac82fb00b4264800300222a343c28ae115f22704587888f0a762ec459a8c2501c203d467b88c6805b00442468003805a3ed4016800309922d6c0088b5f0f0a2b5c00589670ed619fc582853b0a062caa02fc2d91841012e008817c805b017c016804b0d4e000c5c8895f009d012e0c0802d8096000c034802d0d4e01a4001804b005a1a3402f84c9017a1ca43c087850fd6009405b8d51133625f456688930cfe297c5f580c10c6e144428988e3211e13b416887551bb64a2c57f402d8bea00b4264405f8462017c0c0c04b00061dac4b38c37017a1e040128dff0f0a4ae202fc2310bea012c00184c900d200b627c876b12ce318c633800b005a0bb43c0878515b5012e008800309922ddc3c0937f00be4e9434e8181040e012a0bec96512f200fa025c01102fa1e045b8876b12ce25944b88c6318ce205431f864114ce072401f80110446276c05e89791006221c5878af908520e0c238804b1b0505f60088b53040e004401f80110ed625c440a896718ce25945bb8af90f022dc436b93a50446276c05e82d912f20e0c78684ed02fa2cd4563821313910606008878126fe02f43c28ae102d213b44bc8965041105a60088729166a3b3401e8c251dc64cfa02fc01100061324546805f007e04161c686f480bf1e1400889db0f022dc49bf893f0daa1b5c24e883b09922a347b1896500d213e457082d912f23ddc5c1400d80222be457084ab00bd000e008810516c22dfc001800d16221a34091c76b12ce002c4ea8ae2820b000c082812316b63ed4582869d0a76059c5954123824600445bb800d15ea0e6400186a70ed6259c61b87872361048e00881050006048c0b483530d3a2e4472c8d1108ba178c39681e282631a741098131177e0a8c0f1801682f32bb455d83cd04ed05a64ea816882e730441e68ca90f6e31540bc851b0e9105a62fa800d09c61e1c012879712fa25dc4c1880f182220543b5868d159a2b9437e8b09222e35548838c550e2e20fa098c13101fa179c1f281810321048e0068003020a088c4ea805780222be44ed8ae109560b641c181691aaa3bdc62a812309620f14202829d119e220c164805300ae0c5c487826a820b0044001800d020a2d7c5418aef02e62eac4be89831126203c40a876b13aa08a2122c3cd110108a65778ad71c8a12c41148cce82e7004410b8b5e820b01a4001800d02e60414001801102e60fda120c0111ddd05ce2fa800d00d213e40b9821704621dac841896718c630dc7c68bcb1f861e5c53b902912c105ce0088af9001a27540b941b19a22257c2f141678ba2344209ec9d515ad041610b823109f21dac841896718c630dc7c68fc30f2e04141d087b10eee11c40e7854311a237d2082c3e120522a0207fc0112329000e006800301fe2d847da8aef16b64be41b6834f186e254c9078abc81ff000c07f8b791e0a004400686a916e6277c5bf806909f217d4588868d0ed60bb44b340ff800600340d880ff0ed61a340828b9116062b942ba920f1b964c5c559410581fe1dac35385f501fe1dac34681b10006088c006806909f204141b68ae5004a2c241cc8bab027a25f4495889302cd041607f876b0d1a06c4001800d15fe26cc57284ed0b8a0e641209337077e0f3495b81048483009431a8e1d1046041209ecbab12ee30446d6839912fa224c3f08983102a23140a7884f110604f207fc1b10006003403484f912ce203c61b800b048a090407f8e1d0f120cf2122cadd15ea0e643c491b0848317d461b806909f209041b68025179626bc5728af30d1a0bb2120c011186e090434689b315ca08b41cc8e1d117509062fa8c67186e318c03484f9005a0bb41208e1d15e600945e54241845a14ec1b0422d95ca24cc55941b18022000c104801115f22ddc4b2822d166a081c34e81b0845b004447c8c1109da17146d989a50e1a0efc379821313320ccc2238d5e84131dac103c68d161d06c60d881cb8b6a34420d8c0110ed625946088d7719521c3464b8ac68267259427685c518722012001c011001a000c5af8b6102662bbc5e5897d101e08c43b541ab80a6072c16389bd05f6102c16e819b212a032a099c23100222d7c0128a83055e0312001c00d00061f240088b7f151e3d8c4b38c6310c22dcc15780ad8f122b8a001c00d00d2) (ReplayFast.packedGroup 6 0x1f420ffc011091907ee00889da83ef00445b841e380220d4a0d4c011158d065e008833882d3004457c413f80222aaa09ec011164504e60088b68820b00445a940cb80222dfa062c011161d02ce0088b34816300441db40ad80222d7a050c011151901fe0088ae080a737ec86689891fa64a7201fc61f05b2002c1c7818912ea24d44c48d8b13a233bc07890150392291200cc0110c3e0ab419c83bd0f760b64005838f126a26244e880f1202a14e403f853f107221f400c87970d42362c4be89771dce238c4539253027e3dda00cc38f05b21b7c0048e170b0e25dc7b0876d114e04fc48c40098dbe24da001c011000600245ab8aa116be00643c0802515de1f745d5897d101e0d5201bcc3719922f2c24a87cf12ca25c460888151372379c44b853f09de23fc42786e100a6043a00cc011003200245af8b6100062d5c01b916122962d6401293710f9e2fa46bb908312ce152c8a34037800600245ab9371002200245af8b6115422fa44b3800b01890066004800316ae2a849b8801116be2d845f48967001604f2004c0110006006400480bd006e1e445b48b4b0aea1e040129391210500de008801907ee004401b8019001213243c288290f021a0403487db004a2d34222838f007e108466e8931125a307c4bf80499fea0bd201fc50f0a2615bc060839e806f004400487810c3e1a0426480bd0032000c03484f90ed6259c4b6897118c6319c49c8815191200dc5a98b710096299c3b18af9007e0e5c0cb867705e6102c0e781c9020a0b2201fc011017a1a043b5861f0f02012c4b38c6316e2299c4b8881512da24e441588ed18ce00fc3408383199e19dc0e480b110062e6c36a8470806f30dc0128dff05da2d32004c0190006002471640158aea2752004c011003235ac00180690d021dac4b38c63186e322400480ad16fd00260088d6b0d021dac4b28c1112da24e44b38c3718c6187c0048aab153e2a540bd846b07862112004c0111ad600dc5a98af9002a00245c840158d021dac4b28c1112da24e4078861f13a211ac27788830a7e23fc29c8971102a259c6338c6300a601541cb81971b06073c26c8ebb05e61b8c0b8840d14650026340876b12ca30444b6893901e2187c4e8846b0a7e20dc4b38c6718c613e400490b301420e52004c6810ed62594608896d127203c430f89d108d614fc41b896718ce13e4024800901960052024c5190d021dac4b28c1112da24e4078861f13a214fc41b8539176225bc4b384f902721d8c7bb8b8300920f343db80b304c901260088049158d04e6008846f18c623bc16b82dd02e22b1c46a84251742123c2238830801b004425589b5001900de01b86810ed6259c6338c371c2e0e845768c3b02de073c09c40378d021dac4b38c370c3e318c0bd8965182225b449c880f108a05a457683d1006d05a6340876b12ce30dc30f8c6302f62594608896d1272211400585c308d637ec0b48af28323384410186ec829b1b742c29082813b161c2dd84f30abe180c23d854301390126774817e805b00445b489d10a72219425988e116e2477c3f6820519dd0066001802d099201243408781003200940a6878509c6038c4b3876b0fba05f67c9805a829b13243c2868109c6038c4b3876b0fba3e8a071cc3700161e5c3ee8aca80330044016806900061324024868115f2006407f85db184a1e1429380e115c2111c16c838301c6226c49a8cf718f22b1c0f9875081c7319c17a80c10a22144c2cf8f9c8033004457c878116e2276c30f8681099202f454680190ec613b42798b350bb61e142938ae1088e3c5c4e0838313c224d444786d50dae31ec453882710161ae41ba401980222a3457c84c9003200fa024c01116d21e040128af110c62eac4be880f01c500b60088049005a000c034848d029a1a043b5896718c630dc644817d015b2ab457d800b015a093a0bec6810ed6259c111817d02de2a5400589d5159505be340876b12ca30444b6893901e2259c813861f18c630dc0bd8971102a06440b783d10bda29a407b41918d02187c4e880f1108a01fc1ce888b1b6230ea0bec6810ed62594608896d1272187c0788967204e318c61b817b0bea13e40ba812f152a2b2c176878915e50536008848d0092000c0a6800315462bc41cc8c370016337c56c878916c505ee36f879704f219020bac68117d22594608896d1272259c3e78165072642b20b2cc370f9e1ecc340861f13a2409c45287a3139905364b380e3a7221daa024c011091a00440018aab005a00441118b690d02187c3b5896518222dfc4b6893901e2012407f8011161e1e1c00886b316d2187c340876b12ca30444b6893913a203c45d8896718ce318c0a68be10c8626c424981650022276c2598539129a05c4071414d80221acc4768c6316d2187c34089db039205942548539029a213440180550852463c4778e6f02ea123c31f416580223fec3b78ac6829b00440e881c918c62da430f89db096614e44a688030dc623bc0b2817081c742cc371404980222da45bf876b12ca30444b6893912ce276c8ef8b71082635dc3db84470b6a05ec3fd88dd0532274429c8865105636cc0ff8582805b0044246802d0092038c001938312ce42dc0058069029a30dc0058c6718c6073c53281698f122b2a071c04901c606a2097cbe912ca30443e78a5708ce0e7485640e3805a)) (q (ReplayFast.packedGroup 6 0x28f44ca8f3c807f0b2c1324015802a08cc7128015802a0ab41fa874b0ad60d8c06187bb07ea1d2c01f81968187065c00583c7131231d41a340158ad6030c0718b6b01962d545568afb151e08241cc8689002a30ea071c56b01860014071812916962a7c08289c315da2a040478965101e304444b89d5170e437a094c56b0186001407180df0f1215ac4ea8965182216ec26b87b481c72a4c03f84e3159626ac56c8ad514ea1a240478c3b12ce25b44b285870aea038c49c8c11112e24943c38ada81bf1dac2a187b10d122c1a061cb91180a039c782801903c604c406f856b0fce030c09489c302f221ac86241298f1204a436889d50b7643844c483d4825310ec21c86a31b76453c168806d02521d0a098c0190d46049e5d0864f0832028a073c2410209037e2b5800b12ce1dac435854316222c1c02e8ab281871a8c051ca072625022656c8687159900660018283055a065c04487810d6209e41b180190f0a1eec005889b01460b1420a40a38f0a1eec1b180b706ae06046e3401980060a0c14780a30006022445c8003032e0afc1b180890f0209e435882ad13e602f4141801900d2002c44d80c306ae33940708c2505ee13b41d78fc7137625dc21080c10a2e15bc3cd40c38006065c156800b126a0a0c04480190f021ac413c828f057e0d8c1af89f3017a0c840b68f9305ee13b422683af1f8e26ec3b28f6b07f225dc85e8423115e07440e482cf018502260ff80e701be19fc001874b00320ab41418197077a01a41b182bf01121eec0988289024e0bdc20a81cf13aa17143c480070d622eac4be89771256224c60888c50c8a34745c588d682630ef40cb874b06c60d5c2cc82d7026209dc00386b111c62eac5219337186e14844a982f6824f000c1de819705060ab41b182bf01121eec00c8e1d0512275400382f7175617144bb8c110f6a1c3409340e781be000c0c440df8006264c0ff8003032e0afc1b1874b003217d41568283077a01a427c80df0cb2039c1ab859906ee0b5c52e886d04ee105443d892b1a621a740e483ff0262001c1af86b10c7e0bb441188bf0822063a098c3bd032e127c52e40e780060ef40cb8283055a1d2c1b182bf03fe02243dd80e7000601a400c83bd032e0a0c156874b03fe037c2fa84f91c3a0d7c1768989045d03963a3861481bf000c14181ff055a065c1b183bd0e960afc04487bb0f12000c1478197057e0d8c00c85f5055a0a0c1de806909f2001c1af85ff01ca0bc46c582ed17a2037c0e488bf126a262433b833c81cf10541bf904881130b6400583c7117e26243dc90510f6e21ec1e288cf053a073c0e8904c803303bc00183f5032e006405e8575055a0a0c1de806909f21e0400386b113e625546a5898309ea13cc40a8363057e40d43b681cf03a2077a00cc0031326000c0cb82bf0ad60ab40c5806900060a0c3a5856b003205540cb82bf06c60fd415683bd08d602240ee82f719523bdc15487b506ae1eec386837f175625f4495889311fa1e241af86b10e2a14e44218127082a073c32282f30ec60b740b8840d01cd049e33f8c7681130d8c3a583f508d6078c0cb82bf0ad60ab428c83470f760dfc5d5897d112634c409385bb0b820c84348841502620d5c2cc856501120b5c1a24127869e049a0aac197057e0fd415683bd09f205544c58989112630dc7e183e11c2e1e5c24e863b1076092a0aac36302aa077477b87b50f761e242ff415586c60fd4235828f0f7e1a0c30f8197057e0ab427c8519068e05545d5897d125605fc1af85ff0fda26d45e88985079e233429f864510ee07440e4825882ff0ab41fa83630a320d1c09641558a320d1c1c3401983c6000c0cb82bf06c615ac3a583f5055a0a0c1de801903ba0bdc0aa817f031706744c4417f851e0bdc0ee83630ad61d2c1fa819718ea3bdc1df85990f760dfc82492b70829055630f8155131626244c88d2d186e2054229818b0fb214fc1e7871b006642320aac61f0f7e11ac65482a902aa08ac29c90491756362c441897d130607440e482c91a5a20540bf840b08a21f940ca817109e216146a540198006065c15f856b055a083c4c48018841f065c0cecc3700160bf410787ba8033000c1fa856b03c6006428c83630e960ab41418197068e1eec3c4800706be1ac48248bab111a10544c18815069e16ec1908131033a1664305434f99521ed41ab870d192d0d1e2358197077a0b640058d55078e3bdc44d84bb0bf211cc1a2c3ff0e9100660018197057e0d8c3a582ad050601a427c828f00320d943c4800706be17fc0728bab1b1622345e8898512fa25dc0e48d2d182203c419ec48b1bf5055636e86df0da211ac3df921b0f6a08ac0ca853f0e1a119c0c581551306135440a870483173f0c1f08e1708dd062614180a3051d00fe1bf87890bfe062a00cc2ad032e1eec00c86d30e1e00fa093c34508290176005889b0312197402e40118022049a19dc0110bd10ce6008878c863700442d7431780221da2072c01101c9037e00880de85fb004433842fb8022426216dc0110d5d0b2e00886f2858f004462042c380221ab2157c01107150a8e00893ee853700442f94299802240ea14bc01126fd0a56008936484f3004434b42658022173a127c0110ae508a600891de844300448d742138022131a104c0111209081e0089042840b004425542038022) (ReplayFast.packedGroup 6 0x65c156874b03fe0d8c15f878901d70a3c1de819706be001c2ff8627175625fc4bb894518224ce45cd86c71b5a37ec4da82a108ee152c29c81710aa9017607587b4802700540028019002603fc82a920106021fbc7d181ff0bea031c00d839912ce25944b88c3718ce304440a896b19922eac3f08dad112e295c2bf884f021e119a01fc005018e0062009c00521ea004a017c0fd07ca0cb2009c1ff002a00640098b6b01962ab457d839916221a1c3b58c3b12ce15bc2bd8c67164a02ec28880c10535004e006801315462a5c343813f17d225b449c8aa303fe1e2494d8aa5170235da009c1ff002a00640178013139604e45788b07150a0e647db86931876203c2b7857b04ee2c6c05d92a0802700bc0ff800d002a001400c8013018a00fc07b8154802707fc2fa801300ba15ec73f8399187615044f4401383fe025413480f70f12004c1cc81030d0e2fa461d896712ca15fc6338c110fc2225c097401395ca29dc5588af30d0e004c7db40f7812a02045d08d8901ea02ec3c48767190618143038fdc805f00140178019018e091a017c1ff001a00540028019005e05a406286870ed6259c4b2897118ce304440a88971b5a295c427888302d2088c0ff85f503e2031c16581a9027a03dc16b8ef30335040e4d98ab3079a0e64116880f149e29745f4856f0cba3492017c01903e2031c01784e70a8226cc57284eb156500be57e802f0d0e06da063c0b90b3e168c4174065825e14fc249848f1092424202ecae7136e29ec1cc8689011e30ec4b3896512e215fc6338c11102a225c6d681ab025d00be57389b712662ad2006c015000a17d400c800d032e0ef4156874b051e1eec16c800b071e22fc4c481ff01620d8c06383c71dee36b46aa82e90bf221ec883840300ca17fc06081c3028a0b0446784670dce4374149857f04a22f9a006c015005e032c09f81ff02720314343807f0ed6259c4b28c671152304485887a702d200346d68102805f00bc2b7805d15462a4c54b8687022a2a5202ec02f0ade01745b58ae316221a1c08a8afa80bb00bc2b7800500321f3c02e9037071e33ac9008c3b0386168c33f8bda80bb1f3c017856f000a00642718c3b0cfe022467581c304e20172071c7cf17d2420c61d896d12ca0e4c49c8c1121622492017c015005e415418080ff0f9e40dc00587ef12ce26245f48fa31dee1a1c181402f802a006431981ff005e268c556813f15462a4c54b8a950d0e0f1c5f4811512ce25944b885ed0afe02d661b8c11102a038c835402f83fe00bc5b580cb15c62c440058687120500be0ff8015005e07ec09c816900fe081406282d90d0e1dac4b389651152304414a82cf0f4e42c477b8557023e0be429c402f83fe001401783b900bb091c005896717d21a1c344805d016900be27181ff002a006428880c1017635446bd82f51ec2223c60f8c11114e340c2a6854923121d9456c89ab159600bc55741558a8204f200ac1550642005400c8695000a059c0ac81a705ed05560aa8005002a00649008159946e164404085111e763a7c06c8d5c82ab001400a801902531a540b3401593aa005202bcbe90a6a1a2453e4015802a015c5928f5f0e95015e00a80050bea015c156828f05d21eec063c1970016262445f838f05b207fc1b180c7078e35541e2840518aa1c6c50d4057802a480400a805723b5038e83389b51275015e002801500ae138c0ff85d10a3217d43c383b90016259c4c4876b22ba3624071405783fe174409f80570446362401f40e38016262444d82d903fe35ec0718abf18aa40347fd881c82472b2c56c808f14e9038e0058989117e01748588ab1078a248a061c3730279005600280150e9627540cb8363055a0ef42c887bb05b20f1c73085f8802b07fc00a8b6b01962ab45888687024500564ea801480e71a243438a78802b07fc00280190bea18cc03980c30036415407f80150d66259c0058acb15b200dc56840c38b22006405cc081069a3a7a039c1ff000a164400c85110ba203046c48d511af601cc05c834d01862a8c53883251521030e10984e31aa22f1c33f9373012902e6383815920e501ce2c881b30ba2144405c8528808b14ec059401b8ed601cc3f7853b13d100564b3896d001624e456c8acd15a2330c0fc8ada800b0014119800507ea1d2c00d85bb032e15d415683bd0032005434a86590ad618cc51b8363057e078c6b982af12fa260c3868893102a09140aa8356803700141fa874b055a15ac1b180c304f5001671280050252041454f8aed07322d544e180150ad6006458180451502038c3498fb7169a30ec4b389650036160461b8c11122e0df44df404580320054002812915da2d5454f81e30ad605b45c88695146e20bc082839917fe1e242508483002e28143fc820d1b76076c0e086d106f61e5c0228c3712a62aea0b6c12915da2d544e18105153e005432c856b003218cc56a82151722002c13b88bf1312224c3dc82450b6a3cb2094ce251e0204a41204155a23e3b2c14593a68253006400a8a37000a078c34a8b9117fe128426f812928061c346ad86d105664c82094c5750b761a542b581550d2a28dc4178bff0f12257c2418017140a1fe46dd81291a51055627193bf1aae1c3463b40058ad6055400289d50fcd055600a8b9100321a540d8413186fa119c2bf879482531c343688d5a81c7)))) (q (q (q (ReplayFast.packedGroup 6 0x4ca428081be803302f413680030016001400787e90f0e0242007c26d13aa0014127800e801700140058992802715fc2c084671016017a005c00500e2004c03d826d0f0a00141278add0016259c01b4013800a264c0028b7900421c2c0098019000a00a201bd3870ed500860028b79000a01c40028aa7004209b4001863300d217d4002824f270e1dac03e896712da24e45b28b31006e2c2c38781f880fb001457a402184da01f40104069800a264c009801900d200145bc878b0053093c9c3876b12ce319c4078029000a49c413b8af480d32e44040878b0043000c6c48ba1099a193c649802100d102065c8807d9b122e84266878280d300141488ede80bf21d496b404b800a2b74585800b12ce1dac29d867f0fd201e4598404987b6273201fc005174900ae002915a805300a4015887080771e145bc401b8b9a0f6c3dc4019800a2a9a009c00500e1003e3b582ab12cd0016002870b0026196418b801b055a0d8c1c2800f0e1a1c843948bbf082a0214003874b22120f9482987ba802700143858013017a1e041f6878500321fac18b826d10b2003c1b182bf01620ef44f9835f000e1eec20a8627001624d47c9832105ee1134276897911c6232449389771156250c5d580010f360b3c1fe80810b0207ac02f828301261c4c3618423082d0066002870b00260fb43c5800f07ea1054190853702c60bda009c01300360bdc3a582ad032e0064002800f03fe0d8c15f841500760c840d3803f01d6164405c403f8d461b9c0d2834d0ca203440f290dc8077006c15681ff00260bdc147874b077a065c00c85f500d20a0c27c83210d0600ec1af827505da24d201dc01b051e004c17b82ad05060d8c0ff874b025a187c1e382d9209e1e1a00dc01b0026415200dc26d000900660df8013800a1c2c009801903aa0ab200cc013000a057c385401380260ab4002870b1b122e84266800f0f06105200acc371d62405442240138f16001600283ed0032004c0cb8363002a22440f9801b037e1e143dd800b1136371c06383568037006400a8695000a1ca49d39215184a006400a80050a3222440f98013032e0afc1b18781000e0d7c1f689f3077a02f40778bab206a25f469881d706ae00ec7b3831d05d205dc054807d04763d4c2038840802b004c0cb82bf000a1e04003835f07da27cc05e828f0c4e005417b84ed119625dc4478049000100560028013032e0d8c1f680150f0a3e4c3dd835700160f0444d8ebd19ad0056002878100260d7c1478627032e0afc00383ed13e602f400c80ef07ea279481a857505d2030428984390c9e1e1401f40138026012c00d80152401031e39493a70d2a1fac22b8017986625cc9a583e8802b00143c280b10fd61e0400c80170102005200dc04b01fe012c90080130032012c00287eb07da1e043c280b101023e8c81b87dd0016259c00d4081810202e4133908e80970014009801901b2012c061804b02720014009878500fe1e040fb85db003230947c98527018a03840d484470d0e279c06380a080970014009801900960366394869511222ffc7668e010105012e00280130f0a138c1f68781017a3e4c6a8804b1aa60ee400589670ed61fcc123862713ca08d2025c0050bb61fac3c28f93227a138c00c80810a4e031c2308c932746016c0d985130cfe1f742b780c104224282009cb91002600140eb8e25007700640028729274e1a5490a928b009e02340528cbf26b2034408540139722001407783ed0f02012c06c803b02d206a40fb813901420b5c34481fd011e25b44b289391762004c6cf403b81b2012c077800507da1e0405e80df24d64ad401d82d70732430c31389e5162e29ec2ba86891875037e06c804b000a0fb43c080bd09f21fdc71680ef00e607644b38c3718ce26fc4b580df05ae2ff441689591072200c7bb8337095e29da06fc0ef03462ac206cc0e71c5a012c28c800507da1e0406c926b0c4e037c3c2800481bf4ad416b80ef017a138c0a98daf13ca226c45f92c715ce2c5c7a68575038a3d8206cc0190d46088c025800507da1e0427c80a3087620bc09d80d90a2215bc3fb86270c721e1407784e302a6129461d8f610eda226c45f80890d0e3ddc5728ab31076391c1e4888904e60b22025c00501de0fb43c080bd0f0a03d407280df02d207dc09c807f01420e0c31382d90d12023c0258bc709ce0304076813c81bf0394002878501de054c4b3876b00e6037c5a540e581ca0062076ce4d0c9d039635181271c4900fe0cb879b12ee229c4bf89450f760d5c1de828f0c4e2e6c2b3873b09ea13cc1e9866b04ae2ed41ba401397f60c72002c00500264804080400d840a2694059400581ca00640068013000a00fc00aca1306b203b40cf801481db28dc34a8bbf208e06843838bdb00da4dcc14389f90c1e3a7a072c019001a004c00280178d2a02040d28f3b132e03b410d80d1033e4a0a00ac08d0d2a284c00a8e991d45005634a8bdb12520052009c019001a001400980e5002d03ce74c8bd881cb17740468695033e03cc0ad852d225201bc50981bb021a41c46c3816101ca185a00bc0190d2a2ffc5df801709964d1c945895f0562006434a81030df210f476f4103803203de34a82bb0ead004e34a8bff002602340a440158d2a3cec138907280271a545ff801705622efc04081931a21003600a800d0026) (ReplayFast.packedGroup 6 0x205483589b50047419c00dc495127500560ff800b002a272c56c8af125d62cb49c8838917d2045401d896712ca00d42fb8c3718221ecc83589a50dba1dda00ac1ff0016187c3408be912ce25b44b2897118c630dc49c8c11102a32240bd8d3f004637240ba8015005a006c422800f006a2b9a011c00303fe1a045f489651822187c4b689391a7e259c6318c3702f632244b888150016008c0ba8015005a006c42283930a4900d61e385ec805b2ba45948389078e00a61e280ae8047000c0ff868117d22594608861f12da24e44b38c63186e05ec644800b15a22b2c6f38845073a1492007c58b1d5d002e00780c30016003c3e79156801700a4007802d1af6002c5ab8b6115de2b5c4e38b19272200da005c029005a35ec007800b16d62c945718afb1592187c340838905be27943b5896712ca25c42f68c63186e22a40188bb1102a05ec66f836f06e206bc727400b805200b46bd800f0016008c4e5805f15e1008e014802d001635ec00785190d022fa44b3896d12ca318c61b893918222ec464487b31a7e008c00a8061006a00ec558400b9af62b644d58acb155e1a040058be9238222644b3896d12ca17b449c8c112056211201ac3d705be30445d88a27201a315401a4061956a34f416f8156806b0f7c40e402983fe00a4016c0ad02721a0430f800f027a032c03f81fb0ed6259c4b6896518c624e460890b113a205a41028d55045200b485784270f0e139c024901f04c223ba016c005015a04e4340876b12ca30446aa8229136a187c4b6893913a242c44b8881512ce23cc631813d03f6419c3c384e70092295c80f88ef0a7e20d44a382e70cd61b8c2138055231e00d2014c0030052003c0ff802d16ae2d845778ad7138e391458c8253006f1dac08a896712ca25c42f68589016900b60ff80290bea003c01b8b6b164a277c5718afb0d0200b408a80250af61e1a01bc1ff001e00dc4e58ad915e24bac02fcb1b272200ee1c4876b022a259c4b289710bda162461b8c11102a1ecc77b8d55078a28ec201403783fe00a42fa86810ed6259c6319027191200dc01d404b822a39fa01dc1ff0c3e1a043b5896d127225946088d3f12ce318c61b817b1912409c0148acb025e0922016c61f0d021dac4b38c63085a420c2bd802c806f05d410b802d8d021dac4b38c630c3e30dc0bd896521061e5c857839312c2109c23382d50aa500a6712800f805a003c09c807f0196028401081a9040e0b7c0ff8324801f07fc01690b70ed625945d8803b21da00ec01690b70ed6259c6318c8912ca2ec460888a9186e003c28c8d03007e00dc0118029157e47541c4854d1be100fe00c8002807700b40104037a16e259c6318c8912ca30444b6893915b229d456b8acb204e34fc517812e805b000c026800e805326bc578817515dd008e0248175157a303c1eb806280331644822400f800a14642b58019005a008c9c190b712ce25b44b2896f101e318c61b88ed1272304448e8c89006e003c56c8aaf15c629d456a8ad70f4e409c6c28a2f1c1e431c68285750b7622940a38141005100de85b856b2706259c6318c8912ca2ec44b68939186e00dc01d8b6b15922d543148a8f1146187c16f814d1d6228bc67c8bbd08de12e41e9403ba16e15ac9c1896718c632244b28bb1182225b449c803b16ae2a0c2988abc807730dc2b587b300762d2c55f8077029a3ac480a82df201a1704137403b986e1ecc00a8a810a622aea01bd0b70ad64e0c4b38c6319122594608896d12722b645578ae314ea2b5456b8a2f1c1e1efc452858718760e74565402d8ad604e403f80cb015a04140d482070d021dac4b3896518222ec43db901500c5008e111856b0046002c9c8800300571ff408a4023803200b4015400f8ad61dac4b28c11001e2d845a48abd07ae30aa007c56b0ed6259c6318c8912ca2ec4608896d127230dc0078391072600dc5b58ac916aa187c16f814d0046064447784710936200c4a88198806f15ac0ba8b4b0b7601da016c003003215ac5788aef15f626bc5588681208a0b7c2b7802d072630ea016c76b12ce30dc3d98965176230444b68939002a21141ef8aba805700142b58ad913562abc5718ad515ae187c340876b029a259c4b6896512de203c6318c3711da24e4608891d02f6274470788a50b0e30ec4aa8d8f028e05043c385bb0053027442d40198ad6006409c80cb015a041430f86810ed625b44b28939182203c401080cb00fe1dac4b28c11202a25b449c896710560c3c111802d0f0e2e240b4401980320086001821f1ac100662b5822327221dac4b38c370032002c8358389004a003c3c3401980064e442b5876b12da24e400c87e7001e0e0431e401980062bc407d8aee801f15ac3b58c3b12ce25b44b285750b0224e46088b4b13862d540b28b4880172b644d58ae302de2b5a002c2eb000700144c98005154e0014038800b0006001401d400b800600145bc826d00160014127804a80071ebc007807d073209b4001863300161964002824f13a649c4561827705ae21b452e88931a6201847548cd707fe05cc45e400f807e003c136800b000a093c5bc87850095003e0058005001e483c3f4400f800a274c136800b001e01f41cc824f0ed630ec407857504ee2d3c1df8110801f003c00c802a801f0064005826d0006001400787e90cfe447c5cf84cf23c2)) (q (ReplayFast.packedGroup 6 0x12ec14e81828113021c005836d1c49021e005878103fe1e1c3598659011235ec04382310ed6259c4b28971186e22a46088bb1102a016c04789df15c62d845478ac920d60e2436f801f05be393c43e836f006607d412d408f9bde340c62a8dad0b6a060c29482a7053a038418f82990805021e00187810e421a741b68bff06d234a494581e30eb6021c11c8237061102260018781001638742b8401d80061c8401e8e5d075637dc0f0845b037a097c113801c810b021455b4083800603e404f82190106033c91d408585be082a040c76b12ce30dc03ec3a5243101ee62e908280ef4a8c00140738b26175c1d4405781de04946ff8aec8017002c038800b0a3a000c039800b074a4e1c3b589651762015c68c927c80e7000c4fa805780160e94121804b8ed6259c61b84bf006f15bc016d0450005008e56e811515e9002e01680230016031429d80b300c60552016c0e70047000c016867f00464dbc00a402d8046002c3c08057005a012c3f78037206e000c7d187fd0421012e0018d19240100b602b802d0046002c2ed806300e6091c00580bd077201dc2bd804a80ef2b9c53d8ab5258e1f7416f832480e7000c0f386a300de149a02bc003001600b401189f51f264802016c0030046002c3c080bd01de1dac4b389651762015c712833b1a3200b4a1183b280af015c5c84069a25a000a02bc869000500de00580bd063248b461685f10fba48944b3895906260b7c946402d965213b415e4023a722015c01189670ed600a63ee916c8047015c0058781005a452c01280bd006e008c61b8c6300520ee402f82df0fba13fc4774037800630dc01280bd1f260d4401b813500bf420c83582a280af017c0058781005a018402b8d532705015e0058781005a00944b38c3700c63e8c02b903680c7000c03087eb0bb62e64293913d1925018600180db1ac218f414690dc80bf002c3c080350059015e3ee906a806f000c56b8acb15b61f7466d4035809a000a016c00b017a4e44015c0ef004a1dac84189670aea30dc576813715a900a655a8ccb1565008e56b8abd1b822c62005c02300e2008c06180030046032c0b4813903fe002c01d81a90426326c11489410d0e0312011c02316f2008c5b2802b0047000c01481ff0016008c5b58ae315f60e240168ac91af60b7c1928a8f19362dcc31389e51a322c92016cafb00762c942bd81150cfe1a240348a8e804700a40ff800b006e35ec0118ad915e22afc1c482df005a2c6c2bd8a1713ca45ec4bb88a7047a1b04511402d80062c1c29d8d19150a16347db4023806e35ec01481ff001600b402b805f0712008c01a8be900c625dc45e8a1720d631144db8ab5163a4634833858105be262411f92028047000c02b83890c661acc64d8023011e29cc53d82df142e08044bb405780062b2c5588ae705be139c192920314ee326c579402d800600dc6bd802903fe002c02b805f005a00d45f4867f00c625dc8358c450da215bc0d293ad035900b60018633193600545f4802d12da269c4d9899f1886329a02fc057006e2abc02f8cc30112250202fc003006e2abc4d580571af600a40ff800b1936048c53a8015159a259419288990cca30443b0876305c20b8c18a871b1b5a112a02bc003006e35ec0ff800b15962ac416f832514ee326c8fd898b101e4ecc5f44037800600a4005803715b22bc402b8b1b0af614d408a8b2d0cfe01a42d5405780062bc44f88a85002a294c08a8b2d0ade02ea01bc02903fe002c02b803700be018401a8be9011e19fc03492db14f615ec8bd4069923e000a030c003001600a402b803700be27c4030405f959626bc57982a32766038a01ac3c712ce25944b88035186e304440a906b188a1e9c4da80492162419c24a930c80af000c01481ff001618cc35986e7193600dc02f806100462fa4047867f14f6194410f805680470f1c1c4896712e200d461b8815142e41ac62289b70045018601481ff13562b3c0918a750af6139c4b38965101e1a2461d908311e630441cd839d0f4e36b444b812f09520104249884d0dca048202fcacb135e2b9c53b82a309ce1a2461d908317d20e441c9896712ca203c49d8c1100821e9c02490b1023e0dac1d68538807727d4001402980522de40148b65005200ae0ff800b0c660c1c56e89d315ea4e1c01640298056455c014802b048d00a6015920100c235ec01d85f5005607fc28c878700be1a1c03188bd005226241dc87f306222acc5728afd22f60b7c8b140299bde26d48fd871b1b9a00a2031cc11176237bc4da91fb0cba330c0698ac080c300ac90082490075017e0ff800b0c662fa44b68965127230448ae805f0c4e33bc4da89d10549017e93a8adb15e6273c016403b9c4a00ae0018019000607fc005803b16d62b8c0158ac91af60b7c1928d19151d00ae0018ae315f627c45478689005500ee01b8d7b00be000c01d868715ca2b3458180d507120c44300405f807600dc6bd81ff001618cc5f48965182226d43db87871986258c0168af280772b6457892eb16960e242fb85fd1b0100de00189f5001500560398b070d262a12005c00b03fe005409c807f019602b40b486810ed625946088d55001a1e1c1144015802a002c1804015800607fc005801516ae2bbc56b8b2b138e391401690b70a6a05440268b18805b2fa408a896712ca25c401a8c371822) (ReplayFast.packedGroup 6 0x96073801d800600ac0ff805f009a455c001804d004e19fc0459391003a0cbc2bd8003009a48042a0836d156600940e58f40804f000c013804d04464804024916d17d2259c4b28c63186e30448de919300a20db401289550fe63e342c0814f026101468de8be912ce318c1238c8902dd009e0138002808b1a740b3402b93aa002a00ec00306b619fc9e493908017002c00e805100890076001802b003a346428e402b803a002c19a8068803b002c00e802b008b00e42a0916d069229e2015c003003a002c5cb8d610c7a0bec016401d801601b400e87810092000c036800b008a0094015881b00b6036c86e85110a260c342b7842107021e6c4be892b250233749cc406d8006017c013c04d004d017e0078e248097012c001403980722b9a02dc25d01150146001800b066a0b1a027c003251606f2025ced7135247746ea80f5187a020a00ec01d001600ac5cb8035009345b419f832a808b05a419f81a88057002c16982cc803b002c00e802b0066018401ed0bb0a6a30b401cc34914f500ce00189a90f8500ae019802b240100ce0018653003900ae001804d003900a60b48349014100765c883f30005003e02880028017003c00580fe801b1ca405b8c3312e60fac19188e68017003c0388003001a0074005800f0e52031407780891d9a00a4448869500664e9c15c928b012e03ca014c541005100760ff800d801e03fc00780710016003c006801d00560312019c0030e521a5494593a7276a079c9d280a50e0e01bc3fc90f680571ca49d386950a8648546128104803b003c038800f00fe002c006801d03520b7c05680bd0f020a5c062868d0a761dac059896711de139c014c13d00061ca42a18b99020a41140278ecd007a167c04690a6803b03140eb8044801b003c038800b001a00ac19c800f001a03140aa800b0d2a01dc51b806d0b3a00b200bc00300561a5403b8a3700da03742ce85150872017c10c906f197e4344244400d801e03140aa800f00fe05a406580ad018a1a343b58965182225c440a896718c608140058017007e003470181a9003a0ce200bc0cb18aa3bdc05681fb020a16ec23581870f0e07dc14b809907de119c3d183d8801f000c0058029001e1f340ff83a501de1f7434a8729274e016c1728089002d003e024851d000601240148081001e012403e400f800a000c024800b001e02f401486d10ee24ed43c08ac30fd200e456e8af507820b7c3b58389022a17b44b3896512e230dc4548bb1102a3bd41b7837119ee393c2a888110066232c233887508a90126001800b001e00a434a872911224e9c0248e251cda01bc0f39201023a447476640498006002c014869500ee28dc03680dd21ba000c00780bd00520cec5c84023800a000c3688771276a08743f588de801f000c00580290096023c0248967186e003c58f857b0f2a1b449da87e90045003e00580290096023c0248967186e01f400580290096023c0248971102a25946088967115230dc3c384bf16f200e456e8793163e003c57a83c708060f1420289d304d5023e014800b00560ce4014804b00161a540478e2480e7000c34a8e6d1a6e467434a80770b263cec69b821b0bae01cc2b6806d086e0042047c1672401021e0f18cc11401012e014804b010e02143f480372105021e001804b0052002c36893b50fd200dc01140859a32000a025c04b0052002c015833880f3078c500404b800600a403c804b010325f4407876b1a321fa2025c04b00f201f2025c003001600a403c86d1276a1fa402540798006002c014869500ee28dc03680dd020d017e09580bf090215b49a09319031a4d3a024c0030ed619fc3f492011cb2079c03740398db22db2015c69500ee28f43ce82548053012401280290d4e0e94040402980f208c40158029010d00ae02f8049017a01e4118802b00721f7404240898e520ca2042c17d1f4500e61188049004a1dac84189670ade318c61b87971b9a0214835803915dd0216024802504621dac4b38c370f2e373463190830ade00e456b407980be002c34e808500f24802043c0490ed6023c4b340858006002c02f93a50d3a1ca40de928b269619d48f08b9880bf0124012805f0d4e1ba4040405f8092009400581ff010e023c45f896713121dac118805f011602243f992011c4a0cbc835920f010a17d42a089771af62c4455988a70806101463587b7023637c2047c02518c630dc3cb8dcd011e0e245728aef15ce1884665408f95ae18841a1408780920ce404380188113017c1c4808a8033000c00c8b90810f000c0ff8049004a022411880868113000c0ff8049004a002c044805f011641ac4bb8c1100321a740ff82b50a8634449078b110b6a340a045cae50d1a2bba044c00303fe012401280878ffa420a042c69d02ce389202fcacd0d1a2b5a024c0490f0e0b6c353876b12ce30dc25f856f0af600b458f404980be480402f878106021e040ff878700be0214118800b0cb240dc01b876b12ca30440248967186e420c09985b2810b000c3c081ff0d66002c70e86a91af602144bb8fa3206e022c8224085801619646088bb1134a0214568405f8f021e1c043808904620ee402f8afb0f822c9202fc7870f0207fc04482310ed6259c61b80870772017c4b8881512ca3044359800b0cb2023c622916c811f01242bd82a30f262f041e38ef70806))) (q (q (ReplayFast.packedGroup 6 0x7fc1b1828f0506187c27c878906be001c2ff802f1bf63a9c2c0857f131626244958d2d186e20ac13a9193003e1b24363805910be21f40da847711a6014c2178685007a1912004c02f0f120102001c00b008207fc1b1828f05061d2c00484150006019a004c00b00e201040ff8363051e0a0c3a58223006a1dbc1ab89d5006217242e3800b00520ba4141861f06421a7c34181b90a7214fc42e800921564182004c02b00521b7c0049079073a25f44f2892b05c200f45f140318052002c174857b09ce1dbc1ab82230c3e32a47a0898b13121b7c36e892b11c630dc01882e120f201a443783210d06190a038c029001601040ff82830e960fd402d85750b761e2401740678f120d5c2ff824c80b727540204055805242ac8354041801600a402a8415008217d43dd81ff06c60a0c3a5805b00660bdc03082e91d7e00a4015800b05ee139414786850c3e07fc3a5835d06c637843dd80470d66019c1618d81188a1c642e6897d12fe25dc25985d5203e238417387e50dd611f4213841680cf002c014802b051e1a1430f874b06ba0bdc6f091c10b1611bc03385cd0b9614fa033c02b0052002c14786850c3e1d2c1ae91c10b16119c22182f709ca011c3598ef713162624282892b1a5a175475d845305ce071c23e885680b700a40058363051e10546f083c707120d5c15b8609049a226c6988719115223044f68df080ab002c02a82e90d7e002c014805505d201041b187bb008e0e240ff828f0506187c3b7810913ca1e1a02ac035008101363c380468083002c1b187bb0082011a010c00b00521054010802d0c1215bc0ae4047801600a43a580070bfe414a020c00b00521eec1b1874b07ea25a43c3402f801600a43a5835f0bfe3562015c00b077900a6005819680231a5403b80970f960f9407e802f0bba01bc1998cbb00220c9c0238262804b025c34a8721083a09fc1f38674802b009435180930cae1c1c02a806680170054005807080330104047400b8016005400c802900821472014c029002a1472014c019002a002c02880350a2243742b7802901060264015401980323892015c015049e2e5c03d4019803200ac0478b908033002c00a824f0032003c5cb8c5d009a1daa00cce250032002c04180291722020401d805b241e08640f64019972200542f28019002a093c0428051011e00842888b9723020a442ce856f21061b4403e40199c4a0054127800b001e008400c80998f12088200ac00b0f0a0052001c11d0005025e17280028127328400140918502000a047c33b000500160028770811b06f4001408b9936000a041c63d000502066b0800280ff03e4001407d9dfe000a037ce6d000501b69da800280d300144194067a452000a032c4bd0005017e5cc800280b7027c001405581ba000a028c0db0005011e17f8002807b00140e940398616000a014c3a70005009e0f48002804b079c001401d86a2000a00cc00301b6003c2888b970ade255a00ac0150016006401c8041018500560058019002a2c4401c854100822c9200ac003001600640138a13003a19fc00a8025000600640058027003a19fc03b80870e0e1be406b92290c9a028c712401d8006002c00c80271426007434a8039004b00940148e6d2402000c34a802717fe21cc0ad81171f22033c39682b116ea1c1c07b402980061a549518046804b000c34a83510502406437c802504350076015800b0032009c31981ff007200f40208b970ed625945d88c1112da24e400e8ae7136e29ec57e8ab5163600a46d6849103fa42e45de876105c6121a00ec5410039010600180db1732025421d9002807b000c0058019004e0d444fa9201043e0de476b4039805600645c8800306763892014c1ef15cd009e001835b00d10076002876b12ca30444b388ed186e23cc407800b06ca139c2bd880d20c2285c13e801d1b5a41e40138c550b5a24ec0208493091e142c7f980ab0191009e3b58967186e41e44b28c111b5a418450b827d09ce15ec479880d11da002c1b283cf25421e9c032401d800a259c61b9061142e09f4273857b11e620344b28c1111da203c005836515622bc402d885b09221e9c02a85c90a7e22cc1d140198032030c00181ff003202b400e802901423d8c4b38c630406002c06d80510a222e642cf84212452070c3c482970c8500660139157004e07fc00e823100322e5c3b58971102a25946088967186e01442fa800b0056191c2bd8581054615fc4db8b19156a464c6d6849d08ce0f3465488550f6e066c5304027800607fc00e823100322e5c3b58967186e002c82281ff004d0066028801d003201848ab81ff00c2284c01c803d00060d449008113013e03d44d4805e807b000c0308351001600f476b821f077e0c141c08d250f12091c38787f28073000c0ff806106a2002c2bd80391c36027c07a89a9005e017e10c8f4512b9006602882490032480202dc00504fa002c1b28ae715e22ac440f84e709221e9c42d814b028217242858561013614fa01ec039216e00f46169221044a4e0c8418c3b073a259c4b6896504fa24e46088dad108a484a01cd0b70af60a8c2bf89b714f62c6401c8b1b2382378409740519c4a00ac00e800301b6002c2888b9909460c6c914843f00ce2682026c967186e012600180db0a22009e2b78646804b0f949bc401d80060074012804d0185) (ReplayFast.packedGroup 5 0xac00487810d62001c05e83630506000c3dd8389001e0184190835702120f040098415056e1a4400a82f713b213b40fa8f6b11c63f1c0e688ab12fa42f4211880b06e100562ed802d00be149c2cf93d48027000c004872900a21a749d2808d205e144a007c029001600243c0800706be02f4141805712fa24ac007841500be0c8421082ee801f002c0148009017a0fd42ba80ef0f021ac400380030e521a7405b93a50212013c08c40098052002c004800f082a07fc141805f00921e24190842112fa0d7c003869109d1002600580290056002401f800f03fe1d2c1b182830f760e241e3801506ae042415b801905ee17148278ef91b02365431086230c4a262436f88a90025006601483c7005a432c7b8401580c20026014800b0e960d8c1fa8015003215d42dd801b06ae00247a0401b801600a41fa80190aea0054007841503fe0a0c04081c30642191c3c4869112fa46d41af401993aa0056005802907ea1d2c1b187bb12d200a4005800f002a0adc1ab874b06c61eec1e3838903fe085c835933712ee380c0ee4015801600a43dd83f50e960d8c18784731b0236542ba821680131e2413c400380160054080800b0052000c05e801505ee13b40048363051e1e041af8627000e01843c285670f7625dc1c480370f350056014800b06c6000c00487850f760e24147878106be189c00380bd002a0ba400084e712ee3e4c2b34015800600243c280628013002c1fa80a700160fd4260800b06c6000c3c287bb07ea003c0104003801600a43a5801b0012000c17481ff00320bdc2e2878900290066005802903fe006c00182e90af61d2c00f80070bfe0d2c1df807f0b31005600385ff00b9000e00580090036000c3a5828f002a10540ff801f06be17fc31383210086000c00d80190011007e3c48009801600a400d80030e961eec00482e90af60d8c0ff8047188a3604045823312fa171420a8d3105ee00cc304400980161eec001874b051e007c1b181ff078e35544c589891a6234b461b88a9008e002417b800b06c6006c001808b082a1824047802f07561c9200fc00b0f76006c001874b0bfe022c20a836303fe0f1c00f82f7134a262c698803b0c11007e005874b0bfe000c04586e70e1a006c047809500d6009ca07802f00ca0a14367909b003d00be00186e7012a009ca0786f100d6006c05d850d00720a1411386cf003f11fc293401b93aa002c3dd804d06c50026005802900560e2431986b30116105419083410ec231148358ef506e2050c00d40038052002c00f828303fe000c17b874b00b61714174857b0011007e00580290056000c17b874b00b61714276804106ca)) (q (ReplayFast.packedGroup 4 0x142cc81ff0e960024001800f06c60d5c17480130af60a0c190869f002e3d043ca834b0b8e17244be870d125634c400c835f0856337420a867f1a52061200cc00b0012003c001869f064200141ab82830cb21acc1b68183082a0adc70886910ec218fa00bc00b005200143a580090006003c1b18013050609e4369836d056e00542e385c90f12002c014800503fe0d8c1ab800905d2004c2bd80030cb21eec08482c3188a060c4be8d311c210056005802905d215ec6c0812c800b002c00482e90642165c014800b00120a0c00980050642005c174857b000602240ff80150f2a10544be892b085600641af40178016005c174400580160024174800304f2001411983210b2e0066005801d00fe03a402540178a7a0fd200ad20f0005004e005800905d21afc005800f017a07fc1b182830012000c02283210d3e10543488787000e1ac402a827a801f002c11980098012000c34a8077012a002400780bd011e06fa007c00b005203bc1fa83630012000c34a80770e96003c1ab80131a0a262487086d100da021a009c00b0052003c2cc83570e9603bc1b1800300121a5414f8013000e27543dd8109066225dc8354013800605ac004400f8012000c34a8077146e025c03c86e7001e024419c400f800600244ea8016801300243c2800b0052) (ReplayFast.packedGroup 3 0x2002c4c940018052002c0018009000a1a541b18007004622443c281f30f760e24000897d1a6200341ab829f1b8d003600180070e5200149d3800f0fd6224434a80890019001e005800905d21afc014800b00120ba400880130af60d5c00180050d2a01bc3a5800f06c606147a08015000d004e007800302520012008c0090006001434a806f001e025c01280110f9603f42ee8339197601cc03a80cd0e0d0016014800b001e0d8c002828300120ba400180130e521e043c287eb06be001c3dd83210d3e0e24299800105ee25f42ed8ecd125644f41f88cdd0cfe4cfa009c00b00120ba435f80290016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  intro h44 h56 h58 h59 h76 h96 h100 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,Z3957,Z913,Z913⟩,Z1608,(R u44 Z2448 44)⟩,⟨⟨(R u71 Z301 71),Z3534,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z4040,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1901 u69 69),Z2649⟩,⟨⟨(R u76 Z554 76),Z3725,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1309,(R Z4104 u100 100),Z1309,Z1309⟩,Z2124,Z2796⟩,⟨⟨(R u71 Z720 71),Z3878,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2339,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z949,Z3973,Z949,Z949⟩,Z1693,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3579,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1124 7),Z4056,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨(R Z601 u5 5),Z3771,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1348 u59 59),Z4120,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2183,Z2833⟩,⟨⟨(R u76 Z778 76),Z3906,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1500,Z2367,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3424,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z987,(R Z3991 u100 100),Z987,Z987⟩,(R Z1743 u100 100),(R Z2563 u58 58)⟩,⟨⟨Z421,Z3616,Z421,Z421⟩,⟨Z1163,Z4072,Z1163,Z1163⟩,(R u71 Z1991 71),Z2713⟩,⟨⟨(R u6 Z641 6),Z3803,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1384,(R Z4136 u56 56),Z1384,Z1384⟩,(R u44 Z2237 44),Z2888⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3922,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1535,Z2390,(R u125 Z3241 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3498,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1051 u69 69),(R Z4007 u56 56),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1795 u100 100),Z2613⟩,⟨⟨Z474,Z3670,Z474,Z474⟩,⟨(R u57 Z1231 57),Z4088,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z2060 u100 100),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z677 70),Z3841,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u76 Z1421 76),Z4152,(R u76 Z1421 76),(R u76 Z1421 76)⟩,(R Z2301 u61 61),(R u57 Z2927 57)⟩,⟨⟨Z880,Z3938,Z880,Z880⟩,Z1555,Z2418,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3327,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z3961,Z924,Z924⟩,Z1612,Z2465⟩,⟨⟨(R u71 Z309 71),Z3548,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),(R Z4044 u56 56),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1909 6),Z2656⟩,⟨⟨(R u76 Z565 76),Z3737,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4108 u100 100),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u44 Z2132 44),Z2803⟩,⟨⟨(R u71 Z727 71),Z3882,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,Z2346,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3382,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z964,Z3977,Z964,Z964⟩,Z1705,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z370 1),Z3591,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1130 7),Z4060,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1958,(R Z2694 u100 100)⟩,⟨⟨Z612,Z3776,Z612,Z612⟩,⟨Z1365,Z4124,Z1365,Z1365⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2837⟩,⟨⟨(R u1 Z798 1),Z3910,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2372,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3443,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z999,Z3995,Z999,Z999⟩,Z1749,Z2579⟩,⟨⟨(R Z442 u12 12),Z3627,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R Z1186 u56 56),Z4076,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u71 Z1999 71),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3811,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1393,Z4140,Z1393,Z1393⟩,Z2277,Z2896⟩,⟨⟨Z854,Z3926,Z854,Z854⟩,Z1539,Z2398,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3506,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z4011,Z1057,Z1057⟩,(R u44 Z1807 44),(R Z2619 u59 59)⟩,⟨⟨(R Z496 u12 12),Z3689,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1237,(R Z4092 u96 96),Z1237,Z1237⟩,(R u57 Z2072 57),Z2781⟩,⟨⟨(R u7 Z688 7),Z3860,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1431,Z4156,Z1431,Z1431⟩,(R u125 Z2318 125),Z3070⟩,⟨⟨Z889,Z3945,Z889,Z889⟩,Z1578,Z2425,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z3965,Z931,Z931⟩,(R u1 Z1649 1),Z2477⟩,⟨⟨(R u71 Z313 71),Z3564,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4048,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1923 6),Z2663⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3746,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨Z1330,(R Z4112 u100 100),Z1330,Z1330⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2818⟩,⟨⟨Z735,Z3886,Z735,Z735⟩,Z1490,Z2356,Z3173⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3388,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z975,Z3983,Z975,Z975⟩,Z1716,Z2511⟩,⟨⟨(R u1 Z379 1),Z3598,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),(R Z4064 u96 96),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1971 7),(R Z2699 u100 100)⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,⟨(R Z1373 u123 123),(R Z4128 u56 56),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u44 Z2224 44),Z2841⟩,⟨⟨(R u1 Z806 1),(R Z3914 u96 96),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1525,Z2380,Z3220⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3470,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z3999,Z1004,Z1004⟩,Z1760,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u76 Z451 76),Z3635,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1202,Z4080,Z1202,Z1202⟩,(R u71 Z2004 71),Z2753⟩,⟨⟨(R u70 Z661 70),Z3824,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u76 Z1404 76),Z4144,(R u76 Z1404 76),(R u76 Z1404 76)⟩,Z2283,Z2903⟩,⟨⟨Z863,Z3930,Z863,Z863⟩,Z1544,Z2409,Z3267⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3512,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),Z4032,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1822,Z2630⟩,⟨⟨(R u76 Z506 76),Z3707,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1280,(R Z4096 u96 96),Z1280,Z1280⟩,(R u57 Z2080 57),Z2786⟩,⟨⟨(R u7 Z697 7),Z3864,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1451 u61 61),Z4160,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2330,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z897,Z3949,Z897,Z897⟩,(R Z1583 u96 96),Z2433,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z939,Z3969,Z939,Z939⟩,(R u65 Z1670 65),Z2485⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3572,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1116 7),Z4052,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1935 70),Z2677⟩,⟨⟨Z587,Z3757,Z587,Z587⟩,⟨(R Z1344 u59 59),Z4116,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2170,Z2823⟩,⟨⟨(R Z760 u12 12),Z3900,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1494,Z2360,(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z3987,Z982,Z982⟩,Z1727,Z2548⟩,⟨⟨(R u65 Z396 65),Z3611,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),Z4068,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1977 7),Z2704⟩,⟨⟨(R Z630 u69 69),Z3789,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1377,Z4132,Z1377,Z1377⟩,(R u44 Z2229 44),Z2850⟩,⟨⟨Z814,Z3918,Z814,Z814⟩,(R Z1530 u96 96),Z2384,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3483,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4003,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,Z2594⟩,⟨⟨(R u76 Z460 76),Z3656,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1223 57),Z4084,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z2034 u56 56),Z2761⟩,⟨⟨(R u70 Z670 70),Z3835,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u76 Z1411 76),Z4148,(R u76 Z1411 76),(R u76 Z1411 76)⟩,Z2294,Z2909⟩,⟨⟨Z873,Z3934,Z873,Z873⟩,Z1549,Z2413,Z3274⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3521,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1074 6),(R Z4036 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1874 u5 5),(R Z2643 u113 113)⟩,⟨⟨Z513,Z3716,Z513,Z513⟩,⟨(R Z1294 u58 58),(R Z4100 u96 96),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2117,Z2791⟩,⟨⟨(R u7 Z704 7),Z3874,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u125 Z1458 125),(R Z4164 u56 56),(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2334,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z903,(R Z3953 u96 96),Z903,Z903⟩,Z1589,Z2439,(R Z3314 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z3958,Z916,Z916⟩,Z1609,Z2459⟩,⟨⟨(R u71 Z302 71),Z3545,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),Z4041,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1902 u69 69),Z2650⟩,⟨⟨(R u76 Z555 76),Z3732,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1312,(R Z4105 u100 100),Z1312,Z1312⟩,Z2126,Z2797⟩,⟨⟨(R u71 Z721 71),Z3879,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,Z2341,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3376,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z3974,Z951,Z951⟩,Z1696,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3581,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1126 7),Z4057,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1949 70),Z2686⟩,⟨⟨(R Z602 u5 5),Z3773,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1353,Z4121,Z1353,Z1353⟩,(R Z2196 u59 59),Z2834⟩,⟨⟨(R Z789 u96 96),Z3907,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1502,Z2368,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3425,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z992,(R Z3992 u100 100),Z992,Z992⟩,Z1744,(R Z2565 u58 58)⟩,⟨⟨Z427,Z3619,Z427,Z427⟩,⟨Z1164,(R Z4073 u56 56),Z1164,Z1164⟩,(R u71 Z1993 71),Z2716⟩,⟨⟨(R u6 Z642 6),Z3805,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1386,Z4137,Z1386,Z1386⟩,(R u44 Z2240 44),Z2891⟩,⟨⟨Z845,Z3923,Z845,Z845⟩,Z1536,Z2392,Z3247⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3500,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1053 u69 69),(R Z4008 u56 56),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1796 u100 100),(R Z2615 u59 59)⟩,⟨⟨Z490,Z3675,Z490,Z490⟩,⟨(R u57 Z1232 57),Z4089,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z2063 u100 100),(R Z2777 u56 56)⟩,⟨⟨(R u70 Z679 70),Z3854,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1423 u96 96),Z4153,(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R Z2302 u61 61),(R u57 Z2928 57)⟩,⟨⟨Z882,Z3940,Z882,Z882⟩,Z1571,Z2419,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3328,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z3962,Z926,Z926⟩,Z1613,Z2469⟩,⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),Z4045,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1912 6),Z2657⟩,⟨⟨(R u76 Z574 76),Z3739,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z4109 u56 56) u100 100),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z2142 u58 58),Z2804⟩,⟨⟨(R u71 Z729 71),Z3883,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2348,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3384,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z3978,Z972,Z972⟩,Z1707,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z373 1),Z3593,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1139 71),Z4061,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1962 7),(R Z2696 u100 100)⟩,⟨⟨Z613,Z3778,Z613,Z613⟩,⟨(R (R Z1370 u89 89) u123 123),Z4125,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2838⟩,⟨⟨(R u1 Z800 1),Z3911,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,Z2374,Z3200⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3445,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1000,Z3996,Z1000,Z1000⟩,Z1752,Z2583⟩,⟨⟨(R Z443 u12 12),Z3629,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R Z1187 u56 56),(R Z4077 u96 96),(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u71 Z2000 71),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3816,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1399 u12 12),Z4141,(R Z1399 u12 12),(R Z1399 u12 12)⟩,Z2278,Z2897⟩,⟨⟨Z856,Z3927,Z856,Z856⟩,Z1540,Z2399,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3508,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),Z4012,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u44 Z1814 44),(R Z2620 u59 59)⟩,⟨⟨(R Z498 u12 12),Z3697,(R Z498 u12 12),(R Z498 u12 12)⟩,⟨Z1269,(R Z4093 u96 96),Z1269,Z1269⟩,(R u57 Z2074 57),Z2782⟩,⟨⟨(R u7 Z691 7),Z3861,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1434,Z4157,Z1434,Z1434⟩,(R u125 Z2322 125),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z892,Z3946,Z892,Z892⟩,Z1579,Z2427,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,Z3966,Z933,Z933⟩,(R u1 Z1655 1),(R Z2482 u108 108)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3566,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,Z4049,Z1105,Z1105⟩,(R u6 Z1924 6),Z2667⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3749,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨Z1333,Z4113,Z1333,Z1333⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2819⟩,⟨⟨Z739,Z3895,Z739,Z739⟩,Z1491,Z2357,Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3390,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z976,Z3984,Z976,Z976⟩,Z1717,Z2541⟩,⟨⟨(R u1 Z383 1),Z3599,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1148 71),(R Z4065 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1973 7),Z2700⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,⟨(R (R Z1374 u89 89) u123 123),Z4129,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u44 Z2225 44),Z2844⟩,⟨⟨(R u1 Z808 1),(R Z3915 u100 100),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1526,Z2381,Z3231⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3471,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z4000,Z1013,Z1013⟩,Z1763,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z454,Z3641,Z454,Z454⟩,⟨(R Z1210 u96 96),Z4081,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2005,Z2758⟩,⟨⟨(R u70 Z664 70),Z3825,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1405,Z4145,Z1405,Z1405⟩,Z2285,Z2906⟩,⟨⟨Z866,(R Z3931 u56 56),Z866,Z866⟩,Z1545,Z2410,Z3268⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3515,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),Z4033,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1860,Z2639⟩,⟨⟨(R u76 Z507 76),Z3708,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1291 u58 58),(R Z4097 u96 96),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u57 Z2081 57),Z2787⟩,⟨⟨(R u7 Z700 7),Z3866,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1452 u61 61),Z4161,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2331,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z898,Z3950,Z898,Z898⟩,(R Z1584 u96 96),Z2434,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,Z3970,Z942,Z942⟩,(R u65 Z1673 65),(R Z2486 u108 108)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3574,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1118 7),Z4053,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1938 70),Z2678⟩,⟨⟨Z590,Z3759,Z590,Z590⟩,⟨(R Z1345 u59 59),Z4117,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u44 Z2177 44),Z2824⟩,⟨⟨(R Z761 u12 12),Z3901,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1496,Z2361,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3417,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,Z3988,Z983,Z983⟩,Z1736,Z2554⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),Z4069,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1978 7),Z2706⟩,⟨⟨Z633,Z3791,Z633,Z633⟩,⟨Z1379,Z4133,Z1379,Z1379⟩,(R u44 Z2231 44),Z2856⟩,⟨⟨(R u65 Z821 65),Z3919,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1531 u96 96),Z2385,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3488,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4004,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,Z2598⟩,⟨⟨(R u76 Z463 76),Z3661,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1225 57),Z4085,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2045,Z2762⟩,⟨⟨(R u70 Z673 70),Z3837,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u76 Z1415 76),(R Z4149 u56 56),(R u76 Z1415 76),(R u76 Z1415 76)⟩,(R Z2297 u61 61),Z2910⟩,⟨⟨Z875,Z3935,Z875,Z875⟩,Z1550,Z2414,Z3276⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3522,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1875 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z516,Z3718,Z516,Z516⟩,⟨(R Z1295 u58 58),(R Z4101 u96 96),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u44 Z2118 44),Z2792⟩,⟨⟨(R u7 Z706 7),Z3875,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u125 Z1469 125),Z4165,(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2335,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z905,(R Z3954 u96 96),Z905,Z905⟩,Z1590,(R u44 Z2440 44),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z919,Z3959,Z919,Z919⟩,Z1610,Z2463⟩,⟨⟨(R u71 Z303 71),Z3546,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),Z4042,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1903 u69 69),Z2651⟩,⟨⟨(R u76 Z556 76),Z3733,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4106 u100 100),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u44 Z2128 44),Z2800⟩,⟨⟨(R u71 Z723 71),Z3880,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1483,Z2343,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨Z35,Z3378,Z35,Z35⟩,⟨Z952,Z3975,Z952,Z952⟩,Z1699,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3582,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),Z4058,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1950 70),Z2688⟩,⟨⟨Z607,Z3774,Z607,Z607⟩,⟨Z1354,Z4122,Z1354,Z1354⟩,Z2214,Z2835⟩,⟨⟨Z792,Z3908,Z792,Z792⟩,Z1505,Z2369,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3427,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z995,Z3993,Z995,Z995⟩,(R Z1745 u100 100),(R Z2566 u58 58)⟩,⟨⟨Z431,Z3620,Z431,Z431⟩,⟨Z1168,Z4074,Z1168,Z1168⟩,(R u71 Z1994 71),Z2719⟩,⟨⟨(R u6 Z644 6),Z3806,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1388,Z4138,Z1388,Z1388⟩,(R u44 (R Z2245 u12 12) 44),Z2892⟩,⟨⟨Z847,Z3924,Z847,Z847⟩,Z1537,Z2394,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3501,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1054 u69 69),Z4009,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u44 Z1801 44),(R Z2616 u59 59)⟩,⟨⟨Z493,Z3680,Z493,Z493⟩,⟨(R u57 Z1234 57),(R (R Z4090 u96 96) u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u57 Z2067 57),(R Z2779 u56 56)⟩,⟨⟨Z682,Z3858,Z682,Z682⟩,⟨Z1428,(R Z4154 u56 56),Z1428,Z1428⟩,(R u125 Z2305 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z884,Z3941,Z884,Z884⟩,Z1572,Z2420,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3331,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,Z3963,Z928,Z928⟩,(R u1 Z1644 1),Z2471⟩,⟨⟨(R u71 Z311 71),Z3559,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4046,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1914 6),Z2661⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3741,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨(R Z1321 u122 122),(R Z4110 u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2161,Z2806⟩,⟨⟨(R u71 Z730 71),Z3884,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2351,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3385,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z3981,Z973,Z973⟩,Z1710,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z376 1),Z3595,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1142 71),Z4062,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1967 7),(R Z2697 u100 100)⟩,⟨⟨Z618,Z3780,Z618,Z618⟩,⟨(R (R Z1371 u89 89) u123 123),Z4126,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R (R Z2221 u108 108) u123 123),Z2839⟩,⟨⟨(R u1 Z802 1),Z3912,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,Z2377,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3446,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z3997,Z1002,Z1002⟩,Z1754,Z2586⟩,⟨⟨(R u76 Z448 76),Z3632,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1193,(R Z4078 u100 100),Z1193,Z1193⟩,(R u71 Z2002 71),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3817,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1400 u12 12),Z4142,(R Z1400 u12 12),(R Z1400 u12 12)⟩,Z2280,Z2899⟩,⟨⟨Z858,Z3928,Z858,Z858⟩,Z1541,Z2401,Z3264⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3509,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z4013,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u44 Z1816 44),Z2626⟩,⟨⟨(R u76 Z503 76),Z3701,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1274,(R Z4094 u96 96),Z1274,Z1274⟩,(R u57 Z2076 57),Z2783⟩,⟨⟨(R u7 Z694 7),Z3862,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1436,(R Z4158 u56 56),Z1436,Z1436⟩,(R Z2324 u105 105),Z3096⟩,⟨⟨Z894,Z3947,Z894,Z894⟩,(R Z1581 u96 96),Z2430,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z3967,Z935,Z935⟩,(R u1 Z1659 1),(R Z2483 u108 108)⟩,⟨⟨Z315,Z3568,Z315,Z315⟩,⟨Z1110,(R Z4050 u96 96),Z1110,Z1110⟩,(R u6 Z1925 6),Z2674⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3754,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨Z1336,Z4114,Z1336,Z1336⟩,(R (R Z2168 u105 105) u122 122),Z2820⟩,⟨⟨Z749,Z3896,Z749,Z749⟩,Z1492,Z2358,(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3412,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z977,Z3985,Z977,Z977⟩,Z1724,Z2542⟩,⟨⟨(R u1 Z385 1),Z3602,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1150 71),Z4066,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1974 7),Z2701⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4130,Z1375,Z1375⟩,(R u44 Z2226 44),Z2845⟩,⟨⟨(R u1 Z809 1),(R Z3916 u100 100),(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1528 u96 96),Z2382,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3472,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z4001,Z1019,Z1019⟩,Z1769,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z457,Z3644,Z457,Z457⟩,⟨(R Z1214 u96 96),Z4082,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z2011,Z2759⟩,⟨⟨(R u70 Z667 70),Z3830,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u76 Z1409 76),Z4146,(R u76 Z1409 76),(R u76 Z1409 76)⟩,Z2287,Z2907⟩,⟨⟨Z868,(R Z3932 u56 56),Z868,Z868⟩,Z1546,Z2411,Z3270⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3517,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1071 6),Z4034,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1866,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u76 Z510 76),Z3710,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1292 u58 58),(R (R Z4098 u56 56) u96 96),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u57 Z2083 57),Z2788⟩,⟨⟨(R u7 Z701 7),Z3868,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1453 u61 61),(R Z4162 u56 56),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2332,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z900,Z3951,Z900,Z900⟩,(R Z1585 u96 96),Z2435,(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,(R Z3971 u56 56),Z945,Z945⟩,(R u65 Z1679 65),(R Z2487 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3575,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1120 7),Z4054,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1940 70),Z2680⟩,⟨⟨Z596,Z3762,Z596,Z596⟩,⟨(R Z1346 u59 59),Z4118,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u44 Z2179 44),(R Z2829 u56 56)⟩,⟨⟨Z769,Z3902,Z769,Z769⟩,Z1497,Z2362,(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3418,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,(R Z3989 u96 96),Z984,Z984⟩,(R Z1741 u100 100),Z2560⟩,⟨⟨(R u65 Z405 65),Z3614,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4070,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1979,Z2707⟩,⟨⟨(R u6 Z635 6),Z3792,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1380,Z4134,Z1380,Z1380⟩,(R u44 Z2234 44),Z2858⟩,⟨⟨(R u65 Z824 65),Z3920,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1533 u96 96),Z2386,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3491,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4005,Z1035,Z1035⟩,Z1789,Z2601⟩,⟨⟨Z466,Z3663,Z466,Z466⟩,⟨(R u57 Z1226 57),(R Z4086 u56 56),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2051,Z2770⟩,⟨⟨(R u70 Z674 70),Z3839,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1416,Z4150,Z1416,Z1416⟩,(R Z2299 u61 61),Z2911⟩,⟨⟨Z876,Z3936,Z876,Z876⟩,Z1552,Z2415,Z3277⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3524,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1876 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z519,Z3719,Z519,Z519⟩,⟨Z1306,(R Z4102 u100 100),Z1306,Z1306⟩,(R u44 Z2121 44),Z2793⟩,⟨⟨(R u71 Z714 71),Z3876,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u125 Z1470 125),Z4166,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2336,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z907,(R Z3955 u100 100),Z907,Z907⟩,Z1594,(R u44 Z2442 44),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3325,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z921,Z3960,Z921,Z921⟩,Z1611,Z2464⟩,⟨⟨(R u71 Z308 71),Z3547,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4043,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1905,Z2655⟩,⟨⟨(R u76 Z559 76),Z3735,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4107 u100 100),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u44 Z2130 44),Z2801⟩,⟨⟨(R u71 Z726 71),Z3881,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1484,Z2345,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3380,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z953,Z3976,Z953,Z953⟩,Z1701,(R u57 Z2499 57)⟩,⟨⟨Z368,Z3589,Z368,Z368⟩,⟨(R u7 Z1129 7),(R Z4059 u56 56),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1951 70),Z2691⟩,⟨⟨Z610,Z3775,Z610,Z610⟩,⟨Z1356,Z4123,Z1356,Z1356⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2836⟩,⟨⟨(R u1 Z795 1),Z3909,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2371,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3441,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z3994,Z998,Z998⟩,Z1746,(R Z2567 u58 58)⟩,⟨⟨Z440,Z3623,Z440,Z440⟩,⟨Z1174,Z4075,Z1174,Z1174⟩,(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3810,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z4139,Z1390,Z1390⟩,Z2276,Z2893⟩,⟨⟨Z849,Z3925,Z849,Z849⟩,Z1538,Z2396,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3505,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1056 u69 69),Z4010,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1803,(R Z2618 u59 59)⟩,⟨⟨(R Z495 u12 12),Z3686,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u57 Z1235 57),(R Z4091 u96 96),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u57 Z2070 57),Z2780⟩,⟨⟨Z686,Z3859,Z686,Z686⟩,⟨Z1430,Z4155,Z1430,Z1430⟩,(R u125 Z2312 125),Z3052⟩,⟨⟨Z886,Z3942,Z886,Z886⟩,Z1573,Z2421,Z3295⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3333,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z3964,Z929,Z929⟩,(R u1 Z1647 1),Z2475⟩,⟨⟨(R u71 Z312 71),Z3563,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4047,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1915 6),Z2662⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3742,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨Z1322,(R Z4111 u100 100),Z1322,Z1322⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2817⟩,⟨⟨(R u71 Z732 71),Z3885,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2355,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3386,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z974,Z3982,Z974,Z974⟩,Z1715,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z377 1),Z3596,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1144 71),Z4063,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1968 7),(R Z2698 u100 100)⟩,⟨⟨Z619,Z3782,Z619,Z619⟩,⟨(R (R Z1372 u89 89) u123 123),Z4127,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R (R Z2222 u105 105) u123 123),Z2840⟩,⟨⟨(R u1 Z804 1),(R Z3913 u96 96),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2379,Z3211⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3469,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z3998,Z1003,Z1003⟩,Z1758,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u76 Z450 76),Z3633,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1196,Z4079,Z1196,Z1196⟩,(R u71 Z2003 71),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1403,(R Z4143 u56 56),Z1403,Z1403⟩,Z2281,Z2902⟩,⟨⟨Z860,Z3929,Z860,Z860⟩,Z1543,Z2404,Z3265⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3510,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1065 6),Z4014,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u44 Z1819 44),Z2627⟩,⟨⟨(R u76 Z504 76),Z3703,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1277,(R Z4095 u96 96),Z1277,Z1277⟩,(R u57 Z2078 57),Z2784⟩,⟨⟨(R u7 Z695 7),Z3863,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1450 u61 61),Z4159,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2329,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z895,Z3948,Z895,Z895⟩,(R Z1582 u96 96),Z2432,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,Z3968,Z937,Z937⟩,Z1661,(R Z2484 u108 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3570,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1113 7),(R Z4051 u100 100),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1926,Z2675⟩,⟨⟨Z580,Z3756,Z580,Z580⟩,⟨Z1343,Z4115,Z1343,Z1343⟩,(R (R Z2169 u108 108) u122 122),Z2821⟩,⟨⟨Z755,Z3897,Z755,Z755⟩,Z1493,Z2359,(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨Z88,Z3413,Z88,Z88⟩,⟨Z978,Z3986,Z978,Z978⟩,Z1725,Z2545⟩,⟨⟨(R u1 Z386 1),Z3610,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1152 71),Z4067,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1976 7),Z2703⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1376,Z4131,Z1376,Z1376⟩,(R u44 Z2228 44),Z2849⟩,⟨⟨(R u1 Z811 1),Z3917,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1529 u96 96),Z2383,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3477,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4002,Z1022,Z1022⟩,Z1770,(R Z2593 u122 122)⟩,⟨⟨(R u76 Z459 76),Z3645,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1220 57),Z4083,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2013,Z2760⟩,⟨⟨(R u70 Z668 70),Z3833,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1410,Z4147,Z1410,Z1410⟩,Z2289,Z2908⟩,⟨⟨Z870,Z3933,Z870,Z870⟩,Z1547,Z2412,Z3271⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3519,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1073 6),(R Z4035 u96 96),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1869,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z512,Z3713,Z512,Z512⟩,⟨(R Z1293 u58 58),(R Z4099 u96 96),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2086,Z2790⟩,⟨⟨(R u7 Z703 7),Z3873,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1454 u61 61),(R Z4163 u56 56),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2333,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z902,Z3952,Z902,Z902⟩,Z1586,(R u44 Z2436 44),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,(R Z3972 u56 56),Z947,Z947⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3577,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1122 7),Z4055,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,⟨(R Z1347 u59 59),(R Z4119 u56 56),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2181,(R Z2830 u56 56)⟩,⟨⟨(R u76 Z772 76),Z3905,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1499,Z2366,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z3990 u96 96),Z986,Z986⟩,(R Z1742 u100 100),(R Z2562 u58 58)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3615,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1158,Z4071,Z1158,Z1158⟩,(R u71 Z1988 71),Z2710⟩,⟨⟨(R u6 Z638 6),Z3801,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1382,Z4135,Z1382,Z1382⟩,(R u44 Z2235 44),Z2887⟩,⟨⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2388,(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3495,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,Z4006,Z1043,Z1043⟩,(R Z1794 u100 100),Z2607⟩,⟨⟨Z472,Z3668,Z472,Z472⟩,⟨(R u57 Z1229 57),Z4087,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z2059 u100 100),Z2771⟩,⟨⟨(R u70 Z676 70),Z3840,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u76 Z1417 76),Z4151,(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R Z2300 u61 61),(R u57 Z2926 57)⟩,⟨⟨Z878,Z3937,Z878,Z878⟩,Z1553,Z2416,Z3280⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3531,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1079,Z4039,Z1079,Z1079⟩,(R Z1900 u69 69),Z2647⟩,⟨⟨Z526,Z3722,Z526,Z526⟩,⟨Z1307,(R Z4103 u100 100),Z1307,Z1307⟩,Z2122,Z2794⟩,⟨⟨(R u71 Z717 71),Z3877,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1475 u89 89),Z4167,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2337,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z911,(R Z3956 u100 100),Z911,Z911⟩,Z1601,(R u44 Z2446 44),Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
