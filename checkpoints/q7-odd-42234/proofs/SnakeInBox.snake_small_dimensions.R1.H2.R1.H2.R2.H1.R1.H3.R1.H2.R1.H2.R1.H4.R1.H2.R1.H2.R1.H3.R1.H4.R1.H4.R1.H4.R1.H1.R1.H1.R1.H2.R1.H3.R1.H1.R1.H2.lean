import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2479041 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 7986667575) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875298467) (lf 126454038577176) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401632412) (lf 16980353181)) (node (node (lf 1204243) (lf 4722938507100450308190) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 128656283091016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602264933595545760) (lf 3984965149814424109092)) (node (node (lf 50031738724379) (lf 3277089) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 128107132035209) (lf 128108608430249)) (node (node (lf 12953329823) (lf 12080701492) (lf 12953329823) (lf 12953329823)) (lf 136902151184553) (lf 6107586627) (lf 69826438324327))) (node (node (node (lf 73735) (lf 140754200363192) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 138549740404776) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705567) (lf 17114587343)) (node (node (lf 99516339626131) (lf 1153061709118554334) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 139652607492186) (lf 16040452263) (lf 16040452263)) (lf 125907571876035) (lf 1892455)) (node (node (lf 981886983952629915) (lf 3178833) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107859607) (lf 981897982156300482) (lf 130307900334251)) (node (node (lf 12013854883) (lf 15436144742) (lf 12013854883) (lf 12013854883)) (lf 103916399648939) (lf 4353854988144777674774) (lf 1144045712696787118))) (node (node (node (lf 368657) (lf 16980599019) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 109963377180726) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866543) (lf 17248788689)) (node (node (lf 100615985504407) (lf 141304359002361) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 113812943986883) (lf 131407143297191)) (node (node (lf 12684894365) (lf 11275378728) (lf 12684894365) (lf 12684894365)) (lf 66524816023607) (lf 15906480325) (lf 7315742797)) (node (node (lf 125905424130211) (lf 12215001142) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504365) (lf 4501428942933745877018) (lf 958563))) (node (node (node (lf 1695889) (lf 4722929496601989447740) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (lf 106115691421857) (lf 6913024035)) (node (node (lf 3246879176145877778440) (lf 3293443) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 6863008549520194945170) (lf 44535120453701) (lf 57731273269289)) (node (node (lf 14966595743) (lf 15436128358) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 14966972615) (lf 1135037413930598604)) (node (node (lf 30239724216359) (lf 15704662122) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472891) (lf 1567303803656044572) (lf 16779067570)))) (node (node (node (node (lf 1335443) (lf 70926621139001) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 139648178307096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356244535) (lf 69825364451407)) (node (node (lf 10403094675) (lf 4722938504900890050622) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 119861129461846) (lf 4228243499) (lf 4228243499)) (lf 1597507) (lf 128108474425541)) (node (node (lf 87421711769747) (lf 3227943) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 1044949476249747592) (lf 136904835670185)) (node (node (lf 12953329817) (lf 12483354682) (lf 12953329817) (lf 12953329817)) (lf 9150449853405433594024) (lf 14765555860) (lf 69826438291503))) (node (node (node (lf 1122439) (lf 2056315) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 105565196386356) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405495) (lf 122610245099679)) (node (node (lf 10537345173) (lf 1148555359906676926) (lf 10537345173) (lf 10537345173)) (node (lf 4362477615) (lf 138553766936676) (lf 4362477615) (lf 4362477615)) (lf 13758963909) (lf 4353927054535982596134)) (node (node (lf 4093878299) (lf 3318163) (lf 4093878299) (lf 4093878299)) (lf 855785096552530086) (lf 5436448837) (lf 131407411962027)) (node (node (lf 8338730055520019054755) (lf 16644104312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276699) (lf 14899929238) (lf 7449976881))) (node (node (node (lf 1417361) (lf 17114816731) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 126456051843126) (lf 129204361732267) (lf 129204361732267)) (lf 7084410014100092207262) (lf 122060556337312)) (node (node (lf 118208171532435) (lf 141304358969537) (lf 118208171532435) (lf 118208171532435)) (lf 3959873587) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 12214902838) (lf 14832607389) (lf 14832607389)) (lf 35737953542185) (lf 5436465223) (lf 68726792478765)) (node (node (lf 99517413531813) (lf 12886089792) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860061) (lf 121510733373595) (lf 974947))) (node (node (node (lf 1433759) (lf 139105067180253) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 117660629778496) (lf 4094009381) (lf 4094009381)) (lf 141300197744801) (lf 15772459235)) (node (node (lf 101715094462613) (lf 3195149) (lf 101715094462613) (lf 101715094462613)) (lf 4279914871868140961828) (lf 3837319124235667931144) (lf 66527500738633)) (node (node (lf 12819095703) (lf 16644087928) (lf 12819095703) (lf 12819095703)) (lf 106115288719513) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 56628540203047) (lf 16912621692) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021037) (lf 14832853149) (lf 8389566565)))) (node (node (node (node (lf 1089541) (lf 4722911483303528562776) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 105564391079976) (lf 26940786663461) (lf 26940786663461)) (lf 35738356211759) (lf 12913148743045081579550)) (node (node (lf 12013756563) (lf 141304358985919) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 136353804124246) (lf 11879702699) (lf 11879702699)) (lf 13624729795) (lf 130307766132901)) (node (node (lf 120407060603027) (lf 3309867) (lf 120407060603027) (lf 120407060603027)) (lf 4353710855362368126998) (lf 129206509478091) (lf 1117020816129196200)) (node (node (lf 2886000675) (lf 13422878792) (lf 2886000675) (lf 2886000675)) (lf 9150449853405299277976) (lf 14765555860) (lf 131407411994799))) (node (node (node (lf 1122313) (lf 8389615675) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 125356405981236) (lf 128105521225897) (lf 128105521225897)) (lf 106115691372719) (lf 140202699579551)) (node (node (lf 1237015) (lf 70927023841345) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 138553901154406) (lf 97318524526761) (lf 97318524526761)) (lf 8412634141899923931268) (lf 131407277777123)) (node (node (lf 4093878293) (lf 3252619) (lf 4093878293) (lf 4093878293)) (lf 855784546461073558) (lf 14027432139) (lf 9224444023324234498218)) (node (node (lf 55528894275619) (lf 17046757502) (lf 55528894275619) (lf 55528894275619)) (lf 9224227824150620029098) (lf 66526426882121) (lf 576521232691560528))) (node (node (node (lf 1679533) (lf 16846119099) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 139650191573046) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588483047582) (lf 140752254009504)) (node (node (lf 7895918115861830975622) (lf 17249050817) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550840499) (lf 127008023044291) (lf 66527500755045)) (node (node (lf 4228128799) (lf 12885991488) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 7449862223) (lf 68726792429613)) (node (node (lf 6641602578041397330052) (lf 14362484822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311917) (lf 999920078253801626) (lf 1007667))) (node (node (node (lf 139273) (lf 139104127525053) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 128655746220096) (lf 12684992683) (lf 12684992683)) (lf 141300197728433) (lf 15504007363)) (node (node (lf 101715631349897) (lf 3162383) (lf 101715631349897) (lf 101715631349897)) (lf 101716973740197) (lf 128106595147973) (lf 8121032745)) (node (node (lf 1318945) (lf 17046741118) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 114912858317001) (lf 8523735147)) (node (node (lf 96218610196643) (lf 98966247473176) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472885) (lf 139103053766861) (lf 8121147495)))) (node (node (node (node (lf 1122437) (lf 4722911483302723125304) (lf 1122437) (lf 1122437)) (node (lf 3837174995301750325256) (lf 125355600674856) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 69823350956063) (lf 14967070879)) (node (node (lf 29139004497941) (lf 140204578824415) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 126458467762266) (lf 11745452199) (lf 11745452199)) (lf 55530236715075) (lf 1062977070778040484)) (node (node (lf 120409073901723) (lf 3178809) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091763) (lf 120410416439491) (lf 138004750246123)) (node (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 4501275802401721630746) (lf 52232775721031) (lf 140203773452463))) (node (node (node (lf 6198790635083801870468) (lf 8255266907) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 138550545711156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117023) (lf 14967087265)) (node (node (lf 47832447049751) (lf 8658067577) (lf 47832447049751) (lf 47832447049751)) (node (lf 797232803100295312) (lf 139653681234026) (lf 797232803100295312) (lf 797232803100295312)) (lf 56630151028807) (lf 131407277777063)) (node (node (lf 10537361557) (lf 1089553) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 14027432133) (lf 9224444022773874507946)) (node (node (lf 88253503491431971867082756) (lf 11275477032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9224227823600260169882) (lf 1549304248486395928) (lf 576521232422928432))) (node (node (node (lf 647185) (lf 4722929499901061333052) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 119859250413626) (lf 837765199746654370) (lf 837765199746654370)) (lf 4722659250934311747616) (lf 6778806339)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 8486466154191170060422) (lf 7047274569)) (node (node (lf 3468267126628559306774) (lf 14630821978) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524816023577) (lf 16040730831) (lf 139104127639757)) (node (node (lf 8412526040113757855876) (lf 15302008932) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 95507501207548606221221916) (lf 1126021967331803290) (lf 4501537042519412064306))) (node (node (node (lf 1187977) (lf 1139548160517701820) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 117661166649416) (lf 15906250925) (lf 15906250925)) (lf 141300197695649) (lf 8634112179769926238370)) (node (node (lf 828746454143238280) (lf 3293455) (lf 828746454143238280) (lf 828746454143238280)) (lf 103916265447589) (lf 128106595147913) (lf 128108608659657)) (node (node (lf 10625612834976808796176) (lf 10201653272) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 101716973658265) (lf 941365585509941392) (lf 7449927759)) (node (node (lf 127005338443943) (lf 109961363914776) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 1810589) (lf 8523800663))))) (node (node (node (node (node (lf 1204359) (lf 2039929) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 128653061865496) (lf 127005875364007) (lf 127005875364007)) (lf 9298010295745849426076) (lf 1826911)) (node (node (lf 1543675923) (lf 4722938507100450308158) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 9445602264933595480224) (lf 4280113054993776934948)) (node (node (lf 50031738740763) (lf 3178789) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 1044949476249747652) (lf 136904835899593)) (node (node (lf 106113677893785) (lf 12214255623) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184537) (lf 6107586579) (lf 69826438324303))) (node (node (node (lf 188423) (lf 17181909176) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672815) (lf 17114587295)) (node (node (lf 10537312403) (lf 1153061709118554302) (lf 10537312403) (lf 10537312403)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (lf 13758931139) (lf 61029808365607)) (node (node (lf 981886983818403986) (lf 3342673) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642841239) (lf 1053955576194228418) (lf 138004616011947)) (node (node (lf 15235080355) (lf 15704342535) (lf 15235080355) (lf 15235080355)) (lf 103916399648923) (lf 4353854987594686316566) (lf 1144045712428351662))) (node (node (node (lf 630801) (lf 16980599003) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 117659958689846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866527) (lf 14832771233)) (node (node (lf 118208171548823) (lf 17249067261) (lf 118208171548823) (lf 118208171548823)) (lf 3691421747) (lf 118210990497987) (lf 1071984270166999238)) (node (node (lf 14832378013) (lf 12080021509) (lf 14832378013) (lf 14832378013)) (lf 31339772715033) (lf 15906611405) (lf 68726792478821)) (node (node (lf 99517413499043) (lf 12482723857) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504349) (lf 122610379350219) (lf 958547))) (node (node (node (lf 1302663) (lf 141304224768237) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 138550948364346) (lf 3288703013) (lf 3288703013)) (lf 141300197744829) (lf 7181459523)) (node (node (lf 3246879176145877762056) (lf 3350935) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 1482805) (lf 48933703852103) (lf 8121032805)) (node (node (lf 10671579287) (lf 15704342533) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 16040714439) (lf 1135037413930598572)) (node (node (lf 56628003282983) (lf 16643981329) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665325) (lf 1810651) (lf 8389599349)))) (node (node (node (node (lf 1597587) (lf 70926621122649) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 98967321215016) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356244527) (lf 69825364451359)) (node (node (lf 12013707411) (lf 4686022498755334094910) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 13356277955) (lf 128108474425509)) (node (node (lf 102815008792731) (lf 3309863) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 1044949476249731208) (lf 1117020816129425608)) (node (node (lf 7084274890716363292816) (lf 12885426183) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9150449853405433594008) (lf 1802388) (lf 110621361574202983892762670))) (node (node (node (lf 1237127) (lf 8523849851) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405487) (lf 140202699612367)) (node (node (lf 12147957909) (lf 2105473) (lf 12147957909) (lf 12147957909)) (node (lf 4362477613) (lf 139653278580836) (lf 4362477613) (lf 4362477613)) (lf 125907840344261) (lf 4353900032388126785574)) (node (node (lf 6241361947) (lf 3342687) (lf 6241361947) (lf 6241361947)) (lf 855785096552530070) (lf 6241787981) (lf 131407411765419)) (node (node (lf 1351717) (lf 16912449543) (lf 1351717) (lf 1351717)) (lf 105015911211163) (lf 14430027926) (lf 8657952817))) (node (node (node (lf 1679505) (lf 17114816699) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 128655075131446) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751548590) (lf 140752388325536)) (node (node (lf 118209782145171) (lf 17249067201) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 127008023060679) (lf 1071983720075411622)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542169) (lf 6376005711) (lf 8389501029)) (node (node (lf 125905692598437) (lf 13422362641) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977645) (lf 138003676356811) (lf 974899))) (node (node (node (lf 1695903) (lf 141304224653533) (lf 1695903) (lf 1695903)) (node (lf 3984766962290204688420) (lf 119859653066816) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 106115557171361) (lf 15369789635)) (node (node (lf 101715631349911) (lf 3244301) (lf 101715631349911) (lf 101715631349911)) (lf 4279914871868140961812) (lf 3837319128084159971336) (lf 66527500738601)) (node (node (lf 14966579351) (lf 16912449541) (lf 14966579351) (lf 14966579351)) (lf 136902151184567) (lf 5436465225) (lf 1135037413527748780)) (node (node (lf 88858040197222780681601030) (lf 17046683665) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100906021021) (lf 14832853197) (lf 8389566517)))) (node (node (node (node (lf 73733) (lf 4722911483303528562744) (lf 73733) (lf 73733)) (node (lf 3837174995301750325284) (lf 109962437656616) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356211743) (lf 14967070935)) (node (node (lf 801725406134829203) (lf 141304358887647) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879702695) (lf 138552827412566) (lf 11879702695) (lf 11879702695)) (lf 15235342531) (lf 128108474179749)) (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (lf 4353683833214512447510) (lf 120410282221763) (lf 1117020815994978472)) (node (node (lf 3422871587) (lf 14362001415) (lf 3422871587) (lf 3422871587)) (lf 1531963) (lf 1761367) (lf 140203773485263))) (node (node (node (lf 40134926082057) (lf 8523833451) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 126455917625396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372703) (lf 9371950412022486253726)) (node (node (lf 47830836387863) (lf 8658083961) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783085) (lf 139653412798566) (lf 106114751783085) (lf 106114751783085)) (lf 1630279) (lf 128108608643271)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 13758980293) (lf 8781713157805590528170)) (node (node (lf 29140078370853) (lf 10200743953) (lf 29140078370853) (lf 29140078370853)) (lf 9224227824150620029082) (lf 48934106505241) (lf 576521232691560496))) (node (node (node (lf 918828892453732484) (lf 9372081034554964132026) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 105565599039546) (lf 129204361715875) (lf 129204361715875)) (lf 9371806279240076607646) (lf 1859683)) (node (node (lf 7896026202252887867526) (lf 17249018049) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12148170915) (lf 127008023109831) (lf 57731273498697)) (node (node (lf 2080595991) (lf 13422862408) (lf 2080595991) (lf 2080595991)) (lf 66524279119897) (lf 14027448523) (lf 139104127639781)) (node (node (lf 8412490009117514285188) (lf 14630469649) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723839311901) (lf 1126021967399051418) (lf 811091))) (node (node (node (lf 270353) (lf 1153060609606910172) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 136352327729216) (lf 15906218155) (lf 15906218155)) (lf 141300197728417) (lf 15504007331)) (node (node (lf 6789122479188201341064) (lf 3211535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973740181) (lf 110514274869385) (lf 7047028777)) (node (node (lf 35736342749209) (lf 1105937) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 14027448525) (lf 7449960527)) (node (node (lf 100616656707747) (lf 100065759117336) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472877) (lf 139103053766813) (lf 8121147479)))) (node (node (node (node (lf 1220741) (lf 4722911482203211497528) (lf 1220741) (lf 1220741)) (node (lf 3837174995301750308872) (lf 126455112319016) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 34638576148511) (lf 14967038159)) (node (node (lf 86321931657363) (lf 140204578824383) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 128657491050586) (lf 12819226795) (lf 12819226795)) (lf 55530505183301) (lf 1044961022799544484)) (node (node (lf 120409073868947) (lf 3277117) (lf 120409073868947) (lf 120409073868947)) (lf 101717107957927) (lf 129206509461699) (lf 131407546245323)) (node (node (lf 12013838499) (lf 15301640199) (lf 12013838499) (lf 12013838499)) (lf 4501284809600976371738) (lf 4353854988144777773126) (lf 1144045712696983758))) (node (node (node (lf 7379382255801213173892) (lf 8255266875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 139650057355316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309487) (lf 17248805073)) (node (node (lf 87421443301523) (lf 70926889590849) (lf 87421443301523) (lf 87421443301523)) (node (lf 864788446912544912) (lf 138555109113976) (lf 864788446912544912) (lf 864788446912544912)) (lf 56630687899719) (lf 128108608413863)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 66524279136309) (lf 14832771277) (lf 1941613)) (node (node (lf 88255274378863047984037892) (lf 12080021521) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1548349) (lf 1794139) (lf 576520132911300656))) (node (node (node (lf 9961593105864873607174) (lf 4722929499901061201980) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 125356808634426) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4722659250934043246624) (lf 6778806307)) (node (node (lf 18143619768341) (lf 3195139) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 8486466157489772093574) (lf 7047274537)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 13893198023) (lf 139104127639725)) (node (node (lf 1368103) (lf 15435874321) (lf 1368103) (lf 1368103)) (lf 106115557187765) (lf 1810525) (lf 2056419))) (node (node (node (lf 1319057) (lf 1153060608667254972) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 119860189937736) (lf 12684992677) (lf 12684992677)) (lf 141300197630113) (lf 1876069)) (node (node (lf 828750302635278472) (lf 3326223) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916265447573) (lf 128107132035269) (lf 128108608659625)) (node (node (lf 106113677910173) (lf 11274616839) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280873) (lf 6107619411) (lf 7449927727)) (node (node (lf 127005875314855) (lf 117657945423896) (lf 127005875314855) (lf 127005875314855)) (lf 7084401006900703232156) (lf 16980353229) (lf 8523800631))))) (node (node (node (node (node (lf 1335431) (lf 70926621139049) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 136349643374616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808193998979228) (lf 69825364451415)) (node (node (lf 1812127763) (lf 4722938507100450177086) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 138551887888456) (lf 3288719399) (lf 3288719399)) (lf 9445602264933327044768) (lf 4280131071041755185188)) (node (node (lf 50031738707987) (lf 3227941) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 936859236700815496) (lf 136904835899561)) (node (node (lf 10805813401) (lf 12214919222) (lf 10805813401) (lf 10805813401)) (lf 136901614182553) (lf 14832672917) (lf 69826438324271))) (node (node (node (lf 319495) (lf 16712007864) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 100067638165556) (lf 101716705222823) (lf 101716705222823)) (lf 69823216672799) (lf 122610245099727)) (node (node (lf 12147925139) (lf 1153061709118423230) (lf 12147925139) (lf 12147925139)) (node (lf 8781505959783715651750) (lf 128658162139236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840311491) (lf 56631493189671)) (node (node (lf 981886983952621714) (lf 3227993) (lf 981886983952621714) (lf 981886983952621714)) (lf 100617327796375) (lf 1053962173398221003) (lf 130307900137643)) (node (node (lf 12013887651) (lf 15704580202) (lf 12013887651) (lf 12013887651)) (lf 103916399583387) (lf 122609976533143) (lf 7449976937))) (node (node (node (lf 9887797121271134814212) (lf 16980598971) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218878664867) (lf 119858981978166) (lf 96218878664867) (lf 96218878664867)) (lf 140200551833775) (lf 17248788641)) (node (node (lf 118209782161559) (lf 141304359002305) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 127007083520195) (lf 1071984270166999206)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 66524279136297) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 125905692565667) (lf 12483436602) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860085) (lf 138003676373211) (lf 958515))) (node (node (node (lf 1433735) (lf 141304224768221) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 139650460008506) (lf 4094042157) (lf 4094042157)) (lf 106115691389089) (lf 7181459491)) (node (node (lf 88520954929301) (lf 3178761) (lf 88520954929301) (lf 88520954929301)) (lf 31339638579237) (lf 48933703852101) (lf 7047258185)) (node (node (lf 12819095707) (lf 15704563818) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 16040845519) (lf 1067481769849749676)) (node (node (lf 56628540153895) (lf 16644186232) (lf 56628540153895) (lf 56628540153895)) (lf 103916399665309) (lf 14832853197) (lf 8121131109)))) (node (node (node (node (lf 1597603) (lf 66528306077753) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 100066832859176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356244511) (lf 69825364418639)) (node (node (lf 10403111059) (lf 141304358985967) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 13624713411) (lf 130307497681093)) (node (node (lf 120407194837147) (lf 3162411) (lf 120407194837147) (lf 120407194837147)) (lf 34638441930791) (lf 113813212455107) (lf 1117020816129425576)) (node (node (lf 1335331) (lf 12886007872) (lf 1335331) (lf 1335331)) (lf 9150418326558640242840) (lf 1605780) (lf 140203773485287))) (node (node (node (lf 1368199) (lf 8389615723) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 117659824472116) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405471) (lf 140202699612319)) (node (node (lf 12147990677) (lf 70927023841401) (lf 12147990677) (lf 12147990677)) (node (lf 4362477609) (lf 128658296356966) (lf 4362477609) (lf 4362477609)) (lf 15369576645) (lf 4353927054535982366758)) (node (node (lf 2214830101) (lf 3285391) (lf 2214830101) (lf 2214830101)) (lf 828762948696850582) (lf 6241755205) (lf 129207851638955)) (node (node (lf 24741763391523) (lf 16912539772) (lf 24741763391523) (lf 24741763391523)) (lf 102816351084699) (lf 122060220711062) (lf 8657936433))) (node (node (node (lf 1417373) (lf 16846250203) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 136351656640566) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548574) (lf 1153043565163184288)) (node (node (lf 118209782210711) (lf 17249050873) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 118211393151171) (lf 1908841)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 66524816023605) (lf 7449747535) (lf 8389501005)) (node (node (lf 125906229469349) (lf 13422960712) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977629) (lf 122610245001371) (lf 1007715))) (node (node (node (lf 1695919) (lf 141304224653501) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 125357211287616) (lf 11879686315) (lf 11879686315)) (lf 141300197728441) (lf 15369789603)) (node (node (lf 88520954912905) (lf 3260685) (lf 88520954912905) (lf 88520954912905)) (lf 4279896855820162596884) (lf 3837319128084159954952) (lf 57731139051561)) (node (node (lf 14966841503) (lf 16912523388) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 5436448841) (lf 1957999)) (node (node (lf 88859811084653856798556166) (lf 17046839422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557138605) (lf 16980353243) (lf 7852564533)))) (node (node (node (node (lf 172037) (lf 4722911483303528431672) (lf 172037) (lf 172037)) (node (lf 3837138962656239321096) (lf 117659019165736) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 69823350956087) (lf 14967070927)) (node (node (lf 1220629) (lf 141304358887615) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 139652339056726) (lf 12819243183) (lf 12819243183)) (lf 1017924579749298371) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3211569) (lf 102815008776339) (lf 102815008776339)) (lf 4353710855362368028694) (lf 129206375243971) (lf 1925227)) (node (node (lf 6644097059) (lf 14362402902) (lf 6644097059) (lf 6644097059)) (lf 4501284810151336230954) (lf 52232775721043) (lf 140203773485231))) (node (node (node (lf 79791760605864921497911300) (lf 8523833435) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123428) (lf 128654940913716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117047) (lf 14967087313)) (node (node (lf 47832447000599) (lf 70927023808577) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783081) (lf 136355146301546) (lf 106114751783081) (lf 106114751783081)) (lf 47833655337027) (lf 128108608643239)) (node (node (lf 6241624093) (lf 3219847) (lf 6241624093) (lf 6241624093)) (lf 35737953558581) (lf 14832738507) (lf 9224444023324234301610)) (node (node (lf 55528894308389) (lf 10201735192) (lf 55528894308389) (lf 55528894308389)) (lf 9224227824150619963546) (lf 66526426882073) (lf 495455339618631728))) (node (node (node (lf 253969) (lf 2072701) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (lf 1581121) (lf 6913040483)) (node (node (lf 7896026205551489900678) (lf 1157564759124410560) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12148170899) (lf 7896134315035445444742) (lf 57731273498665)) (node (node (lf 6375596055) (lf 14362386518) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 14027448519) (lf 130307900350669)) (node (node (lf 8412526037914533249156) (lf 14630920282) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570810925) (lf 9224371956933029609626) (lf 811059))) (node (node (node (lf 401425) (lf 1153060609606910140) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (lf 106115288670369) (lf 15772442819)) (node (node (lf 720660063086346376) (lf 3244303) (lf 720660063086346376) (lf 720660063086346376)) (lf 103915996995733) (lf 128107132035271) (lf 66527500509225)) (node (node (lf 35736342732825) (lf 1187975) (lf 35736342732825) (lf 35736342732825)) (lf 106115288703129) (lf 14027448521) (lf 7449960495)) (node (node (lf 127004935774371) (lf 102264782405656) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472861) (lf 1810637) (lf 8121147447)))) (node (node (node (node (lf 1351813) (lf 141303956185273) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 128654135607336) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705591) (lf 17114587351)) (node (node (lf 99516071190675) (lf 140204578693311) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (lf 112713432342723) (lf 1062975421309026468)) (node (node (lf 837756402579759250) (lf 3277119) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107957911) (lf 129207314800843) (lf 131407546245291)) (node (node (lf 15235063971) (lf 15301927012) (lf 15235063971) (lf 15235063971)) (lf 105016045559979) (lf 4353854988144777773078) (lf 1144045712696983726))) (node (node (node (lf 7379454313395251101828) (lf 8255135803) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 102266795671606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309471) (lf 14966988961)) (node (node (lf 100615582834835) (lf 8658067521) (lf 100615582834835) (lf 100615582834835)) (node (lf 864788446912512144) (lf 139654620758136) (lf 864788446912512144) (lf 864788446912512144)) (lf 56630687883331) (lf 131407143526567)) (node (node (lf 14832345243) (lf 10201636888) (lf 14832345243) (lf 14832345243)) (lf 35737953558569) (lf 15906513101) (lf 7315742821)) (node (node (lf 95119098552483) (lf 12080783412) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026805) (lf 52233044189267) (lf 974965))) (node (node (node (lf 1302673) (lf 4722929499900524331068) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 126456320278586) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4722659249834531618848) (lf 7181492323)) (node (node (lf 3246879176145877778452) (lf 3219847) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12550824099) (lf 8486466157489704943750) (lf 66527500755017)) (node (node (lf 10805829783) (lf 15301910628) (lf 10805829783) (lf 10805829783)) (lf 94300641436780481776779288) (lf 14966972619) (lf 139104127590605)) (node (node (lf 30239321546787) (lf 15436226662) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187757) (lf 68725718605901) (lf 2056371))) (node (node (node (lf 1450129) (lf 2089087) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 125357748158536) (lf 15906218149) (lf 15906218149)) (lf 7121298999747529801888) (lf 4280131071041755430980)) (node (node (lf 828750302635262088) (lf 3277083) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973625493) (lf 114912455598217) (lf 136904835915977)) (node (node (lf 106113677910169) (lf 11275395112) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280857) (lf 5839151171) (lf 8523735119)) (node (node (lf 100617059360931) (lf 119856968712216) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697964) (lf 16980353181) (lf 7986798679))))) (node (node (node (node (node (lf 1597575) (lf 70926621139033) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 138548666662936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1564735) (lf 52232909938719)) (node (node (lf 10134659219) (lf 4722938507099913306174) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 139651399532616) (lf 4228259887) (lf 4228259887)) (lf 9445602263833815416992) (lf 130307766132963)) (node (node (lf 10404368998033204142098) (lf 3162407) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 1044945627757707400) (lf 128108474212521)) (node (node (lf 12953329821) (lf 12482723847) (lf 12953329821) (lf 12953329821)) (lf 7084382990303170461848) (lf 1802436) (lf 69826438291535))) (node (node (node (lf 581639) (lf 140754200363192) (lf 581639) (lf 581639)) (node (lf 101716168335497) (lf 102266661453876) (lf 101716168335497) (lf 101716168335497)) (lf 96111964126363120197550110) (lf 140202699612375)) (node (node (lf 99516339658901) (lf 1153061708313116862) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (lf 15369543875) (lf 4353927054535982596166)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 1679437) (lf 131407411962059)) (node (node (lf 15235113123) (lf 16643981319) (lf 15235113123) (lf 15235113123)) (lf 105015911276715) (lf 14899929286) (lf 8657952877))) (node (node (node (lf 1286289) (lf 17114816747) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833759) (lf 140752388325584)) (node (node (lf 100615985488019) (lf 17249067257) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 118211393167559) (lf 1044962122311188646)) (node (node (lf 14832345237) (lf 12214255621) (lf 14832345237) (lf 14832345237)) (lf 66524279136281) (lf 1695823) (lf 68726792478797)) (node (node (lf 125906229436579) (lf 12885426193) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860077) (lf 122610379350171) (lf 1007735))) (node (node (node (lf 1695879) (lf 141304224768189) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 109964048269376) (lf 7315267629) (lf 7315267629)) (lf 141300197744825) (lf 15504023779)) (node (node (lf 84122774184073) (lf 3178765) (lf 84122774184073) (lf 84122774184073)) (lf 33538930286629) (lf 3246987285079943315464) (lf 7047258153)) (node (node (lf 14966579355) (lf 16643981317) (lf 14966579355) (lf 14966579355)) (lf 106115288719529) (lf 8781650092566125297862) (lf 1135037413930401964)) (node (node (lf 56628540137507) (lf 16912449553) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021045) (lf 16980353243) (lf 8121131061)))) (node (node (node (node (lf 873787397950718084) (lf 70926621024313) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 69823350956091) (lf 69825364418591)) (node (node (lf 12013723795) (lf 141304358985951) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 128657222615126) (lf 7449600047) (lf 7449600047)) (lf 15235326147) (lf 130307766132933)) (node (node (lf 102814874558611) (lf 3195179) (lf 102814874558611) (lf 102814874558611)) (lf 4353710855362368127014) (lf 120410416455883) (lf 1049465172316979368)) (node (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 9150449853405433495704) (lf 14765555860) (lf 131407411994831))) (node (node (node (lf 1630343) (lf 8389615707) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 119858847760436) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117051) (lf 140202699579599)) (node (node (lf 6641530511650192507012) (lf 8658083965) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91880723694654925561987088) (lf 136354877866086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15369609413) (lf 4353927053985891008550)) (node (node (lf 6241394717) (lf 3342703) (lf 6241394717) (lf 6241394717)) (lf 855785096552431766) (lf 7315628109) (lf 9224444023324234498250)) (node (node (lf 29139809902627) (lf 17046683655) (lf 29139809902627) (lf 29139809902627)) (lf 7010609527555859234970) (lf 122060220711062) (lf 8657707057))) (node (node (node (lf 1679517) (lf 16846250171) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 138550679928886) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751483038) (lf 140752388227232)) (node (node (lf 6715326495144419672198) (lf 141304224751809) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282405043) (lf 127007486173379) (lf 7047274597)) (node (node (lf 2214846487) (lf 12885426181) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 6375989319) (lf 8389500973)) (node (node (lf 125906229502117) (lf 14362001425) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311925) (lf 1126021967399051466) (lf 1007699))) (node (node (node (lf 927837191354318982) (lf 141304224522429) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 126456722931776) (lf 11611234469) (lf 11611234469)) (lf 106115557105825) (lf 15772475619)) (node (node (lf 101715631349909) (lf 3326221) (lf 101715631349909) (lf 101715631349909)) (lf 4279914870218672078868) (lf 114912455614661) (lf 8121032777)) (node (node (lf 8191210140627843104918) (lf 17046683653) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297257) (lf 12396576851988690042896) (lf 7449960551)) (node (node (lf 88859811120685952352403462) (lf 92369177608216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557138589) (lf 14832853149) (lf 8523817079)))) (node (node (node (node (lf 303109) (lf 4464643554372395663416) (lf 303109) (lf 303109)) (node (lf 3837174991453258285064) (lf 119858042454056) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 69823350956079) (lf 17114587355)) (node (node (lf 29138736029715) (lf 141304358756543) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 125358956118106) (lf 16040468655) (lf 16040468655)) (lf 1613893) (lf 1062977070778040516)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (lf 4353710854812276670486) (lf 129207314784459) (lf 131407546245347)) (node (node (lf 11208532131) (lf 14630469639) (lf 11208532131) (lf 11208532131)) (lf 4501284810151336230938) (lf 48934106587207) (lf 140203773452495))) (node (node (node (lf 110512261243017) (lf 8523833403) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 136351522422836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117039) (lf 17248805085)) (node (node (lf 47832446984211) (lf 8658083905) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751766697) (lf 138554169589866) (lf 106114751766697) (lf 106114751766697)) (lf 56629748359235) (lf 131407277777095)) (node (node (lf 10805813403) (lf 1105925) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 15906480331) (lf 9224435015574619766954)) (node (node (lf 55528894341157) (lf 11274616849) (lf 55528894341157) (lf 55528894341157)) (lf 9224218816401005428890) (lf 66526426767385) (lf 576521232691363888))) (node (node (node (lf 385041) (lf 4722929499901061333084) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 117660227125306) (lf 129205167022243) (lf 129205167022243)) (lf 4722659250934311747632) (lf 7181475939)) (node (node (lf 7896026205551422750854) (lf 3162371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550856883) (lf 8486430125394151096454) (lf 8121032807)) (node (node (lf 6375858207) (lf 14630469637) (lf 6375858207) (lf 6375858207)) (lf 66524816023593) (lf 14966989007) (lf 130307900350637)) (node (node (lf 8412526040113556504708) (lf 15301640209) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570810909) (lf 1126020867820175514) (lf 679987))) (node (node (node (lf 663569) (lf 1153060609606779068) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 139650862661696) (lf 12685025453) (lf 12685025453)) (lf 141300197695665) (lf 15772442787)) (node (node (lf 828750302635278484) (lf 3260687) (lf 828750302635278484) (lf 828750302635278484)) (lf 99517816152213) (lf 114912455614601) (lf 136904835916005)) (node (node (lf 10625473221738958618640) (lf 10200743943) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136902151184565) (lf 14027432137) (lf 8523735143)) (node (node (lf 100617059377319) (lf 105563317338136) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971885) (lf 2072797) (lf 8523800679)))) (node (node (node (node (lf 1613957) (lf 17181909224) (lf 1613957) (lf 1613957)) (node (lf 101716168335525) (lf 136350717116456) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705583) (lf 14967038111)) (node (node (lf 10268876947) (lf 140203773386943) (lf 10268876947) (lf 10268876947)) (node (lf 12819226791) (lf 138553095848026) (lf 12819226791) (lf 12819226791)) (lf 13490495683) (lf 1062977070777794724)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 129207314768067) (lf 130307900334283)) (node (node (lf 11476983971) (lf 15435874311) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 4353827965996922093590) (lf 1076488969238724782))) (node (node (node (lf 237585) (lf 17114833147) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (lf 140200551866551) (lf 17248805025)) (node (node (lf 118207768879251) (lf 8658034753) (lf 118207768879251) (lf 118207768879251)) (node (lf 864788446778294416) (lf 139654889193596) (lf 864788446778294416) (lf 864788446778294416)) (lf 56630687948871) (lf 127008828350631)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 35737953558553) (lf 14832738501) (lf 8389501035)) (node (node (lf 99517145063587) (lf 12214255633) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311931) (lf 52233044189211) (lf 1007733))) (node (node (node (lf 1433745) (lf 4612235521360850026556) (lf 1433745) (lf 1433745)) (node (lf 1053944579064422562) (lf 128655343566906) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421881) (lf 6913024067)) (node (node (lf 3246879172297385738248) (lf 3227907) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 12550824083) (lf 1646665) (lf 66527500754985)) (node (node (lf 12819112095) (lf 15435874309) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 16040714443) (lf 139104127590573)) (node (node (lf 56627600613411) (lf 15704342545) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187741) (lf 68725718605853) (lf 1859763))) (node (node (node (lf 1712273) (lf 69826438225983) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 126457259802696) (lf 15906349229) (lf 15906349229)) (lf 9445602264933595545776) (lf 4280131071041755430948)) (node (node (lf 1269787) (lf 3178785) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 128106595131529) (lf 136904835915945)) (node (node (lf 10805829785) (lf 12080021511) (lf 10805829785) (lf 10805829785)) (lf 106115288604825) (lf 5839151123) (lf 8523735087)) (node (node (lf 127005338427555) (lf 125354526933016) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697948) (lf 16980353229) (lf 7986798647))))))
set_option maxRecDepth 524288 in
private def p2479041 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c263f28b0899b720fc4394cd98cf21f8266bc7810d4d335642588a299a70b241884cd186ca0b3c1804ccf8fca1fc43688810999b101c20e848307c22712665c7810d5133261ad881899871f944168cc2998f1d0c42f4cc588120c42661c8bb19831d0c42c4cbf90762b9265ec0b501c132ee3f286570e7a1b8c33e48db926a236a479c8f300b532e61618310996f20cc3c0841516b1328603e807b069a0cec65089c8996b02641754cb38fe2205a658c34d058a0ef457e4caf8e021b0a473c8e7008932b63b889ec99570eec42d4ca9878a216a653c23b03f62702652c70106b626e2588c4070761236646c8b10994712ec2cd4ca19382327e21a8484993b0f3c45d885a99371cfc42b4bb9909a2ee2443c8b7081e221a1ffc7430cf90ff61ff804d07f93266415885a992f023c0674c9586ce324e0fd823a972b0fd45ca4c918a7a14e434b4c8f86ce0ca2646caa70dca2b142658a8299133224645c5fb0eba21ca644cbb51909321e0c385fd0c95321643988750bfa2e52641cb490a41320645088a508722d5a63ecc7d14261b9c53e4c7d8de61b9450c4c7b98f61d743af8c7c98ff199c34d4c7d963e014c1fa887698f721cc43a83f3163d31e60ae816909052c7e2f98b1e98ef10d441f88a498eb0dfc639c18901f531c61f8830298df13243614c6d8dea31ae1ab881898d302a42fc8590980f16c46034c678b622f12632c4a10d35318e15b823c98c307c411c4c5f83e60cb262ec6dd1021316e41b888498b3186c62bc4c70b5931563f3881298a71b344094c518eda2202627c2010659313631f80fa98971fd44094c498fe6204a623c6f5103131160ed830e988709ec0294c418dd6204a61fc415110530f6378881298770df44114c398666208a61bc415061d24763fd84151109109e02d842711ee24b448e4c35881e2212619c3f710e930c63f9865d0dae12ec3534c2f8cd21f82616c353179d30ae15a847c98530b441ed8300984f1bbc40c492b8fea205247dc92b11c7016c47188fa984b0f141cb4c23858a00525b5c7eb16d530863ef8730983f101c4424c1d8916135a3c3c7f70f0d306e42687e098330d944124c1787ce21e260ac6df1025304e1f8887698231fbc44247878f0e2202607c7771101303630e88a498170f3c22c4c09895a1a5a603c7f31021301621a8ba098071ddc600c6550d4d2ffe25d86858caa1aaa340c6810f821a125e3c429178d2ff60fd86c497a30b5c21f8bd097f71fe44424bf9855a086a5fbc62f17eb1e5c4504bf389961b0a5f8c29f00dd2fbe25986a697db0d944114beb86ee208a5f4c60311012f9e30985a897cb1f8c56e4be38eee220a5f0c5f517bf12a42c34bdd85920c3a5edc709171d2f663fa88bb17a52f5e0b6845097ab22142a8888297a71f8c40a4bd190960eca5e7c7e710292f36286849497971df44404bc987e20d7c2404bc785ae0caa5e2c7f310292f0e17f869c978318144424bbf895e014a5dec2cf06ca0caa5ddc3bf10b52ee6312851d0bb12ede2518586976b1d7c0294bb38dfe2ec61c08820975f066412d4bad915622025d5c8d3103d2ea61bb8820974f212c2178afe974b210c2e94ba38c0616a25d0c2cf06be0caa5cfc61d0b512e763b686c49737147c2ec4b998bc6174a5cbc60311152e561f9805297270b3c1b0832c9723233c4114015802e00541764b8f86f620925c6c4ad0bee161a5c5c6c7096613a25c4c8b310312e1e3f28816970b1f943414b8385b60b640074909926224225c0c36b10412dfe1af832c96fb23144394b7b899616aa5bcc4ad0a152dde37b881e96eb1d4c420887496e7132c3634b71919618743274b6f859e0d941964b6d8fce205a5b5c2c5078a0ba25b4c8ad10252d9e32a867e96cb231c4114b63814a162a5a4c53516912d5e2b18b5696c31e642b1806e96bf095c39c4b5d83ea1bfc3634b5b915a2d663f7888296af0a8c0374b558ce6003a5a9c7eb079e22c442c4b518a6e09cc0294b4f8a6e175a5a6c6cf0f9a1f1c5a5c1e50d512d2629b8872968f0e8c2e94b458ce61f825a1c66d0fc12d0639e867c967f079c0f48aeb95d6000259ec34110252cee0d5869c9673023c3f04b37888618c44544b35812a0bb2599c3b302da174a598c11b0ba52cbe21683b2965b02d41884b2b83ca0c3a594c0b50b392c9e1a08adc964b1ca44514b238cde1f82590c69d0d2e1c140e84b1f8be2014a58ec3eb16092c6e16e82df001d2c66398873904fe14dc0294b17853e06a2479c8f311d3011446ec8dd11d12c563b786a896270d3456c4b1191ae0002587c6750a3e1cda586c6750cee003a585c001008a235c49988e696131b8c33f4b0786822b62582c75b0eb2014a581c51d160318ac2e74aff85a20f6c1d94afd8fce0ba257dc6d710212be63ef8ada95ef1fec57ac41d11052bce3a58af1879e2162577c4cb0b4d2bb63fe86a695d7016c46d893511e52ba6479805a95cf03fc04a809295cb0b243ec4ae3891e1234397481b86da03ea40cc81b0f7a2062570c4b30d552b7e06285aa95bb1b5c3f8881295b707ec3634ad98fca1b8c4094ad78156163256ac1cd0d352b4e36b8a3295a30d3451f4acf947e2b361ab8a0c959729042d88a4295932b1c51f834d14492b1e19d834114512b165618aa70d9e2aba561c6e30dae2a8a560c01b011204e408e805d00a5) (ReplayFast.packedGroup 6 0x1fc03d864e96f301fc03c8b789afb20fc4504d7b8fee33c26bcc8cd103d33e667c89bc9aef230c3274d75895a27326b9c667039a1bec34d4d71881e220a6b7c2c505d535b632b867e91eb23d402d4d6b8976167a6b4c6ef1021359e38389b89a7715ec2ce4d018f022202653c41d110932763f2867e98ef0d6c65389b8978b231463b4b0d961a10fc4e0842f139222ac43089e9118e27943fa83410fc6204c56e8bc50dde27744e88aef1399326e28289cc961b231c5864b25905a326a586cb251096218402f805d0092011c4548c9d07620ecc586811f001234043f04b0d82362c343f04c9d9096218445489e51156176c16889bd0fce230c46589e9139234ec4f0882d193934ee16889bd0fce0b5c4e0833b1a75357e28f8b0f075a176269dc78d15ba277269bc6970d6e1252650c33b15b92c9643783bb1156231c4f489e50fc6176c6b44b0d80c2017c4ba893b16aa2c343cf48618c6e21844e08b2519422fb44f24d018e52096a592c8611382340469b85f700ba012402389bd080a34ec4e28bd105ae10fc2e3811f001218dc425805f00921f841d88b2504b534ee2fb89e91a0227243f58d3b1aab176c5dd48618c6e2182655c07b00f20df46a448619942279440f8d5f0bb6180c65589d10bee27a469d8ca113ca34044e48d5510c226f46af8ca113ca32ac4e886030bc630ec4ea89b50af62ca2430c3cf05860cd443089b91ace0ba2430c70510c1359e40081b51ace27644e686f713ba12ec2cd87cf10b5357e2ed8603195627442fb89e91a7632844f28d011392355440f8d5f136a30ec4de83cf1ad3178c4ea882f10b5359e381886193b21d2c4304d5f9956274465089e51a7617dc4f485db0b66273438185e313b227543a5882f10ad35563e187e90fd627644de8d55103e30ec38189b50b6627326aacc3b1aa9340669b8ca113ca17dc4f488c91a021fac5f589bc9aab2ca44da4d019a6e32844f28d3b0bee27a42ed8d01085e27144188ca910b626f41dd83771acd340669b8ca113ca23242fb807d00f60124023848509060ddc2018d3710960eec69d85f713d2176c42d8861105a20bc39d874b13c227544ec86690b861f841d08736994334ec2fb89e9195627443f18d5f139232846b28d55136a1fcc03e8079178a20441a3835b0d9a1b5c4e08d011371359e03e807b08fa225c2434d559942357c4e4807b00f235526b2c07b00f216d44da8d5581560dd407e4ca1994226f2654c831195132862fb89e90fc632ac4e88d3b1a6e2f1419986371941340664a89dc978b1fcc03f8079178a2b6440985b113b21b346aa4cf986820d6468089c1136a02f40558cf89abf17dc4f487e31a7634dc2ed8bbb138a212c6af8857193a1d2c39f89bd13b227841688c2e9ac70b446b0c84b0fc1357e69b85f713d220bc30b89d497b30d045ec4bbb90622eea6aec3c510bd356e3f18d578b6a2f1269dc5f713d234ec45c89e49a7722ac41185f713d232ac4e88d3b1002355a6acc1b5042d34ee455881f1956274430185e313aa34ec6abc9c106d6355a69dc8ab1a76355e45e89c89a770ccc1c08beb070626e44de89b5058602d469d89cd0dfa27740f283129a7702d42bd85b30b3934de655806100ba178c3194cab8c3a27b42fb89e9115e18dc6558d371046279269bcd3b138234dc30e85f713d227b46a68d56995718dc69d8d370c3a17dc4f489ed0c06176c1998cab13ca355e56c89d90fc601fc03c8b690d9a1bbc6aacb79139932ae4e0882b103e32ac6a389d89aa71d2c42b4cab8fd220ac03e807b110a247420389c91956120a6a3c6f71a8d35463d1872e9a9f0b441d94d4d80f601e4199833b068e352e4de89b51a9302ac07e4d438e76215a69dc61d0bee27a46a189e513da34dc30185db0c6e34ec19987e3115a35244e48367187a26e26a4c3330fc620ac5b48c9d0de226f41b089b89a7722b44158d490fba01f403d8881110a34ec20389c5090a103c4e44d49915a20ac3f1807d00f6216c42b83bb0e961cfc24389d913c227243348c9d0fc20b3c4de4d47981e27726a1cd431a8b18dc4114d438c3a27b42fb89e91056176c1b58365139226f46a0c8b11a7f0f3c69ec7eb10b534ee678877713c2277469cc84f164534de30e85f713d227b43de87c70fde1fec3fb89e51382277431b8bed1046207c4de836b0dee27244ec88b115e534d603d8079018a0dc407d4d338ede34c632e86a69a5f12b456c89d89a5b0b0c1744d2b814a0c1a682c07b00f20ccc1a083591a0a2702694c6d110250e261c480ab071d349e3f681b516cd34960da87ed05d1348e0da86829a431ca41dc4cf1906633c268fc73b0cf9347603f80791a37132c37e85089a3319545a54d1785861f6268ac8b71239344e0da82e89a230ab422b4d0f923a2702686c1b50d01342e062836901f5342603d807906660d4c6824d078cde1cba682c9b5018a03ea651c7fd1945340e004800b0cf12d564ba893b0ce22d52680c07b00f20ccc1ac8cff81f626d267ec1b505d92ca64008b2899f70ab410c4cf980f601e402e897501a2035c1b180fc99ef0ab43d94cf58e8619fa679c07d00f20dbc6494cf18ee22202677c65719db1cf433f4ceb86d62702674c36f0659339e1bd882099cb1fa442b4ca780fa01e41998347194d338e3ed8ce184021b2a66fc2010d8d337642185e710ed)) (q (ReplayFast.packedGroup 6 0x1442024ea58af637e2751c51d0b9d3a8637188109d3f101c4414e9d89a61b2a74dc1890ca13a6625d86050af6372274bc51d0e5d3a563f38adc9cd321147344e938a3a19bc3c7872e9d2320ac4414e8f8c061922746c03701f93a2e38e86989d1318144404e8783961a62742c13709013a0e25084949d03059c1d94e7f849e0ec2478c8f100b539f6139825a9cf718844534d31897634c2147c3d710b50a36147828d061d026604c83d705d504ce09982ea9cf318142bd859a9cef20b473ac73f10b139ce15387b29ce31d2c3d849159056216246dc8db00012376157804511ba2452610cc21076139be12a83b09cdb02541754e6b9c1221da734c3e110e9399e38488269ccb06242424e638332075a730c1a1033e0ec272fc03701f539761dd88589cb709bc1d84e598c7e11f20f3c7ff03ce19843544e578aee192272ac25707612bf60d58afc9ca7130c2d34e5186762b62727c627115139362da8c2c98bb16c462e4e4b8b62204271ece3d0d4d392638288209c8f1d2c42c4e458e122092721c61b0b4d390626685a69c7f146c24a4e3d8fa6167a71dc1cd18511d8e1dc83b102762c623b0c76100a21d8a71cc84d0e6138de32a87f70eee1aa271ac1fb065138ce3738cf69c632bdc4418e2f881e28fa716ce2d0ff6200454a4e2d94861fe45284e2b8fe61fd45214e2995661fe45464e2784020cc2712c04f009a1d92711c5ed10ee38862e985cf04fe04ec5a480529c3f1f0c3de8e149c3b05a4226c16d0b51112e22680690895386e2128e198c1e221266fc67319bd385e45988129c2b02d4709c5b30b3d3846156840f08ad383e21e8b569c1b0ecc1d7884f1c170a7412d4e098bf617f40294e0788da118c1944e05809e01441fd4e0382da113a700c73f0f6134a63f887e51a5137fe21980c1065537f6424885114c937ee550884b14b137e63ff865d0fb137de52f83bf14e133361f88ccc9beb19743544df3859210241874df183821a626f7c2c91bdb1ffc5954deb806613a25f8c02d17e137a63ff87d89bcf006c00f858c9bcb09dc1fd4de38c3a22826f0c2c5058628f26efc1690b5d37762bd87d89bb7195432b8aac997f200465f4dd9836a19fa478c93311e1375e16287d89bab12342914dd3812a037a6e8c01b003e163a6e7c7e51021373616282e89b9710fc1984dc98ffa166a6e3c1e50d5937164608d7c9b870b0c5964da9905a36a26e0c82b10ad36fe15687ba9b7b125c33e4c9b80fe01e425984bb193536ee367867c9b730eb43f04db790a236d616b87e09b670efc42e4db18ee220cc3fc88809b5f1fdc4414dad906e2bda6d5c8c9104536a63a188569b4f1cb42ec4da5905634fa6d1c84d13c1368605283029b3f20cc4414d9d8e5a0ee26cdc7770ee2277433789e09b33024408e4d5f90861d4c6af4b83927625d45c14d978cce36426cac78d1141364616787e09b1b178c0234d818eda1ec2684c5e7008f17dc0234cf98b0a03d2675c07f00f225d403085090a16127c26e4ccd87ce1122655c07d00f6101c6558ceb090932ae03e807b1999300e36787f718052c6e1a68d0519f1011e430807f00f6193c45589d513d220bc02389d90fd2176c6a94b0d83ea1b12023c86100fe01ec2ed85f713d2193c4558cab0bee27544f4882f008e2c3443085db1b1a27943f18b1b13ba36046c889bd1a122da26c8c5db10c22c346c84d818d9a1b746c04d919636279403f807b0c9e27a42d387e31156360c6c8848b098616344e680ab136a16dc4084d9193ba1f8c4ba806109ae12b45bc858d0e0e02ac4dc89b506b62b7258dc9e500fe01ec32789e90b4e16a42688b1b1b2226f258dc5a709a21f8c03f807b1636193a684cd4d1a12270258dc8ab127625d465489c51636362459289e09b23279443e89e911aa360c49d89751b22365406582cf001e08040e3832908c60c026cac7e3138235345b44d918fc60ccc5b44d8d80fe01ec32788ab11a616a44e485a7016236343e087c50fd626f46c28d910dee209419983651382364e20a83109b23273425989dd0eee1b643534d8f880e0ca26c6c82f1776271469f8b25137a27846c5c2d11b1319a46c3c84f0fc1359e37b86c4961b218403f807b0c9e22ac4f485db161a27b43f787f70ff627944ee89c111a61bdc4e4882506ca34fc4de4b0d90c21ef403f807b0c9e22ac4f485db11962c344e48bbb138935962db8818808f218403f807b0c9e27440238d478fe61fe44f288c713d9011e430807f00f617dc32788ab13d2176c0238cab93da231c4658b0d13ca27244e287e31775011e430807f00f617dc3278d4713ca234c4e489e913aa20bc4e8857b0c0a32ac45585db1776216c59280471389351e2fb886100fe01ec32789d513d220bc4e8857b0c0a32ac6a389cd115622043b68d66808f0eec4f0884f008d351e4558d65110132ae45587e30fd627944de8cab136a351c4e68d858e062de26a3c5b3165227041b28d471049359e2d888110b361b3436e84b313ba199c3614d6596f21be43bb89dc808f2744430807f00f617dc32788ab13d2011c4e488d313ca1f8c6c18b69102216c46b289cd137a2de41a88d669b071b343778d8196f22732023c9d113aa1814430807f00f617dc32788ab13aa27a4417805f00ba01240238885123a101c20789c1138a0b5c1d883b3023e0024617825a9aff) (q (ReplayFast.packedGroup 6 0x9c434e87310e6e129c2af8c829ebf161c04a868f05d60eec43d4f5d855a0d2422b4f5b8706209a7acc41d06213d5e2b184d49eab199c37b86c29ea7129c24a4f518cce1a5a7a7c421083e23ca7a6c96913ca321455a4f4b994e293a7a4c82306d60dc44fb4f4786e2208a7a2c105161525c64b889ed1572321453b4f43869e37327a0c6fd103d32164208f370c0217fc5828c8493ab27540038003000a243a79fc6550cae2a643c68a9a9e7b0e0c4114f3b95561fe45454f39906e20f45504f37908221cc43b83f516093cd616c82069e672a3c3c68a8c9e630eec6e64f2f9e5e0d5c1a68a0a9e5f28441a88a289e5b3cb41a2835114493cb6505833b14193cae1a8881493230ef44c84f29906e20d452c4f27906e3ba67178ee89e4b092439a4f238c5e18c40034f218aae15842844f1f9dfa124c2d54f1d88123c6e1df84569e33095c3b14f17815a0fbc1814f159e2a28341ad89f29e2b0d1c1a289ee9e2720443f787f514a13c4655586eb14453c3e257869c9e1b0a7415081a89e1707fc3654f09949a29846538abc9e0f01b42ae8f058e7225f412c4f03906220b452f4f019c56204277fc5610aba125277ec02f005616aa77dc16b01a93be665389f29def16cc5944ef58ac21372779c82f105a2a6a665c65d0fee332a778c40f083a28fa717c885194e38ba775ceeb15721d0c5554eef994e33c45254eed82ce0472775cab91dca2aaa1ffcddb07fd3ba6529891d14793b9e49b89291dcb195c33e4ca78ff6329a771c6771dc30b4c3f04edf906220ac5324edd8cea1f8276dc16b01a13b6625485049daf127c2824ed58ce21b0a769c6e70de22a9a768c2d30fc206741804ecf86060c2416981d29d9b01e401e4ecb9d92283419f89ee9d930d5419e89f29d8f1cfc3a58aa49d8b25a44f28052958319a4253851f0b1e1cbc4be85d70eaa2b02761ca1f14c228dc4d48aa69d8327f405a8a449d7f00340d285210e713af600f84a718b93aee2c681470b0d3ae616a87e08b8721842f585c29cc7032c1954e3b905e20c452c4d13857209e41368730998312342518b88991320c465488570e9628c262ec2e1005600b41974c49805e00b43654b898e5e25f43b54b698d3a25d60cc897493631bc462449ad8cd21cc434c81a512e926a60da8b6a934b291c1b889fe8b87170c2f7897d00a52686182830304f6074a4cec51f0a2e170c4ccc4b10b0d265637e882493230b141a48d129313102419e8456930b147c24a49818e0620924bec72f04e61ce24bcc7ff12e525d613781d092e70b24204833d165525b63f88c5c92c32344644495d8dae2e224acc8bd15e525564168cc092a71f8c5b4400f92aa003a4a6c951131125164a48984927b25b44c0493b92d225f249cc97112f124de4b28974926b254c4b94933928a24da498c93d126924b64b08932925325744984925928224b248fc94d1251243e4ac8924921b24ec48f40299272243a00cc01900510046008890c931b0074731406f852238ea01ec019007900e600c80388077006401d401380e200840094007800e01ba002c00500dd000e001806e801f26540074989931a003a4c2c985001d26064d6800e92fb26a400749799362003a4bac9a5001d25ce4c8800e926f2604007493592f2003a499c9a1001d24c64ce800e925b25f400749299312003a492c999001d247e4ba800e921f25cc007406580ca003a031c063001d00be017800e805b00b400740298052003a486c937001d019e033800e805700ac0074045923e011202dc92900b50006494800091db24b447648e1925a238246fc93111bd241e4988924920b24c448248f9926a243a47bc933121923be499890680b723e402d48ed91ee016a022c8ef008923ae475804491c323b4022400191c2000246fc8df00012d7e33b884f16bd3ade3ff86ac8ec7213c3b14e3d8ffa38f269bc6711a6d2cfe0128b3e9d6b22e456c4c81805e3202579c7e915e530864278c2091af005c46b40998fd6026270dc7fb1c35385e3f78e169c2b200470a4887906e221a660c7e9198132de45a8cb698631dbc6184b698fde2da2759c84510ed3ac641f88769c6f1b3c71b4e0f805e383a713c705176137fe16c8e269b2b0da46ff4ca98fd632a2693c6d51a4d321e4238d9496c323446434b5d805e2d820bcc07302f105de0398176855f01d415741b9802e06e20ddc017037507b601281ec83d700940f541ef804a07ba2b7c0770add2c0e4268b02806b19cc5ae4013802600d25a3c7dd168d3abe4238b2296a720ac5a94b5b90562d6a731c26f1cc539a64678e689d570ddc6144e3b80fa3aaa6fec3731c7530760178c1c99e71bfc6794c978056325a26ec02f09b9135601784d489b300bc26c44db805e136a26bc02f09ad00f6014803c966f212c59b457980fe15e2057c01b015d0ae603e82b8857b01f415e42bf80fa0afa0c5c07b031500e60148038807700a401d4b57805e2d5a067c02b019d034601580d081ab00ac06a40d38056034a105c02d04150816016820481af00ac06b42bb80fa0aea0ecc01d03b108260168208841b00b41064207805a081a587c84d161d12c600f84b083af00740eb41d3803a074a0eac01d03a9074600e81d09bab14cc6ea4dfb9bfa37ea756c7051049235e32a865f0cc200040dd88d71266240a755c26d05753aa616b8e349d4f) (ReplayFast.packedGroup 6 0x36b43b888d310c2418400dc01b1909184647d8610929321844a48a47190a1b9c82d8a4a9957415c30188d31fa6218465587711b5a25246bf4cab949636b45d587770dee2ab24a8c01f19562544832d00d14e9418e248855b09a93df62fe887692a3403441b8393119a2204678877714de3d04538884110c217dc7be88731c0a25440a08f5f8c9619442ab85789e9717dc7af459b8b66166a655c01f1956234c41b8fd31e9541662fa84b0995732ac82c506191a63f4c5528a4b036a0cdc82fc2ed20bb0254823505b836a33ba82cc8d3106e3f4c7774cab91a620dc4428ca7195632147e9894897031bdc5c0505791a60076420801d0ea636344395039910233c43bb8aac9edb234c7cd401f906e0b1400f8a21143e3db45088f2f081e0ef4441876d0ee21ddc50e8a1b108219bc56c8a190ea61cc411f83949edb007c51088d11eda180c81c8a1511a225044dc88370bee32143258a1d03121dc457b9057141940e64a089b914420e4c3028f89142d40de30f861b1f253db64688923928226e46428cf11439007e7b68923207240dc00f86031fe625a44f285f71afe2d843258647208e161c0c480af0a72002c258505796c2411c2d480cb015d415601080251ab2266a829c07700ea1ee2828c837083e40d26bfcd7f16c22ed63ae8bb4a09f3e940da89d6a09b062463dc5f70c95259600e8a9b12ca31ea824c34f066e28146858a4c9ed704fc3284d7f8bee3daa00fccf11fe63d3200ed0490cd21d4c00e801f0d3921864308d7e8037006c00f85f70b21218603d807f10c21942825c4af0af1342e0c48d0a924740f481c89230c063fcc4b489e515762d845c68aa71da606d48258cef1569412e79b8f8b07e638227c5c8411f15411e2fb858a9e13009c011859e98f7210c63d4923a07240dc41b8393208e3fcc50281891245344e2f386130c95248e4f28969110a22046788f09080e1db43bb8ab506d2120455788410cde12141fa8b190522344a022c56f008a248a824c84116ea0fd44b05047a08e20dc44087711e99411e1a78c3c9fd7199c7f55039a0723db68208c3d14e6103c7b6503da08240f4822c40f207d410e42685e30b9e192428e85170af141061a8834914e540fe1de8d10a07b30f4539503b8bc63f1a7b6ca73077a3db281cc8d1206f3fcc55d459b89761a9c3e9859aa06b1dfc4414ff185b23fc2819c3c720631d3c42c502f8dee1a62816c1e517b940ae2c39029891a409e29984b0a04b3cbc40950239fde163a0a9c6f902a53fde2f68fc6878721041e141779fee05da810cca90b7f0b142df83969d7b19a4426858b0b0e1f8404f82d91d79407e24b84e8a03b14cc2eb501b89721ab280ccbcb1e9d405e256858ca02b1b34412500b8b52162c043900aa0271bdc41245a1804e008c2d05011881e316a807c6fd17e5373616d82d9129932d61a78cb51b9a23a2806c40f1ebb0ef47ae4fd7896612521e0c2c507823f5a805c58b0b0e3fbc057848b0ba61744027884d2013156c2914ff99ff2173a803c2db0fc1401655a8657154d400e04a8cfca00302c418847418ada1d043d84fff85b23ff633b87e09ff7059c0494ff982ce175a7fbc8ed12013fd610186ca9fe70d4461e4ff183fa0ca27f7c139011202ba7f6c1390b1d04ce16281329fd71be45f943c38ea621e2099c3c302653fa61de83969fcf1d4c34e4cb5858a0f0c65a4fe58842107c5744f5985923d627f1c9bd0006001c0028932935b26b43f041538cce3022083c3691ed102160a98085020d04ae16283c5195221642978dcd1fc204ac1cb4fe18bc223844934fdf800a24927eec00512753f6e4d98fd9816203825b3c74b16cd3f5e0d982ee9fab031419585ab065e0b6416d8587091600b2560c84d13ca25a4553858b0cd22b04054809f0b0e38e449d84af049a014a7e9c36b10453f462c58fcf8bb632a27e6c0950b153f2e4c58f3d12ed3f26256869e9f8f12b42c341af835e2c2a7e2c4a70b0d3d267a489f29f13210c2f6887310ee3e247104fc38cae28d27e0c77714653efe3b88a349f7b1db46d64fbb908621dc43a875f163d3ee633386989f6f196c32c88da9f6b19a434c4fb3833e09625d1c311110a02c45d14fb194ee10245284faf99fa2aaa7d6c2d905b624e27d5c0c516f53ea67d382010b5e18947c94fa78402134c7c94fa580e201d410d4d35938226d469a89d092a325445828f9c9f471ddc5374fa18eee3dfa7cfc77115493e763b88a709f371c0c40f4f9983b6332a6e6c3c1036637327cbc677049a38e27cac16109053e4e003800300593e4633487570d393e3e01984ec9f1b06d46e64f8987ea2e545a485410bae3e242c74e21908621dc71088729f172c1443a4e238aba37526e8c8430bda21dc439827f1ba2388c7c3814500a62d242eb8f8981123bb27c3c5ed0b153e1613d81d09f071dc46d64f818eee36b277cc8231e923e041c18ef89f03329c51f4f7f94da1bdc5374f7d92a22724538884110ea21dc7bdc60116093de661a8a109eef3cb44094f7593b6267c4794f738dea29f27b8c3511025078e06285a883bf078c0ef8aea996306ac6584f6f8d361a5c13e81d09edb3d7450f4f5f9ebe162a7b5c58710f612bc5ca4f69818a0caa7b0c8410ea63d8470488729ecf07946654f6594a225e453b4f6394ce0dac5204f618ebe19a4420887504f6)))) (q (q (ReplayFast.packedGroup 6 0x425e369865515db12ec57650958aba175a849c33f21232004596508f87ee21dc43d87dd04fa0c02846c76f15d935b60db8d6ca1171d5c3aa8052a1130df4843c0ab06051da6027804d0ed12bc63f58af0a10b1ff42cf507f8ffa41fa841c4bb1c292bae25e84bf15d542061fb83f900a5310e43a88730d320524621507f897641f637086aaa0f70fa41f58e0900a6150443950799ba217b443b887307d20fac2a08052a0e709ec83950778226175a83ac48b09b941ce09d8404a0e309cc1db506f876609c41dc506d82b61922835cd4f076e0a6c73e5065839a1a6282dc7e9079e0d240da9048920f241c33e50578dce3b921e9c7ed20b505d61e9817508b9011642c885707a60f442958044a09319fc3ea82e8933b21346bf85e31fde174c4ce85d692a317dc439887704fe2544029853d0c8e1944235904582c2062a4a8c141028a2542821c84b087e0ec281ec1cd0eae1d541808305028a014a810c7e907aa1d4442c44e18caa1b3c3fb877709c21a9a294c3650651138641588af0eee1fdc440854f09c2009c441902102ae1b3c32a874b0fd2414c3d888f1124219f42a785290add13863bb86cf0caa22bc3a587e90f62138433e5021851638da80ccc810b4d400e1ba8c289fe718bc3cb88a89fa3232479e4fcb919630327d0c163019d3e363388673126d3de60ab8ae89e930c4414583129e0b15f425a859e9df307ec1b78238858f025c16382ea977f162c2c68149177d3b1638380370a0d2c5632e8b149d7b1f743ef8f04996b0014003802a98471b344a947878c121e1a57ac3511f192b062d58561183926b62db85b31521241e24b858689db01dc03884ed13950bbe3028a8a8267021c057412b8312120201ec5f70bc62a7a00fc01f002a00f441b812b143e316c441876d0ee21ddc50e8a1b0cde0f1441b8859120e1cec3a58a171432213437b89ac825720dc4428883078a20dc42c89070e961e9450b8a1912a640ec7978f2d06a604ac4f7403d883a103c5068a110b72287c01e8603081e284420e8a0d078a20dc099835313de078c50a8605142e0624177885892d31b8c50c42ef8e961cfc50c8a1d2076410a099c97b127e26dc177412b9d9a284c68586ef1c96285201eca1f007a0d4c4f78333078a20dc654885920661d2c39f8a19143a22042ed841d141a101c4bd893f136e0e4c3be8ac11d7a285a01ec3c5106e216444087a512a5005600f8015026600f40958349066e0ccc1a783c5106e220c7238cb51d863e84412412b984604ac4d489d7124e276c5bb88d3208a271a493c6db0bc31ddc829403d881e107409985e1069e00f44e385bf936616fc4df403d878a20dc723840f083a0d3c57a8333196a107420789270c060f1441b8ca910b240cc2ed874d0e7e00f42ef89691d8a234c7a54ec5881e101c1c98a6d1de23af453845e18bc204ca4b4ca6b0b7229122f0c41d081e25a42f0892705df0f1441b8ca910b240cc1774ec391a63cf265ac9f711a63d222dfc8d31e8d04ae1e28837195216fc0954133906e04cc4424af59316234c7e54133906e0f1442c874b0266403441b8c0f069e0ccc41b8ef9104a234c7bf4133883a40340998969938e16e44df4133906e0f1442c874d195240cc806841d124e17840999018924f251c2dc894e8bc3262c4c185b991a63f4a1e0c2770571005600f80151fe6180c2dc834f066e281452683c10c0a078c54843c19fe6180c54e9041078a20dc65488590bb61d2c39f8aa707822ad22dcc5b90bc2241e1e28837204117867f989e312ce20dc09545b99fe6278c4d38967078a20dc654885920661d2c39f8ab50b722a9c2ed840f14e6180c1e045b9953a182456043c1909a162c2e9903b1fde062482142ef82661d3401ec8e11e9e249c30485e0802b40f400f883705de2214203841d002a0ccc1a8834f12d227945488a4d140a4124062803d06560cbc16c82db0b56130c0164015906e22047bc877d0eee1db416283c5002a107441b8393187a269c7618a91149a2abc7f28feb1d9a342c5028cb50e9a2162177c01f106e2bd41a8834f140a06244428af506a20d3c50289e3134e27944b38333078a20dc162839305de2a742bd841f084220dc440877d11ea241c1e0809501fa03dc01e80b109be16e42ce43c1878232a4560c5dd0bbe3d3a177c351069e28146bf85e3012a02a42c382ef036a2a9c2578ec5154e2204678876d156a1d5c5604f79987a278a57ac2c5078a0bac04a8fd09283176c2c5492380d6034247dc6f512a5007e00f88fb1442248c30188cd0726250482b8a170c0a400c50a42a98552115a4a0c8cd128226e441b8c851fa62874506877115e93d2e0c4864a924720dc4918f7892a323342fb85910ca2192c2ab8539103e13ec2bc4923919a248a47dc01f12a223ec83288cd18723d2a801c8cd0bee411c2d4900301ca192a801c8cd0bee411c2d4864b010e04fc0574f4b9e960b1480183bd20bb4174175500394da400c8234f4b858a23347a5881ea0af179c421864b10e621dc0a08cab84fe0fea47dc8d311f632ac55481b520ae2a4c4698603058a2eac411833305da02542d390698b1616342fa906789e2418624584b0a0af181454f88d319562aa47e98a4f066e06d416282ed012a35fe2f1858a995720dc7e98b77149e2ac420e8be292931b9c82d48fb858a234c7e98cab1292) (ReplayFast.packedGroup 6 0x38827ddcde71f753f566f38fd49f4f379c7d34f939bce3e4a7d4cde71f513e266f38f889ec3379c7b04f199bce3c62032cde700c9170e6f385c280c7379c031402b9bce00aa62ecde718b9019e6f38066805b379c016402f9bce00ba624cde718913c7e6f38f1e9c13379c70447639bce1d8a4b0cde712c12e566f38b94963f379c58f4b519bce2d42590cde71641014e6f380529633379c58c4b059bce2c1258ecde7163945660a4813d0769453e25d8c029c9b15042584b119bce393449485f722b21f744868587092e15042588b11160a459449b8877119a32ec49d4b119bce45642fb85870a82393425884970b1624a439d87dd005e00640568145126621dc58885090d9a1fb433e8d0d0caa2494380892c962322ac7268929119a18ec588893a9c9b379c2fb915900ce24345da875d1f8e15e42c58e4d1dfb04fc3244e898db24232726cde700ce45643a9875d0a4624345da85f70fba018c77e858b027205142eb8877118618ca588cde7005600bc2d7800f17622c4449a85b1229d321641a8e88962345646428e4d1622230c49c4e4d9bce00ac01785af001e1fcc2fb9159121a39ac58289330b1602a47268930990b379c33d85f722b21f74486887722ca32148ad894ca2cb09fc8b1cbdf0ec945662fb9158a2c3379c77e51598fba21cc46687dd10f221cc8ac894d22b624ea8afc5330a41457613b82ba9763379c3ef802d005e1b3436b8bb0a2b7162c1dd82c1012a0bd449987e7069a0baa8accde707e2118c23683e118b9455e09d811ca2ab12bc2c7514f90320ccc8a788110fc61f9c49e893316fe0b3c4a683411289453e6f387df005a00ac01787f50fde1fc43f98945127224b4007832f0d96453644f85aea2971bc43718925039a24a25bfc8d116fd423e13782589e6f379c8a54bb18d8e24b25bfcde707e201945bf8bb106e60ae413c914c9763379c5bf83f100ca24345d88f370fba21d473582790a860ae40298765028e07341844f379bce243418082751c112ec66f38b7f07e20194486887b1e6e21dc84787dd107e0ae41808939045a2ec40e6893b12522c463f28b1096ff379c1f88063005a00ac032914f0bee21dc3ee8b7f228b20fc8a2515387e211940a1813f10ee1f74181514f87e211fc24183771276061c6f383f1121a3e2c8a68bb512521f945888939107e304c31c88a4a29b17dc43d5149827e120a8a2c84508a5450609e811e9ef70cec6254f798a963de2588c67b0dc61d8470b8de7126e20cc3b888b316b2101c3f7802d00560ccc1978945083a105419d891f129a24cc16883e1108a2c42735cde7121a1d6c7358e09229d39ae6f391490ea624a4735893b0fca243458283f9005a00bc7bd9141228a25348a68add125a4546337878d0d95453e6f3890d160a0fe4735893b22921d4c8a2894d229a450449489390fde2b628a6c33306b20c0c0538930a29339ac49d875312520b3c4a287f51ef645048a29148a2971db43bb8c4912594526583894c9ef7379c4868f7aa28f0c0c183837b03a539ae6f3875b121a2c1442088cd1bce0fe47355145921a44fa8a1c66f0d9544fe6f3913e9623379c03289371cfa2c446cf4191832207b266dc8c319b5450645588b3117222fc49c893d129a20fc609454f8b3e153c2ce513f91a2321289ec36708523aa289dc43522730d9c19740dd816a037289bc0cd065544d621a8fcaa173213c3378791217144ce3c688a2a263058c068512f8c0a33c282dc6e720b544b631485a8a257135c2d75129a2061aa24c8c7ed1321449e0668330a24715ec891512582ba1212891c6050b3944863668818a23f10fc66a4bc1906a2f0288ec4bb21093be637f8ef8a23710d471a511983f638d48898232a22f173c2b2872ea22b1e4c31588a8a2270a5415d5111878a2162887c34d102544361b480c5178d442e0628be6a2130a7c1035107855a1b6c3d9510586d2062423e510383b60cc2880c83110b143fe0c08648a1fb1dbc3d94285869a2b720c9c28b0509063e0c9818f05d10a1614284569fcf19a47f34eb78bb6191a622c2c3066a31121e5c4bb03ca1ddc75b426387960ba41318456998b0b0c19a8cc4a1f709541dc50f985860cd480050f78546114287ac25508820ee2879c25b076d06be0d981aea1e31dc46cf50ef8c062282876c6ff104918464428bd50c2143ae411881f0e0a0e1a874c7eb10b1439e10286ca8f071e0c47850e58ab61b2a0aac7fb084a0c440aa8884a0630f5481850e38ada23ca870c6ef12a5437e2fb8876a1bb107448dc2c921212386232864a87b3238448d83d8a1b718b42e750d98872232c86bc62311490f4e37383d2a1ab22e456e50d38ffe0d1461e50d18f62204427186a6a19f10bc45250cd87b60ec2865c3330465432614b82b8a18f1df43068888a18b230c6be4bcb8c1a2f2a861c2b5054943063ee842f119642fe30b88a4a17b234443b50bb83ee10c419750b984aa1cc26b8c8371ae142de3f38c40a16b05b40b383b4a16722d43f7834d179d24ae1a0892aa163176c42d50af8af632fa856c33d1a2142ae15688bd1e392e8e3fd8ba28cb3196432d88d8a15307943ff86a8a14f0e1441150a59056354a80cc7dd0c3a4062851c7770f652c2e32c865b161542861568988a13f234c5f5508d89761974846509d836a1b9c824509b8666424284cc8c91299)) (q (ReplayFast.packedGroup 6 0x33ae3778d64994723444e486e30fca2de44e88d051c2d124e24984d696ab124c26e4049918621da023c04913ca011c4ec87e5194627a468491b100be01740308d9b091e162c5aa8ceb0cde19dc4ee890d0da2027c05289b51fc646ce1a98812a1970cc4114832a96ab328c4f480471a12162c0258d9b19fe01244f287f10fe627744e88b55010e2dea675c9e10096011c6cd8cff009227944ec807f00f233ac4e890cb0a1212cc26589dd0da21dbc60050cb99d6274465189e9008e34242c5804b1b3633fc24784f10b56021c5aa90cb121933ae6cd848f008e33ac8d98679219706740d1804713b201244f291b100fa01e438690cb15b146ce02389d90092279437191bc99d701244f285930096011c6cd8cff091e27648d88ceb23662b626cdcca313d234242c34047809227946cd87e7137a19b465189e91b1a011c2c34d9b8092279433389dd0fe219a44f091b10ca601fc03c91c50d9a1a244088d8d1b36472428251c58092279433389dd0fe219a44f091b10ca601fc03c91c5102236346cd8509239312cc3b786a6a38b199c4ee80490dae2792651cd8d1945470608d83b6994701fc03d8ca30c9146ee3ef83670655366e4e6804913ca012c2db89b50b0e162c04f848f19fe19b44864ca38092279465189ed0fde180c6cd4d758af62522651c5870c3a328c4ec804913ca125c3f186530dc6471a651c04913ca2744301805f00ba018433389dd0c2e27542bd8d75129316c465140499b1a01fc03e807900be017402480610096161c2c5848f2376276425891c10cde19cc5aa86fd13c202942848fe303ae1afc3f68237129226e28e0cd8d0b0e123c8dd89d90b16125c430865300be017403089dd0d9e471433b890d014a3f8c8e489ed23821fdc6cd51c98fda23044f491c78e9619f28e2d1bb13b227743678d8d0b0e125c43089e1238a27b446089e907ff1fa41ff51c59b1a46c48e08d7aa387233446389e909c227b26cdcd9b236233c444089e1106e271433789dd0fee19dc33a890d23621f7c3ed805f00ba01844408889106a101c4ea811b1b3a175a8dfc415111146ee33489e10cce27744308d8d236201fc03d8649118e180c6bd89eca0eb046c2eb4dc9855a462267fc48f0961326e2478e4c992b1b7440b4b799936277464a85b1139a2de44ec86e3237d325664d89dd236232540588dc90d9a41d437d89b9103201ec03c8cfea0eb46ec6e4cc95016241d44e68c9b13ba46c46e48c26808f129c48680a50b163e1c0234dc980f601e46e44d4b81fa03ec04380d6992b470c6a580470bda27a43f18c949a97470c3f991c10b3a1f0c64ad075139a326c4ee91b10fe6164c03e807b00f2017464a88150dea0ccc63b91b3137208ec4da800b03f6035c07d4c95993627748d887f300f601e464a88190fce0ccc63b8d4aa387470c3f98d8d238216728e1c7f32362326c4ee86cd0f8632528ddc6cd193627748d887f32376276283acc9b13ba46c43f9907513b21f948e186cd192933fe199835b19fd470e64d907513b21f944ee91b10fe6164c03f80790a12142c24591b31029470603f807b1d1d46ce03e807b00f2017c02e8061066631dc4da80fb01fa021c06b80ab121a08047f1823b06a226e283acc9b13ba2de637c8b789b930ccc07d8c771369326e43e859300fe01ec02e8061193616c44e691b313b240ec31980470c91326e8e0859320ea46c43f98ccf102227643e18dc9097635d464d51c180fe01ec02f805d00c2180c30289d50bc6192283ac6a100fe01e403086cd0dba41d44e651bf8fde46f68d891bb8fca32528dcc0ab0b1546de0fa8236992b164c03e807b00f2017c02e80611026204419985b50b6226d44e680fd01f602ac04f8fe301ae0d341a889c913721c0464a50758a1241d428551b591a213844f451b3a3621b443f787e500f601e402f805d00c2204c408833310c213842da89e9136a234407e89c901560d347f151b1915621825d7c755094a1cbc2b1849495ff10a41af804d235e04e409f8aff075e11f44278291175e0c028d7c35f060546b616882cf147e46ae1df8a3ca3531bec3b551a787ea2c12899c847226546964598880a04f2b8c8135109865a442419551a38fee367a8d0c84f04ae1cda497c30506020514497519f85a20c048cec3e307ca014a8cdc2d30cda0c1418086990d3605142a0892f84fe014a471c8e3125d46663718f12962f19dc38d827d162e1d8a8cbc2dd05be25128cac4410f2a22a28c9c2872069464637f8b8ea31f0dec1be8038a31b0a8c229806b0f41462e3f288bf1361462645e87b2a30f16cc65151858a86052402951838b9e1744428815b026e04728c0c841160a0fe443b517f90ee21ec3ee858f0d2a0c1a8bec1f90d8945ee462883f22f31e6421b88a2a2ef27040028003000e25128bac16b019d45ce16982d522c145c68b78a75116a2afa8b7c8ad117629da8b6c2d50cde0b4c62482cf05a23af429b848d09221b2c1028d730ed5425684a85d2a2d726d40028007000624c28b4c2c3066a0c3a8b3c145015d45963b78a34a2b737bc400830f0622079405a8a00a0f325e45134def951a37bc52b4de79bce41e283dcde720f542066f39080a06f379c81b4cb59bce32d25dacde71769422e6f3908a9f17379c7c5503d9bce40f2621cde718852efe6f38bbe92a3379c4a84e219bce) (q (ReplayFast.packedGroup 6 0x4e4029479b8f3601b43ce509d8692427200ac87d002946263a59188a3f31fa48e34ea191723a828d2c7f317a52bae0138aeaa14722bc851401f85c6007a680c8331a01077e01281de9ddf20dc7774baf8a1a2eba6cdc7f91b3541263f690488b371ff42cd4af58fca2bd285bc351216d33062478cc09d7f1f7c75f4f7592be3dd2793c3931e4d38c641b8e30a34722f468e50c78fde469261bc7fb186d370e4008dc2a0671fe486350318fd640c27bdc7e71ef52d9e3f48b669e0f20c48194d6d8fda35b266bc5651e0d171632e8cd68b8717142e14da98fd236a28d0c781234544564269114a1eb213c87a4bc18ff22f02891c7f922453de603b8f788f0f20d43c34da591623692785c6731e15329e41b8ca6a17719dc8d04e93909a3a4a821c36721753ece16b90429ea719ac7a94c9b85323eca02ec55b00b91a363468c9aa11f06648474fa1811a3e827c6c66f1f1947de28385550a1547d602380050006001c49651f38e9647c645e91c4a3df011c0028003000e2532637cc6f23d944c60469130a3db011c0018007000a31228f5ca1f03f62aba8f4c37106da28543f98a1e97e3011c5f84f93800a3e4a8f3c1d10d3947961b889809d670f8475951e385920c4a8ecc35f086a0ca28e4c41d17b946d63f583cf1a5b0cd469651b1882a44460f291689e570b743f04da3919e21ca6c6c1e50cba41fa6c2c76f0f6135a63f38f2a9a9b0b5c21f83289a8f149424a4d35859e03141b1832c9a5f00240574b7d907e2df2679c83119e534761df90a09a1f129c2c74d0581560de41824cf38fd64442677c3730601334e3f18856994b10548b44c7785ae3622633c1a104092e760ed8b9c98a7124475e4c418332074a61ac2570e61308e0558306970707cc1944b798812334a596c37901563a3258dc42f114527b641f88c5182527a63ea867e93cb0b0c18949dd806633ea471c3591ac91e2e471878a93b310d464749d18dce27363f4874b1dc9272637187e519dd271679e8beb015d270600580ae9373032c04949b5812a038a486c6550d512186167852880ff21146da407d832e074a03dc35700c101e63fd86550daa2d2a030c7e51881017e3b88e3280bb124426b404b8ff62cb2023c07f00f6017c4f48d8d23622184324860300fa279446388d313da27244158d0f00f6363403f804b139a1924430807d13ca231c030805d00be27a46c289d913da13844ee8d1d0c6601e437e850b093e125c3f4874b008e27445c189b90fc2415c6d1407d80f6363403f804b139a1924430807900ba018403e89ed16f218cc7e389d9121a34146a689c9138246d468589dd136a329463b490d809627346c6807b00fe192403e806100ba27b45bc86331f8e27648d8890d099634a44ee490d8096273403f807d13da017c4f480791846142203eccf300be27a43f1807f0096273443091b100f2232c4e48b1b00fa314c285407d90c2232c4e48b1b0096273467991b11a5d012e8d8805f13d2243403e89e50fc62c6c02589ed18ce4762025c04b138a01f44f28cf3121a017c4f488312362363403f807b0c92180c61a4cf38fe61fbc8ec89ec80fb017c4f4804b138a20c443091b11b1a01fc03d88c70c9227b4301807d194e270203eccf3009627144868861118e27b4207805f13d20efc8d8830b13a234d44dc807d1a2133ce02589c5121a218446389ed081e01ec6c6807f0c92180c02f89e9106246c46a3888493a32184679836f13ba3ab46b4404b90c246c402f89e9009627424f0c7e3102101f603e833f1381012e03d8d8d00fe1924301805f13d220ac02591b113c222028e1c7eb195935a68e189d893c335a44f2805f13d2012c48691b1008e1fec3fb89c113ba36d4679884f137227843798e4b8e7e33da6b4c05f13d220ac02591b11b1a01fc03d87ef17d21922656c3cf05860baa025c04b1096213c4f6877113c1012e430804b13c235a44f288c7195935a602f890d08aa21844018d6923b223526b4c05f13d21f8c43091b11a8e16c46b4404b90c246c402f89e9009627464f688c713ca1f8c37791d91a8e392a025c76d1b1a017c023807f00f60174030887d0c92012c3198d7f0b0e1f840458cc12391012e03d8d8d00fe1924023861300961f82486c86100be27a403c89c91196234c4f689e50dde24342db85b1136a274468589c11a9a254a486c05f13d221844e488d313ca1f8c4658d0913d9012e4278d8d00be011c030804b1d7e0b7c2c3890d1983129c6604e3d897638f28f0c7a31c71477e4158884a3bb0dc441251db86820c5279ac32b1e6a0cba8ecc07f00f627446c691d78c3a19228eac4351149474e1dd885e937b1bdc410407d80fa01e41998355069626e44de8cf313ba13844ec81cd0e0a08f28e8c3671c69473e08d91cd90a2174a8e5c6f317f300cc1aa8bf8a3930b7448651c590620efc42c45518a9615443d851bd8ee235c202fc861119a279445588c300bd366e20a8b2c9b07147c2e74d098fde22cc6b44ca3917e359256dc6fb15b5017e03d8d0900fe3a3c46889c913da1fbc684805f00ba018465189d91b36103c4e28cf113c20f0c1f38fe30fce0d346c14b7980fe01ec5bc86489b071fbc6c188129b3727b465189d90fde011c02f805d00c233c4442888913c220a441b88350eda1d4c4e289d51c72179c1e183a50ba62de63098b7913a1) (ReplayFast.packedGroup 6 0x1fd4524535986c20b3c4975357a6ae27dc1a089f2a6af0d641a38a3ea6ab280c1ac8a70a08b19448228646a6a720ec41c8a58a6a307cc016534f976a1a3c0a28590a69b0eec1de8bd114b94d2e43a8873269317fc8405347888a080c94493458fba0ca29a1c17f088e03040b7534186ee2d9299fc1c10d354cf6467801aa67706fc1804f578d8a3d5c363533986664cde4698822a66b094c00253338bee336a998c461113e1932997ce09210216442a08cdaa65b1b2c362932b8df21352994c79911454c9e10081f30e214c961ef83dd00a54c8e37c8c6ea64321e498fc3eb263b0fa4029531b90ee21cc1f58bb49e1f2ed4787531987d2382298bc30107120c1a98ac3cf1ce94c4e2148328a62318144a4530f823e014c0b283e9261b092c1d8530b8666204a984c7e90fd628c2983c3ab254d4c1604f858aa34f469c50c86df1545469e36886eb1435011e02391a6a30b011c8c2518f808e463a497c047125d467e023919ea337011c8cd513f808e44fa6f3c0471bcd41ee023907aa103011c8405037808e40da65ac04719692ed60238bb492cb011c4b2508b808e422a7c5c0471f15006e023801aa033011c80c503d808e40f2621c04718852efe0238bbe92a3011c4a84e21808e38827ddc0471f7537460238dd09f4f011c7d34fa9808e3ea27c4c0471f113d860238f609e33011c78c4005808e0012001c0470005001e02380069e47011c7914e0f808e383a704c0471c111d8e023876292c3011c4b04c81808e32025cac04717292c7e0238b1e96bb011c5ae4b51808e2d4201cc047007100ee023803a96af011c5ab4053808e014a58cc04716312c160238b04963b011c58e5141876e0ec40b29140982b1fc460a530389921b22980ca9f17822afa97fc0471f26000c0038005005e1b2297ec6550da219f22f7c0470bde17ac02952fb8156050c2c552f986b216d440c52f78b6235aa97ac8bf0fce0a12979c7dd065203ac19852f1907e210c5504cf58cae33d2977c27b03ad4bb61f88303010e169c06852eb808e08cc5b9803aa5d30b5c4258b9f0c3a032c06688a90b4e158c91492bd053a0ee409d811ea5cf0db47b452e58ce619c449d52e3808e420443a92e184fa0c1a7eec047000e3f72671c5610aca338a96fc84d0e5d4b7645192dba3fe0cc296cc0471c121d9a96bc5410a86163a96ac047039a419434d8541125d3bee2d28efa9b271f143de8d92a5a71ef43df8be2a5a31fac00f4c4b8682312a967c64b0c9e14ec2bc4c4b917a1f8c62552cd8ffe34ca919c61d181a228415184492466057c2d684f50c9d4b2e023861d10963034450844316ae169a8cec04723394b2613d814908014b1e13f827d06113b3e05383751d9d4b160238b050e613f7e02380071fbd480e023832d0d8e480c36252c38e7e471257dc7f115f54b062d492bf810e033a95ec84b08820ec414e88a89d0305b47404d238daa19543f68d22a5771f7c3638ed525730a8410252b7808e17d42fc8052a56b17ac2eb51bf916e46fa959d2b1157e20bc55052b1905620d454f52af808e000c0038e6aa55b1cdc397829d04b14aae02380050006001c48f52a5808e20a48c092a507ee3822954c72f0e6a19dc953c29b04b14a960238829230217f47c55181808e460443952a3a2e22aea950c047095a3f1c34b869b1d76150c13e8052a53f0e048768a331b5628ec4118ead119e49ca94ec8d3104d41f60f2907ca537156c2488520a533003428d825aa52f011c28b80530bd204342e952958dfe1b125b9c70116e54a4e0658330a5230704786528f85be0b74499528d80d201b426a928b80160342944c799115148b60b1922ca50f04fc0c552858e7e28d2941c6f90d894a061278730a4ff16d42db8a2d145649f630d927b898e169a93cc5db193149de3c08a34a4eb28dc51685b1031228ac01b8d4aa4e728c42708a3892070d1c51248ef91de240a59ec7f5167949c622384451fc549be51585b1145949b63a591c4a4d70f441558456a4d306243275267887210dc7f1526582da1932931cee5146949860648062a4bf176c6e0525d9b5a289a92dc41d05920c5a05dc0bb00c549662bc8646a4af1fec440525590562472929c1f7191d492e3e4924aa4a307d411c524f84061b12926c41d1115492e37291f8a493065c86181d8a48f09ec1d84b17808e147c28b81130236014c58b8064983f20ac60f5245a38a289a921c36b065149060ff81a8a47f180c678523d8ff220ac440523b944e0b2451252398a6a148a91bca5b036a283a91ac33506922832919c169089148c62ec85cf027a0472917c74b14b548b6046811ca457011c4529203114148a602380031969489632a9224a44f19546dd5165a2ca28ca912c6cf0d4d488e12883b0a443030c2d4521f83ee0ca290ec1450809486e0ed890ca433111490952178c5e48563c988a0a4271e54451521187061202907cd2714414836151879ea4170ce48485209808e001400380031279481e39d872f1d8d481614a823aa40705a45ab5201806e08f28ffc2a11f2547f606685a89f27011c7c951fb8dce372284ec74b1a4d415e3f6909c802b083c00a4ea18fd23a8275fc73d20ad007e43e801e975f19d45d74d9b867e366a6e1c7dd1d7d0ffe38a83fe9adb0ce46e14b678d9e2d9a3a2c7451ad917163fb85c49cc70b6c731479d808e))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc46188a49c97088422387f30fe22a3496182cf1c9629a45d0835f02ba0ca49cb83ed26e6232c242539788fa4dcc13a83009c971fcc11084470fe22a349618a151c96188c9cb4e4b91761fcc3f8876d1e661bc472553978fe6088422388a926f2211c54787f314ae0efc45d87bd0f8e39d2961c2cf06c238d2110c0f30fe21fcc1108c052586101c21f8445278227ec5468a6914ae4ee49db83590f2e188450a9397218a2a4c9e1c3bf1a214f061108b9ea77f1cfc6e453bd89a2134c001802ea777080433980050f2e3a729dcc0070006001400753b7859e0d849b553b5a5fe47b435985aea76722843ed85af09a647b2961c221180a0b3c3f887f306624b0c4558e7b151a29bc9af88bb156139ee1018f930f2e39ea961c2cf04420cc460287f30f7a4ecc1018f930f2e18849bc88a727564eb452b88c3151e29a49618a92a7671fc43f98b9f15194eb61018fa70b5d4ea63788818a7171bc450d4e4f9092393a720c73b1f690886110861d1c8249ec3f8938b044218741679229088a4d7c55888b9275a29bc9d98795155a1cfc9d453b391721fc43de87c726f222a452e8847077e4ec673a8aaca75f48a406581fd1ca600aa9d6c2cf06be232c19491ff114d4ea63de87c710b247141dd92bd14b939063f8938b01e628041108a7f0b6e1bbc9d487f10c3a032c16793af275a286c1b0832903e6390401553af8fe21bbc0798a01086a29bc1ac8ca2857708ec11c827505754eb637780f30fe228042db93ad086a29bc45f8cc8a75b1bbc2db87f126be2ac445c8cc8a757211c3c988a8a75348a4222935f156222e49c98cc914354e4e1678361243d4e2e11080cb059e4e349c9939b0d8a1b2c26884d309961694015922926f24d1c222928906c20d7c41f938b038e06a49cfc245273e0c1c9d3d2b727424e9602993a3895e161a9d0c04f027e4e729cfc401009e05040a4939d8af219229cdc6730ce200aa9c9c2210196080c65a8fa727014e2e4018712a70318bc2d3422184424e2c2229380a71703cc3f9938b14d2034404387f1151a4e343de87c727262a4c45d89412736365c6a98a8aa73722ec3f987bd10962eec52b5393907e230c451538b84421fcc3f88a8d059e0d7c9c893818c4248a26aac2750571088607980d1010e00243f987f1151a4e341108d5514d210d49c94221a71a1b349c58a79270208842649228a7171b3416786e90dea2a2c50a866706c24b526aac0f301a2002c6aa939b0ab64e2c26a539b8fe61fc4546938d272e03cc4fd835901a2021c004822126f7359453c4221a71a0b3c11087db0cce22a418f832713421c043644221a71a088416786cb26460c840fd89a09aab1fcc3f88a8d271a355453c937b2716159c1109228a7171fcc3f88a8d271a4e5c9bc8a570f7a1f1c2649229088a4a2441f884715262a3c9c3c3bf1ce94dee3f98d5514f21fc4546938d26f6132427a92292703080c22292890fb61b129bdc7f31aaa29e43f88a8d271a08842ba92289aab1fcc3f88a8d271a4e5c07988e313f50886101844525121f6c36540f3859e1fcc401836326f603cc1109381270e0304062938d272232d49c58067040219cc36283290d9610d426485550ac229a46aa8d77060a06fc3895399a56e162a9cbc8ab11764e566be8a929aef071c1824d558fe6295c3de80e50c9e35dc32488ab1aaa2a4a9c5d38701820884167836301e64e049c88cb5099e02ac9c553939196229a9c8c203271f1114194538ba70219c4079938701824e3436581fb27154e363cb879924514e2e9c08671001a4e1c060822101e64dec1b182cf1daa1b2c1018cb527160c1418189a126ca1a4c5e6538b8ce200349c55387a70208840798363059e1fcc602832d06564dac0ed82030402111c0168bf10ce2133c3cb938301564e1a9c5d0870fc20c144d0827b107e1a4c20093898292163a9c3ca1514d20d5c36186cd01f20ab40188218a70b073c497869ca7073c8c2d753818fe21fcc54680f306c60b3c7b48447088a47d431781e284430d8c1678009017a02741969381221203e41108304a70303cc1b182cf017a0cb4195844717e207ec04e80f9270213247665381813a02f41678363065a0cac2238bf10f2e07ec00480f91d9a4e043ed86c30df226829c0c2cf1b2e26829bfc3bf072d03ce9bd8363059e1fc43f787f3152a2acc7b48d35018a080c0fd820126fe00b404e8fab01263b340b280f31f52113c0c18120a6ff1fbc3f88ab30fe62a54062937d89a216aa9bdc363059e1fc43f787f326f62a545598f691a6a10f41018fa715bd4dee1b182cf087e35341958f6901822a341018f930f2e18849bcc43f109622a294bc619252d4dde0d0819b046d4dd616a82d312714dce14982b890d3150c43488cf26e6120c0a1805304e60ed41d8815b05be179c08f53738a8621a413c805322b20a4415c5371870211fc24082b70286014a3c2c8410e6a1cbc0d382588f071e143c1536f86d22f1a9b6c0a706054dae0fd832ca6d30b3c69a80c51ed2365462c8bf0a6cf01b40358053023e147415e876105014d961f783ed00a523be2c58587028a150402942638152014a108c5d30b9e044c28b805283270f3c0c984570fd60ba4131821103da23bc0dd536386e20dbc01c5361909e0fa473f40498bee20fc024535f907e230c606535d8e120dbc412535b8fe2) (ReplayFast.packedGroup 6 0x3ebc0154325888e449a110c7ef0fe22acc3f98a9515ce033411082031f4e390c7c9422195ce1fbc3f88ab30fe62a54065939b018a2e2c079880304422a1c2658b730b4e1b2c1c89167064a0ca2110cae70fde1fcc54a80c5141203cc51d8b8b14ee0d341108cea95cf1fcc3f78a950b521fc455985ab09a23eb48b8833102da134c0798a3b171629dc1a68cb115ce24e2658c673000a10ec14d8a65196206a2573c4070f961ef43e38003087629941de82eb15ce0e5a8b8c7ef0fe22acc3f98a950b52080c1009036a2cf4f4c9eb4adb8cce2b6a725c6fb0d8d328e06684330661313e26984330862392a5c5c22101e61fbc51d87f115661fcc54a8c4f0012032c16d8b8b16f620145438a230dde0d448b393bd1b2a328a8b3c7ef0fe64f7454a4ca39aca2822192c7f30fde2a543f88ab31f5a13443ef80f31476088419285a70fde1fc455987f3152a134436386cd14120d4c9ed8a0900724f7c24f8ed70c6a161a627c0f30fde28ec3f98a950fe22acc6278a0906a608846518b7b22cd328e8b880f30fde28ec3f98a950fe22acc6278a0906a6088406693e312724f9410181fb1f26288c01c8ca30de24f529f2d39b019a313c50486c70d964f349f2803927be2bbc24f8ca31dae125429886130a494f969cd86c70d9a4f6a9f1c7ef0fe22acc9cd87f3152a03348b880f31476313c50483530442080466f86cd27c64f6e5b993daa7c71fbc3f88ab327361b2c9e68ab90fde288c51d87f115664f7c37c83d315554f7e51186cd27a945c607987ef14761fcc54a87f11566313c50483530442132c8b3cceb150d313e06285ab06d213447d68c4f12713ebe26886ca97170b6c1018431252520161b3936a8d7f10a41d942218fde4f243f787f115661fcc54a8221018a3eac2d583691a1613447668fad26d508863f987ef152a1afc45587f1156603cc8b3822103f60d9c5c58fad100a4744196800902d210c40578005027e051c30d864a9717002c26880af0b4e013c09f81471013186c403c5790ca120167d6832d019624e2110c0f30fde1fc455986bf012a202451d8a230442199c3e587bd1f5d08863f78a0901e61fcc54a87f1156622ac35f9167150e288c0198809100e201451d880311722afc2fb8587092e45c45c581db0406080411090371272032c2d451718e261a3c2578b9510f5459e2658b7b15de0334065861b24524e6c8b380af040610c45b986cb009a04fc86484829ab32dec065939a99db480c8e84ca395de155c76b46bf8fde22e48238abe8443129c6ac8aaa81e71fc43f787f301e608845048a9515661afc6768ca309a6169426884cb22c24edc5438a2327be4f3c9f09171014a411a9f0c35b272d4f7e2d293e299471fbc11087f3152a33b435f87f115660b3c9ef8ca312724f849494ca384421fbc3f887f3152a4f7c35f80f314124f940b593e9150e328c30d922899472acc9618a230dea0d6c167820306520d7c6518a76a7d31afc9f2816b0fde1fc41108ab30ce21fcc54a93df2586288c167861b000e080c19486cb0d8e0d7c3b693cd0df229dc55c8aab117e4f9e39e8e32a7cb1fbc3f8822115661fcc54a8ced27be1afc9f1c2cf06624f861019036a7bf1fbc11087f3152a1afc0b693df0c362fc29efc7ef04421afc67693d70fe22acc3f98a950d9619c449c93dd819616aa9edcd65150d4f5e0b6856505464bb60018007127133b635f87ef0fe2088455987f3152a08043398ced276e4b0c2d293d30d9533b63f787f104422acc33982010d7e1fcc54a82cf1006288c9768ced27ae134c2d28331065a05b4002829b035206ac0e382fd15561f243de868327b3125c2c653d78ce608041678cdf0d9615949e98dff02d648a478681c70e2533b63f782210fe62a543f88ab325da19cc10086bf059e1f243de84cb19be1b2c37c856515564f4c6ff816b24524f347868ab9035633b29e9c56502da0a8c00252ed8d9a1bd466f84cb150d1afe3f787f104422acc3f98a9501e61afc9e984d309962a1c9eb93d914461bd411087ef0fe22acc3f98a9527a6132c54380f314121afc26993cf14ee0d642db92ed10314f66339820106c24edc0df816924520a5497553d78fde03cc1108a090d7e1fcc54a87f115664f4c26993cf14ee0d642658a870b6e1344976893901964edc6238a22a7a71fbc11087f327a54f565438cc98b6e33229e8c0cb0b5d4f2e15b825ca5db1afc3f787f104422acc3f98a9501e60b3c9e593d114460d849db8169117e29dc9e784d325d94f463f782210fe64f449e9c5a715294f4611087ef279617dc9e853cf88664f3a9e8c7f304421fbc0798a09100a201c54a87f11566132c54380330966407c2c353cf97e20b3c1af843124520cb29e5c8b9157d392e00293bc8d7f1fbc3f8822115661fcc54a82cf1c961afc9e585ae8d7f0b3c9e783310d7e1f829e7c2cf2797032c9cd87e09c971fbc079822114121fc455992c314460d6c3f98a951c964f2c2d384cb272e2a1a9e6c7910f1e48a29e5c5a7059e1b04194835f279322fc53b4e4b8fde08840798a090fe62a543f88ab30fb64b0c51182cf1c960ca436586c506be132c53b8a87117e16dc3668cc89c9747f41018fa70b4d088611093c51c954f1e48288eaa78b03345cf53c18c62033436085ae9987330c55153978dea3592725c221088e1fcc7258a930c46)) (q (ReplayFast.packedGroup 6 0x8846618e7521ae03cc51687c71e664ecc31093b90406111445188c311962a4c5348af10e761cfc3a58a8f151619bc8a8872f0d8a124499553b3914222a49bc88cb080e295c7ae8a689e67111c31188a88fe31fcc092888f142a1bc473a8cc304421fc43b687970f323ccc9dc84472766229446188cb15264efc53453bb8cce1be495053b384421fcc4478cc30f321e5c31193b8a763059c16b83b91d0209c412d50d791564ec43cb87992772111c86b53b19156228c4508445088e18849dc4e75911e1fcc1108847151e212c52b883f152603cc516889d8e7e22e4679488f9986049411080f31cea1f6c3ee888f113a4d1c222844711364ecc9dd832727e54d1e453912706624f049d6489d8fb618c4317889d113249c48f6488f844203cc0928cc31cea1f744018891111e4f149d88203268e0cc406288cb07214f169e28220a76303cc1108125198639d444793bb277a169a938c6310c5e49c410193b10fbe0b648b886caa763080c1988ae70b4a3c2a938c2db0006080c9494f23932224a273ac61d24e23c8c73a527180124f449388445088e4ef2938d3d105b622a436092929e473c8c45491271bfe45c42d74f23888a111c44a93bb277a3c8c033867127d20c9c3654f23996a4ed273ace7517ee475445293ef1e5e101c21f8445088e49c495593bb000647bc81f89249ceb22ac5fb91d5114a111422393dc99871fc473a8ab101e628cc3f98a8d044222e46618f2314dd4ebe16c80629e4744d4425884714ba4f545564cc381e61fc45198e7515620f3c0928a1b1986176c1a887cb0f7a3f341754e759cea03cc3f88a33024a286c1108bc514de22fc7918407087e3d7452e4f238fe208843f9935f1519330e73a87f10442330c791934d91722ac2791cbc5117e29ba661c7f11cea03cc519812514360d443f98a8d0442330c558935f178a101c21f8a6f207e2972661c0f30fe228cc3f98a8d04421f1c661913510964fb273ac7f10fe62a3430e8220998734fc5374b8b818a0da4197412584421fc43f98b8b151a187479187f30fe22e2c54680f3146608840f193eb024a29fc93d85a70b52033406591f5275e24b416c89d914de39d455883cf269a22a44239395155a12b4661534d91760f3c3f887bd0f8e1e549d84e75907e4f7c4549395033a0a5c27984f1046d049679187f30fe22e2c54684df024a01ac066912a824b2e2c26f8f23024a135c5c587f10fe6169c5464125a7d603cc3f88b8b14661fcc5468f2304421ef43e393ab155a2e7c9af80cb0b4e2ac4496856305b207cc72788a726f2276409288ab14de4d3473a53eb97161fc43f98a8d03c628041108447088a47d493d8a7f0b6e00ec21a8a6f01e628cc1a98f230b4e16a45ab80cb063e0c9c49693e5156222ec40c86cd0dd24fac11c53ff807608ca791cb8b0fe208843f98a8d1e464ff630e85a6a7f707dc1984f2381e61fc45c582210fe62a3426693ef1e46122c9fcc00b27294fbe2228447000d4e562c68ebb015d3c8e06281e306da3c8c658c1f7065d2e2e11080f30fe62e2c65887dd05b60b6400793fb099e122c9ca93b916ba111494491e911454e5665882d901e608849f78b8b0fe60b6c00781fb27c629e4377939527f14fee079822127de2e2c3f981fb19621f7c16c82db001e4f8c53c86ef272a1b2c3cb879927724fe69bd89fb06a635929f1c701098a2be29bdc36d27b547a631b858699631fcc079822127de2e2c9ca81fb19622764534834d23d21f6c33786710cce2a3c0078a8b27c64dec22293b927ee29e437488190b6e27ec1b680bd26d54fde3809302a7cb1884862537b84424f8c3f98331271a228c9bd88c315254dee1e78954a3d303cc11093ef17161fcc9ef8a93272a1fc43de87c7079e4fdc5fe8e751e6532c63f980f304422e2c9ca81fb041e19cc65893e5065a0cc419991e9088e27ec9dc87970d961b1426486cd26f54f96079822127de2e2c3f9867327be2a4c0fd87c727ca10d418f8a6924064fde37d93f6a7cb03cc11093ef17161fcc33993df15261f1c8e88a6927ca2b6c9fbc95915154f9600480f304424fbc5c5820f1c6a47a4068806b0fe64744534867327be2a4c00693950fe21f1c26a870117fa4f9479953df907e1f82658c00900d211149c88dff23d203425c5c1fb27be2e2c1928cb1001219cc9dd806d088a1e649c88dff25ce1b2c362822f0b4a06a4122914da56e162c9d080ae996307ec5c5832515ce11149de8cb1229a1b2c9cd85aaa29b11149de914c97170b6c16c91710fbe07ec5c553ef83f6088407987f3145a4fbc3ef82db05b224cc26886cb0f32449c9c153ef81e608843f98a2d27be28ac0fd832527de1f8441f8a390dde22e49f993bb088a4e44973833327eb35944f853f3864a2b9c222889b27e54fbe19286730ce22b9c4998445277a4fba9f9d3bd0d954fc615a8232a7df4f443188cb0a7db32a452e53eb83822a8a9f4c007099a4e0a9f2c73f15e14f8e22380c706614c0e3cb9302a7bf1c040fd84cb19be2be43648ae7229b449c8a653dd917e47ba9cac8ab27ba111421a844714d24ee445d87970c424e529eec8ab03f622e445f8a9314d220fc5e2913b1146188c9c653db888e4f5e060832ea7ab1cfc679517189a200ba5c5c6cb1716449e066938c99634f443178002971718742d74ae7864a0cc4949938d2736) (q (ReplayFast.packedGroup 6 0x2ae467a8abea95b2214a55c0f30ff62932a53c849294e52a633b9490a94f21240348009294b51fc9e254a385ba0a7ca50c2510351527e22084430009527639e8ab6a9374d5c4095499957a2c1e0798aab14ee2c1c528549581e652545555497954646845524eeb9dd62afaa45d43f29155256511807b14ed524e76f883714c55246151829b0e61523e00a8a36a85b288c55f8aab15662ae453b82ad2859522ea298abea9071fdc3fd8a48a89f513c55e4b4195522d0455b53cba79652060b681650ba14f2e0028bf127960a6ca31c7dd03514f2e004811d0bad17562ea948328c613fc27884ad09524f2c33b884d0a3a1cbc9e985cea79701ac0368453089e0024a40806d00d600242c59489291618542c587db0b4e4f2c2dc870ca7970b6400481f306ce0cb49e581bd04c60342a46c2d928de02b40e18052a9171f6c6708ce30abe1742a44c1390239518e2ea948328c61a4c30a9489109a3a8aa44c06b00da114c336825d089e16e4a43c2d90e224c9ca438367065a00ec073858aa017402c2d3548785b21c449938367279706a49e58232a90b03cc408425d85b201b403580091d2608043f081a919c60974026811d0ba2156c2af8ce0a8c701ac2ea800d001212c40278533023a518aa41c5d500d600244249481a12a51fe08e81390b1530961628c24a8fb2abc5418ab51d122a42a3dc6cb03421f82a3cc64708d21922a3bc76f277d51d6156876f28e71cfc3d9546781e6519c5484f018fc63c02a38c843172a21e2a37d36528db0d7c180546b89e2169aa34c4fb0c91519e07987fd155d519643c846310e5518e30a85d0a8c31fa4341545f95722afc1ff8aaaa8bb1a0c1ff8a35036a2872a2dcabf28574c247754e29a85638a454a54599c522212a2bc81128ab1f8c3f28aa8a8a720ac4198ab6a5470dd48434cf58fd233d28b7d16f2545514655b91a11561513e55a91a1155d513679788189b9f03cc6e7544b86f64ceaa22d4451509348e5548ab11442348c51c544994462aac5599447a13a28eaa22ca93156e3a245585443841606a2714c7f71c51376e6ed8aa50cba2a8aa1fc82b105a2ae22eac2dd10a22d0c2ea542b8ffa38a22eac5d510a2003484a943f0a1e17342a984b10c8e1924234942aa8832aa451c8a21216f03cc85b543f90a250eaa1ecab713922aa2a1dc6150b9d4d9e55d8ab719762aa2589ca91151632ec54745d585ba21445a1862b0baa2c4c21782dd10a2002484a83ab073e044c2e787e10a1e067467f870926cd50e6a1c88010ffe2a32a1cca430ffa29222eac8510baa143c99045d590a21754a1bc39f10f12c4e16e8b130cda3582a1ac4bb1a652c4e4288b13073e4252589c62b10a22c4c5fa870b286713ec323543181e629344008a90a85f50c451b4b138c56214436685cf085e22ac315843f05ba2144035850f0a3a154c84a8d7f07561f8432492870f3a02ac339819d05020a9ca17943116261f9ca194b1381e629d45898aa8a8673b1ca19882d14e24bd4556543381e6204c578833b147d50c60798a2514622b1c56c542f955e2ad45538abb14e650b63b79188a857143c16e800910a2174c1d5839f022621e446a87030e121f840ce9366a8530fac0295427895a141a79bcf370eee1dc47c6892ca84b0ccc19d832d22ed508e032806300ce3f743f1802f005616ac00785b11a1150860898145076d507e9438648a83b22b4442541b89c224a2a0cc54325bd505e0b481630771505614f8450a827058c04680d6a4b71fec92d47358af2192429191828e671cd43ed8732a823013c0288402a81f03f47568ecca81b03cc368890c9b0721346c1540b839a0dcc1844f7d8dae1a9a4b0c8d11efa258264ac0f306a63252a04c6670b5616a42b08492a80f187c30d92ed800a4bb2a02c5390a7e19429f6c74b19394f7615a8431090932ce3f28cb2a78b4254736cdd50bad1fd63f38e6d0b1d1fbe2f68fbb10e61d4c5da813b028a42542eb8dd50b1d03ce07987f50fdd45be8b78a7311622af29b6c05326ca4db29adc5390af138ae29f9364990f27cc2da8a428fdf321c71587ef14a250149f68a4f11724f74035935b15de290437793c4a4db1e3493653eda7ba38ac3f78a5127da05a45cf53c5973e435c0ae89f3259e16dc46593c4a7bb38ac9ad8c8722ee134c9ee54058c5e18c48bb54038fc20b4c16a802ea803372450653ed8fde29449af8e2aa7d71f7c1824e4b8cce07d472553e98cce1b0c36586fb04094f760798e2b0fde1fd49fe8a50a7a30b541699170a78b4d5c40c53b395ae02ac2c5853f1c124204995c1c90611435e2d385a909a6030c9144c878fea03cc64387ef14a24d6c3cc8e2b0f7a1f1c30e935f114e22a452788ab1196212c4238a3f21ae28f2936c8471151321e3f787f501e629449ad8799080e10dc2208a3f147a321c44b926d141a4cac1df8e74a70f1b2c36486670e2549b607987f50fde29449ad8799190e225c14f8437088228f49918a4724da4cae8628a4ea4db1fd40798a3f117e1ef493653238cce1bec3624f4582023d12643c7f501e61fbc5288437147e22fc2208a3d26b61e6471587bd0f8e18746be8c87149e435e9c38a4a9ceb22fc1ab8d109987134c2d3488f95de2dec318862f24511fce39d8af08fe3199c99142218f921ef46ec412585b60b6458840f38fe21fcc092888f142a) (ReplayFast.packedGroup 6 0x114c0368579296f234ca5b5479939a12bc253942b29764dfca4086930baa101c366952128f2114ca9380651a565144a778603110a54929eaca61156a4f5455d5525aa4e2af4a818812a9df27349bf942b290253bca3cd521095a52eca408689080e51e430195252986184ca2788852a6154962189524aa632ae45438ab318622a52695d36505aa34aaa77c45300da53baa97cab7149e2a4c5588a211b1a2a12a37c2cf28dd54b655b8a4f15623d9c5105529aa4e54a2a95ca65157e28eca848cf2aa533ddca47552781e652ac55e54d78c2a4bb4003800329ae4822a92c6152a471e848f6548f94c22af4a478a1e93c303cc4f0551daa3a298aa90d4bf157e22cc55d551f94c62afca8ec01f14713efe7df8a3a91c3119c47053d5a7aa28daa8dc77714b9546691685d0aa2f298c55f8abb144228e40798014a85721244e686890baa50aa6f7ca431bde2852a8ad365060d50ae30b8bfaa6ff52049bf844f00da3754a8a88432856175aa8ad48126fe113c2ea82950536273434984a7095e0194a89c58b2a23029405183fd0502014aa87c8af117a29daa86ca5725a228b2a85c0f31025542639f8ab8a6ff273434485d5080e212425393c501fe542444b87ef0fc252ec1608091129a24f49bf891eaa1321245fd54f194d2299c7448a6ea90301ac6ea94809fd30b147f454db8af21932a3fcabf0fee2ac28c6c06d08912fee3f085d30b9e0244a6a49cd8baa101c9e5918d10a24f1408d839f022621e4a6a85cf139a10ac214842f0c2638b45fd88d3283b27142c54bfba916180c30a92ed283a48224e6d18d10a217549e2811b29aa173c301839f10f2044c1d593cb080e125c3668bfb139a114487b9415052a0194245849f0946123c02982810d961c3c0e4947ea0ff079483f49cd90a21b342208b01000e27325fdc603080e10ec21f948b0c2a184c976920923de4ee44588bfaa9ab37542468066a31b4f2c8c68843278a50aea448f86a31b4f2c2ea840729b650aca6a8453231a01b414f94f10c2653cca8488d30b1652249e287db0d96208c1c094b509f61c3aa84c4970c0638b4a6294bb26ce52fc44254d5a796125c21894790b725352a83c2cf060953f698494fca46f48dc5135479a79653b46ea855328f149de93b8a32aa0b293c51c8a931ada281aa81ca51067628eaa80d09115255076a0e8fdca9ff0d7c4d054fd95521fb451c4bd381e62f4aa7dc625000e000c8b054f98b5252c62d3922901961334017542ba9b652ec9e585d5080e125c366844f089601b4151829f29e2180c30994f329f2162ca4493c50fb61b2c6ed8e2929f62d06a1594b1155228e43f68b40a9f7162c5b791b9014a0342a7cc06d29e652ec24b86cd22de52f49b394f90e1652c424f858b014a0192a7cc6cb0fb653de9e294f5a91235faa79c4f129d54f2e03593caa9e301b403494ef9baa53b6a6c85d0a9d7122c26a54e9811a0342a73d1c514e553965308cf3146d27369048937139a24a2a71ca7d154a2a8c7448a8aa9c322f451454df94b62b6453054dd86f20c0aa6dc849278a0594a6cd4890b15535630a94d4a1cf1bfc87354d3a9a624eaa6bc8ad1275535600380031fba534e49b8cbb1251534649b89290e863b9aa67c1e516292b465688a4d066a29ca568cac715a153361678c70a997118432854c9a2ae21e2a63c13b245920ee41d88371066297a41dca6510762ae2a62caab157232ec55e54bd81e652f455e54c381e62abc3fb8abca9832aa455b8a2107a628e2a5fc8b9115e2af2728cabd1ca228eaa5ac467296952260449488a97b1fe454854bb9e06298c41d8ab6a9730234068948901f952de41194b588ca1942a54cec710b1529e42188491dd5528e9858232a04b03cc8125463a30619225c2c04f00a210022eac5d5279600145c28851294652a4a3154a38cda1a4ca515463970a17549e58005088221449e2839f10f237542e7860302260b7421d842b052a0a6c20384970d9a518c5a294a728ff51fca15d42b29672afc45b8a74a85722bca15547fa95a522c366947f29632214a1554af94da0f3c51854ada90629443ff8ab2a94f2d14a25870f0952014ca4cc1c3050151fe4428abea8c72e142ea93cb000a110442893c5073e21e46ea85cf0c0610ec215840722de522ca569498970b17549e5800505360a8c5f88b850cda1a4c71c9462a8eb28fc525947514195146a2894598fc61fac51b545195761f9c51c53cb82da05942e985d1109a37525c2cb850cee2134a484b85a94e0a6c14f80690baa002424b86cd1baa52c49e5945128c62e14384858b29124f14414884328b222ac41182fd03b201344e280af06e2112aa2cd47f0c06101c3099458a94b0ab4536547f95562afc3f48eea970b01a414f829b2796518c00485d51baa514425484fb2962529c24b8b85294939460798aab1ca229425c2c6cd10862e14455916f0e1a06f4328818700a52e16203944f01e620a40d586031bb622145c28aaaa8c70024a5294618fb6518aa28d47f0ba14f2ea5885d51baa529c034800d0012125c258804f023a4f143ed93cb0e165144455870f045e208aa28c4070d9a52bc0d588430d9a5144a4b8ddb28c152be0d58843295d52c615194b109e23c2aa58c5d51baa0a8c034800d001212c4027811d0ba23c2c30984d4a93b3b1ca4e8aa895ef1dc457b54af9556)))) (q (q (ReplayFast.packedGroup 6 0x577e38984a909f61c342f18d7f015a029402995df0d725794ace86150f420a7403281c328c157962af8dd4abbf1f743ed84fb09e23124aef81c30b9650cc32488d508f211cc18055e39102567aaf0caa71d7e287aaefc7db18923c2ca3186192bbb185400255db8bc62124ac593c50b1618b4a4455d995561f9455e55d7954e1fb451b55d594a6105451e55d3878a0e62ae8c5ab010e4582ae7c677266a38e2ae6d5c50b15572e30c85d2ab83043408b95c100a55726029825901460192ae3c5ab0fc2032c33b802aab8b173cadc85d6ab8721342e992a90f3a0224ae0cf9700c556fea448306a477378491d55bd86560ca401581fd245156ee42193c51f0e56e60b39488ab6f1f8435a8330ab6b210cac555b393f616c44fc55afab5e56c65308ca7149956bead68f1523723cb2ad6d1c7102556ae1018330996b000c65a8f93066156a631286290b56398c9148ff122c1569e5638ad1144956963ee90caab47298c20e8a4eab431e046d6559fa38e3baaacec5d10c92056ca76559b94b6103c5365599a6160caaacbd029096214fc2e7559594c6103c53a544f94c229cc207944eab27297c2078a70ab232984526841d289d563e0da8a38a9a318ac31691c729a15636001811caa8f2aec5108a4f068a551aac5c5cf255201ac6ea55899106561e3bb8771155956161bb83028acf18542b3557d8b4e55f42d5557585a255d2879c43b05ae43caac1c8bf14e91a0e0d5868310265606523833b146155fe1278736aafb1894914557b8fc20b7c16e9160aaf3019422855779f4216b2abac2dd03a955ce31385a6a03b0b4480e557182d248a2ab7c73f149555b63b78dc8aac3558451d550daa1a2a52ab5c6891d261bec757878d29e6319c365550f8fc23b8c16a80628bab2134005851f0ba952cea8794b2aad30a54119556797e21b2aab2c76d0d95545ea909516aac7051c0a48306aac34b4c519553f80d654faaafc3612a0d557652b80b513e9556e9b2940a88cf1194233864eaab306a40325269919649a2aaad5552aaf22e445e8a72aaab29d445f8abaaaa70b246fc55519522293451b8d6d1409553e50f93bf14e555361b19506a9ff0b3ca7f554b82d2059403182db012555261e283bf1451551e5588abb182a2882aa2ca5b177629b207fc5e301fd550e9b28302aa8307ec365553f80da114aa9eca632a23293c53a8ab112f22882a68d209000e001400194d0a9970b6416d8066a38f515455387e9157517562ea85d89d47233c7e94cd7a93a215a4e6c64f08ca208a2eac13d02ca047207fc4070baa273442680ff19ae1a24a489027094e4f2ca7d91c720ea019c49e893910563a8c37b87a3299553ee42691c7113e532e71c83a70fc1471e42685d307523622813c3c307d20fac1ce80530a661cda80ed19d060d335e07f89cd109a335c43c83e907d60e7c80e805299af532c9e580ff238e335c83a89cd0baa101c813849f1252019c49c893d2a22003ca7786fd29f553be49c87f9127a20aca775511a0ea4582813d3cb0c0621342039029204e175c3b6856522ce0eac904882b0e6e19bc8fa87f71115532e30b91c699af471c30180ff139a21342ea8407092e0a8c2158441053610eca4890b919ae409ca5687df0236145c81483b709f64c148ce858b0146014c1f49045115623543848d2323be51228e3d3cb01fe273442685d51b062cc410885d30b9e01944948067049e0e7c81488792412471c49c94cb1c7219bca7dc4e123e9532e49c806500ce4824203876d2995471e2ea89cd109a03fc5988d8300ca019c9e585d3073e21e490486cd1b0601949e58067005a00bc8a891f50caa1fa424b91c6a99751c45ad8fdca8e31bf43d15027909a1ccc1d585d699af0a8c571806481ff273442685d5204e1a243499491094e4f2c25684af01fe51c481384a70baa12b49e589cd109a1a24a488693095e03fc66b80032556101c49e88312996113c22985b91d47000c7ee80f32a6503fe4269491080e174c2e78ea301fe047428e891f009a04ec09b92a710f238e449e883129f6113c229946f184a3f8aa7dc84d0b9e147444a94daa8e321cca3894fa9d4721347518002a90305942e95027939a21349e59027290221e443992a908c653ee44b844ea903409c4e693cb109a4aa4a40800329b24252a40c603204e17544e693cb2996114c22784072a22127ca7d893d00ce24e49dc8edf0b721fe4a405511909a40a42eb811d009e013467f92aca99727349e5884d26ff185c954d4d90ba5409e2ea89cd2796213424b82a305360a54a4892a915c6409c32987df0cde145c03284ff09e213ec982858b2912029404380a30ba616ac02986030c2e38a49bf870903aa0a04a659045119a5442a65c8d329954dfe2c58087014a0a7c366937f10e651c4455844b065a54ee199953714c22af48088a72aa6f204ca5ac7e70fca28c29bfc0a5052a0a7c366937f089652d43869521046606aca9b9539954e2af455d84e1155d54dea288683102654d6523834713fd4dfe04380a5052a0a6c14f8431065a54441178390a5530a8c79292a8939b27349bf88510d124f141d487e0aa6724e4a77c6032903535c44254798f024efaa32c7ff299d50ae4288b3129aa173a83ac0030aba064e4289074831f063c0c9537fa6fe50ac4219464a8574dfca4089cd285612b425794790b72) (q (ReplayFast.packedGroup 6 0xa5c140939d2c5f014cb16c0a9273158ae46a8646a22f147488b56298492589e1598280ac3f524c48f8065128a1074a995615a66a5562647d0db05621a4c34480ff2c22323cb0f84af0e2250ecb0996152c4a0b64993933503515896015802d2271323e86d9521109a0ac434486fb1b2e323ab11c2d900c9588651d834d14ed5706ae09488ac3f436c46a9611109a0ac434480ff2c3e3a4c25787e10af24ebcae9561fa1b62354b0882b101fe12bca1d96132c3b15e4ae9c58b0ca24a1c077809f01ca0cbc993802c9e270b3c1b0830098bb436c15886cd18ba574c78986fb2a4212bc9b2961ba8a254a2789d5d318ba436c15886890d9a584438884af26ca2134a1d961309ae531c3f08f1324eb022c2c54f13909a586c2e986032876549ca9082e12b9e1db47898a6115762af441888809e275144a9395210b1605140578f1306fe2b2c93a833b18a9531e30994c6ac3704ec6cc55d398ba213415886890d9a0ff4ae98e932b3e306ab0cd0a11499567e16982d52a1e567aae9cc5d21b60ac434486cd2ba5585e53b8c4b14a1574e1fe8b852876584c60d82d305aa567e0329608a98f174ca6385ac98bb213486d82b10d1203fcae98c5d0df6567c9b282cf06be14cc19486b90e5d567ea908c8fa8a2545c3f082d905b6583c079893a98bb574c42690db05621a4c34480ff2c221c4464794112876584cb0a959f05b23172b0ac367000607dc82182b5017a4ffab09d43b109a1864ae085d2991f21349b283ed059e14cc39b92ad033e323ab08c4ad0561583e7d682d905b6247c9688932a877213428e943aab3f556499a82712b3d556671c91ff2ab21e8ab06c61921fd574e42682b107fa365c1fe8b8521b6235442682b10d26574c388955f2b8a0514055851d0af24112ae9c3fd0d261a2407f84fb2866194430c86150282100482282712a9a0d8c71c80e523fe0cba9cec03b071608ca1cccb291405099e3dc82670f61090e1cc83970512090a9bfc8312ba5436e9bf862d1092174c86d85330562056c03584ad27394dfe424937eabc7000c08895e300a5582e1e78a52ac133f7490491ef189645da62ecd9105b60d9c62e4e8582763a125e7c0f3179d37be52b8a4314d210246f7560395622a4c4b68a84a29305148a4559f80ca0962a9dcdd52bca18ac45353c794c2287c5578a7312f229320dcd3c703715296a528a18aa6f0b245264f27a3da3c2c62442b1856217b44218f271ff240a427d861920da2e92a77c7ed05d53c9e15885ed108603fc36694ef2c0621e443992a9227e22ac30186150c2635fca5e95c5028a145c8148053210213fc13b827b04e2567c386953b2b9e4b14ada87df219654dc5308f27157954deb04930526ae54daa9dd1ff2a7608caacfc2b10bda210c43c94ef255235fcae28517210218541dd959f2c16000c00292ab1fc63f747ef8af5125158264a6892d25ea24caadac087005553be15885ed197756ecada4683948e292c65d8a4c85631a0c42685e305621864acb85d309f641b2158c6832c0654842f1884d238e03fc36696090c2a184ca5e94ef0e161c34a9c941b09fe13ecb06867700ca12a42c593052b8a029405187270e5a014c15882a503ee20444099607145a16d44f8560d8bc62134a0d95b70a2e54e4a5e9521238e162cae482a1052e204c19982332c1a014c0de806501161f82b06c13f028a194423e88d4ab932134adb85172b9e38e412495c8ab6f1cbc14e8736a9df1a0cb0196090c2652f430a95210bc621348e380ff2b3e1c4c254960b000648a400293b925564bb4a77801f083a24cc4a282cf2b6d582e33787912b9e38e412495c90b15582634185e3109a4aa2b03c33b06a627cab02ca5b1b5a291ab01c5e3109a185cacb85d309f61924b00c15b255157fe3bb8a5d194e2922afed5a7102557ee0de8232a837000c90491f5000a506c97655f984920194afbc1f103514bf600192fcabeb573c03252fda41247d400289290e964bf2af9c1bd0351570603487a32b81570e42685cf0a3a162c95495c32be301a43d155e38f2a092471c55db822e018a9d7c2db275d56be3a58cf2ab3f21343808e930cde40a4258959725be4ad4027879102ce5632899d26d0cde3a4c899862d1126454471c829923d9314662894c4996b32d4a74c1f706520cc41b694e8ab231e640fc86caa5e722a4af285ce8d0703fcad785e32b16576ca9094bb092e1b343ee95e30e02162ca6192f30d06180c81c959e8d071c04a618ddb095213ec27f9521238e125c366959d286619246ea88d5030e11e4239847b031201b402995ef1ca202bcac88009041a1a0c11955ef83920c02af6c6130b4d4bce27d95a526a2021c46a802b0ca250cc0f992f30c263b6aaf1c7db096214e4af155eb954e3b9455a55e38e1640a4a9094bb092e1b34ace86030c321854309952329e652f40fc86cb0eda578aaf4c4e1148d4d463ee95a5191e021c9a855e795a250baaefd5a50fba0d84194822303e600b4043955eab5f03fcaed95af0bc6562eac593c52b72162aad7c71309f613c438686cd0fb61f74aef85e31afe579c36595e52b3a180c30994bd2b5e0cc4194808701d23b6aad7d5212b5d579ea90870d0e261b34af386030c3218543099523297a080cad7d5af1ca1579e27d959d286619246ea88d5030e11e40368189015e0024043832b0409) (ReplayFast.packedGroup 6 0x1c1437b86892c321b34a59937508f651e4a968abea8f352b47b2947925a254ce5198a0b145225e45125519ab8a4f146ea84d980d6522223dc25d2c321a2437b8705124652cc71787dd0d2612bc9ba83fd01fe162ca8c847b09b151e65078a5d14ca294ca3c8a5e8acf01742e585a688f72f9c066847a89b31a2437b8705296638bc3cd870309b2159aa8cc0a9013e0dc46478053005a3fc40cf95988acf162c3ee84af0e063fbca0f94630ba2159c30c92870ca2207419580872b79507e6ea85cb00d6154ca0f5375a966213471791170b1657042e9860326ea2afc53a8a4f292634529bad4ad1dbe3ba47b24e2f8fc20b6416d893d22c238a4b074923895e097438286932c32248c1bb8d2b28de4d94184830101560b049ba917305a6247c492800f128a24c420e804b8686012a491c25d0e061bdc34986892c3203fc49195331aa21c0c37b858b237202b471795190c52189495f84d70b5538be38184af1c5e518e2bc806b0aae53b2717c58b014a52ec37b94ad29661c0c38294630c06560c7178f649aa32134adb91171aa154ce07f825d0d121a4c37b870312461c14a998dd500d615742a9858b237202b40c586489ecb29945598f65144554ce4268eb91dc654ca491cbbd059e0d94a8387e1015602944268923273a11ec0684923909a172c02e8dd50b4e248ab0ec81d06e24112a8cd5190b51586607f94f704b9585e3a58d0cac231c9c3f0560d9546286c53789911465582652d923716ce2972afec973149d577e3f491c4aba728645368979148d56ce16783652a0e1f840ce89a0ab4b25e48bb558394aa560c52e5599857a0a02ac1ca571d12297aab0ca6f08122922a99c925123e25144a68979125954a61569188aa2f175c7fc8d98a9ef212446390bea9ab45cca8a54cb9dbe216aa63c76d0d59521eaa4960b144d513e16a893a84bb178c12e5351818248a286dc8b92b0532ee03196088563434c51e425d856232ec12e4fa98c26173a158c2b104ba1a247d486fb21b6287c89f8a61108621e41dd8873115629cc0929618a1b73ea415886fb04ba1a24366884310f20eec43988ab11a212bc8408125204a1f9c5138a29141642845124125824a1f827d4c2b121b60974421887310f212b445586930d1203fc36694c31e4e12bc5ca8fa914c22abc55e930b94e649d63bb8d709f53210c4398879172a4204a6188ab1f524c2c93a87e71452103cab0530b94ba289c97a8a52a4eb210c4398879172a584c88b84d7298e4204a6188ab24ea530cafe5275a22e20444098c5d06663e1c054809f15ee014cb1195f89f5b20dc8088fa311013ea651d962118a93c9e2568710991f0ca4074833098bb56cc4d685b514f1097e442825f2b252bde7c99229065d097e3c0959e84bb49d462e90db0562097423d825e8e6b158426b447b8c2653b46ea855b0b4d097e25695272a421a4c12f84af0e6a1beca98858b1f5252249e287dd13623c9ca768dd50aa601b43248187031211e423d80af007608cc004820c93634d946774735895a097ca9094bb0d261b3439a8a61156a2af457b8a4c8e6b549ca9089b1191e1cd4a284c8faa4e548464787359f521cd2647d5212a511cd62578d2b26ca53b479387350aa6535432482d308f20c024d8d5211446294454a8c8f068a26c27d4c6031ddf3bbc6788a5e84bf12b4366825e9e4f3ea4323425f895e097ca93952114c22ad455e91bd14e5097e79395272a4252ec12f962b1f5315e42a994ec9e4f585c55f4bfb8c2651aa12fc6031dd1097693a8c5d21b60ac4349868901fe097c256825d0e222fec1b38e632c4a3fc4a434bfb8e22530c46a8bfb018a35fc3098dcda50e192a5fdd4bb2b4a432c7d682d905b637345fd8065123e103ca99425d8d261a2407f8fa9019600ac16c825d1baa548c7868f270b4a53b27d4d60d1f52548ca65833084bf436c93a8c5d056203fcb08825f0df64c2c2c5948926a24f12985d531297a548436688d5289e53dc3ee95a52bbe5144985861529da154cae9530ba45207dc985425f98ba436ca9094bd056203fc344869324ea5844257825f28de5144a4787112a2e583cacc961d2c3d58ce52f801f1469587e38894bd2a421b34a91820326174c2c19455998d9a5662a89c08d0055097e86d82b101fe1a2434992752c2212bc388825f2a26587612e961bab6a162aa89c8d52c39097e15880ff0d121a4c86d8c5d24ea584425787111bfe583415e952304be544c033560d9bfe080c03282db06613ec67d88a64abff332cacfca5d081e29ba9cec16b273949d6158927500d612b425785792c1949d615890db18ba12b40358dd5095e15e493a5531aa622af29cec1630ba149d646a8619273a17427ded5ff1101323e55e87e3157d317686d82b10d261a2462e8c8f24ea12bcb0f8c1b0d9a1bec749959f2a422134b0d8d2b1dc64dd4a018f27123e3ef44a2561f85621a2486d8c8f24ea1bec42695210d9a543cb0d559faa422134b0d959f262d4e760ad864ca4eb436c6478c5d05621a4c34480ff0d9a584438884af273a584ca90884d29b2174c3f09275109a1f8488b95272c3e514417095cf000a1db414b962900a6061c23e8333102658cab0fd527109a3b8cb0f9374ac67298455e8dad1499445e4269116a73b584c9ce56318152162a9cec84d28761f84acf927505c258240d281a12b9e))) (q (ReplayFast.packedGroup 6 0x1f840d194a2ac47097407f9622ac8f097442886891e56535ab22c8510b9e174c299811300a558de525841514e158d655a8e771575535e12e885113a203fc366942b1c46064c7fc893b126601943f3956b01e6185c40988ab10e6535aab5c02b005a0ccc19d832f128913c612e885101fe58dc74990b909e20b7412b8005284b04641dc44f1ac6e19bc12e885109e2509458887e0a84b2144b1f513384ba2144b1a821089e358dc278956b04ba42e43378e9310a2274436694fd2a4244cc380902909624ad40c98ff90e6e24ec499802d00560eb40799425102544ceb1b84f12ad6097433789d10d9a53f442891332c7f0b7c3f05133aa4224ec49989251ee303cc7b844f19d2603fc899878d09e2393c26a556bac6e0974ab582dd1b1155aeb1b825d2ad60f0c1f483eb2c3f12bc029556bac6e097485c88510cde36d4ab586fb13a21b34b0f52558c064bb48bb920924aa47bab0fd52128a2549c6c482df2c3d55ae07f878d1c9e55aab1bd63704ba21449e2811b2c7e534ab21c6731e5559062b085650d9558fe33982dd2c7b21443f054d3892e534ab1dc2dd2c7319cca5081ff000958de12e885101fe1a249e2811b2c46548c3f0563587d221e2b15c24b0351588e428861725e5548e16e9522ac3f3ddc49d561985860f4c506561395662a1c54a8a5121062822b07c8af1565563eac78a20a17f22ac85f552380ca019c0319522a9c71dc455f549794de10545244e5b84ae0ee24e8c25d10a203fc16889d10a7e16142f7919d1cb64072a11c76d18013e365238a6d082a525a4e8c25d10a2508cb078c1705a2125c6bf80a529c61bfc3f08b45124a3e3449489d11279538ea118d7f014a02b407f94f723720974428960f182e125cb0990290962565c7fc8fa90a721854a53803b182e0b4436690bb000a09441d883db05fe0bec82288ab0fc21c3ca22949d034608cc15394e30fd23bacac387b2ac270b44254919d00a64c34a53560f85a2570aaffc2d107b64a8a700c76f1c01508e07f825d10a2305cb07858b2bfe0294b0990290e26565c7fc86170c2a586449a893d284624e2b0cc2d10ce606fc0fa94a0ac27162caff80a5015a0b4442884970952467402983b1049e092ca69560f8b1657fc05280ad05a2214438584a9233a014c1d8824f0496529c30b942aabff0b4442895c38d121f82ae0c00503fa5282acfc93b00ca019c03192fcaa1352cc55f8ab3144629dc55c95090ede33daa50d4a10009566653f85b11519545eac3948b110111ee96f95b70f45097612e847b108617b4ae4404b8592012aa53c06500ce018ca0d547995622aa45108a4f0b971ddc03c452989c2296a23dc25d08f6586407f84970d9a178c6bf85cb0dfa1bfc81484b12b8a013c29c87db109a5674acc949d0c06185430c95230a5253f4a1685b91c5a368c7779447915e2aa47728ab6a85b1f7441486cd29662d04a168e2d1dd150b6b0e8e2f84060ca2294cd7f2b8a56743019599105214a484f8e2d29663ba45a0c84d15562afc3f494a68b9709746bf847b0bc6586424b86cd0b9640a4258870f2b8a14e43ee959d2b32180c30a8619283638bc5a088d3283f0e044114b41909a53f47758e291bb620a45a0959b2b2a1384acf4e2f814a427c0328b852895172e12e847b0bc6586424b86cd09f61c24a1685cb17f6234c2dc8e290ca206246d194792a2d368e5558abf14462e96b0b8a3a8b9750b412e870909f635fc23d85e32c3203fca5994470b96028c09f86510c92207430a86190c26506c71480651fe2545a2e5d61908f60974384942d288e52cca7e84fb09e235fc2f180ff092e1b347179519174a1f742e5941f2866192440e80e50656368a717d61908f60974384942d288e524ca5984a909f635fc2f180ff109a570cb09943b0c06184ca0d8e291dd252ccb0e8e2f1fe21f7cad4d5b52211511e5558abf1566511c511542d84ba427c12e8d7f014a11ec2f191b909521c2427d84f12c321b34a5995ed1c5250b4a4995a92a32561ca0f8be92b3956a6426961328763b8c032941aa85b50b449c884d1dc5545e9ba8e1f2c1151e645795a32a092e9636694b3174a50b46d1d4792a592e96a5986cd2c3a2e9441487dd109a529c194832b1bb6076c91685d10c0656a471496332bfe2d025d2d517065648b42eb452980a20b3c1b28529213e01f45c2830088f7586412e86890dee1c1423d88430bda1fbc43c84af0fc2368c455858b2a320514045911700a62c44ae082d91f2e2e94a568f650eda180c7188a53237e28f2ae4c8cd10e511ee2f1847aa6eb298c5588f81149d387e9688a331f022892491c7770d59159e3bb8c3e88f712bc12e87030e0a1bdc3449619124611ec70f858b2a3216e49ba856728c65666309959ca6eb162c04a87030e0a1bdc4698ec31fde56649ba86032b9222bca2255c9ab32561ca5694bb11014dd62e886470aa6375270fc84d0b72445c2bc858b012a57042e98e1f1156194430981892b3222bc5428a21152628e45279375140d5666acc8a949c3f445c26b95ed1c3d2d2e5058b4b1449387e42691172b82174c3018095295a15e446996130ca2061c0c480af000657243b6960f14c62ac45428a2115262afc51c8a4f140e12ec70f8014ac1f52b476f950d110256665118a8714762944504937580660cdc05a85b301bd11ee49184af04ba) (q (ReplayFast.packedGroup 6 0x18543098007297a0ad423e833306e60d9c9868e50a63b03ccad6530dab5a56c212fc25f11014bce96f8abd116e29ca96fc8b32791396672c825d10a212342eb811324ab21e4251931c9cb342fc30b825d091a123c42882850bae3fe472c51e1a33a0ec272cc497094e471ca4e86cd1cb203ccaf54e59894e125c9b391c7293a522c72e81130946014c253849f0e26125c8e3949d01fe1b3472c91e12bd5488e7728aa6a3c3214430a8007048e0ec416b881305a2579a72cc2b70c2a001c84c822f1cb211fa899ccf10b9942661239626a0eb293420a8a729dcf29b448e8a469aa306d467a4acf959e0d041a28a10968f16c453449d185261b2a496c2052c811736538891d14950a167fc91172b6e001a12ec0ff04ba2144142892d115621cc2e68b310b9e591445289d1286650ac6ea902905ba2d14125806d0d2642624e8c25d049e214407f94b325be0f7472a45cd850a03fca7b825d10a224b445588730b9a388c7fc819313a203fc24b86cd168e0b745a294b30f361854002825107624c9425794fd1aa2348c4578eea9aa30ad4a6b45cd81fe0a14a7b80ff04ba5924496828523c252cc2e6907503262d1e49e88af12711736a1d892d11560a1412e885101fe1a2437b870308f614cc2e68d7f0af20ecc32882df027e2712496c28504ba21444e880ff092e354477383bb125a173c2e9942b2c8a2d1c6ea83a5168a0fa413d806d2132565ca7e87091a464bcca4594a8a1331a243829098925b0a1412e88512b92097477388511aa2388c2eb83a302263fe41dd828513a203fc4968b45226618ac00295c32c7a06740d19255092e488c3848d23105a28d45568aa5213a287292ad4fd0776125c91187092952348a911c4b10e1e01442028fd1056a0e049ff513384ba21441428ee71aa2388c2eb83a301fe27441dd892d168a180c24b86cd22660ffea45945f2b0e2204a3f87f7155a0ffc55151338c061b3434486f70e0a36d489984af264944cea56948b2072542284ccdb5288524b67118193126e24cc033893d105a1fac899892d29513b9e6a8828504ba21444e880ff10f23b9ca15964505ba4c32773c851092e388c0c98ff924aa18ac77382dd24460012773c6cd126e24cc49e87eb0e7e3b9c496c9370e7e019436686f70e0a24b43cf89250ede33546e49098a4ab21447118ff922660b74aee51339c46064c24b86cd126e24cc49e87eb0e7e3b9c0c989390d9a1a2437b8705125a24946db8f6712893546142825d10a203fc6a892551662173c2e9821122662d1c08c83a504f651c4b0888a8a8e3147412e92df0cee58e4b0a52df8a3a01948ca8e390d124b7a92ac28504ba2144ae480ff1aa20a14a7b91e181fe0974b24925523c2064cafc92df8cde529a8f0d25501fe0974b24828510a215746ce90290dfa47843f0525581fe0974b2482850d121bdc88b91e11b113546142825d10a203fc72a88791aa22cc42e7821100ca019c1278c2129ee46563d194710dee40a26a8c0ff050a53dc6a84db9875a1cda6a8c0ff04ba214472a82851aa241d40c985d7294e19bc6dc8736a0eb21442e6902907661bf416f94a69aa303fc12e88511caa0a1434486f70e0a445c6da8d510a6617341d983b505be093c12a806300a60ae492a8d7f11a64522142c25d10a203fca51828520ea4654108913307ba55528cac8ab10a221cc85fc6172a4141d6455885110f613c685f9520850b528c278825d13a203fc36682852ab2592496f90751b3a064c49d8933125a55ac74a5075892e57e4299931f2c92514483a91952b3d4b7e278955901fe0974a5182852c9221444e8849725be367443c819328a2567a96fc4f12ab203fc12e94a3050a592442889d1092e445cb25819308f64b7c49d893311261f9c43d959eac97528c278955901fe0974142964910a2274424b85cd10f20ecca2882df2b3d592642890bb0b9a396a6cec7df10a217346ce4e5585ba3952aacc285294613c44e8825d01fe1b343448693222e5924afc8533263e185c83ac8512bf2173472d911723c20ee4127825500a60514b25955920e9592ea6194511276592c49951e185be0e8403291e0ac9321441e196490c2e514442894c308f617341d982df251e24ecb25d56b1025592616e82571cc206a2b23c0532c4705142c555f990a2175c1d287369cb70b7472d555982d6024a8cac62d05be046c87a9074850b528c278825d10a2274407f84971662173c2e982112266147408c824f28a20a148ca83b105ba24ec03292fca32b093c08c885116622d1c13d91952ab219dca535195a8a20464428919525fa3f72142c9d1294644cca28825d10a208441278b3109e203fc34486932c460a141d8828105ba0b5c15b893b125a569c56e428590a2173c28e85d3023208441278e3923fe2cc45a383dd2bf257cc4a68fdd23ea0a147f1562384ba528c4288211049e27448999451166213c407f962307620b7416b893b125a24948698944ac47528c12e8b471b11535e0f882a4a947588c12e8851294622ac4399520a94713c4b23962304ba535c42889d101fe528c7118ff92c9221e412e885101fe2744278964729ae588ca518e230bae044c3858ff92c920fa42548052ac930b74428849729fa522c9b394a9077657761d882512bb9528e16e88512c8a092c1d883e904ee54e438681bd0e1613fca6186cd29fa) (ReplayFast.packedGroup 6 0x443ca90964f2a72471c385870d29861b3427087772dda515c409833316625b3c2da85e3140e46e40c48037147203ec19d8a4f018200dc0c485e32372431c44494532926101ca1d9229056a07dc119847d25de06f499295f9895257e2598cb31140e0d4cb738a389663184c199877716615bb6270910f2a42593ca9c91c70e16530c36686030bc6515c40996e714720d4c50396eb83125ba632484fb2b3d5b9eb308bfb140e16d4b674b31831200dc88580fd01f6293c04380c3067628e46d685a714c6131c261802f166248a4b72c1f127e15b8e21881f7056a0a944c6823297f72fecacf56e1867632e2b6fc25703515b6633b81a8a21f2354a90964f2a72471c38594c32dba5b6436696df14da443c51856df89c25962b6ec5e32cc235fc2c380ad09f64112b6dd2f514615b665518ab1146629bcb6bc82b12b15b561a689f0a4eb29d493a8a62ada704fc0a083029ca7394c8b94b3190a207240df85ef2c822cc4a5356d18bca15dc32356cf89c22a4ab15c2dd2c555ae65558ab30caa5764b5c56cd85ba0eda7cac16d1f295b2e14d83b2ad93176c42f56c78e76349ab62c3f310f55b0e992842b09055b061b981c9046558961b38b831cc658925c1c2d917055afe2f18fa92052567ab5ed3252d215aee167832893630b4402883e3039226c47899074ad735a14acf56b782fe5222b5ac3e303920b4418056b38ea20f1c48a56b180ce148ab57c5ef2ad6173c28b879d0b115ab60de824d05015aae1bf96a98312121ab53c6750a3e25f2b52c517217508464268210ad47420443b56a1823241bcab5569f909a5a7a78cc67705ba3c62b4fd0bb1caa5a7628b9324ab630b7cad8569b887a10ec7ee42118bde0842a4cc24d29315a662f780ad0b155a5e168919d2d215a56039807508b53f7e0018fde8a9315243535429ad224d84a145693a10221e2b48c84d07660ec4089968aad1f1d441e88914ad1b0d7c16784c709864f3c73195bc930b19d44c2452f8a5e19f2b45c24f00a55a2601380250d555a1e28b8544ad0b1b3424b8d1f07fd31061378c40ad0702c42d6568182b604dc0c5567f880e2d62b3ec0cb098600ba9c2c051270959ee9ac8b851e2559e61ab835913dd59de51592f514cd59d62f68586ace759945054973943a292c4b98a70a07b0734334903d0d3959c605e802aab530b3c34e83050cd619b4ad4566f8d221d54497566d8cbe1a9a158c2b1141d59ae2e785d90bd248b2b34ca2b06762902b33c34306252cee59d8b6aaccb0d441ad89f0acc72824b30c5e32371597e34783fe81ff567c34780fe99330f1464c565d855a428ab2dd3250d7d596651c92f514e9595e51c833b149d46feb2a882b1562293c53a8777237d595644288810eee525ab29c3dd04e60ec2b28c5db1649593ead6868f2b3d59362038b5a8d7f0b5c35f5075a0ea2af2ab5c5ef0ba52c06ab58b00ac972a1425d8a92963f0fa458f5649880e367ab22c43d087600128e0c2df238159062e985cf0226144c02956398bb6215ab13c4b31a6558566998ab6ab63046cad88b30abf317bc2c355eb87fe1a72af3c64708e61922a6bc97529ae07429b6c37526d93f760018fdcabbb00140038003277216c449a519785ae465a737d4911cdd491e92381d0a257001c914912a9023204440c87e314420d6c50355bf839e4072ad8d06f0bdd56b61ff959f8bc6161aab5c51900cd556628c8006aa13353c1db829b04b553c65588a21157629d460ac3571829536613d8404a9af09ec1da54cf800e04642ec54c994e60f3c51b54bb82ba4b3a985d30b14c13bc67788fb0a94728545468a8f148607946fa547181e62abc3ff8a4ca8d32ae451a8da514e1478680e82d104de4782a16c65d0d55460e017802b0b59455e13887369db752b45598a231572533c5284e51a64a0ed2698c7fd1a613146241881d08f9271614e82990d950ffe2f180fe84bb394455d40ff84ba002c246848f26ce0ffc07f848d001a50ac0059183093e128ca31864887ff210c43c85d71ff21f841d1915681ff314407f94f707fe0974246848f26ce314407f89c496830ddc18049c5a88601b424f84a30af2129c03494bb0c06002c24b86cd0c26162cac589c5115620744698b4128d21c3c3668b410fba184c301942d01523b6c1958e2d1ddd27164e28650a8d31bfc931545f8aca1e82a21c6150c32001aa0ec2d10fc14f26a788a7087ff097424688510bae044c62880ff29ee0ffc9e494b287ff097424688511ff21854003848f26ce03fc62894f70bae044c30183fea4c738a481c49d1a83a498a1ffc48f0916125c36684a7093e128c02983ff048e1c3c3f083a32aea0a0414b89d087ff1bfc1ff541d9dca343450e53ff87620a4423f5099a64a426402953c991a6002ca0e5367909a0a124e2c00b0b16208c09f89c501de062a986c84d2b6d314612e8c51001612348c19469091a17440068d832856002c8c194d900d64d6c32450bf9156192a72cd1572b7d39464aa8aa698a30974246800b1cb2314442185d71ff25322628d0bf04ba394424f88490c2652f430c8615000e129c42688290c06123c24584970e161c4c0fc8c510d953bb63ee92529ca3185c12e848d0bae39640058eed026e013c7fc80ff094e394446a930d09f61942986c8d50c2a201a728c00b1dda04dc8ab8e51093e1c4a728c6cd0c06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d9e0018928aecb0d245b55763915e215abb0d2d114615d7e14f820caebb1ddc55f575b8eee2aaaaf8c06b2be15d662a1876a9dc319b477055d3aba6296ababd5870ede2ae2ad4c68b0d0e56a2baac7612b595d4e7448a1caea3154cba7c5310af15d360589084ae97213428b85e50b9d14a62948a64ad73000cb5c560dac1a2972025c41d00955d2616793cf2b795d1e1b28ee3059e56cc3f091090cea56d2ba2c5a709661712ba1c8b11ae15d0600580cea4ef49dc51d55fd94c62884afe8a74ae7f09d413d8482ae0b22e4b824e218bda3882b7fc75d2dfd5c664249719114d5cf645c8a62ae7722e455b4f89ae3e3e22b9cc337146d5cde6ae8a36a9cf232ca7357358bc6173ab33c0b52ccd5cce0e58280a83350645c45731886e10e47ee572f8ebe071434e572d839e1a724b9c97315595cae0e6955eae5329c41a08a4aae4f1dbc546518d80d64632b92c06b0016146408e85d8ae370d644f8452f8d9a542a296c52d0a5d5be6518865514655ba60e48f12ad5f204c42496e92cbe5abcb8d971f2df15c8e2af879eae43158c2af849500cd5c7e03580690f3d5c7646591d4ae375ba4b2f8813109222a4b8cc5e32db53a5e42487931d2d5c5e2f792970b9d5abeb5796e8ae2b061432456afacbe204c424903b2d5e1c42b89c72b03515abeb5781cb1f21578eae795e300c940f61b9903cae2314744be558b914a0a8cac5570f963209c4200570d94da312c523570b82be05a407d55459aa65512b84c003000a1d2c494570786e606fc184554386e6550aa0cc51728315ba6385881310922e642f192a902b65ba2954c5e310924aa2b82c43708724822b81c2b708f95be62f191c0addb150c2e7542d83ca50b2b73c437114d5b8e42484432b62018ab6ec5d30c9a56360ad81372b195b6e2e9858f02ca5222b68c66929221cc4847869cabf31474afc4ae595ca2932b5cc005000e24a2b4cd02b0b9d5a1622288a2ab17111c90454d38c2e17a40c3864ca8a70dfc242530788823c640325101aa9244028e0c5d3236752242c742858cea147c1424da78236369c8e04f89887218b44534d13817e00aa5fdc849112e4c1c2ec4b31849e534c58789389027593cb5c881311562cc44d888b712ba29ca4d8c8ab25be25762f38eb31f11204e4d8964f10261c2c59885ed154e52d48dc89ff1a262a8c4688a6d17f60d6454585b512b9344e2f6884310ee21cc1f390810a8214dc65bd5c50b1d26c640987e52c9e1c2c59885ed0fda28dc55788430e1a35fcacf80ad07fe1504b718765156a562c4d891a090272cc4b27870b0e1a530c4098aa715461b34a298aa5196e27fc68991b31461344eb7696dd14d932de6898a6d2db6344c3668379162a076c53691a1196e101cacd8a4705a20ca2a29c6cd2d0a28c4a298aa32d0a28c468992f514d95a16b718d01809a5a62409c8131a025a1459888430bce5be2b43d6e70c914c2e58285f310862c7443b481390262abc3bb96851a022cc4421964f0e16530c9858b051afe567c89f8fef0146127c5398b991276180c6b8888914c2101c72d530b9662179c4098aaf1086593c38594c307fe5a1c43c913f263e4c2a409cd012d0a530c36696d116625a1468085e71026210cb7ccd7f2b3e5bae7f793c49027530c59896851a025bac366881325ea0d4c89f89f6add727c4366913f2dba28a2b68ca3323662802ad3ca2706a627d2a69c24f23813406598964f0e161c346898d00a60b20dc4404f998236019a689c37f006e179c468818918ea192c68986150c32352c9ee92289a034c14b7c8ab514e62abcac3964f0e161c3401b96851662210ca6186cd0bce35c468091a114c2180c203907522160db416b8f9907624c7c2bb96d110da0ffc2a296eb0a093e66037898d1f3208ca982d5ad2c9e1c2c59885e70d9a530c38696852df200dc982959f102612a424f83332b4e1d94a69827d04f25c060f98232adff17c443956fd8a3e0192b79c5e72de55bee13d827704655be659895ad2dea2c12b7bc517263d5bd60548d7eade7210c43c56f1960a21e2b77ca6f069a28cab76c3f111a23372b42cb312c9e1c2c6bf959f015a5b8c6ed9684add7143c28984dcadc7179c4218b0507fe21e442185e72302420443696878aee5a1ab6ec359102557e64be8210a2e74b1c2f74b3196622afcb278aab2a4254e48e3870d0e16530c36685bb10260ccc8b996dd147654941a98a09031200dc07e80fb0182178cb71948b1dbe50ec21492ed056a11f499283dd2bf15b8e199874b12de27ac679902110b2215c6fd8a6507760f5c7f0842905ae1afc29383b108fa09b43ce56dda986593c385953916621b34a9094572cc228242da8bfb152945cea9086cd10262354b6e9620a21f2b5c715849f22e538ae56b91b91c564a8a598d64f2a722cc45518aa90eee20ac8638b312c9e530c38591c72a72548488786cd2dc628c4a2981890c06178cb7456e39662593ca61870b2a7254845fd8a8b0d9a59844ff85b528ad514e8d989fe9663443ca90964f2a72471c385870d29861b345988ab11056514c5fd8a8d2dd628cca2b88130b6a0ccc19d85e3140229240c4803701f60304863876d2b0e50ecb7191f4add72cc4a61964f0e1654e4a908bfb151a1b34a2b85b50bc646e450056e78ad21ec2a29c6cd0c062fec54694570b6a178cb758a009663) (ReplayFast.packedGroup 6 0x4ee2c06d307222a5b8c8fa4dcb9f26001c9149177232e372a5fdcb5f17f61ce2c05d06f04b5602616b8328acdb293c8f28a84897b1ff425e966cb00f104457556ff8c5a110c4524fbb91823eecb7f931e99d30b5c6745805804e008c8424b1f90a221cc58f8874b007110cb715767aece5b8cb5c9307a60e0b7c08d90f4adc7046472d96e2aecf1104a4f8443000e5d9ab71c0690c5a5ff4b7158018882110c8f757ff8e125e12bfec51f299d4c1e428879504aa4c1c33a97fb8a3e1ce2bfcc8851102101c3b68f18ad9f5b3c54557f7abd2293ab57c8cd2d5d5fd64188837157d5fce2708a6cafe30794b33544f839a1c1c34d919b25aa1284a2757ed839a466cbf657ef8e7633dabf6c23d04720a4c10652438582490c91d57eb85a601921ccc39914955fa650893b3147d5eb6bd69746afcf0cbcbf2c3292fc70b6c0685501aa02281a658c36d19615f861c08e66afbf2aac3a98ab8afbb1b6457657db951e4ee4909c43724255f660018007000a24d2bebc73d0f615f56005800d05c100c601884e8a4030adc0e59200afa705fc32552fd8ff63312781d45525f9331e7818cc6afa31dc4ba150278ea6409a987c009261d4fce3ed93f2a49349240eb518b86ae462a4a8c8cd12a156a634495a8aa470b7ca915315917a4c52acec5ed2b3949c62229270a76305b49d8486990d239a2767c3ef1d9d5f3e45b900cad1f22c4b47564190a25902ad8c8512b614ece36d9464992b1f9c64a536786f24eca949c51f26cd23be8c288eea433211c90c5181908246027b0c2db25252bfe1f28afe99171fbc7b0496191a225846458b94af9b1e3442388c71142185c3378621114605b45f886cb23da0a6c39c94910a6e4a6a022c0770089387ea418e1ea5fb001c97e4cc7a612331aafec7fd2bf953ee33494faaf971fe460752758fee49d2931c87d24c558761b5961c960f4b7c5835027909e409a23dc84d08f54c3e9878122af930b4c5a25249931a49225e5c7f9179556a633395a8ae930d7cba45255908a4952408c0f3102156ee26885a6aa471f7ca915315905a4c528cac55f23294ffe21593feaa130b44a8454b982c652e2a4dc0f329353dde0798f76a9d301a4a74559dab7659d262ac0f318a951ee2f1959c977722c45dd541b800e506a998c895266149c63cc9270a81f19cca3d53b5a4524ed29d8c06927614e860a393a090e32604a07486990e221a258bc725162d5f1e45891c4a5c701449714ecf809a3b3a8ccc7e5233141ae168906a802b0b8c00a4c89a6123222b84c0072e115c16b8290daad671fa4b59568f8fd25a3a737c84f1cdd533e42894cea3c301448f055198b0a5462a40c16d2901515e0799456ab830b64ae054a185ba52829a7c871269d32562db8c94a6d30d8c9b453ed8dc64fb294bc84d252d49ae45e926aa577003495d52af800a4aba974c43f25d14bde07992f69d4303cc7504de79086379a61ec0f318793ad60798eb4a9a7232ca695711909a5c42b70c0f32dc14c1e3ca9306ad830adcb6057578d425d5a9b3c67526cd55fe427957e96032124580537f858a4dfa2eac5d51b0530964188c24a8970b4ca2553438c464d0a477c27f11dd5086428942099c319cc67052838cce4a0a9eec36727b932ce3688cb2a5b318740f152c58a864b62948c66d2521485e4239216a2a721049624f598ff63d6257fc2cf15fd0186079806080f703cc03d446988d2454a83dc84520f525964688964a033232c80c4fa784063e9a6b4c0f31ad130b60798c2c96db03cc5b657c581e6205a40ac0f310292b660798ad89de30e4c77857a588aa5e92bccc6132f315cbe336972eadff210cb7f4eed88623bb272ac84f1ca9396e4278e5a95a30b8c56854cd86be533262ec80318b91fbe42187eea80f1874a034d7785a635da94cc06d2531305e4228c16803b234400e549390fa524a8b3c89f22cd4a3e168928ea2bf12348af518584fe4612900c37f24015f0e039807508b93ed63a98fb4af832e0c0f9844505755efe3bc8ae8af7b111c95557bb952a2acc55c8e89150d3b6e5598edb0db6288abdcc5370ec959f62d4967d0b4d5ede6888a14af6b2afca3f951caf671b6c35657b18db21b6c50957af839a3c4abd6c84d0cd236428cdc1c723355eae0f289e48f031e046cf57a9951a285436d94a2af4f10746b657a3950a5e8c52757a5af120cfc4f857a3a106281abd0c1ab1a595e7eadb908f0e6d5e760f28218af37463445457998b52169c42488c724555e5e1be8824af2b580440f4f5b91a63d6abc9c8c7103d5e46327864702865e3e0ae818aaf1b02d41a18310af17420c52850938812424abc4c335067227da849c2c92125540619f840905925402bc3c34b05d5331e5298a6d14e255246635785870a2092bc1c34f14115e0652d8a0f144e5dfe1e98a5eaefb2a2cbbdca2d2ef32854bbac3d3151d5bb6518873d14695abe4218fbb2dfe4202b00d6af2c02210cb7688cd0bce3374439827f2eea0fecbbbc1410c955dd666e85e710862e545a485ceaddb5804b578843119a179c66e8873210214dcb765773919a2fb202fc73d00bd5806b2785e32b3e580481483ff0a82518ea31959caee322f4688575394265d4c50a54a3a872528abb7cd6d13dd5db619b834f13e558062f1959f07fe13ec3b08649109a58045cc576ba59a297abb4ccf31475)) (q (ReplayFast.packedGroup 6 0x5c962588cff301a1e647fa53efa0522124b7f95970ce25c949f787e1114a0c6c40e86c6b22b40a44248319320e0c2c6da867119fe565c2f5862b0c5a064c0328dcab2271114994590785b22d1281fca751442298c81f8a38929b44c41984933888a22a2498c925125224c4499891f129a0d544d4582b869227ba5a1c2d916856036315862d000d5e561e7885aadff122cacb53158fd64c527ccc8491f3158463b791069f3318ac3c9851d2bf2176433a8f98aafb19a495055018fd2354aa7bc74b148d4c2e3ab8698a463002c00682e11db945cec2191ff30550c664638318a25746e4055837d22e60df456b83ff1049445653797e914e10c6618c9794a2230dbc5b243198632429cc16990710925bfc9839111114a228c88a980d0c06189c3b6916b2fb24ee436c859aa2232124c838ffd260e5bfc18c90a7305a101c30b88a104221e4cc868dcb000645ac003912b1fc635b40074bfb94ea54045274319b20e2fec185921906325bfc21f91151b950c66c838bfb29ee212490c84470c2e2284b0087931042000c18c961124612feea7b9915320e5e54983930b2dfe6404424991711421e4c5ab9913222247d4abe87fd17f5645e313862b28724442c8ad9072f2a4c2cc8082d11b1253dc42499130c2e2282c89c76d0f2647eabcac6172f2956967ef95a5255564468148733321f40a43468738b20f2124c83862b1142157cb9a590d86f65ad2c85ca6f14d2299c508907f147d642634683feb20f21242f1959f0c2e37542e759059bce59d2c81c4a7272964062f1861729ee23845b258ffa0fe12ec3e98e14b1fb0e045b258fb894e3dbac7ccaad07a628ca8bec79122f963de26a9800b1eb07ec1b798f3a40638d2c78ca53141e297c9df8a62b1df29543798a0eb1db1cec34b949cb1d71e4439c58e9805e00b403298b90d9219bc3d057258bb2173c09e97249e17003400284d50f323c2ac73c37d1329509633982dd000a527c3cc9424b1cb110499458e39cee2a92c70c4412511637e3cb84cf0d856376034806305be602ac6dc955157d636653a8415149d635e2b085650d85635655586e5150d602ec0583b8b1a70a5c14986c4b1a30a6414e86c4b19f18dc40f58cd944638cc55558cb8ee22a02c64cf9f15553a9e0278ea6b18f0e0c4ca58c58a3a1e3c5af58c38abe156c67058c184960edac5fc4cf092962f6c008bf116ae1b12c5dc2a30f4162e6016802f0d8d62de0038005230562d6b1b9168b16728c41618a46b1631b1c36182a10f4162be26292bab15b0f4c538542590a21b140ff819f284a4bfac00c6c723fe1b0a01ac6ff09aa00d4c0058ab8abe156c36158a98d8a158c363580189aa00b436351fb88861104c0096b924123f7c3a591fab14f0df45b25111888611042038fe33002372c8fa91111fbd62962aa864e99d362949148ce8b14b0dbc90f58a394ee2aac4ac8abeb14361c45035867b0ce624ac4fd48b29662afc53a9867149d6276a598abf155229d4510805f156d626e0728648afe75fcc8ef5899956629dc5288a3b2222288ac4bc3bb12296156c2a8abeb103620455f58958db63722c49c4e114dd483e5588aa9241e28e2c48ca6f1b92286ac47c5750c916236c0a9828b11709543b15889a2620ee2c43c27d03ad62162f796409ad702d46b55883801a3dbac40ca75149e1054a82587f85665b0ac3ec3830312352ac3dc187029561e6334824f21161cdac3bd0a70e1e207a674c2d706de33a45f8832ab0eb61a434b853700a561ce4578e90ad9f5b3c5465871940213844ff57f3a92e1054bf9586fafe629bac36c6d90b8961ae8c283b6b0d31a6c13e8696b0cf561c61f586594a25fdc52457a395265e8c55855b1b0ca0464ad88e5b00c56196034806b2ff9618e1c28eac963f23342f38cdd163e4c7c29e8646b0c35274c0d585f8e962aaa939ca3324e628eac2ec04f009a1daac2dc9631346277c479495b92b6266c4eb88f2b0b3150c3b341d983b23c32c2bcf37110521a646788691d653bee062837130463da257bc44f15ed369e42882d10fc23ff4017811b1b4e18a477d800301260becb654f2b8cda3caab65d6cb076d61565588a3914ea28848d88a4eb0a7079461b5851819a48a2c27c2c3082a613619a8ba29ffb0b747fe584bb096525c44258318b4e16a402e9830b09735ec2e65849941e296c03c8a3ca37f52b48df58478e0a0decbf6584596de2fc45de5205b08607dc902832eb0873e4c15d58419a4e283abd8d7b114361bcc53f583f86de392291cc5d92472174ac1ec3d3147560ee5378ccb14e160e61e98a1aa43f0b5c21d921eb06f0cd419e8a0a99730cd465c5835948e1cf4525583388a20ec2c0cd819292e60646bd9636b0633e842ec582f8b4e01742e7582d8e12207ac15c297047560a613f8404b04f031462f582584f639ba985d30b163d608e5f8832cb04300ac016832ca6e34dc4434581f8a3a175ab7fc8512dfd60769d98aa4b0372a8c5368a1915522a94ab6c6db2ad93e367c68aaab033561c4444da7823621446d385d90a2e46725a7c76b2eb22d3ac0bc40706296056027804d0ecd604e33482d1038e5b7a49cc193127160469d98a22b01f1974bee56e385a246748cf8303039e029c0294e978d3a0ffc34c4bfb90a219a498396e308864ee43158e970a3a1e4c450875717f55b8e98391152dc6) (q (ReplayFast.packedGroup 6 0x22acaaa96dd197710dc3ca88a6801f185c2c4974b0bc62c0c2bc8849173241b42c4861709e25d2c2f18b030af200d4007862b157621245cc8d8314c23f743ca8cbb0cd24704af18e590e76422ca2891c529a629ca65dc035001e16242f188490c2e18ac55d8d8309e2298455391c72b2e1d2ca7397189943471c42b44f1801e162401a93071f32600c7ee400f8c2e003c4558e210b1200d442485e316065c14278400f8b12185c2f18d8310922e64007942519424aa4b0094370bc64aa442485890cd2364430b85cf0a2e360c5818b99238232ec3ca8e58997716242f18b031092185c2e785170af2360c315800f006a000c00291f52dba1b5c4658cba9cb319a4af1908b0d2a0444bf58e58a553162442486170b9e145c10896970eae53ea650d4250b12185c2f18d8310922e640078ca12c024aa4a1bd717022e1d5c91c8062a553185c9548ca1806a185c31594510b12178c58188491732003c98381191b9647d46508fe2a84b16242f18b031092185c2e785170af22e64836861710922e64a7a800f10925afc2c485e316064c1cbb391f52bba333aa07c6e929094fbe0e78f90a76b19a4c344f998f2614745af8f98a5ff231400d52e586c60caa96dc6ef29094af60a291b29f131b7440c4f058dae3dea71ec5e3305d162630b85e30b1222ac71e88490b9e003c7c48f05257938f630b85891156388401a95548b13185c00788490bc6173c02e95730c2e16247828e3ca57b4704af288a09e0b232c42485e30b9e10bca9d85868b13003c01a947d0b1238f642485e31afe54642c34cb5897602d470a8f051c7a1f4c3eb857f0ef21aac8488413167d162600786170c561624b30944505a221242f185cf25b60f8c65a9379257a5c8a96dc00f0c2e18ac2c49661288a21245cc913105a2044c08c85e30b9e014c2878cb526f210fc96d4cb58fc631747804589806a185c2f188491732173c08c858915924b9400792ff2cee00d430b85e310922e642e781190b124b943159451001e4ed22c4c2d726f210fc2af95e523fe0ca465a8331072203a42c453b595924bfc36e950aa5ff56645e952e5806a185c3159451001e580a95dca67069a28aa91cc66d038a1a628f6c6d10dba29f2655c6d7195546ce5da805310f209ec34c4b51874a2d4443c50e581560c227ddc2dd000a0944a4f83b09c9f0de496a4cab8dde29fa313c34d102917567128caa812341ec43b400f801e024472786270baa178c936866f10922c0c2e996db02ca597cc5e45d58122003c313926d1c9e175442495970bc62f9c5cc81692365393e3c6866f0c4e2124c7095f9166e4ed207fd3bd0d850246007862710922f9c5cc95ed011a058c26984d116ba00bc048949f1c9d003e424800f0bc6185c5cc8b031b0649b40b284d517e24542007c8490c2e03fc00785e30c56173c785c6673156375434b981530e9003e30b800f1092178c5cc85cf20525b6c94488a90f2e5634ba786489e034d5c40a4b018dde29f249ac6e5154d18b63718aa881ff178c07f85e30c2e2124b4c462b918638822e1d7250d91003e424800f0cde1e3498385c32bf249b422191ec8b8718ac31691ec801f212430b800f1e56178ca158586801f170c01a87130c2e4aec42498e10d9a178c5cc85cf239e0464aac8fbb160219cc9728935001e24f42d888b91e012c06aac8b011e1607d43cb90e496032c0449a800f127616c491c4fbb9126358433986b12d6222a429b943691270b7458845c39092170c63388931f75319e33384a71e56319c3f04fbb90926384acb9029299d224e2e18497006a2124315862d1c465094a7598010ce2199c346991903260194494893b25fe1b8c449887329a1170e30b88491f76170a95dc84931c20c2c9bc843f05ae1e5cb508dca8b872124c7080350bc62e642e791cf023255642e197d927723f74b5c85230dd216c491c88c3169148e67ee91c7241222e4a424fbb8cce3cac34b98690fc24b14b208c6785be62e22e1d8ab0ce62c0218cc6e90dd6284a178c1f926450b8699283b0806b00d418c86fd2f2500d6bcc8034812359ac2919239009e48b201ac319320221249f780350cde1e3404882f10c5618b417091ed29d627147aa990f0e610bc63c6866f109249b4bcd85d509aa4544361940f053e439a170c03501220c64757878d0cde2124315862d0b863c2c8f6858f2b8a022cb7e409186323abc3c6866f10923ff498382df1f323124c0697fc806b4fbc18c990110922d9495d86670dee1f847dd82e1094e0bc4bcd923929d663dc04886c700d200d463342f18c5618b4c7b42e1b0d21a6c2f782f10336163c04582e09f77212418c86670fc21bdcb218fbb283a0b7cc5c84a730d21a5c7b785ef30c6163cc0a80aea577637cacf8b6527de0c644248de732365bfcacb800b001a19c43f092bb06f60b82c8dd59f31be40a418c88490c5618b4a7599192b99637eacf902916ca0c644248de732366384acb94cf8ce2637ca67591b96ca567c6f388490632590c814862b0c5a53acc8c81933235379e40e83ff1bce1d82c8dc81f3002224c338802d0d9164662f585ed19fe1d841ff9800b22f07e4364591585a240741f1826f076d5e6e3cb979aae4b19c426a53ef90920c64c838b6506e20d949f786670dee401cc8198b8a7df2d9418c88492b3e40a4c8a93ef0c5653acb9285eb2b99) (ReplayFast.packedGroup 6 0x16a29eccd0d272b01ac0b58c1d0b4d343695f80cf0b16002c2ff84b0961716349ca808700161cd62d487350b550e3645f8ad88263282419c82c306161fb41718a23070e0e340da845505d20bb404a809702621b9c58588cf157e1d2c9ec8d0c96170f4c37381b50fda27ac4d7896f329e25c45598abf1e820f543a58a871a1a19fc24d8b0ab2b72a849598ddcb2b321dc3ad8e08996b1ffc2d98cb4b2af294455994ad2f5565560e78052b2a707ec5b9489385be224aca8c6fd0e062acc84e8aaab29f06d41e98b6712e22afa98cc8452631653642288cd263321d498c8872b2971bfc4105949a11202ac4379947a10265162548590b28762ac2915941847608e415b81d6b27f199c5fe8adb08662d5ac9ec7df092964ee0c18e8cb2732abc58a8ab4b26f13042824813801e204ac9ac37f01560624746593383f20ad411d593195522aec3719456b25f01b403482b504762fc423e592da6ca4cac029592bad9e2a52c94c1bf03e608e206bc00b01ad649e3ee87db1c6a07ec90159259156234cc91caf114ed648633386f90d2d647e439853d0ca164762ac85650c9d646e0569919809a4e62c8bc1490b154e2605683651832541c18186932711640695b858ea5f702b41be92fb01f9637e3e9907ea69723349a556bf8b52030cb5f4cb58db232d2c5bc2d10606467c056983384fa014aaa0c7df2a81370e0d287dd0fbe370c39885370e7113e627c87df006e13cc7b7582f879e5dc2b43ca3d19e62892b3ac1a10fba1f7cc5486c50f221c6c7fc8004ab3b169c2d5862f0c62023c01592290f2a370aabcc7930f1a135aa91c66921161a740e781c7255a14d402949b18092336c0a28bb492bb199c3f041938326003c4ae8abf156e293c8e3949d155218b43b88b3d14ea26c45038b51868e2b624d8c5e303125a1a4aec193108617b42e985cf0fde2574814967492bb17b4421800f2b3e3e1c6ea8533093e546409c808900d601b498f889316a260ca0c9c00f032654844ae8abd116e1fbc539495d801e064c4d89520929328ec3718b6c829f05440a783108327180c007952703262afc6788ab68327064c3f7c8d112b9064e301800f2a4e064ca9187ef0326180c007952712921b5cc0c8ab29293180c00795270c2655e43e19819001e2acc54a894920762a1aabcc6033032003c5288b3d14ed1fbe0c98603001e549c3f79523b0322af23f7c1930c06003ca9398192a45064e301800f2a4e064c55f948b2265064e0c9866710861fbc2f691e92b3a12bc9e2965f022646caa91c00f160d064e0c9959d2a45064e0c995239576293c53a91c70c5a2cf20c9c5e310a2064c04896748327186430a85e310a2180c007952723d2125c71193c51afe064cc179523126a62dc3df9132aa47127c2549523263e1e7443c827304fa0ec4b1d9578b16f60bc341952719e22ad459e8a70b05f2c1c55e580d94c622f45295803867e2812bfec1cf0d312e4e9148f93172524ce3ca8932afd72b7452e579b8dde312abccc6fb20c95e1e21f88a4926f001c0018005126d5d9e508835b13ed05de15681e102ee116aba7c44511495d2e60682a311415c9673b8ab4ae471e6445057198cce500ab8bc0f30d4d5bfe36f97c4a8a705f4a294ce78dfe339ab7ec49109a95b767198a14adb738cc50753c1a7820c92b5fc003316d24ae4958a4eac831decb2056b1833e0812b50c0f3156e1b5c6fa569994860cec51656778ce62682b35c26f04b559060f4890cac07102c7ae52e5859e4b92b00cadb03f657e49bd8b5cabf307ec99152e581824b92afac1fb27ed57ae37786f114252c061a08ad892d33b4c4b48a1e926b2c0449a8a8296031b8c5804acd86822b32996c6672659565e37b866730012e4e7f18b931fbd55ce33786ff22f954ee3a995eb1f6953d623f8485264a4d9413f814108054f2e3748aa2a6070b248d3c8010fb12b96a188ae4a1831c04c8b45d590ee17544394f03890603bc23f4b9983f64c0a581c25b1f65212601b82368c57469ca854617888a07f416c8330806b26ec82789b6801f00d4424953b0bc6185c5cc862b0b9e145c00788ab2aaa192c0c094f5085e4304b5e400f9092185c5cc800f011235fa08ecac52a15003ea9d88490c2e178c01a800f207618ac5cc8d8316064f2cacf8497023a3b8c031411d823a3c0a9e5d53b1092185c5cc800f207618ac2f18b031b06047401a959f092e3c0c03193cb24da185c315953b0bc6003c4248b9902b6192c46580352076565c56291c71ffe13c2781cf931fba001401791511e05047642480690f2a047403286772ae5578e3a58a20ab2f2a9c55d874b238e2a9c9138aaea5c34614970558d955230045585307871608d208ec069260e0472564cad1159228daab9c04f009a2e243b5851f2be94cfe383933ea7f711149fd4903ac0e240c4f85559946e29846798abaaa77003c42485e30c2e2e6481d862b0b9e1d84acf8dd507fe01ac2ba855b0c8e192428488cb026e062c0768d7ea9f7072c11a54e7ae3e05944544e5f86fe397a416c82d2951534e51c8f7b149d53463668810a99f199c6b0549f877a5e1aa1bc27f0ec95096199950aa5532b6451851c1956e195c554506d898a12527ccc6e3146139663f28e218dc652122c4ca351cee28e2278cac92a15003e27886170b1200d4424974b0bc618ac5818579001e)))) (q (q (ReplayFast.packedGroup 6 0x63fc8b54de7a3ea4d047f180050006001c4948de7330e3f7c0da8b6707a624f489f89369bcf001c002800323ea2eac8d893b9001e27542bd801924523e4cbec870f097631d489d916b1c2a45da68cc8d3103e46c49dc92ed0ff2234c0028003000e24c4017909f1e6e4cdc1c0836b07063f7c8bb916b016a3464bec98ff23ea565c891890f2b3e26746f34d198d9a001c00280031e821c0c8fa8d191251608641a9978b02f3f7cad2c007000a000c017959712523e4c8a899aaa8670daca0dc435065d46c60038003000a458249dce1522d524c60018005000e31cc8b093b912625f6449d91b10b6645ac5b288cd11a648248f78af722ee001c0028003003248a407c80ab012a32b47f14af7800e0014001982105ae2bda656c7eb066a32b28d8c93b104631ca49dd1b112625f640038005000645849dc85b322d624ec49e85f7208e161c0779405100d24ee8d88c7312625f640018005000e45849dc85b322d63cf48f783851fbe0df47f1802f127647d4acb8d07125124ee7f18c7312625f640018005000e45849dc85b322d63cf48f78fdf1e8e45dc400922900325d2440f893b0d4212ec0f295a530ee45a4b278407082a047c9768d33109624dca6b866921161a74257915f30f2014a8d8c9312fb2001c002800322c24ee42d9916b18e6231c976881d000a001c00198e923ea1fdc46991ef23ba0df41c291771fc646c47ef493198e600140038003005e0064cd48931103a141c6bc84ad118e63a4a0d493198e6001c00280031f3660b47a089291fbe47d4a199209294e24c46399341335924c6cd8916b28664824cd48c731f36001c00280031e82529c4949709245200bc2d593b923ea1ff4c168fdf066647bc45e8931308a45dc0f280b51c661db43b78937108e605c4514931800e0014001838712620c2c6e559b1b35231cc7cd943324123d048fa982d1fbe001c002800312520df4cd6d09d1fc550cecd48c73000a001c001802f003248a4a19883f1db20124aee8951263e42045ca974907f550ce6399905000e0014001881f245200bc2d586330bee50cc2c359a998e6001c0028003132a260449499ad33521c248f78fdf1b56506c4678b7f00363f8ccd5c3d3126d66a60038005000631cc4c0892924523e4c22a99ab1fbe66a44a28b6f30423f8c58899af9a0e4822cd6c82518e566ae0038005000600643849842b353001c002800318e62604494899523ea20943848fdf3352172c97659a996ca31cacd3cf67126d66960da8212ae9302a40c280f4abbb01242fb827f19b5509e1998ad89db315dc76c4c73800a000c0038fdd18e622ac45988b9117e4bb449e91ef22c24ee42da916b009217dc0c48cf9972a50142c34c73800a000c00391611fba31cc9dc95dd0b6a45aca138cf91fc5509e0038005000646e405585f70b1a48242568eb5125133e67ee8c7312763152639c005000e000c00c9229066631cc8f7834d06b23f8c8b580ab01f131ce0028007000600bc9148c73124a16ac00380050006006491493b90b6a31d48b54c73866600140038003003248a41ad8c7322d52f6631c8cf8927724ec8fa86cd000a001c001802f00321b3c36c96b9284e5f6249dc005000e000c5ec893b0d9a452e0038003000a207c46398e897b3000c7c980052452001c01786cd17b20064aee85070dc612b4b5c4bd99e3e1b1a5d8c7e317a62ec45ec91ee976352145d88afb23e92ec63668333000e0014001801924523e4cba489250472452c5d88fe306764dac4a25749800e00140018d69068a3f8cba4894497b3001c002800317a62f641ab8b93869a2e4c4a252818eae4a02cd1d3cd2ff5668613b8236b06315842639830b33f416c2c64b6382d62d8c068599d899616b2ccdc8b91471666629c853f0c990ed61da87dd075d665e4c6806f0465395e2fa8e56b32b0b3c96a59938b4a05acc005965859e0b4c64b917132c94ae63338f5525234ae43634f6195b613440fd86fb0cce62a4afc8f6131720b646ff929130a1664645f8a52b31f191c327998d8286062acc5c34506b6294450482cf26d966261b78eacb30f234cbf05157a30a052433a853f091a455c0295985894e163c8c2869cb3070dccb5a4939850a24e2cc0c9d3001e27aacbfc82f14a2003c52250cf9096433acbeceb91dc250748b084a72a463f12cbdc58710e621dc2a08b94b2f31814be55977a4be161a82dc53f0b15341e3a5905a9893211c68345cd910a220477485cd080e1db4168866f109e3c6476e8eb9189157565948a3ea35728fc8d58a4e9f630edc1d8816521ed3bc67d88ef12ba92f765ee955d062965d654b8a9f0e862a6a760cec1151165ce522841514d565c63fd8415062965be30f85a89ff71fec44140c981923fec2d4596d945633cc52a596b8c3a191acb4cac1183a01ac95f582386e2078c7ea80c515be0b642b08e1d304512e60f284b90ef21ab2cb3c1f713b1582e679960b21d14876837921d0765024642285f7012165960b585a6b2c722ac4424c3783b630dacb0ca77147629446568abea7b323349ec4887a26617343fd8a3f147a1dc44434d0d8b56169c0b58d0c815f013c02880af0012075acafd395257d224e422931f11260eca718ce312baa220acaec833106a2a6ac60c2dd3181653eaf78052a7b360b440f8823214e1c1437f837b06de2c2c9ec8ac19582) (ReplayFast.packedGroup 6 0x24a40088fdd1262056449e8b8d1f125f623d5c6fb0f5524a600c91ef041e00447ee8007000a000c1a08b92924b00447ee87e5003247bc49888bf1112521248fc011117e3f721e5c3cb26311a8e1368236803300649dc8007000a000c35194072305243e1a397c48d4724c400c93b90d465f640088fdd1a1224360088fdd000e001400187e30fce24f45bf8fe28d4700447ee8931000a001c001802f24523e4c2d68f1f280e2dcc8fa82cd0fc61f9449e8b8d2d7100660088fdd126248a47c9801925da44ec8bb86a31fc60cec5b6888980223f740028007000600bc7c986cd0dc61b5cb5c91f50f57199c36346a3800a000c00380111fba24c45bf92090ad722e45d842cd91662bea00cc005000e000c1668019121d0b360088fdd1166181400380050006056449e913f126e00447ee80f319e105660088fdd12622ec200cc0111fba24c400c87ef00f32ec49044019802222cc7ee4011800e001400191b12772004403c91f500324bb445b88af0eee47bc49e913f126e19740ac99872fba5f620acc005000e000c008801925da22dc8f78fdf02b216e44a24159800a000c003807923ea1b6c008801925da22bc49e88b723de44fccd34029907e258200cc0111156207c8d893b900f247d43fe8011000a000c00392291f261b340ac8fe3005250cc8bb80192fb21c243818fdf1252079419b81b503bf084c3d5890c80333e4c9148029286645dc8d893b9001e27542bd807923ea00140018007003212ecc3e893a8053001c002800300f2004445591ef117a24f441f81df1e8e45ac16697d90ad6322c014870e8ad746c49dc800f13aa15ec03c91f5002222ac3cf90ef230d0b360038003000a077c1858dcb123e00448f781591fc622ac3848f9b1e463f7a0efc005000e000c00891ef117a24f441f81591fc6003c1668b1103bd0f2e58e9958859b47bc8bb8005000e000c00888bd127a20fc03c91b12772003c4ea857b23ea22ac498891f089222943018b2922d6429c4bc8fde83bf1b348d893b900f247d400888ab000a000c003994d0e76077c1f58b1d176a24dc4948ddb0ede349c57689250e125f620efc877228238241278e7c82b3003c03c801111560014001800724520b8cc22934123de22f449e883f26964abc73e879f11461124666928f228221da03cc07925da05648f7914b0dfe3f7cad293411fc5056600380050006004445e893d1af2077c199807925da00448d893b902b2200400789d50af622ac49886ff0dfa3f7cbec95a51fc6629ccd6916a83bf01e45b292ec82b301e49768007000a000c00c92291f262514a1991ef1bce249437f836f240901e60028007000600bcacb801110fa22dc45798e923de24f437f8fdf000e0014001892916fe3f8c89f99aa8023001400180071a3247bc00892ed02b23f8c0ef893d119a0b34494807919ce3f7c02f8937108239ac9a54079800e001400182cd1252077c49e88cd245205647f1984522ee004497691f50eee01e4492837b10450b3600280070006077c49e801125da34648f7922902b23f8cc229177082a46c49dc96af0599077e00892ed1a3247bc91481591fc661148bb841523624ee43fc80050006001c01788551056077c2b583cb25722f8c8fa43cb8ad648a40ac8fe3308a45dc42a81df1fbe004497691b127721b3437b870323ea0f2cbec456b90aa077c7ef801125da34648f780050006001c49497091e6e38ca0efc1591fc6004468c8007000a000c00c837b30861c1437f94a682b346c49dc801125da34648f78007000a000c00c922902b22334904856b03be45dc1618cad1b3602548b5838501f115ae00892ed02b22334904882b23624ee43fc8d1923de0014001800724523e4c968891f0ad61054c2b456b905625148cb83311e6e3a7a0acd1b12772004497687f91a3247bc0028003000e48a47c98159128a3cdc6b8891f232e0cc42038bc111062224487882b0c062c7c49e41599a3247bc8d893b900224bb420a8159059b2f044ea41598006001400381591a3247bc7ef881f2c9e6414cd7892882b3077c8bb815900224bb468c91ef082a46c46b693b883bf004468c836f15ed00464638007000a000c0088925005300a40acd0a722d500a68d893b9001e27542bd89311046207c1b787090dfe45dca1c97d91ad647d2008d1b12772003c4ea857b118e34648f780050006001c014801124523e4ccd891f50ffa0b344a28dcb16de247c7f1883d058a0d244c896b91f36208c7a397d922d600ccc0381df0fb21fac49e883f12a102ce0818173081a181c059815883bf0d241de86db055a1f0432f86a30ad60b1c0ef86070b3515ae2b587b8b00f1b6c67d42cd800a000c00399b123ea1b6c8d893b90ffa34648f788c7005200440f282cd016a02dc05c916b18763f8c4bc9169123e101c2088cd50eda601c57586612151601e3fe86ac859b66c48fa81e51a3247bc19e80050006001c8d893b90ffa003c4ea857b126200a4008859f0b3a181c3fe8313062a0b341659806b36334648f791b12772003c4ea857b118e24c46f38801067a56947f198a71e8245acbec99ad816a66a6019981781c216740b88603259d379e0038005000600bcacb89291f2648a44a28dcb16de247c4c88fe29a3334649a08fe31756379c37f98169bcf2eac8d893b923ea379c38187050b723f44bec8fdf22ee)) (q (ReplayFast.packedGroup 6 0x199c96a4b1191a206049328480927b2134ae24065a79e4b0a031c06300c900b6016876980ce114e2a085430b0d05ee05a912280cf0dcc78b9365329d00b61b987df05a60b5401698b908a6019c0bd84a70a821da4c9680ab05ee318a0bdc067005a114c6b9876080cf00b422982d505a61f7cc5c837300ce35cc712893d0eca64b413e80ab02f524f62a18b1082f71d9415b823d046a00ec0fc84c520da1b0cc5587a1001e1492033c373094e15047128765325a09f40558c62805b0b3c16887dd06e61b3438086ff0df600b42a0906700ce05ec712992d2a3202ac2c289ed1826343445598e91d7a1f94aec98c92c0905ee49e817a80cf1c0437d854109621d848d48cc102f61ae4055803b2d8100b637d870105aa0b4c3ee87df005a014429b85430b1e02ac17b803b16221d8477f993d2a1e0196033806500053bfe37d876106e61aec35b8233056a45b2588c7dd0fdf2344609402d8df61c0416a82cf05a20b4c1b99365005a1d847128765162264b415b80ab00765b0435d86b9327a3bfca9f87ef0a4954fea9f88d108fd3bfe3ef800f118a149477f8d7c805b4d9437d86ff0e021b3416a82d30fba0dcc39d817b015a02ac58280530076471c15b96c103f21aec016993d0a36000cc5b8586b1d32af454e8a4d14c22a443028ca6b16f176c0c090d908fa54840b685a71d7a2aec6e08abc9d7b3174a42445382f60bdc16980ad160a02ac052866f06e662e4631845300a60adc11e803b098a41b4638c71b0d85318e2a0849f00a600ec63144538cde45f4028853722da125483686c1007608e20bdc66f08a645f40bd92d706e64b1caad876a82f7114c1b992c70cde21043a98b05008e1d647048c7106125c1cc5b82d51622423c2c7849f0916643c363878f043a47fc0bd814b08d3059423e445386e64b1c75e846932b24bfc58280470eb23824a668309029662dc116847d02ca114a75ec6fb06e64b1c3c881f931d24b1c33787591c121b2c833858e88d306041b980030f1e65644208b05008e11a463881372e0e353c16a8b110a363af2cacc6fb06e64b1cc74d7590ed6615e2a0858eb087213408685d6b00f48742c557ed94ee2944420884f157e3c7453257dda64a10b424157d98312397aba5c605153d56462659591111d5c264688b9509012ee65dc851d109a18942e7813d0f1e19bc749897d160a5d62b5cc837107a2a540078a88ad5f29745378a492ba7424c50055a5952e1b9c50b559795521b9c5105179919645e2983c62f0c62132c860800290932124983556384da0ae2a53c3631ed150ce2c3858b095202b402953f98bb6161a9dcc7e32a154ebe374950aa5c75f142d884ad14cd4ae626b8c1d27f13dae7b59044a55f1f74b69818aa54f6634323528f94d248a62da97c4a42b065c102520981622e7a902c0ab23eb34140e49398a3df02ac82351b18bde46e28cbc3612d6a460e7048c16973311142238b99000545de1bc80370e0e0734727919b2fda31fc16a84a1317145aeafc8f6103f62b6c5ab8169065a13449d7514b908e003c8a587310e5e4a9c028929aa297211c00787550eae4a6c9538738996f17bc65b5141804600944f28982a2771bfc00f50ef86ea0fc4240505f8e0e30227efc61d05c6231c66185a7103e208c96786b70dfe0e1c23288a69fbb436446392131f27000c31092149e6f06d43f6905e9e47211478fd319176a17f41f588769d3f29445218e2d190939ae1bb929c8b9b181489785cc9bcf1c0c4c084ad1f36463c28586411f8d372e3348753108235ae43986971ad314fc6214d19943a0dbc5254ce78f4e1ea422e4ccd888e000a635c84110ee17f47c54bb18fb21954ae94b939082336c39887330bf619d42904b7fa31a228c2b288a496eb0ddc5c84b1f8a82161a498c8cd12612c76036845093ab0d941814945880e2f0249ec0ad160924ee2c3858b0a821e72498c3e7108a21dc49885ed127524c61f3884510ea21dc2a1893105a2002449e8f8b00a641ac04492e2927b01340a3914692770f9c422887510ee0b448a082731c1124de168811f2d9611446a7493185a20f9c422887510ee2dd45da875f027a558c0e39508805f20fc00182dd005e3eea494c677266a1cc2492c61d2e95243653e873d150100be41f800f04a211041f5811f0771000e0018005000e00447ee801925da00bc2b5893d111247bc45f890c91132224b5c8005000e000c2b5893d003200a4976456b80223f74498856a911300649768889005e00447ee89310fca5f1200cc0111fba22cc00c4079849e084200cc0111fba24c403c80191fbe00447ee8931000e0014001892523de2dfc6b48fe2924b00647ef80111fba0d5c486c0191fbe00447ee893100c2311cb5c8b8d2fb1056600c8fdf00223f7436f8931000e0014001890d02b224f45bf8fe306a25f120acc90d02b24bb400c8fdf00223f7436f8931115a5212017c0191fbe00447ee9229000e00147c9800306ae00bc8f7491f9186336c9a4887482b305640088fdd126201e40ac80191fbe00447ee86df1262247c63591ee923f001c0018005162220fc00c8fdf00223f74914890d118a434c4a2843525b9056600c8fdf00223f7436f89312452001c0028f930006247c8f7890d2f8a00be19983452836251200cc0111fba00648f788bf1f2600140038003005e2494b5c87ab23ea) (q (ReplayFast.packedGroup 6 0x1b0ad14c41d1b3d689e1f89a2591a221ead11c2ad34430d5422b5a1f8eda2c62d0cc841119a6862ce4c3f9339168763108002b4372104d0cd18118d646149a55a17908230bab8cc4d12e3168562528052af532a3c37b97272f51684e45b8d70b4230b4c16a80628b83176c2e05a0fb41e0fdc1fc8bb53419683e41f88c33411682e0539a0ab41b382466d5a0b86c60c0ad04c87510ee1d7c70440a18142018ad03c75f2ff968161dd8e74b3e71884cf95a0386fa404ad00c0b1224567fe1bd8980b3fb655418059fb8de606ac5fc59f98eda2bb2cfbc481090e0a5415c59f58dfe5e12cf9c623000567b63e08aecb0eb1bdcc3a43978f8a1efc1cb59e98f7a367a16fc2df00c55f7e2c38dd50ba15e0e2b0816b00054f5e1b693d6aecb00343398f569e87299433d8715103e22acbef8f42a57b0254054978305d53d0ecf6866905c61a5c2578f43157e2104cf485ed1f0e4af41e14f438cd21a640d599ed144629947a18a091eb65d9453b4f4394ca0f143f586690d3206accf68f43144567c646991cb14ed67b633499ed33df1a5c34c84af094e072c0e0805300c6028cc8c59ed903e22ac532867b0e2a5f7e39d97df33d733cc55f59e98cd21a5c34c979f12ea679e8af855f0e61640e1718aab3206678acf2c2e333c5640e42782e31556618c7fe8d8905be640c03159e3909e19a47fe8d891ede0b7c2538062b2cb319c7b75883b1521b1c7ab94eb310560c694b8ff88ef323347a3465b82be057419845498d9e1de42a487b083db195432d81ec963b01ac58e4f2596a629aa74ec2d1076d369e368950a97731cc42af8736926f1e3c74e444d909e0b4449b8b23089924de5dc884f05a20954b6583b108760a8c7d08937060e369c1814eab8e621ce429b85209b4f01b442782d11ffa1f842d581d332ca19d46d380510a423c9249bc2d1109e5b2c12a83b108763e842208069011204e45f38936889b213c168844d06020c0c62083b1076e05947558002889b2ee442782d106ca678c6208257060e1f8433a80632b6a02241d99831089a000ac18c06b30621142cf1c84f07620edcce581651f42000cc18c62f0b513aae0448139023e1894ba392c09773213c1688eab07b60ddc6208303076262e41db84290856000c04481391f42047c2d58bb9306167867f783b2b3bf0d9c5e359dda33a0becccf50fb909e10ec87d59178152645acedc2ad0dce084acecc4d331ae169acebc06b00da113aceac7091af1674e466882695f32be49b559d1a3024d2463559cfa12e2a5ab20c7ff2c8167365428a7d09c229fa722ce45007543ce87983b2b3970edc1d8816508a167267128874b38f110c2208002b38b18c40015371a64a233c9b859c38766594c09e8052b3834e942c58fc53377028c03151cd8bc647328e7cd83239e018acc9c5b128ad5b361678365221201a40b4820710c11e2642782572d99107e3c4841f16b157ce71c929b0e65056621c843702b1535615d806922e54cfe256933e8d4706f435195f2a7e70b4c0df806703524f3e0378236a74f131424f8502a70f2a9c5398ab5143e1cf467b5175800607fc99a8791054943fe30f90fe9f2319cc0ff8f0d0d8934ae33884d118f3169c30d89b8875f0144125919d075d26e62d599930b4d1a4662e8a91140a16cc54140c98d22281433393bb1506646c4d693a5233201440e787dd019226e42c6869b0d3a567c05299ba93731a4450293bb150626b406491990fba646c9d281cf00a2199c25389b92c3e66dc139827904fe24bc05293cf00c62e7c0d4820103ea0e3c06788cb18f126e62538691140a4eec54189ad019246643ee991b274a073c02886670df6597c9c340c9a3321f74c8d93a5039e0144333884d109e422c7c8979901921a62348c667274e1be437d8c5d2332646c3ee93a500a2073c348884d109e3e44064c4a722ea029469580c9060a0e3c09089b8a2eb018c1269174a74b4adc9d246918d224e9c37c8c5d23321f7437d866700a2073c34e83ff094e4e1e9c3904729aa4074182830710a60e3c1388b9f064251849f9538780a21f74052858500c645d40cf8245270e134c2bc99bf800666f630f85a928bf057432453878b4e4e1c30e945e8d234e9c37c8c5d23321f74333868f0d2266dc2c3959f014a4b142a199bb84e645d40319171092a169ccdcc55d0a4945d60d482010d7616ac8ba85a6a74f199c9dd8c5d23321f74c8d961f211666dc05293cf0c3a2e7c2d3917109a6071c9d38c7f00a216142bc86490c8e0574465818ab36f162c97092c4ac3f1a6434b81cf2c3d4f3e8cc87dd2776199c9e78063038e466c63f84af33661b0c36284d3040207d40ff80030af20e3c30f94d5030266d62c28648b3673c34a2f87a10ac6169a9e7c667001a129c9e751998cce257475c9198b36328243b88a02b35f5484a8559ad9c12191c8c08873335714f43b2492d925a000acd3d3cd0e5e42e42888002b31b199c37c9800b2cb09f40e95801b1ae6002631c6fb18c54666cb29198b2b31b8c54b4c718cde14dc94d8c70b29f38ec42c58e982d6352ac5cc42d076162de3c795c58f22000aa9fc42d00054f3e8b886c32e4262c26efd1710d96377c5f8422d845a121a96ac053056e5aaa932c6c531521e828d4ca09068e29428ccc2d322e216aa8b6cf291101377e0b68dde9dff4664a9a881498c7) (ReplayFast.packedGroup 6 0x62a4c6b93ac989f313c21986c730024eb619393acb5130fbc23e5171a2e216946ff595182da62f2c6dc70924e6654451157df8e1e209e68187612b5a209abc4caab0fd22afaaf2cd7b1b7757942e248279a061d84413949d022e003c0178825070a0dec1c094fd24e635fcacf85e31fde125c9e28dbb10a2582a6ddd49d1bb62aa46dd8ab0904f003c45594b32b3e0e041ff8826add7178c3099785171e402aaf2c6030966169aa95c41d23bd4a5655c98db155536863ef8da132953be637f836f1df139b6bc489f3144a0d2c51f45c39452105451d4227ab3e178cb754117822e1bfc40f88ab21da0dbc1c08d03232267d4007802f1afe567c2f18fef2bca175c2e888510c06221ca954117a1da1bfc2e19295044e000c73686c50d8607d42628063022e178c30c97de844f132436482270aea1422736c7db232267d47365295a32267d403681f9252a1f6c736cd7f2b3e178c7f78e6c8b871bfcd459a8900da07e42e19294b5174644cfa86130bc6402ad44c6ff232267d46bf959f0bc63fbc81493c50ba21f6ca2198d70c3263da896c0c3225968e6d1c8bf29df33be4649827503ad6a1e4698bb2b50b1f7c16ac2d305a96a0e1648ba2b34b0dbc876594b8ce219cc03157a5809e3894b49537189a23b526e8c8cd1ba14c6e0a2827b05fe0fea017c02f001e522c681c8cd320900be414935332ba2d34460802f17de340c99499f29cd30e14ca54d0390524d4ccae8b4d118200bcd3f8bef914a2fd4b91844300052d3677997a5156d00becae935311823c8c5a6995d155a20a49a988c1011a292c7348a71126228d45528bef143a6534d408e25005e110c220818b000664749f24bef855a079436d833533492d36414995d26a623040468839153229143b7895134fa429c54b8b4d142d00be9a9882932ba23045568d030f9a1f1c45288a30aca1db4b8f8003005e0a740319371263621dc5528e25263e1b3c08f8b490a820ee45f7993ca6e346148ac811f076939a64608eb31cd210bc2a19370b5035ffcc3b5a7f888267cab1fc3b72d96096a681d35332ba23047918d032c7d023616b843f2f0e228c2b2971f0f3e4b7414e8fb307720fac046811eb2bb657455c8839154169f64668f22b4f737e451a49738fb219744b98a5eb4f30a7c1055a7781622792d3ac8b734e71ffc2b34c3f8ffe1a845148a3b1f8230fad38c0eb259d69be20a88b708ad69b603581810c3e4b3ab07d60f156161bec378a74b4d749d45585a37945268dc5185a69b4be4a9ec8e8559254d699ed2f9a6582be4b3ad31ca0b2a5228c2c50d8a1141169863a790a2b05769844fb982b13e16986d30834f06962842d30ca2906aa282ad2fd2cf24b2062abd2c839153d548e3c98795000546566ed87d89013202432551619af21bdc3a988411916685c46091610b0e2c2c75d89312a45458637b8669094e2b04047916105b2069406787370e6201a48ca5789af4a5e245144e458e0a5e14c23837b1c894c6e422931ab4bb07d45b9563f908a58fa16ac2cf05aa45c49485a5b909e55ead2cca770ff229a24a8c9511045695e4f891871459695651987fd1459694e4c88a70b4a3285c3028a22a0ff41fc5165a4f8bf62e5279ac003018210cc79a5a4d8fa615ec53d8a17148a41fc54c5a4b952a15ec550585385860cdcc295a499556299453b89911445691e50782c514156916535840f14b1024e0498062b4871fb43ec4fc39f8628c2d20c8a302da35f2c20d841144d68fe21c8482b47b04f48ac83b3034a096a063ca65058a28ea015c0c700554d4e9a98a5f107a2a6ad1dc37b060558365468605153134961778a96976348ec5d8960c965748ecb068d251656282ca778a189a4b28945238d25141935a66b48872b4731bf42658aef0aca26e258dc84b11922c6ad1bc73d0dce68c645b8cf69e3716ac3898c7d0e1e2e7c78d8aa9119a2f9c54b8aab106a1acc2d48603346168d6a029066b46329b47738bed00fe28c4be78a5a9e3727fc5559a3117ce2a5c4178a6d06aa0ab42d4996f0b56180c2b086bb000668d439d90b914b6566c78d5a3594da3b9c5b78b53146168c653682ad154a6324a395259a59e013c0a19258b38722ac7a099c3144222f44578a111446427c7e88a0b0b723f7ace1c8ab1e822ddc63e8a193386288c45b8a11213e44fc5058a1d0fda1cf4d0ec5f70b0e125c4e859c39af21874ce190c49a1b17dc6868586b3871adc2d359a7914a10e400155bd886e12129a2c543230a670a05ec0f314161f9cd0e8f2f06663cb41a9934511a228844658a23003e283cd1889ef05ae3da450a818904da0eecd1a83dd264a0f7c6ca936f065202f4cd3811f2b7a39dc50e55bdb46e0b5c76e95bcb46f185410859a78fce0ee40cf8299040e602c33799a70e762452d1ac851109e285cd19d12f143909b616b847d3466013413683b5076221446ca936f017a047ad19c2d726e60ca29a2c9ef0312282c3f380f33462121424080f30fce68c413b90c926e668cc5119345114568ce07987e73462007cc048a0eb46310d42148a23003e283ad17c76d1d216876505835313de3cbc7968333343a22cc5115a1d831222ac21a8485345a22e451051d5a3aa4364d0e5a2d886a20fc5e290d91146188414b80029c07380c227864900d615e2b78c8412de168ae167946cb4531dc4d145291a522))))) (q (q (q (ReplayFast.packedGroup 6 0xd6ca8551db940e28849f08a84a297436ca8550bf91864a9c862459d917e2b72053c35706b20d041a68a21140e293c51c80a72e55069607991da806300c42ce8b39000a422c3aa87530cd23aec25684a7217e211c3f0959d1e4a135cabc81a4a17f2354404c5f90b1604fc404459d80621d4c5588b391576422c2ce85f90b163f1cc8d80a9150a514450385b715f506960d2862f2755069642380050eaa19a494d914b034a1ce22cec8ab2a42485c42397051f9500c63a98b3915762a4c0188a072ab6436cd758a4f016a1d4c2da8005153e15ec079908b217e180c2ce50bf8bf2436c0c390beaab71d4c59c80311562422c3aa8a931576281c2da86d725f22bec4088a7528a202b4aad40318ea6001454f8b39157600c48455ae9908e232cd745aeb9156548490c884723a96ba690c91d4b5b302a42fc84ad0b2100c6549857b15621b5c05485f90b2212b454285b1097600c405892f6806302a42fc8591092e00c4ba4481b806e206acf2ca9f115e2a82792c2df1b112ce659c8705358a422c8a68f252f0a2c2ccc48ac10bf2657c2c558238fd63702792cb39229a1c14d6280050eae422c3aa87530e766ba42fc9ad70b1624eccc49793028a1e2495994b335823c94ab55655947628ccc108a2caa37640cab54f259e4a28b45a98a689e4b546c3028f25145d546ea1c9654aa1b6084549514d8e0a55f259ccb3935e21d4c3aa908b35b26baccf299250cd26a44d3586690eaa422c0029ad935d66a44d78875333ca64949599ac50eae5434d6b9aef22995436714950d2a36181451792d114b1453600485f90b16608c2d3914d027e15543245aefb5d60b64334875521160014d6c9a910bf26bc43a999e5324a4acc301951b35de161c30f861b0d2a2b0499a83210351546e7148fad91023eb4a8d5af3828204dc3c45af18b726baad77cebb0d1e2092cf2c8ab29663e6cd745925b5d66b64d628a3b0ea62afc00292b30e7664947e994b33245649639d8753000a2afc51d92b332493d0e38199e51e856bb65f18a98b5d72ce4d71908b0eaa6ba646985f935cf061c7af5ae38ea66b6439d8005358a6b8cbd8965d1de2101c84585f90eae23bc72a99c0acbb52cca5692b330aa6264d73989935d22834b2e8a48b5d32d4c61f8a32b13352b4c4c5ae79f46220ad71dac535c6422ac6cd8d9157d6b962e18a24b12b1ddc20a989514196b8e256898118d20e1ad70c8471192484cd6f92170c62004226ec00d09b96b7e42388c924262284452879308720042d6ec8c91fa52ce6381957c81a72ce40695adb94422a4c50398ff15096b664239ac521161d544638fdd359a3e4c5b285f91f360e1c0c29aa69f27211c90c84471f256b5e2fc99c0b5ab3b2c4fb8a11068628fad69c2ad1e396b4642388c7359a110c2208f92b59f071c0d45acd918e211c45288a335971e54cf95ac994d227dc51f908314cd3ae675c8edd00c56b1e3028a43082a29a2d62d91b21156b0e1bd8eacb5832afc5498ab130422a7aca7c3bb329d6ab650b89fd14d660c68e58a7aafeb121cd568480aed31ddc7185007909a401c7ff8062abef2afca8f87fb149d398e55f951f0ff22a4a637d17d18dd31867318b8300c5028ebb48abe800b1d4c00794210e763404a9097f52ab21d5c84594213582028c3ab85ef287660c400197f50ea6422c6808005207657dcb7a8813001e6b0c0cd8c60b58721346174c6180761a44a9082d9358631841c582b526ed6b0eaf58810b06317bc4269830afeb1d5ca109ac12ceb21343348eb91dc2018a088c11100c5597ebfa8edf14c557de3ab85ef109a1d5430985d30f3a162a94bc1c12bed094e12998ea800b6b143ab85ef109a422c334943b252e610cd618004a52f1d5c2f7943b358a4a5c392800503fe161c334965f0d2a59d40d45ac58eae50848459ac10147018c0518d7eb583213428f84a7196d54ae55d8abd14c254ac5264d018eae17bcce0908b358a3404d605ac58eae1d543ce8d7eb5874cd4c755ac18eae17bc42685d70ba61c6c3018613168635fc845813f0eae17bca1d9421001e1d543a98fc72b3e593c2bc94eb0ca23d54455956b292638a47de556b9e8628eaa10d56b0c32185484581130eae17bc0019ac10a3e0b7c12a94211afd6b0642685d6b57f396c9e98b5eaad7422c089884d0eae55aa16fc2dd05bd6af60c4864898df000c3c78c6eae4310a442283e11d6611bed5d8874810f6af49b283ed06523014237829326e667cc8ea92c31706087445399990fb6211cb8f91ff2e42021c1825abd865211fc1498301043a3552d5dc543090211fc0a19ab984f2014a5c3c0f30dd62e1ad5bce4b27d16ad61f8802d10e96ace41f89ed0a8621d2d58c7df065a068c8845aaf814e5332d56c2951aa96aae01697989b0f0b446c35aa9870a2d92d53c64b0ca218842bc5aa5a5f6014ad51cecd351e30eaaa6c0ab2a996a860628ac0b53f47a40f15a9da0523304726872eb537212c6a6843f118e229466a86230c4247fad4cc84507956a5e0da87ed1a596a567639a938cde6a464278db4a7371bf45bd9a39017f02fc9cd5a8f86fa46e43228d48b297652c35980bf0b556a3626889b8b51734fc65685db1f9945c64638b769bbf0dc40f18adf09a645c40b68ddf0fbe3bea8b8ce6322e1377e56f84d303c605b477d8b5705b20b6c6ef53adb17a) (ReplayFast.packedGroup 6 0x5c2432888ab270e52d481253f3a95621f42fb8bb512c221cc7789962a607411c91187e10bee161c00697d51f8a127c24584a31a5602442d38d0d263e233430d861f01d202a407388790e260064029988703f209e411952238ce219ccada44938d66124a727d08b2c3d34de3ed80a9176a1a5c25784a729da014a650c7db0d32587c0e780ad0b1618042f7885281ff32841c980ff157a20fc42386cd1a6e4c0c3ed95e124462a0c3798a1f27aa35cc25387dd0fb641947278d73336e00ec257806303ea4fcaaf0c9352b2225a2981c6cd0fb62abc56286d925422a0a6d8c8cb1d3534de69b80ff157a20fc55d8847156a1cfc3668ca107261f6c6d88aaf1e164f549818db314e6556450f86f3150612b460498690d3641b4c2c81c700c6163aaacc02d20c94c0e36687db0bb63f1c54186f3143e35cc253858b1eae07d40314db19a6e03fc55e883f108e1b3465083930fb61b6436d8a83143e12b434d81cd27a934de54880ff157a20fc55d8847156a1cfc3668ca107262a9c5628969238e195c69b8a4d324e0d84aac4d37801e2a742bd8ca110524c0a651c7db09fb132c63c40ff90fa1b343ee87db09fa2a0c49a86d90de62abc50f80ff1b622ff48f58ca3324e158c7ab836d29d6124469b871924ca62eca3dd28d066136c643e94bd1942293420e947b1b6154ae82385f701523f145da93a529db48e404f547b952221345e08a9c9b6343c455a40ff89fa2a0c49a887d01fe36c45268ab50ee236b46504db195061bcc50f86d9155e24d436687db17fa328c7b08563317503fe36686d9155e1bcc50f87230fb645f407f85ab0b52187c9de40ff8fb636c49e680fe9b631f6c0359a8d24c11c8e3ee87db038207d434c8723035113f636687db09fa2ad46d88a912afa2b145bd8aef17e64e760b593cc9b631b346d892238fb64a82721c02b021304240494db189fa2ad44268a9d0c0a1fe44208abb10fa1b346508393154e2b144b491c70e965f1c539952b191b0d9cc9344fd90fa1b3465083930fba1f6c38a8771191a2a44a5e8db10c06181454e92a1108635fcacf85e3158a25a455d84a9093e5d0cca18a7328f653b42e8806709fa4e7463a8fee991b1b343ed92a1158a3234d7c4ca194c2212c4278851157a2ad454e8ca131ba2a426ddc58b1f8a027a651caaf0fb61b3437991eb0d8d32865309b0319426bec54189350db21bcc9118aae994329844278ab510962af46508aaf298636ec6784ca194c2211455d884f156a5784d81873f1052390c65088451576213c55a873f10962af43b888513372488c6e48a7308526c1c6518dff35fe161c30d9afca4471a84427884b0fb6287c8f586fb1ec210ec9324e43abc26c0c530884510a2213c42585db0b0e162c91199b9095e328c46a880919c6191c822861b013e0314b4d8dfe99c715e42aa8e429947213c42899b910961f743ed8429360e08046ff9aff19c6328c2d298b10d265702911c5db0b0e125c53088451576213c55a873f238e488aaf0db0314c2211455d884f156a1cfc42587db10526c248e3953932a6215c2ed8587092e5782d84c8451576213c55a873f10962af43b887db095a4eec950858d1d76530c3838a1f0f660ab45398cf10c06078c2d485a7019a130cb468d2f01956c0e530884f156a212c55e94ab360633c2d7dc7db0d9a4a84d7d5b03b606298442588450fb6180c5778aaf2a726c2436692a0b60729844228abb109e2ad439f882915066c2c5579b03238e2a9c49a88570cae176c4835b0b94c2212c55e94ab109e2ad436c8cf1361329844278ab5109636ec55e5b0394c2212c55e94ab109e2ad43b88829110629844258abd2956213c55a840720ea6c0c67859b989a23f147a985a70bea66e2d83db010c36187c444987f0b0e162c25799bb01124c940299b05848e0ed2c3fc5f5256e18dc31c987eb603169c2d484d336016c0e30185a70b52134c2689aff3603544cada92610b1622242fa92b7048e4c941da5aff8b4e134c2d49afd0b0e162c25793a100a615e40e299bd2c756bf62fa92b7264a071412583b502c658ead7dc84b108a54e4265884f0fb61b34d7cd8b131ae2bbad7bc8c1107e228a35ac6b50fc105de19e81768b9b1fe42e65a57b4ae28ca416c7151059619e4159866b5eb1fb46ec408d801e02320efc6cf03bd32d619f8cb4a9e35144a78545d8fd251725fcd7b117f15e563f69794b5e31fac1745a6f866a69ba2a4c6550a91545e43e95169273003c49c4fbda9063ef2c0cd4833031612ea41984ab5df2154c304b31801e2cc2ae3c0a52b8d12e63ff84b8b05f0d24c1754e782ce539ad67c8bb18a9682e45e8f0688f7003c23d405f916e017abefd7df1025107e41b841eb1bb1fe48974db3906236cac13c2d9304d590608a98dc9abf357c16f559d85a66b3a1d7c2dd075d529e1679a0a990b1fe464249b18bee26c29f1c6cf2c814ba600792e8a1f70b5c87d4f3f859e529a624c78d18910b6e9f180a48247003c79f40a585b2048a031c0a500c5043e0878062821304240314115822a018a065c0cb00c5026e04d8062813f027c031409d813a018a08dc11b00c5022e0458062811f023c03140898112018a091c2db00c5020604080628017002c091411f8016047a004c009024555e6004811e819f002406740d1801203425fcca1b140229fc5fc8a6eaab7)) (q (ReplayFast.packedGroup 6 0x29545ee8a3d18f627d452e87ff001e296452b955d0af6354625d8e1297bb243cc7e8f36921f3cdc52d8a5d141e1b5448791d514c62f7452985b9213e28f451387ff21de6b846a88a5e97bb3cdc6e68a5d08aa2f744238d8097bb3cdc48791d5118e296c4928bdd17da289a9a4c8c7246718745cf922b0b4d2f7652e8a0f147a07943ff84551e6e243c5b283332f26231c6e6870f1b0248ccd66840717b94756463883f12a1243e79b88c714b6283c7e898a71e8e294c5138a3d23aa298c4878c80a3ab521cd4b4dcd9e6e22ac40f8a5b0e1e243c5318dcd301943be19b81e52aba279279bca5d0a52298c5328a5d0eee3cdc8ea88cd103e254442090eea3ab29743bc8c7b309143be52988b714ba36049ec87092b053cde52d85b9213e289c91d8b9106660e0479b8a0e9b9b23245f597e12c1136065298a5f0ede296c39e96da921f20fc460890f227e4c0c40f8c6b14a628f438483bb141e6a5c513934923013206463987698f7294c52e8dd1355229943fb88b70eee31ec53187791c6131ee5298a65116e299429487f70eee66247788e908d4b1ffc3ea86a506252f2622a88cd0bee3d1c411881f1f36161c823868f095e2c0643d81452c3a24be2bc806b0aae3732492ca6320ae2562487c00f14b2230c41f8a5f125e258452d86570e7a2c048bd8925086e297452b86cf0af6243c5308fd1114a27d4301918714aa661c507934135ea289a487c92f107e258452d8b0122f629744618925086e01a40368a5f0e7a32044878a3d345a5a148ff8c33179218e443b846b2fca506a5e4d3dd17926102619c18906d21212487c92f160245ec52e88c3107e249452b896114b61b3c21b8a5f0e7a195c48789f5031243bc63d8a27056a30ca640c83f125e258452d8b0122f62974461892514ae1b3c21b8a5f0e7a195cb8e88a7147a0a5c6c08c7b831243bc2428a2706fe30ced7a8a0e960320fc497896111864754cf98a3d160230cc6408a6118f6295c9af9353114131ee41f8961121e27d40c488c318f54d4e0358a3d16ae15642d38a5724d236064fa890f8b6a296c3f28a5d0d9e243a640c83f11863f4445289f51902101c6c0938114ad36066b68beb144d30ce41f88c316022974cf981590f3e229a580d9f317ea4364955492f918620fc529935314c2572458099f3125e15a42ba8577255630ccd07972314ba1be433388a51886057c3af8e090c9530cecf98a61117e230c52f8a5b0dc61cf46c08d7c925f2c04cf993532b925ef452b8a6114a6230c41f974f14b654ec52e97233322462c1998341141e28f41678647335a17ec61981c9125d54ee52d8a610dc61f9452988bf118620fca9d8b3d14795d3ecf98a53118620fcd07972314ba1be4a9d8667114a11240af864d0bfa17ec5da8c42ae474bd45134b01a6a6298452988bf118620fc580974f2e4628f452e83413322683c74a8a2696034d4c5308a53117e683450797eb14b66a342228b0114796a36530999106820d3451e9393144d6646cc88a60afd7283c45f88c3107e683c513834d2fd64ca497a8a5cafd7289c3f3889f05e25faad06d35314c2294c45f8357341a683c51387e7187968365298a6106ae664645f80f329bd5ef6ae497bd118620fc2fb8b8d0ba95ef6461861d107e683caee99acab934d4c53080f314a65724bde9991341e683451e834129bd683653080f314a64b644fa835929bd5ef652a8a53144e1f9c1a688bf2eef1bbca8555c9a6a629845299777144e1f9c1a68a5514ae16c4ae48a52aeef4d4c5308a5514ae16c4cc89a0f1cb2296aae4c8bf102954eec8999f317ea5ef44525353918620fc9a98a5b1f3617dc66d887729272ed43ae938782826a9a9a9c5f7107e230c33d85d5314e25426e8d0571ba24a969c39352a0af298cb2f800f1c7537462fb882920ae29944618dd110e5415e6e888291e52179cae4883b14c1374689f882920ae4c0c5328f29254a374453052a59052415c981883b14c9415e3a98a5b20ae298451e9a8d071a294a82bd2a5160a1d4c39d88cd18d6051482b9acd14ca35fc794505794a6415c22552a594a61d6c7048b05115622dc45f8a6514c26b3463592a5113e5dda952c00f1c76298c41492a5144e294c5c9873b0ea6296c82b88bf14c25f3452e8d272a76283a82bc00f1c76298c4149303147a296c63583bb254a289c82b8a0f29262984be6953bb5022542a49c33515b12e4e635800f341a09c49f28b929f0f0d3456c483b906e22cc43e883b1e52524c41485ed227e6bec43c8f870cd254ec98d90469f0f17b489f8a5314b61b8c7c3893d35fe145c1a69afcb5ff24f462a851735fb5a4c5135afba27e294c0028b0514b65bd44fa9af986b22b62d46c341227e294acdcc1fb05b60cc2cb1da11060d650e69a81e303ee40daa35d793173e187446385a728d613d42c6864f02ba4afac43cbdb2f8f00e468dcf411a36132c31d85a6aec718bc31892aaad3710d41b3847eabc3072c70448f3882e23cc70cc4191c31105e3bf84171105559676f8a65245e5d8aa76c6030b4a559444053f38df664fc8e85387801e20ea981c8c31f264864129d9f3114903963718a468033411c91187e12606023c0cd81a12af621f42fb85870c06184c30d861f0b4a6004794801922be325c36586cd04a603a405480e501ce1db4c5d829704664fcc38984a909f6) (q (ReplayFast.packedGroup 6 0x296c8b88a6500be69bc52f83bb18d545c615e8ce5af9a572260dcdd104c20af4bca8da514b645c45324865857a2194cfa8b65b1ce6a8a432cb6506ee306cc06886498370af45b2837714a60dec50785f723aa23348c08a6516ee297c02f8a5a90cb0af45b2837710ca28f45318ce50dee199cbc98a651de21fec82d92ab0eae306a955cb65057a298c67286670dee416c888869b095e646c029511185fa073c34a9900a0b71a64b0f81cf038e6b5a6e9c0330cce33ec0ed8d670eda61ca672cdd104c2540452d4173882605cc22d4b65857a09845b290131046296c4668a630fd25592432c261057a0d944328b3517da404c41488ab19ca33441dd886714c648bc42e4ce5857a0d948c88a0f170a27d40d582bd132a29542dc91cb14a5219615e886506ca541c167830304f626548c8901303a6003482d84b0970b0d944ca82cf33ea3d1caa690891d9a09ec97d8d4900a611cc4668b8496df0d94167832916de05a4945494b86ca0b3c100894a90cb0af41b2826117da404c4558a5b0b0e163459a882910ca298c9178ce49793567c95b885303860934a304b35859e641c3f0867100c509862ed82610b0d252e1948b6f11e705a4068426191e60af459a826117da233460c86f70dfa295416799a5141e16e452984b1170a334484481ab222123ce5e48a57166a09845f688cd14c60af460c86f714b61fa44638a6511560b3ccd28a0f0b72294c6e885db1296270c4c386710fc2161c24b8ebf14be213452c85df0bba23ca5e4cb3504c22fb44668a63057a306437b8a5b0fd2669450785db0b0e125c75f8a5f0cde2f2424585a70b56186c30f93cd1fea4aaa5e4c2cf18321bdc37e85872052162c5f688c706ca16e403184b11c9a080429c832916de66f4227829b279a1cca130c2bd166a669450785b914a637442ed8a271ba6298c130895914ae296c2c386f70cce3f149dd84af33b231e40528ce3179266f4c5e935b9f4e0cc26e9ca271ba60af459a99a5119a25445bb88412f01098659a85b914c60af4c068a2714a637442ed894b1386261c107895914b61bdc3338fc52f2629943fc84171c32098452c903b200e63bc52f877131e1098633385db0bbe1774642876d0efa359c574820111d20984ce04dd3966a16e452982bd1ba247743bc86f714c6256452d4b358bb628f459a88cd11a6298c5298dd3144e3f367e68cac9ba70af46e985db2372621c51e8b3511a6231c53287fb115637442c3858b1dd2180c9608cc326b666f26e9c2bd2322283c51e8b35118e29943fd88d314a622ac6e885db14ae374c6f38a5b00be297c77485cd0c0629646c18d7f109a54ee77180629ba7295c51e8b3511a6294c15e9191141e0cf44638a651156374452a9aa313ea557401985b30b9a29646e98d7e966b28f415e85db1e82207c4118a550dfe0ccc5078b35354627d49c48a572aba16cca0dc0331ba6162a9c4d09f0b0e646c82293818a72338a59ac2bd103e1bfc411833316ee296c2ed8a27247648dc3f68b350b154d4e53297cd2efd48c61e98a5a9e6f1bcc6df4d81927a1d82617c19703a1306e8788a5e91e72f2c4794219843213a40ed84b30d9523ce3fc968f11e52f2615e80a501960334339820131ea1b14c77876d279a63c257bc8d31e81243e26595ec8c63211c61742bd8c6216e44878f37167219a415e870318110af648786311792294c52e88c714ca36045078f370cd22ce44558a55057a295c60d92311d2e2bda918c1ab0d264774888d1cb13e9306e15e8a57179229744638a651156567c57bd82114b10af65e48631057a6a84d4f42bd94aa36045078a5322222f2446683fd121e3cdc3348b390c6227d458584af094e2b046718929019a0af4cfd8698857b19a425380a50fc2306c463881d0d260a4c95b93a50b1604fc324861b15ee457c99a8f0d0e650a4e126828128c20a4c15e5111921e3cdc3348bc9118e299445586311b0229741b282cf1bce30649c48ecd2c9e2964c108a57351e65f49d28051039e4e146718cd12a0e129c56082710b0a018c0669461255e07f4324861b255543be05885a29e6f29745e488c714ca1ddc4668d81141e1b6cc784bc994ba360450786310db63d1c5e48a6523aa392452f876f31e139267c99acc9793243c318881f2c9e29647cd8f4710462fb452e8d81141e1b6c5298777116e2f24c7886693042295c58584af094e1a4c560880900a624a4190824d014a06a2709c4a71253032c56046319b02283c4948a53147a0cf43188a5d0db607944878de714aa6a8c4ee89f49253427c318ca5d1b02283c51e8a270c622994c298a531d8627d419b81e50ffe243c4698f9b1c262952318c8c71b02283c51e8a5d0db607943ff890f1f3629547248fd10c62295c25d976b14a6289c8b48407359918c6724890f1f3621f451e8d811e6e211cc9292172462135c2d385ab2ec618c4689879512513cde52e8a0f0db6519452f4e49921e3e6c52a8d81141e28f4513833714ba07943ff89f51c2763fc52b8dcd961669dc5604d819b0237341c08a5314ba28f43ff890f0e0a3744bc98a651de22f8e45b8be29b9b37344558a5d1b0228f43ff8dd1118e234cbb48a649b9b39244874d81b312243a63dd9952e56466c5eec66b00c5243e79b890f22223cdc4638bdd14a6243c52d8c7b27b22494411837b144d31ee79b890f305a) (ReplayFast.packedGroup 6 0x26a48e04083918e003c54b981d1462020c0a188e1114e180c30e8a8b10463f44d6e857b06660e044ff8a47143202d44008ea51e823bdc53e4ea5af562a8a470c76d02866b3404188c72f26208cd6e86cd0702291c50c88e1341a3a92470c083118e208c1c08a1935ba291cbc986cd0eda23840a19acd11323a947a08799259e06040014ea59546399e6ed90a891c3050cd668aa50106003c54b88d7303a28c4463806d0c42559445290cf0ac61e5c41f801b0b4e2a8cd6e94fd058a2a2c7528a468287020cc0e8a31118e101c2178437086a10e491d99f3148e000c0a1991d0ac606242d389ff24162a2a0a1c083086e67ccd6f842f0036003c54b88d7303a28c44638dc529fa2aa4a4e83c510465b244704083b03a28c44638a6d010639245528e67088a67cc0a18dc5262a2aa20a1c0831cce1114223800333e660744638e4914da003c54b88d7323a156432385db0286062c3bc94fd1552527445e88569ccf020c4638e491cce01b43109565114a1e5c41f949d10460dbcc0d4e678106231c7248e672aca6bdc411836f2692080cc305349918e399c453861d0106228c411836f1e8e5e4c3ee87db2aca01a4198928b01a256d42c694f30d965e1a733c083118e4d247a38e66a6931db404188c71c9229b441f979310462aa4366836f1d8e372450c4e6793fe231c0419349114a3034d06860315162a8c8c38a7d2f0e0dbc7335787918e020c7249aef23aa2aa2a57c8c7109610fcd4d978719aa30341b8862333e6188414e988881076074463808315525e4c41f91d521be17dcaee8cc50baa0fecbe68185015261dc32884fb0b2133162fb883f118e437c8ea8823012225e698f859101de647a46bc02f107a6b446e842e98bee1752041d81d14da003c54b882f295e4c2445e80832f9a52a2041c8bd351e006cc0e93091462291c19a9a0b001e2a5c41798b313362a8c3ff897931c6211c9a48de905d60ba4662808311ad4d260079349152d638e45e98e2b51f6074984800f152e20bcd6894a8a69315ec9a48a8ab03b231c5f68823148e0dec50c9a8f274e6b44c0e8aa2b51f66b4554909f14da231c411837b14322fb452391a300356a36849801ab35b629c8ea534b9262231c84f8bed107e2dfc9a598a733e635f4d3399ad19ca1d6c3cf4c91992215e2c44c84b05ae622496e5435a86a284ad2ad76d13e20d0c5125a3f8302120424283ed057168364638252b1cb63fc525576195da284a994c1e51be5094e9948252adf33f44a35547b918e208cbc9870f30ee496496783810315469e4638b7726125e4c37f8a0b2f9a3f0c4118333274e006c7a0802f001e28bc30e99f3145a1e642bd94e126521f6c3ee947b2476469c512547b86e2080ca3d8ff4a9c310dc2228a2929c26b4c51253a7918e212c5f7cbef31ca67ca7bbc7092f252d2e516867b144e21547bb927314665be4d2a979335a21c248b28a0b0d9e4e9c5149add16954e9e36795289eef289c37e8f412f2622ac7bb959f145e5a1c69c82df0b0e19049d3568794763efc6424f7794761bf45d587e90cf6125c24f82df1a7228d475f8a0b26ba209cd728bc1145d3cee518874b105653f41c991011eee3cec91d9687083a234c411833317453ddea7e8a310e96440443e927314161b9c51b97611c2e3ddc7d59664aec3282c3738ecd1c2e3ddc68596649e7728c43a597610035398ea7e801b10fa398c79d874b2ec316e48804f3b90fa3cecbb059fb90fa28a4d2c801eb38b28c460c8f8cb32319c406558fd89663002c7acec715e163c65338af1145563bebde927b2d7d47f630f91fcb18f14fc67f584986c6421ac20c979003560361b8836516155faecf990ceafcb027c07c57bd8c5e6712147c5df051d5e5695b8f4aaf0316d4659577f8b625f12bb5c5610ab6173a73cc7f91cf15da62ed8da4aec7338406583270ce21b2aba7c29500055c8e4568d5aa79747b49e54bcd859e019c77687db06ce2e845c180cd0196000c26684a3179958761b6961cadb7187c00140bf8b56169c06180bf300158760628af926d6134405247438e921d0c4ad560987da4d942549900ab9310c42198002ab0722ac61d5565b3e6229aaaec61b19854d4e9a981632af14d4ea898163023d327e4658c9ea5f70604d1f52ab8fce521291bd203065148c63808812983716c452b49258c161064442486586de45aa15ec1ab35e109861b5929c80370af449286f710ca289c00d8a5304c25e4c6bc8a651b4a298a492c01b14a621945138261057a249437f8c1b14c6415cbc98d4114c948be3018aee98370af449286ff1af124964329237141e296c60d8924a2e323344a849258036294c4328925144d306e60d89f50036294c15e91cb19ca295200dc865144e0af48b888cf00362ecc52f8a0f2462460415e5171857a45c48c0c6f7175545c615e9a8714b621945138a63057a283c8b888af26a545c64328a2714c61d2c3f5905704c2215a60dc865144e098415e8c1b06e23d1c8098a5b0fda45c47e88b912aca298a8b8ca2714b6294c466892498370af44328a2704c2306c7a098c71156294c8b88a6320ae34fa8b8c2bd183633964668f4098370af460d88ab1e7a294cc0688b719ca299260dc2bd10ca098460d8f3d0706233c8098a6320ae53f491788569837294c51e82bd33ea283c4328a27055a306c53188cd16ee)))) (q (q (ReplayFast.packedGroup 6 0x1db40418bb135a247ec2218ddb0aea64742b1998f01e230ec282849728ba348a5d8c8c710460cccbc986cd1eee3d040a18cbf1236020c00d8fd31c922ec27e9c02f241a34645f6918c997f246c04188c7359a2294017884b107e5e4c4118f411eee006c36683331a322fb45d8c5c12a21035648d81430106231c65f8d7d359a2294017883f2f263d047bb86cd17623464c538bed01a935f61519570997f050c463806b0aea6474cc780eb1045246e5cf891b2f261bf44638143104618745d885a709ea193c075998f35ba51aa5d8d71f02d26b3248dc8c70286187448d87990f2e2e7ca5d80029237231c0a1861d173e169c2b1922b28f6211cb8f4143918e24fc0a1909f314e2fb45d8891b0c3a2e4a641d74109ad246e0a188c717da427c49f801b0106246c51f8c83030a293a641d9ad0285246e5d88143118e208c1bd833317da629c84f893f0036020c0078c831afa5f3448d8a6b14d229c42bd8657197e1fa48ea8a749237050cc53891b1fa63fa68ea8a929fa7050cc53891b1bd2231c49f8bed1762427c5c9860323aa2a1477b8a069bd3003c8ea8a930af62a7a48dc8c7127e050cc53882306f60ccc00d891b2156285248dc91b234627ba48dc409123535f600d8a8d2ba629ba641c01b05921a8432a990b081237a420486a119052ec60a188c710460dec19997930d9a2fb4c53909f127e006c04186fd176217047e99af714ea288452784091af93f4e463893f0286427c5f697930d9a208c1bd86fd314e2ec404183330b823f4c8ea8a4e9fa7050c463893f213e5e4c411837b0dfa629c5d88333080e3f4a7efc63509f6161a7e9c01b059235f46f4c9ef212228526bec01b19070b248ad4bb1918e187445385a70b5213d40b4998e8b83003c71d87e9003617042039561359a235c20488bd28e9235e5358a3f14d229c42bd95528b8350e40c28a1114de40b451f41858fd247ca0a1cfd30286231c49f81850b82320c46b8a8d0c3a2e7c4538169231a51ea46bc1430b82320c0c28a7f1fa629240078a99118e24fc2bd88d735022e4c50086031ded235e00781430b822a642bd8fd314922004463893f1466320c04187ed11ae2ec2641c143030a5e4c4638c83104517060c288c710465e4c0a185c119070e0438748e1944a28ac83f8a0a8b8317040c28a2b1fa628940078a2f0286231c49f987713e22e4c301861d145a15ec77b45c1810606144638fd311c2050c49f800f0b826a045c986030c3a320c3e791d51afa29a44ac8a929afb1f3c2bd8a9f198f25645354c83a8721fb432a801b001e320c52288d70fb1320ed6488c710460ccc2048c8314f242444fc4c838fda195464196b91bd1320e0079a43107a3bdc4fe4b93914e4634d3345c1830a5e4c0a1870e830b231c49f85c1107e6bdc9f29a41000610dc17488c710463ddc7e985c135ee20fcd2093e5000610dc1c381431afa1874a1c829b080e0cccbc986cd11c224fc00d8083001e31ac5c9873b160a46140c281450ca2140407a80b101ae320c39c8653198e3f7cd7a8a329fbf349c51293291451331e1888a0c8b833ddcbc988c710460ccc3668fd3028624fc00d8083001e53f42e09acd108e22847ee99f31fbe3fa450d8a212bc6195471d8cc69fd3211c7ee88c7127e003c7f491a71c7625646938a6ea34f349c5584fe9918e211c450861d28723f7449f801b0e962ac453a9329149d3f7e51c94e114151706a7e8f772f261b347e988e10286020c6ed949d1b8a3f7c6ec8a39145a5be42e04fdf9436283450e8a150c3a169c25992cc9b8b00bca7e8f770106003c7ef8dc50b2650e46ed94fd1bb93f7e5198a2f144a15ecd3d4d19a93a376ca7e8d189fa7050c46380831c9212640178ddb29fa5e4c4118fd30d9a0dbca4e8d199a32170451c4dc59d4a285a68cccc730722ab2663c67f1a4e563c4ac8a1091c3231c49f923b0932238249fc84b19aa69fc45048e18286231c72494af00360b1451c979310463f4c366836f0b811d16450968533e51706514916534c5050e46397cd274e006c0a187c5058a48ec7e98499145252743a24143af9a00bc04188c70b823f4c24c8143146a469c55b4499907e4f94d2096850005050e0a188c70b823f4c04184992f9a53f4a4e88e107a628a2470d3a7003626443a2d3a7003647c451c45c18286020c24c97cd144a0f4c5254499af9a231cbc988230dfe34645068fd31e8e28449d3801b14161fb439e91d523e228820a1c083118e050cbc988230dfe282c19997cd2f261bfc50e86570e7a003c50b897b136e24fc4638f4114261b34411830b274e006c01787ed1b8a28542bd867d092e126424d867f0e8a06c47a288e1080e229c30185c10b0d23868488fe913de0e0c50841438616020c46388e1028630e466397cd2eea37164638f4110462e7c30e8cc334e23f7a663d3a7003628b45cf861d02d237146618a3929c2000a0a1c20f0616050cc1b9a55066e3f44514414391c2101c9d3801b2f9a020c46381431f865e4c41186cd2dda4704a7e8a39212219f44f884970706468c9fc8cc6a38320fc9f285f724ce17520a1d3a700365f3404188c7028620fc6be99f322f20f4cd294143a74e006cbe680832f261b340a148e1918e229cd7b979310461b3419988e101065f349d381430035469e4ac8a709d4b0f4c54d48e1a34e28e20a1d49d35ea) (q (ReplayFast.packedGroup 6 0x115441187050d9a2ddc00792cf323a229c20386390cb6198c3328aac8cc748ec19986631436456c5244639918e020cbc9870301ba11940009add00522ddc6f497a288cb18740b8c5a7314a4b3a06ec6231096000406a808335ba00a484f84552f261c1438186cd118e208c5bb800f02e211940c080dd114e1db431c85a70b52158c6414639aa5e528c91d83330cca29fc5008a1b149200cc2d98cbc81bb231c0418823000205c4d6e909f0c46212c91d80d50052115419997930e0a1c0c3668b77001e187431c94450b16025432d866514fe280452485b301b91996017866315022874c728a028cc719743b788e10fd6198a32dca8f151a28549d98a428c4700044638823001e43643bd99f30cca110458d829d0c46061c23583b101e20ed2311c0010ef667cc3328b1b052e11040419add118e2ddc30e909f2f261c14381802901aa511431090d9005e120c1dd87d30cb6188c46380010ef667cc3328b1b052e5b0ca02844109060f7c1ee85db0002427c3e480828fa70004463808316ee6b74bc987050c3a1c0c31088230666003c0d947c9b38234bc2c8477b81aa231c041882316ee2284452920d08ca6472332c08300026b7484f90d901aa00a446388232f261c1438186cd16ee003c301861d33e61884a22843711461db43328a8d14fe28045249a4d1ded199691d802f08aa003c32d865d11c21faca5186638cba69345768df91ec5196e5408a1d14066394bed46238cba1cfc47087eb10bd06cea1c8a8d14fe280450d8a49349a00cc2d980b5302d03564238fdc8003020cbc98703118e2ddc0009ad1359a39244238b390cd24634a4899f334cd000604197930e06231c5bb80010c3a03540d98b932e3e69a20d9c61d01065e4c38188c723fa169cd2f8555331d035646392ca8003231c04197930e0a1c0c3668b77001e00045468a99155a29bc50d857b055a03548759a0f2f4622f4b57893f0eda51ca06ac0832f261c144638b77143629bc1568a010e0629fc0078a9913b6257c4cf882306661b341b294af1466006c0598bf903664754558873f117a624479b960302ea1dcc871400181065e4c38188c716ee4f2404197930e0a1c0cba980832f261b344638b7700022a3cb9382ad0cb63fa2000c00101065e4c38186cd01aa188ca3b91d51509196e45e94728c47000406a97930d9a42320a1c73f2ad903563fe802f01065e4c38188c71046003c54d8a81140615ecc7f8a4b06ca52bc51a801b058a035455b87eb0fb10356bc986cd118e67e424c40018002035432e91d5156d035600088c701062ddc8ea8ab08003231c04188232f261c1438186cd16ee003c000801b295e24fc3b680d5155a29bc9df8a1a81ab19745258a81143a2a3cc7f8a0280031f543e0802f066603541b295490286197432f86611346277c4b18a9b143a2a3c5388a03146a0b1c05988db000224442248dc90e9a1d3c7a2824288931decbdf4143aa921f04546899f12be276c54c8aad146628045378a1b058e198c332873f117a02cc6e488db2c061dcc57440d5872600bc3ea87d30f921f044b996af1bdd020e463800f0106050c3b6891b01aa112484f98a717da5e4c41186cd06f6188cbe693a70f321e5c017801b33e6699c452883f293a2cac92c8bb100a2196c2bc8eb69657231c0a186230f3267cc22498a701aa427c3cb9a67114a20fc9d3801b17da246c5fd465b8cb62caa5d8c053256e191c5a5c5390b0d2caea008a3e8cb71fa4199885f077e29ac53489f7142215ec05a880114ce16cccd446238892231c411837b2f26035438744498c46231c22488232f26050c44c884701aa3204387971f07024a9ca3d4623918e11244119793028622643ee80d50f321e5c35c86ff259e000c32d817f03020e1a224c0d50286231c22487990f2e68342e0d9f3000614060359a648893231c22488a5118e208cbc980d502863204387838134ce01ac9534449918e208cbc980d50c46320438783810892162c2c39287280a6a9a224c0d5028667cc640891b118e208cbc9870f045e1e54017829d052e176c8ea949d0ec253f4a2292b723a60a02078c11f05bd03560a18083118e0354cf988990f2a1e6401780f12f263ddc36684490a020ba468c45018892006c463882306665e4c3668f7701e2050c06a99f30f32246c04198a717da17048ea951088930e4c22480f102860354cf9829d1132227c48d8083198a14045a58a388a03231cbc998a705a20ec41f183e5256e3f7c822449d9322006a224c0830fda0b8c463882306665e4c3668f7702860354cf987950f32376c01788991236003c24e81b51436285450b87fd0af611243ec94af348d12763f6867f0e76527498c887508cf3cc400d44498fb258641618a4a81e33f448ea891b02860354cf9879935ba231c7e897e1213e1e5414e82970542226444f86230106003c3b080f124861122078c0f105be55d4233804f030e5b0a233c9c1213212742c640f187620ee41ef811f2af2336206ac91b0286020c46380d5213e433cd6f97e110463d04d6e923b01e2229441f84499b8a5dea078c4670aea483206ac143197e0a8c20380d51236231cbc988231e823ddc19980f126962ec47e98e4918d61124a1c83870776057c327850101ea02545954fd3918e4834b8f918d1e8e42fa5d8ccc501e35e4c3668f77118e3d044118cbf0286) (ReplayFast.packedGroup 6 0x8cc15398650faa2afc53b833f1e391f56c37833f1eb1112e95b88cd0002134435d9a1100c61f841d78bc8857f1b3446688ab213e1f4c000849720ce122c02885f50a721504d08858b2b5a018c3ea861b0c3e169424984d7308a1f8437f86bb057e112c6c394a1293a06ac34088719e362862225c44b22ea214a3ead91b213e16a4bc786488fa701e461d837d2f2e46e456b80ab0c8a18dc2fa887120ce169a3bdc77b147e28345248a4b2ade58423bdd589292e1054bf496368c73609cca141b38ef62afa03cc079119a208c46690470bee03bc32893810b0d01e631c81711d860004a5980790dfe49cc0d98abf14ee2aac3a58af10457000441492b30c2638f20d9c171000218e476180790dfe49cc0d9822b30ca0b0ca5694b330de0cd420a8ba306224acc0588be6845747f40f1861b19d106ce00086391d8601e437f94b3036669ac55f41b3803605c400086391d8601e437f9273070a429ca5994fd0fa661948fe80c515be078c0d9805d0c3608ac2498efb065e1f745ab920722011f4e00d82c52cbe52cc1858ef10ef66134c37477b94ee061455540798c7205c43878ddf29fa0004a5980790036597cafb88c70c4629dc5558a3b1a0e288a311d4fd0c463cea03cc001296618e40b8870f1bbe652c76686cd0ef601e441587d5104606cc06188c70fa629b45088a290e9606d419b88e12092213cd2d93cd07763ff426895bb21ce1b2c309863f138a505407e83b502724d4a3e9c82b123652743e989111461246ed2d95bb0c063452463ca47147e2bcc51247d58faa01e600081710c721c3cca58ddf0ef652cc53b8aab14760f3c4ac929510524accd2d861317ce44b403c99a28fab00040b886390e1e652c6ef877b2966231ca4e87d511c21f4c488c8d71415238650898ad1451231e6ef884f34b63ff426885a70b56187c49680e9279a271485c990f0b191deea598abf14ea293cc4e9a5b09a2169c30186130ccb4acc48e463982e200045d58d79104a5e148ee86390ef62afca3c866531391dee0008171175635e441291dd29665e1431c877b0faa231ca598a77147651241e786652529231e63e84e1118e28a45198a0b0cca235e02f8a34918f1deca5987d330de284433281b519ea29c23eacaab146229b455487d390562bc23bdd49d0cca52b4939986530aa1d2ca248a6d1432614c5514665909e34ac337957a8c7352cca7e80d9003657dc880874b1556269451886238ff6007a0b8c00130c605c45d58d79104a207c8ee94b30c46199c63c8d2b09a6324431c92b30cca18dc95b85a901861dec68946659af2000441286671a5618e49598c7909a647745d598630b161994054809f0c3e4e943bdc003247207140ff873b2c76359c3b6877b145628a45058a3b0de668c23bdcef10036582c53a8f5d144119962d480eb0c9118e65f380e91afd188e6bc8bab00020374311861310a238f2311d7b1295a6154cf18edb0c725974a4b9637312a5fa20b8d8631d9a000436686f702e222ac46688d3103a06cc05880c50c46593c39d9ae311de6054b2e9353274a101c778866384e60ed2311c6f7000252b4c2a964f256603543f586230cc63b6c53b8a510cd23c941e792350586129c332466380021bdcb2792b301aa52b433d86631efe284451f81e5066e2792332c2bd0d39198ea5698550fd6188c9598b531a8218e42ed8fc51e4918e6a56989f1db64a14ab7873f143a2ab4c298a708c4752b400d8f65003e54ca0d9cc4d0b5105c637b98631d9a208c79e817117ce16a4cb785ab2812180c30d805d183a135c001800d0366188c077858c8c473d1c37b86cd000203d43288147023e17dc95b80dd048e188c39d9ae3311a597420383b48c471bdc31140dd81ba006a311d4b32afe606476d41b38af214f40288b2082e3208c07581b30c0605c20d9c82301d23d1c79e86f730c600040d99a7d2966188c5198a25147228ec4158c3e8c47000479e98630dee3d1c058882301d206ccd3e83330b82655c51145c1a96646fa0d9c0010036411c06ed4ad2966597c7b2985525a203565198c3f1449000646380832f26208c381800101aa2e7c075846481ab020c46380011e8e30ec41183832f261c0c3828b7701aa06cc2e080dd0c7228cc98a8623156118e636686232bfa19743b781432ec103762e0801b01aa03740178083118e00047a38c3b10460e0cbc987050cf6003c7bf8a2911ae1facafe8623a6664d3c02445c18366035404188c700023d1c41183832f261c14381867b0b823dfc5338a111b1a28fa2e0c8c7127e1db40419a7d03665e4c38286cd16ee170450d93bf1561170604181b301aa231c0008f4716ee50e4bc987050e061b34a1a81b30106231c5bb80dd34fa5e4c3818143288906ce06a8083118e00047a38b772872037441183832f261c1438186cd150228745568a4b097607940d994c7127d06ce525984114e1035606e80d5151d037604188c700023d1c41183832f261c0c5bb9ad1359a211c59c866916fe52442e040d58106231c0008f4714865e4c3828a1516ee4ecc5464001918e020cbc987050e062ddc0009add01aa0374232865b001e020c4638b7710465e4c36687030e0a000422a909f00526b7406a8623109603742328639288a188491d83330cca06ca31cc8c701065e4c381862301ba11940009add213e212c91d80d5005e))) (q (ReplayFast.packedGroup 6 0x28a444388c7281a28c2463cf1f20f1221e36f88ab2935188e3598a0b010628dc00c8a330dbe28943e094b50c4628ec8548a390eda459441f80310cd21cc44ba8fe71e4e3ed2311c019010628dc5058fc10c451ace5058083146e006451986df1452516445d949a8033020c51b8a291416006451c945111761aca00cc887010628dc4f88a29144a00645169093144e231c51d9ae5116a2f02463c84511862fba00cc019107e230c9af861d17ee43146be8b9e803328a40418a37117e282c4f88a25306e28ec311876d1f7e21044638a370b6e28ac577801916f5231e623807b14563fac5184887810628945149837141628bc4438a2513e202d451b800f147628a445a8d930d65221e5178a2d010628dc5058a25145260dc4f88887121e28aa443ca29145e003c51d88b5272d020e1c380831416221c51689952026028a443c0011452265451d9ae5116e2f045179013133a235c518477b906a0352041ca0b144a28cc1c38a29306e1dec51885cb010628ea3bdca3303ca27c44c08a2b0dc22772311c87d35ca28a445a862316b11ace514807b1462289459e86f50d474eec5154623945222d43df882b106a28e45178a29144a01ec59e8a310dea3fdc51540d5945221f445b80d4867f07141fe885321160a4a18ec1c50cda00ec067806b183a1bdc8098699070e09e49bb81f50d450c46959803b24c2032c0478e6d09260c4455f8a771a7e28ea188d35301624acc18e831114710c7619f8d89063a006c7788a2914664b4c5dd44938dee199c80993bd31a60e1c0fc844b839608da19fd4ad183a01b458e820d2b123bc43bd8705067e072c9e783b4867f5364cd0431d9b1232a400d4311b1b2293c16187fb062102be124873281471f4c15f844b014618dc2fa85f90b52169c09990610b19028e15f844b119a234c45587d3007600042c3858b1fde0c7424584b1009e01440578ea71a5e56d45f385a9158265bc9598603277a0cfc37f99a52ae607e4a4e8237222601bc1da801b110e028a19fc587063a122c2c587d3057e12c40278d2f2b6a2b04cb793bd089623340008be72566022c726902911a631f419f98a314750cfe2c38497119a53f4455833f1462282c51c8f3b1d7e006c85c8a34867f234cc1585a90c0665bc5f3858709162334a7e88ab00020cfc1c388250d66124c31195f6892700049598587092e696c24946238036188c679433f91a623344558fa70662101c21d8b57053640fc00d87331d8e33ca18ec7d3057e162c7f780950b0e40a424b844b119a53f446988ab0002169c2d595ed10e2186c30f92b3009e01340a28003257e1dac2588cff001a075c19f882513720dbc18e927331421f84c5188c715522884bda8ebf21f62ada463d86f29fa2564d77884f118e006a19fc09529fa22ac01d881d067e1bfc90f81f7046649ccc50801b332e0a5c399949d33d6231e162949f30dd0cfe7f7870f1fea27143c898bb076a5304a4e833f0035112e3e9844b0b4e16ac30f88c7062a4afcccf48c78896169c30f861b000657b42d5881f0d9a208c15f87d3000216e41b783210e1e1f542fa85f90bee53f495994b310e2163424b8cff1fea1db43c894c1293a3bacc7894ed249652943d94871938234bcae847d58fa6161c2c592870ca25014671444b90460ccc40f82bf0fa60004834844b0b720dbc8fe870f250e134c26886bb259e000c05285a50662101c21d801b0faa68d42c347d58bee52cc81f88710e960cfa225c8230666207c36682bf0fa6000404a87d5092e122c2c2906732d239340278051280a14e437f86b31a5e2ec4822808b0c0611ac3f0887b105253f42259a5b293a516ca238493a93a53f400089d1148e632492b444ba9fa006c24995f70896368c311c62329ed124e91d94fd3386124c55f8ba515551f5604a88230666207c15f87d300022c2cacf85871d761bfc26986b70d6613442fa92b70bee34bc1c385212b6a022cd3685a90fc2000cc3f801b10a60924399873b08961f545558a51026228ea3ead23b29fa124e4578aa91472563c176444ba9fa57dc19fccf31e7628ea15fc7d300020afc40f882327122fb41bd85f5256e17dc387831520ce1acc26886bb0b1a684403182fd0fc258ac5e443158b4e16ac30f92bf2e8212c42c642bfb2361f4c01d82bf0b4e16ac30d861f0c6e47a4001858b257e0d941678c19062a1c3c1018e2f244635f4365431583ee4e4c14a8233039206fc02984a301950afe46688ab213e1f4c00082bf183220945c78333062a08ac19f85f50896124c8ce844c8927000460c88cd30ca52b45c788ab213e0b8cce2989d30ce3b6a225d86500363bc4d418f64867f161ccb4858a862b0afc4128d2b09a6684418a85870b1612c417e80630a723e44cdf43159a5668445c788250666306446688ab3236427c3e980010bb6178c31b85f5256e4acc2d484b101624d4c2c682fb05fa018c9608b451c3a0ebc00d8ef11792214c0ed82930e7606cc18a8a6d2a0229d218ac315148e577c52743158ff60c5215fc8cd32361f4c01d8001103a0afc8f4858d2b3e161c2d492b726a60cfc8fe84930e1e330c35984d10d762cd4001844b00c610ec5e44493859e57bcb7d81f703e653e219fd59f323616a49a980b1256e2334000881d1156427c01d92c100d601a470e849308961c3cc5084d7321a0724006801b041a) (q (ReplayFast.packedGroup 6 0x76cc5a8a4a82e71dc443e8399156e08645d5817502e651a43b8817502e60e6455b8cbf005e335c3b882192b0e20941b28a4b0ff60dec50e8bab2c6e0ccc7ce887d33620e6455b8de731961bcc6e941758432561c3b8882506662eac7ce887d07322adc3b687c50fd21fac7cf8fbf0cce0d946b38c37149505ce10c95870ee220941998bab1f3a21f4cd88399156e1df43bf849d06ca0dec5259637143a0ab465f926b08ae05d40b9985b1bee17741688a9b1b1b58f46bf8cbd8ce219cc031449d843220945d58f9d10fa66c47df877107322adc1e78cbf2b0e08643b6802f16a652a439d866702a6359c34c98cb043e06ac8e58a1c873335e410cc219093a21f46c68f9d119e3cf4cd8849d2b0e32f410c8d8d1f3a340c4aa86fd31961dc46c98a8f0c0a16cc2dc8a8f119e3cf41cc4d93893a561c37b86fd0145363624e8771093a561c37b86fd1b261fe46c64d93893a22dcac382191a06255437b86fd01462a3c30289792022006a4bcc8cd104617dc422809121be25e44a84cbd8432340c24e89552b0e1bdc37e857b197a36360518a8e997b1dc424e49558ee22a6a24ec001093924365408a1314fa24344aa8a2a98730f4c5124b1b813e03d24aac65735e9127610c8d070dfe1bdc51198c912aa1de446685b912a229dc5f68845093a28ea4aac219119a294455c8d070dee632432b873d0dfa2a1c37f8a230d9a028c2fb8c39152a6bd47df9aa3141216cc05a941a8433320c37b975519061bdca4e86ff197a1b3410c8955156e287458d8ec314052c6e65f8aa50fd22a6c3b6802f213e28d40da834f1352006c58d8ab90efe1df482483d707aa215c65f85dd30b616e40518a4b151e35062128bc0997f22bc65f495580021dc464186f704321bfc5118955319134664698beb35ea28ea4aac3d3213e3efa10ccc830dee32f40008d1929c608647ce8a768433320c37b8001319232f437f8d19296600bc3b987710eea086451198a3154206cc52882ad1f7e29941688da912aa17741e8833d000227ac4b789af1b5225542ef83bb11d2422457481731411346600094b3319252740178ab7153629c455c87e90efa1dfc6e0968f0bbe1774051985b151e1fe470c4d15952e0f4c5174d07aeae2aca641d58719060004bab4ce992223316344858c997b1bf4ac38cbd197f000455c4cbd8dfa561c3b78c8380022aca4eecab10ede2ada10ccabf0432320c4ee4219aeae2acc37b86fd0dfe1b340178cbd0bb6028c10c8f4711a6628c7df82cf30920eec94a421994122a1c54a85b3144600ccbab8ab30eda00bc2dc8a7731460ab41aa8fbf059e0d944a585871342018c24b84a319fe086265ecab92eae2acc37b98c91b522afa654d5ad10492cd659a95b2987f213416b8edd187d320e2dc952099035d745584c4d9586515440199ae987f2134d488fff239e046c87d85d7212a000ca408d9c97f7210446683ca97f3169c2d5861f2e812fde37b8f5097df2dac00d4b3396665b2c2e985d70aba000a599c11916652f76ae480032e0607dcb7d4bc98e02324a5d2c0c523fa078c8218b938c36000a5bfc43506d20624619848104ee4dcc15c90c906521f74b424b578dea0d6cbe24ae193ba5552249cfef24390c4624983111f8a586a249c5a90b56158457084ad094e12bc560803b28121bdcca88b570b1666ec045805332de000cad5849296af1bdcc674ae18b52161cc67892d8dee1c0c58543118622163475d89c12b690c462ed84a701960c44570892d14e12b863828083005e34fa188c85506212b1e425963e925b19ec7bf87052fd10c4625384ad0bb6000495b85f9319e0c442d3468b945219a44968a73005e19b433586670ca6161c2c68ebb013e56d404490eb11561a2c563869f0e0a1c0ca04990a958f1f7c3ed873b230a150c5da805314ea09cc1db960a8d1724b4539866b0cda163404f8e6d0112161c75d8a290cd21f7c3ed81ab0d1620941c381cb1c1229d42028b6b2c7e006a496c66714de1b5c51f8803125a28a41618ac713ca199c537866d0cd6194c5ab8b7f0b0e163475d8095013e56d4a048ae103b607945088b9303560bb25c9c70710921a7c2a19ab896ff200c4968a290cce29bc336866b095a299ca048d13192a27da496c90f12222cac199892c96af29a44f28a3f158e4b8c51f8ac713ca19b4335858d013e48a44fb4ae193ca27dc736928f147e1ffc57088709657246c0e78bbf0b1a0c0c2539a1092370c1448d830893cb1f8c3f287e714ea29b44878a2893bb21544eac001296527463a5867e938b396c78c98c5023257124dcc87d1782181477897f9226525ce36c85b1116652143df97ca92c70b7ca67495f859e2752496ca7314ea199c537858d095a299c36e95552771246e3ef99853421243e48788c79c120fdc463490f921e2ed405683f90b1e1a542539962921f243c2c349118cda2f72487c58b015627dc05684af095a129cb49908100a6299cd0887db10f6073cd03830111561b34199881d1aca29ca463c6011c122ed40e788c7060e23863ef9a1111af129c34e48c79c12073c3008bb50b0a1a74b978bdc910f01443ae91e68d67212c1dc462390a20ee2041ca251452282c0418a37003228cc31186b3147622d486946b38c461acc51c8a0b010628dc00c8a33144a221c41f8a331452230c83c83cb22c9221e41f8a2503ca) (ReplayFast.packedGroup 6 0xe84543429f94a22a54c6f829e87433cf4c7f8a08867f04c45558b77156625440d9826114461f4c4118333067e2944a5683a103ca427c6e68a3a867f207cb27882316ee06cc33485b9301a2fb4d4891fd094e12bc49487d510123ffc19f92b68743288c5bb8823066625443348a77296643ac7b282ad2fda507214fd78b152906ce4668c8a826325445118131157e23345fd913f3436006c53b8991147504c6098801b10aa19ec0d981310036288c84f85b91d8628ecbb689a8826309845438a230de61d2c14f867b12a20e845b3866f089a254442788550cf6567c09882d11e4e3ae476e804f009a095c3b58e488263215433d813114752d9e130870f2b3e028cd25944904c23064d519612889b1db41308a8714461bcc3a5829f089a28ec84f952914ed113642a867b0263628c46985b91d86208c0988a508743125c4a882610e961fa442a867b01462a5410c844d0742489c55943a192a2095cab182610146213c3379a9d283a36d43f0878f1476294410283a7074253ac0018e790d8e0604628444d84c2254433d80a3152a0864814884f150e64443b69097156619bc3c78737000615043b58279283a36d451d8a511cf2234c0c097dc8433213c33d8a8704aa64443b6879104310a7e3f488550f9a4acc6de959e84c309845598edb15560a7c46688d3157e5e2453b8eb712a228ec775884f05a211349598d7f3236567cba384a9093e014cb4b8063049e69e433b81c3035111361308ab31db60a7c46688d31d6e28ec5118aab11562afcbc48a7712a23bac168884f0e961b5432a8b670cfa06ac24b885907760c0440e837d231e47dc283844d16aa1f82775c74b23e2006a14fc29f14762fac7758edb053e28ec4a89a1b04c22afc5118ab317da2aac53b8b6703561d2ca598e330eda3d944a8882305a23b7478d8eb904ae3c64d3c81a89e4f0b4475c8f191dee3c7e0b295789e370b4433b99dd00c60c1a77bc2d11d72095c58c87889dd70a7c51d895117da0984427909f1ec90a7e1308ab31db60a7c75b895117f6692275bca231556427455f429f9db60b8c40f895104c244fcc6d8abe84c33b6c4a8866f0dfa35e455f829f1d6e0984c518edf1b6e4aca75bca2315560a7c0da86fd1af22afc5288eb7066e2fba14fca2315561b9c37e8d79157e25443378a3b1cd6306453b81b3055a006c42782d11d72095c14f83e5343e462276dcedb1bce28ea76dcf4312a13ade4a886fd1af229447a088d31cf219ecc814e7994ee2afc5118aab036a46d2724c7310e6e157c2904e3d80023ce49598bfb1ba1386678687a2853f0ec47d899cb053e1b126f7c3b1087a10ec0014de980da01a43194d1990fa0c2c5148a2d145e6b944588bc08d17254404791e50e06137c7ad868b29666364b368ab70ff6367a345c7031eb6254404791e5005e22bc3458a4b2c6e3fea345c7031eb647942568de70e06346498a868b254134666f38951005e4eec06a4c83948a65cc7fd4c37b2e66bb255cc8d31c4d25466418c3715722aac32b808f213e25445ed9191150e0afcc6a8ab315da2a524a8c951157e29dc61b8ab915c22aac39e808f3199320e61b8951157e2ae455586570e7a28ec98a8a7711a6207c3668823070234645114951957230dc555873d12a228ec466881f0d9a1fb44a0c5f7128125464668c3b119a2fb461b909f0bee35e4411895106f61f6c76d991b0b0e339482285390af2419c258806d0ab200348734c37986e23347cd85f7103e320c3bc8ea3208e161c34784af10f605144979044990730dc466881f0e0a2ddc76d4c3795722afc61b8a3b262a29dc2dc88d314a2207c5bb870530222aca61bcab9157e1cfc0478de7150e427c53b8ae13586288c5a2c6f319ed25062c384971dc91f5ec1e8aaa8433425c559408f82e600046418ab91bd2386453b885515c24c5451d894102e6320c017876d0432023c0008ab90eea1dcc6f48def1c3229dc42a8ae1262a28ec61b82c9168a1f5c3e28a95104a0df450489eb12de26bc36184b3016a200439f8b2510b2177c2ee83d111d22ba430385a2986f05cc000876d0432320c0478ab91bd237bc70c8a7710aa4c5451d8a9510020c2c61b49418cce19cc33898c900c625046d44b4580360b440008aa11bf6567c6bf963d091e2d140314c37800220941be8a09171e288c54a8c3703b61b1432986670ce619c4bc480631afe656a70cc219175537be000817304322944130800102e629446f48ab9043237bc60c8a3a9bdf000498a8a769bd305cc00082191af22afa6e9cb992585371604e80929b47199c8324d9d8d36065c7b74d9380c60c0a61bca9514a238b4b3343998fbe19cc33880632ced023e10c8bab04322094000808e8623162cc63858c811f0e6461b8c8304321db49b88173157e52cc40f8bf30146199c7aa86c533b232446c985a9064236746bf858b256e368c188808f336e416a6d1c58d034248e4cdb831c9b3b0c84ada92bf032e0574cda8c7e9b2718dc30f94070b163e9c0fc81ff00c60e1a5f9cbf319af2dec5779223197f18dc2c54c37843235e41be8c83273605cc0178001147605c4c51449d9f22000a0bac5b31cf105ce10c802f0ee20e6455b8173104a0e0c1b8849d1f3a292c4ac87fb02ea3e7a24ec87d04325e5c7df417582e608647ad8f9d0ee2561c43e876d0cce680c6b391dd1f7e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x147449c884d22ce17641088b3102352b0e49c800504322af43f18257165e2d7c66492ed318a15945598ac31b4e10a452890d31446178c2e8839f171e06fc6774da792722134b298210999310b408c8622965f1c6c28e953f1e3124e649c82dd0cee5a7c85d8f77085a14749764939909a2cbc14f85ef05be046c49c969d16652cc628f96a72ca6459cb9a4b2f87ba2cc214fc6750a3e0a7c94942d39992288c5978a8704322af442a92b3287e20a476f82d3000a2aac37487e30bc63baca1d80031c7a542a614c373185133265978a8704322af442a92b3287e20a476f82d3000a2aac37490b7147657fc6648a08965f3b7ca1f88552566086455e87e31b4e288c7b18aab1e2242dc51d95ff2ab62822169c2d30cea19dc08d8b2f12724ad42f7932516612cbe33a867702361f7c3968517264a0eda169d0ab1eee0b4c28b851d264a2cbc00142d3a1760b4a855c2df05ba147c1694f638cd200147b18c089b4f2154959943f1b4e2aac3838669000a30226d3c855256650fc76f8219157a1f8c2f18eeb28764bb471e8da7156619bc380917c9c7b086455e8333243e2944a8183472cc5350e15b80529a03014c95b8bde971f0864a9249518fc6350a10cc0dd0432675455f998714ee2e3c9ae8a51066a1fac1718951256635fc04a996092a3086406e8951229a2aaccea8abf0e96661c53b8b8f29662bc25c7c0dd04322f6c51d42199a02234c53b88cd157e08644a88e3d01ba42ac5c78a3b12b2546c55550ab9a02234c53b88cd157e22ac10c89511c7a03743828aab2f121d2c8558a3b0e96254406e8859030a0eec532944b109e0b4476e80633475340610c8a8701ba208c40f87050dfe028c5598a95349612ec68050ab915623344699923157d340606e838506de282470a8a508433086455590ab1a022542855c0dd0bc63fe484689509ff307040e599c08433567c2f180dd0cf6209c814943b109a57347fc8fa90022086454a4939a17624e26c1c84d1b06173cd08851700cd427628f82de96af16dc5ab508d8cd23a5a2b5c8cb242615aa65dc61d119632ec846489991961e6444c87970006060432699990af1425e42388cb0f1a41e22b5c847119641e486c87930ad5423642388cb242e422686c8002a0ff05242ac864ca0fb269c45d898aa0f3228c450843733e541cec6b9950a00f19a48035067915e56ba830c8af207f00044f5502d9c5a007a80fc49f138216327fbcedd00c525be16b88510bd217bcc3c824f0b9214744b783b89fd342e40014fdf81ba288c1a88abc9fbb16145954fd390a250ac71185d6965f214408c8b2e9f6368443f04f9f95de2dec0b580ce9eef10ac98685172d793d9634b98690ecd3d8e37c88129eab231c7a8c0ab0b1d3d0e43d917f1e6f02b45da4bc3895a231c2c78911015a2ed45e1887a9e630d34a854f2782920514c21851f01253c6e717935106553bae42885e30232572a76dca17145e005452c4eb7813e163273cc00d0cee3922737ce1f26e9363e13d814500a535de05287e09aa3210c08d85d72dee2cca5b3cb67110134f6c958d252c1a1814628c4e1153d2fbe3fb9a1296cf220cd639972967715dc255850a964328fc7d18ffa932319a47da875312ea1a5ccf3873682134984084496fa1f610f400144b9909e0b7c3f0444d8dfa68e2209c2cf315e6842208c58b0b0e02a4582925485a7213c49c829faafe17ba130c0ab165504c63379a5a81bb25440988aab03662afc14f88d314ee098451d83cf14460d2406e82ad115619a4208992505a625d40cb819b08263d94ab58457103a363a209c19b109e42ec398855f0f460a8c73790731cb5104651d8aab0dee546a169c0dd001a25440988aab0cd23a5c34e84af05a6213c12b8e4885a7037414f88d302622aac4a886690d321bdc0d98f6505b209841fe80c7157e29dc51d83cf14461fac3f08293274a4adc95e858a84c3037414f88d314ee25440988aab0cd209845438a230de609bc0e382d30d3220746bb8301028a02ac9d28a09049a00cc1aa959d0743076c67d40dd853e25440988aab0cd20374137991b20b64e9440e81cf16561a74253806284df25440989ac5155503764a8813115560374845875735ad03760988aab01ba09bc1d0895102622aac0d9829f11a629dc51d80dd04de104455f83cf1156104c22692b31a79113642785e3050a027a209c4131afe4aca209c8ab1a7d104655f88d314ee28ec455965f1a7e0e862ed84a7067f027c2c5426f84c204c455580dd0fa62a544a881b3157e0a7c4698a771476288c1a48669150e1bcc5fb8b210d3a2acc714826f035612ec5f78ab31446213c3988db50eda371c52840dd92a204c4555829f144619a41308a871412037434e81ab33e10376504895102622aac06e84a71e4903761308a87053e234c4a88131155606cc253956b0dee593c40e8ab301ba02944949109152a38a4d2580b11aa10a7e4a88131155606cc55f866904c22a1c51186f316ee2accc92833f152a12ec14f85b91e8e2fb4c158a09147600cc2d99a910036407c59d429f84c22a1c0988aab16ee2acc19f8a95097638a44a89925036619a451186f313d625bc4d78a5103ca0a7c5049aa314760cdc83e865f0cc20e8453b94b31eca0ab4c4c97ed080e104c20884b90d5a2ba43b688db0e5e1cc478c8081049e123459043a194a2) (ReplayFast.packedGroup 6 0x12e44df89c30ff64b425b5c66f16d61cc439b878f22bd2dae4278b6b138533be3f58cc986a22e3e45c8c3c93231f9c70b4015971e275c337847b0ea60054d0391831f6a681c3a9869710825e7c2998e092d250056107847b171e275c0d989e301e6372c455866f0ea61a5c7da8841137626444ba87e70b763a4c398873733021e4429980150006270c2f386191abe409ca144b8f971e44fc4e388bf116e322e81f89e2971f11ec5c789e319160cccce94c8b971e278cd0c86e70cf6083c01a4b8f8dce1f9447d89c7171e542c1ad834506a226cc4df89bb355e0fc47c54b8f91f623444e348fb86ae0e3223dc20f171e322c23d89e3227e2334d0c89c730563d1c91a89ba88f7322c5c7833308f619bc107835706b60d141a889c7136626fc4dd83f1299a3b3c1678301160a365462088fb12721adc8a94c8b93ce2e3c020804300aa015c02c803f08f6256c64589e306ae0d6c1a28351138e26cc4df89bb0fd21d2c84b89eb115a20ac167885907766122645c0410086015402b8059007e11ec4ad86cd00ea01dc00082190e9622bc3dd4b8f8082010c02a805700b200fc23d895b0d9a01d403b8b8f13c6322cd0c89e70e96427c00094b30f75322e107847b0d9a00d25f3c8cd18d52f663b687b4977703349e64b8f8082010c02a805700b200fc23d895b0d9a1f941c68e17138e2d3e84b89ea9663127c2c64af58cde134436585a7273a16aa561c5b50f4702ac4d9447b88f61be437b89e30d9a1e8c4dd83510fce2db44e589e30b62273c2d3861d1c2e27aa3d1c47b0dee278c37c89cb0cde2b0c3d180c90b62273c6c380ab2372411c2d389c31656176c4f3861d06ea1f8c4f58bbb138d2b0e37b89e306b62b0c4d947a38f46278a561c47b0dee278c1998357068a271c4df82cf2cde365449c86b90402080c47d8003060a0c0c0e783db26ca09642888732927319bc36593cd065923ee33786b90402080c04e80030a361cbc399884f1936423c028946e88f71aec35b820f0df23b344e586f713c61b34337847b137623ec259807100ee684426889cf0b6213aa47dc9390fc111ee25989e30cde0d4423d88fb0b6e16c44d989cf0fc2134449b8ac31b86066c0028e969587027c6898eb70b162f642d4493993c6211c426884108f627ac4e9952106660d6c1a28351136626fc4dd8d35065225144e748fb80e201dc27547a3988e22ac45c8c8b13cd11ee4f18847108227ac47d89e685a7220c440815705a611ec57489d3190a273a23dc997190a264a169c60d0c122a22108d193055d044610c8abd05a6178c94981110cd219bc33b8aab156608445048ccf0b6a162c54a95b517cd0846088867705a6178c949833e822311ec16985e304322af43f187a30222084455586e32a16549419991172b922e0a108c1c11d2d04463d18a3b05a6086455e87e30222084450483531272542a108c5e305a6445c3d1847b2526086455e87e304222a545618aab0dc6549405295c925cd2b0e16981111d2d084608887a308f60b4c2f1929304322af43f1821112731b8c8468aaa8423086455e9525180e59c4bec8a868223178c169911704221e8c51d847b2526213410c8abd2f3e145c5a792ed29220ad449c80530222174c3098a9515865bd45044ac386a6356a49cca3b04322af40e5827b15562b64a818353220a28223d1c47b05a6178c9498211109a1e8c49c81c92f3e145c9b28ac29273178c16987a3222e11ec1b99293109a2d3c976930d0a2e4d9418496290142014a3d1c47b05a6178c0df9293342224e4a1d87a2927318646c147a3ab9e3c34976447b85a6178c9498211109a215410c8abd14461bc449c8a3b1662204c23d87a30e5e38e428b851d171e3e5c57a998b18992e3e9b2884d171d1e8e9499a11043221544268abd0ca619a433b943b15562d3c97687a3127a028428b805326ca58a465bc1ab27d91e8e4d08333189911ee5988ab304322af41088a230de224e451d85e30fc611ec33486770e4e434c49e94ff14a111ee59882d30bc6086455e8a230de224e451d943b0f460a5c14e9293342211ec28b9365196e0a047868ac2996f086455e8a230de224e451d8b3105a6178caf8943b08f6145c9b287a3052e0a7415191ff10264a4c6648cb7155625f45614cb783562cc410c8abd196e2aca664d36504322af4ace94991556014c0c39427351132de32a93ec96630b4c10c8abd14461bc449c8a3b0bc62cc25c7cb4f25da09245614b4fabb6572a598c66f109a4a4c7d84af5909a1cbc28b93651c724a4c34c897d03322b0e02980a1022261ea4bec6692ff924e63f18f708e433c54a85471f859e46ba234da1100cd0b4e1698219157a1f8c39d9639109a1c8423485d70a3e1c7c7d844698422001442a884d08d21dac28b8541196d11a6108872104322af40028aab284e09e41f692c729120604234472184322af40028aab0dc621541088a65109a1f8c51d83c515ea288ca85952506660d4c504818922162a54cc98a872fb200dca1d80c129722f745a7421184322af449c80051556084416b82d12a062b62108c939109a084433a86770e3e1c8408d986b0bad084649c873b109a0b4c10c8abd0fc6084412a842b1cba0ec2108c939109a2b0c10893452d7a473c28b85d72886046a108cac3109a10b4976851d042225f439c839d07562cbe2f78b328423)) (q (ReplayFast.packedGroup 6 0x1bd63798af7139511be00a87b708de278cc7389cb011e1bcc37a47a38f461ed237ad58320a511be07182cf137e0b444e185bf00ea01cc23789c7117e2f62237c7b701c61f7400a846f115622e44f383f110ea22ac1ba87dd07e2304c2a187430eca09e4b54446f8f6e0dd437a80e3059e26fc16889c30fba010402c804300ae00fc02a801530b635ac4f383f1171e101c20e89eb13da23142374b8f81e61f7403a807707e22e3c43a873b0f752e3e46290f113d51ede07182cf137e0b444e1804100b2010c02b803f00aa0054c2d8b8f11561edc4f388cd13c603cc63889c7118a68a44f54c7181c60b444e182cf137e2e3c45585bf00ea01cc5ecc40908b51ede5c788ab008201640218057007e015400a985b00ea01dc5ec808f0e7e1eda5eccb8f115636725c7c5bf18e2278c5ec89e70fc62e3a5eccc7113c626cc0719a11041e369c2db8dcb17b1369e07182cf137e68442df8da69b9703242fb87131b87127c2c34da780e201cc07080b1016a4df44e74d9d93c635ae3f186f50b7e542a37ac0e3041e1b3437a8bd898e3038c3ee87df008201640218057007e015400a985b041e01d403b808f0f461ed436686f317b3104c4e5482189a22fe23d1c73b0e7a1cfc4eb89e70dee35aa2dfc0e30b7e26ec16789bf067a271c3d1909f13c516fe07187a313c60d244e38821119e16fc4f3482181c61e8c4f18333008201640218057007e015400a985b104226f44ad808f0e7a31c23d1c351068a26ec16789be81c7010402c804300ae00fc02a801530b6038c0d587a312b6195c5ec89e30e7a2c225ecc0410086015402b8059007e1e8c4ad80e303562f643738fa496832d044dd4bd9808201640218057007e015400a985b0f46256c03a807717b21b340478d838e7a1ed23d1c0e3035600549dd89cb0f46278c04786f31f4a0ccc4de88ab20a5357e1e797c28f471d0c9dd89cb0dea199c3d189eb1abe542c3f193df13cd357e3d189eb01c6199c1998351068a0d5c1ad89bb137e271c4d981cf038e30149c88d9526da59c4001850d094a62fa3d1d3bb13961bd402080590086015c01f8055002a616c3b890528e8722e445f88b30f46279a071c74313c6038c4dd83510fce357c5c789e69abf038c4dd874313c61f9c1a886f1209e30f445f88b30f47271c01489ea8e87010402c804300ae00fc02a801530b61d0c39d873d0f46275a3a1c0150e86279c047807500ee23347a089cb0de61ed2638c07500ee1b343da4743808201640218057007e015400a985b0e86418403a8077011e1eda2dfcb41138e0cdc1a785be96830f3c1a497c3116240fa3a1c05900ae0154021803f0e761d0c3d1c667205d038e07189e30f4641844f38b41138e2d3e45b903e96830fc45a047a381c611ee4f18015008201640218057007e0154c2d808f00ea01dc3db90530e761cf43668fb913ad038e5a7847b012a1e8c038807306b6038a23dcd5f13660d6c638847b18e2357c4d9835b169e2f4a6afcd5f138e0d5c45f830707765f0a6afc37506092d3e5a78333068a0d5c1ad89bf138e26cc1828ac31ab6273c9b489ca993702c45bd4b4f969e326c6af89c70156200c02c805700aa010c01f8041019201ec4ad4d5f969e2b0c4e78d5b1396132c10780ab00722bbc5bd8ed90c3e51bc95f4d5b8b6e1e8a64dcc9b1172279a64dcac3139e22fc4e383f106020dd41af89b30b6e17dc4e5858709963e7c24f95d0969f2d3c638c8b913ce0c1c1f88ba9917e271a5a7c6f1277211ee4f3830707760fc4be189c683ab3b1c42b4015802a279c107847b03aa2d3c5d48c711cd6278c3f1948513c6326c4e58ecd0b6e26cc677c375199306246a44c9b93c6104c64d89cf158616d44d983752c12421a64dc66f1a56132c5778ca32a1e6002638cba903aa11ec3788e6b13c52ea623d801503aa2d3c4f389c71752278c5fbc7e306ae30f25d4c47b17522f6619988249753075400089eb138e11ec00a8b4f13ce19bcbe1969507760efc2038415138639548d6884f1d712d3e4f38ae111562ea44f188ad169d075600a89e700ea016402b8055008600fc03b804103aa256c3a586e70f7622bc5a78ae083ab075400a89e713761fac23d866f17b20eec63889e317ee1a646af82710e76001484586c51936274c1ef882f15c22162638c01513ce33bc4dd4bd9802a279c4dd87eb17b22fdc66489e297ef075400a89e708f619bc03a807717ee1a643b6878d0e76356c4f54bf783aa26ec00a89e708f619bc107807500ee1a6439d800518e21ce4423884f13d6270c45792d10ff21eec4e786f3201e272a5ecc9bb002a279c23d866f00ea01cc6af86c517b22fda6afc1d508f619bc7454bd98cde11ecc6881d5041e067c1028bd9109e093c35f8d5f0f1e1c748ff869f022a042cd0a4d5f8cde1b0c6af908b021e042c26780029abf213c34f872f091614cc08d929a97b3067c985825896d73a149a941d5841e016402b8055008600fc0208b6b12b607540cb801513ce11ec337807500ee1d2c3738bd90d892dae00a89e7137601d40398b6b17ef271c1e7834915c211725b5c9bb041e25d45b5801513ce11ec337807500ee33bc4f18bf71b3a1cec362876d0f1a08646adc8af0f6d2dae0d5801513ce1a5467789e320c200544f3847b19de278c337820f1ab62dac199929c9ab7003c0888b0f200e) (q (ReplayFast.packedGroup 6 0x31ce16d98f298271e8c4e384eb25ea26ea5eec7a3138e13ac2378bdd136616dc4e5927d23fa000c60989c305ae10ec97489eb116a26ecbe18d5f0776279c823884533c1304e3d189c709d626ec23783bd117e5f0a5eec7a3138e11bc00a89b7018a47f40f1861d0c3627ac00188b51962101cb4a4b4188de20523d1c7a31681249e0c483670e0e5f6401b8e8d2402030459d8053028a051cc9780030aea3c84d5e47a38f46273c5ee8015136e16d42d889b313966b64383920127491e8e02a80570082016401f804317ba00544db836722d63dd427589bb0fce11bc3d189e71826249c63987dd226a27ac456881498e700544db846f00e201cc19592e71fb5249e02a80570082016401f804317ba00544db836722d63dd460989271ad5304e27589bb0fce11bc21a8c1513d51e8e02a80570082016401f804317ba00544db836722d63dd427589bb08de00a400e89eb30b631cc2e28b6d09661e8c56f89b297bb13ac4dd846f00b2015c02a8043007e01044ad8bdd124e2db400a89b70dd21b444e582db13b5249e27580a51b9600544db892706465f644e585b1174a273a493c4eb014a372c16c8015136e249c60989ce9b9726cc2db89cb093e369e75d901e982703140f18b8b208640da493c0a5002a26dc1b385b50b6226cc4e58189006e127c4af8e8d1d764adc2fa89272e052f76020804300aa015c02c803f12b600544db836716822f746b589cf0b6a26cc0c48c13136935ae00a89b706560ca45c180cd03ee40dca7c4c1591662b725eec43513d613ac4dd87e708de31cc70b4b4189d626ec2378c7316d92b0e2b095c8936b11bc56c44eb97ba26cc2758015136e11bc03880731586275c4da972a958726cc275846f00e201cc7ec84eb002a26dc237805900ae0154021803f00824edc6598f748f6f0d843838c7a89d700544db846f09d626cc2db85b51396273c8fe927d00064e4c22284072b9227ac4e388b52d2913ae1678015136e2b0c00a89b706c218e2237cb4109d626fc19d8347068226ec4d989c7002a26dcc9a87b713d6232c23788b90e86279c1f8913f107e6accce492d488df272c3778dcf13ae00a423747b7802a26dcc9a89cb0dde22cc60a87710f6e277a60ac8b3002a26dcc9a89cb0dde414a275cb41066630544d9835306b226ec4e384eb1ad536763ae9a269ad70b3c00a89b700b2015c02a8043007e01046b581fb27e61bd44ad89eb116639626b5cc73059e00544db805900ae0154021803f00823dd46b589eb11966ba421a985b1b3a021cb4d4d9d80ee0fc44f388b91c0135ae03a807711661ee2275c015136e0b3c3b68d6913d631cc2754d69919610d4cb39564982b2d045ee89bb069a1f9c4e38c1518e65212275c76d002a26dc03880770ee21ddc4ef89db03f619bc3658bfd09661c0427589ca98a719bc0fd86cb227a47445c18c53014931ce00a89b70dde1b8c36b89cb13ae276c638c2db27e530561998bdd13760d344e38189182722ac45988b913d6279cd168c9e97bb00544db8bd9859e48125c7c84126052d061998015136e2d044e3835906820d344d989bf13760b3c31c8ac3939e2b0c8fa4b41866600544db8b41139e2e3c4e585b713662e944df833b1376356c8dc991b0bea64b25c7c015136e2e3c4df833b068e26ecc9a89b2971f2d044e78015136e2e3c5ec89b3006e342a5ecc015136e0d4c4dd8be108d12e3e5a089cf100600544db84c323fa2b7c2d389b30c360d4c63995c9272626ea5a0c333002a26dc2c985b50b6226cc4e59935006e0624bec89bb01fa0cec05489bf01822d045c78bd9256e2f742ba993697b300544db80372fb2062407e80a91682161a5c7cb412b6a07cc5c780531cae15dc76c850b0e023bd25c7c2b72bf52d06254849f00a656d415b81f32bf5257e6e180a4924f00544db805900ae0154021803f0082014c6c782b72df608f464f8bc903b61c1c4f58f751c6e256a47dd60930911ede89f846f93c2279a01ac2d72625005601a805500ae010402c803f008600547ba846f13c61b7c45985e08f6b0b3c1f8946c8f4716dc5c689ca8deb0b3c8ec4035806a279c4f586f5138e11bc4f1820f11961e8c1a2835b137e2dfc4d947a388de278c45c87e300aa015c0208059007e010c00a8add1ee91bd623789e3006a279c45c87e300aa015c0208059007e010c00a8c151ee900d64f5805500ae010402c803f008611bc4f18035341e256c37a88fb138d1bd64f580350b7f17dc4f6403580aa015c0208059007e010c00a8f7508de278c36f820f13760d442df8743006916fe23789e30fce0d4461e446f80aa015c0208059007e010c00a8f750db616fc2dc909f137e11bc4dd45bf800227ac4e38b4f00aa015c0208059007e010c00a89271ee911ee3bb87b888df015402b804100b200fc02180151eea01d403883372f39038e1688cd112be21845de8197040e5b34ada806d053237bc1da88510272047a00ac0150dea278c2df89c708de26ec07187dd0fbe010402c804300ae00fc02a985b041e2d3c1e9847b13ae066c37b8f6f0d2a1e8c4f388cd1ad11e8e37a89e30b7e271c2378b4088f711ec37ac5bf138e11bc4dd820f0fce1bc445f90248b7f11bc4dd86f513c61f9c2df86f1209e1d0c61e46f581c61f743ef804100b2010c02b803f00aa0054c2d86f5011e234c03a80770f45) (ReplayFast.packedGroup 6 0x1c1c97b898e88e31f9c35088030d9a1ff44bd871106a212b4be285b512ee6b64238869d09cf19b43358eb688e3009c8458d33134511be36681ab08de2b5c4bf446f92f600940108351042d075e199914080ef0b3c0fd92c306c24edc9019223060501d671d883d153d01ce12b824f022a042c28a805280e301a40358def3395016694d8b8880af05f405d8e5e80ab5d2c549404388e208ec11e81f525dd0106bde90d6807f08649398bdb33990056020803f0086015402b805900e63dd42f089e70e86274ccc08015139640ec27640158e86274c039959f092e005423789cf00aa015c0208059007e010c7ba807100ee12ec2d984e6802b26cc0eb89e3207e075c4f18015136e0e142f089e700aa015c0208059007e010c0398f7503ae278c270807513ae1b644c089ca8bc3075c4f187431a06274a03ac07500aa015c0208059007e010c03985e11ee91d0e23789cf00ea015402b804100b200fc02180731eea075c4f18001304227aa237c1d713c600544db846f27b2279a237c015136e075c4f1874306f626ec199846f138e01d46af47438e86075c4f1805500ae010402c803f008601cc7ba8015136e000446689eb13ce3ab4276474383ae208c4f1446f83ae278c81f81d713c6015402b804100b200fc02180731eea00544db846f13ce2ae4276c4e112b511be00a89b703ae11bc4f1407583ae278c00a89b700ea279c5a789c708df0e045c8407583ae41844f1407380e622ac23781d713c600544db8bb3116e271a039c1d713c600544db8073232226ea039c015136e075c4f18073334a26fa039c015136e075c4f186ff00e62eac4e3407388de01d44f38073082a0cd4605407583ae278c03a8015136e1bfcce9407588de00544db81d713c601d4039833307020dbc4e38e85137d11be64581d78082010c02a805700b200fc0eb895b0dc611ba23dcdb10bfa4b52237c46f116627ac45c89e7107e22fc4e388ab0082010c02a805700b200fc0eb895b08f641e41508e3888df0104021805500ae016401f81d712b61f946ad41d7802a26dc0eb846f13be19a482f84ec88df015402b804100b200fc021846f1eea1b5c23d81db01e62c52276c015136e272c3a189bb039a015402b804100b200fc021846f1eea1b5c0eb847b20ca1a741148497182613b23a1c05500ae010402c803f008611bc4e18f7488df075c3a1846f002a26dc333979913761f9c4ed97771395276e0a981d783ae1bbc4e58b412776276a0ebc1d713761f9c3a18d5b88de542a5a0c1d71376270e3f387431c01075e3a18803002a26dc02c805700aa010c01f804103ae271c1b98b411386304c4e59935019238047ba4c13802a26dc0e68d5b12352d0600a89b703ae271c1b981cd0fc6246c79b89e693871d0c5a041d788f6076c0eb89bf08de03cc6098df31385304e6c189df0eaa304a6c1c73b0e8600544db805900ae0154021803f00ee010460985411ae63dd4649c6d71b09304e00a89b705a2073468289b30e8611ec80e919f015a24441148bb50d36279c25687e3139616dc96d4ba9895a3aea23dc47b0e8611ec4558d83139611bc02c805700aa010c01f804112b61f9437488b3117222fc4f589e7138e20fc02485f720f221cc5ca853d26625dfc9af89ce936b1e5c9f2447b802a26dc02c805700aa010c01f804108f62ea437d89b512b52ea66c189cb08de016402b8055008600fc0208ba912b61f949d74ba988f6304c4d98015136e2ea46c189cb08de200c333952b2ab25144bbb4c139b06272c5d4847b0b6e11bc00a89b7185a35944dd86cd0dd200b46d189d69753360c4e5846f138e2ea467589b2975311ec73589cf03ae26fc5d48415081227ac4e1861d1096638486b447b9b06272c02c805700aa010c01f80411eea1b7460985b7136611ec4e38c930fc61f9c4f391ef137511ee6c189cb182616dc4d9805500ae010402c803f00863dd473589cf03123a2c23d89ea9d17232c2324e85882a116a609c05500ae010402c803f00863dd46c18c13139539ae6c189cb0b6211bc02c805700aa010c01f80411cd6256c3f288149cd7360c4e585b108de20540eb89bf002a26dc3e187e30fce279c4dd91ef039a26cc6e780b5122202b497b8bb52f32276a6e7c8c70b1e12bc253908132c5360e6e78d8313b626d49dd89d69c7b1b8cbeb4dcf802a26dc6c189db116627ac9fb88b9117e279c4e3883f22f642226c1c07500b2015c02a8043007e01dc0208dcf115622cc4f588b9117e1d0c36b89e7138e256c41f90790eda38e49098d829c7327ac41f90790eda436403a805900ae0154021803f00ee010400187931b07360cc2d4dcf9b9e00544db8e3913ce38f43f387e51376275c38381cd095a231c34d8e5d9222163a71ec6d71926271a71cc6d7138e1f8c6494dcf88de373c56e4e0188de2b72632c707039a0c043ef8c653421373e00a89b70fc61f9c3f289e71376275c1f88707281607342568dcb92221a6a6b5c03706fe0624bec8d4b02d605a4bca82b728a5324e0eb8b3d137d11ee03a80770dae11ea609c46f1f112ea623796948f47043c02944eb81524e92095c37f0255075e23784eb13761f9c3d1881503ae1e8e3d18ba897bb09cc49d41d7802a26dc5ee89cf0b6a26cc2d889cb006e0db427589bb0fce11bca8586cd1826276c0fd93bb192608e413a81d70ce6)))) (q (q (ReplayFast.packedGroup 6 0xb044c389af299e2b644cd406183ae269c373897700c20d5c1a6897b17b225fa030c6e712ee1b244c98639135e115406e899f03ae269c4db89ab20fa46942d8898f277601844bd81fb06da1c045cc82db065126de46195dd0bee01248f78587322e41ec1fd46e78c7226bc00789970d92264c2bd81d7134e03cc2da8f088d9318e44d780dd133e11540eb89a70c3a2e7c2f081e3224e263c4bb90c50b6e0d644d58ae117a518e60eb89a7116a1b244bd83570c72264c3738977136e4f844c749b781ba26dc4cf46e7a3fa03744cf81d7134e03cc56f89b3018a13447d38003014a34d4198897f08761f9c00f89868c73075c4d386c912f60d5c4df86e703ae269c45a8023138e263c81d8638938f075c63689a6937f075c4d386c912f60d5c45a80dd133e16c44c789b7a77601860eb89a700c2266a364c0dd133e075c4d386c90df626dc4bb961d132626fc2d893bb131d26fe06e899f0d921bec4db897706da31ec4bf81d72166269a4dbc6c903ae269c45a8359137e16d40eb89a7185a26dc4bf49bf81ba267c33381fb0df662a44c9916b1ec20c7cca885a88d93075c4d3899b0d92263c37487e5116a03744cf89bf276e3cc44bf49bf83ae269c364898f0dd21f9445a89bf11c625da4dfc1d7134e03144ddcc0713251b260eb89a70fca03744cf81fb0e020b6c43286c9099213144dd89bf12ee0db478d9671138719cc90149bf9326075c4d388b506b2355a4ddc865132603744cf82db03ae269c45a93b726d625fc1b689770b6a30b2364c0dd133e1c040fd81d7134e22d43638cdf0d9219bc338876d134620cc4dd967f337126ee0eb89a7116a59c4d7c897690cb03744cf87c18e0207ec5bd84cb0f822dca400c4cb0e020d9cca98af90f83337ccc846ed86ce45aa373cb871335178630e8aee817f1c0426580be842b232c5bf41d781ba267c10a898f0dfa075c5d5898a83af17844c180dd133e08544c781d7004a008400089af0dda25fcc738bdb1d9625ec67d8de70dce266a376c9931002009465245e181ba267c10a898f0dfa30644bf8215131e03744cf800119ca26bc4d5882b12b236944cd85a18bb63f1a10ac1d7132603744cf8025004216842d989771d861784cfa898b12f60ab467d821506920cf40d5897f2a9a260a31cd123132d168600089af03ae264c01080270b4218144cb959f092e13a42f0c001135e03744cf86cd0dca1bcc5d58d79133625ec4c589ab0cce67bc39d86388b43075c4c98001135e1fe42d041d790ca262c3e08977137625ec1aa80dd133e17847a0898f03ae266c3768025004233ea4ddc0dd133e178437f881e90cb03744cf85e1176625ec06e899f0bc23d044c781d713361bb43e0897717d625fc1a790548f8303744cf85e11e82263c0eb899b1bbe30ec4c1897f1cd225ec19b86ed20a917860eb899b01ba267c00088cd11a626bc4d5898b0e9620ac31c897b0dce25642f0897f0dfa0afa31cc0dd133e46445a9897e8bc320ac0eb899b004a00844ac897f2f2e30647648cfa83af03744cf86670dee075c2f09a3910ca0dac4c7897b131618e446691fd1a5631e44d593ad1f4e029437986c506621db49e68dc90e7e268a31cc0dd16ee267a2f0c98303ae0ccc2f0897f000226bc3fd91408bc317840eb837713160ccc012802332e111c692d898283af0374809899e81bb075c31c89a701e603743e087e30fce1f944d5897f13362f0c4c786dd2d1103764d38471135e03744c986d7137625dc2ce898b137e270ca85834706a60d6c4c1897f12f62f3489a49c391724d7c4d549bf8dae18e406e8993004e10d40ac8983242e4b344d1459d86b216724ddc471135e18e406e89930c3a4b644c189bb15ba22e445f89ab209a262a4ddc6d701ba264c23889af01e618e401280270682262c69986ad13461db4423921702b2228a4d9c61b03c518e60eb89a70c72232c4d946398c7226ac0eb89a7118626ce23889ae8ffb19ac6c8463983ae269c3f187fd12fe22ac06e89930c7234a44d9899a936f0b3c0108023039a1edcb958d05131e02544bb85b701bd18e64c589a706660d641ab834112ee25ec31c898293671ff44bf81d7134e22aca8586cd0dba263c4add2a1124712b4488858c8ffb075c4d386d703ae269c3f388ab0ffa3cc44c547fd8ffa232c4d747fd83ae269c238c0f308e11aae25380a483af00940eb899b000238dc4d7446f9632095cb8741d78bc2075c4bd87f7004a009c23745e1800226ba237c7772f65075e0eb9ac312fd075e23789af0fee1c14412998903ad11be382979281bb008c01387fd08de265c2bd85e101ba1b5c4d34685abc23f2206ec46f132e15ec3fe8023004e03744d385e18b461814276c0010431037627685b1131e03743fe8025004e1a14355899b0ca64a82276c46f09d911c601280270dae248a237c00f135e1ff401280270bc61ddc35686cf0db2266c7e3898e81bb1ff401280270d9a26cc23789a70e0a1b343fe8025004e000449180dc88df1b343fe8025004e26cc2f085b512ee16c44c7895b12fe1c1c256846f08e1256e35088031026265c2bd8023004e421436687fd004a009c4ad89b38d0a266a07cc0ab165a481401b837902fe684416780d701f1256e2da89770b62263c3a1c4ad15ad17863508803102613b64cb857b300911c635088031026265c2bd802308e2) (ReplayFast.packedGroup 6 0x19743bb87f70fc643441ca455190661ddc3fb855111010e563f188330dae1ddc3c08857072a1ec23c0c6d7182620cc3bb87f7124222043fb88f102ae1e02609c8330eee1fdc8c9947284df09f4139827f00a240ec007800529165984acf84a734220c1c180951900c611e4a3086190c2a184c00181f1182609bca984c13a07609f4acf84a704fe6844183800500a2598418084790c06184c93144798bc6304c291855300d6191c3248479250d304e2f194629817046c7e94b2d811e2cb204ec66b0cda02725f5c06d06ce57246154b7d85ae2df40014235837a0adc11a4bcd837e30a25e1ca010b6a2a325d9c9ff0b6a2a2a5bfc13513352df621e980a96f32ad451a833b14952d3e074858c9683093c7284b3f823201a4428906f0766602c793840496632af4555940d15652cb63b88ab495f321442538f2527892bae30a85cf0aa61922574c2572db11d26428811b0bad0fae1f583e9274904263ee81088e8f1d243a388e695c33cb450f9739149927b668985a893d7214459949e7838e400a4f1c1e7135630024efca2d0af628ba4edc20f35b64acc10c89c7181d275ece78a7a8ef71dec51749d3954629b450c98531461273e50a976f1415272e5498cad1459271e4578218804328540108a173042286a308cab11902592cac64021915e288200ac021002a1842224c021002a1122213c021002a109a0d7c015004206ba3c5c01500421e2a4dfc015196906e600a81b882ef0054010817691bb005446e43d9802a0f624ddc021002a3d1232cc0210cb11e0e01080150f0526be0108f789357005457549a780423eda4d1c021002a3f924cfc01500423d3a4cdc0151fc1236e01088da91bf008446f48d9804223624cbc021002a2ba247ac021002a23d2478c015004223c2476c021002a23b202dc021002a016a475c01511d523a600a88e891cf00544734993802a2cfa4c7ce6f0035262e50d84e11431261e3708aec92ff1594319431986323dcc50c497b92f6070c95b897f25e6012499983e721024c6cc2b48f3865a23cc1944983a56e50ca4bfd55512f7000445581c3038e30eca599a191c12208c17c887b1c4a1d944bbc53d208923ee2d9817a90cb54dc53046eb8e72157475546e78e0219bc6374639926e571203ac07520ad14aed08852a8b3f05f406180f68adf4d4c2d5452b813a0c0a148c2912ac5121e71d885a8737200c4b497c4872b14ac2b741299d6a2aaa042c395073604a4042447180c24a8a10bc82b32fd075e0308e2a804f0624d0887dd06ea075c83c80f7323a0bd401341d78fba406486c80d681bb05b43194061b42202ac59840278fba232c86c84872e9e1202012c8cb0c3a192a011c61b2db500860eb89a700c2262c01084710c72008c4c18345068e25ecc9a8976804718e410b84710042075c4d3802513561f8c030898b01ba267c011897706b625ec6388065133657d4a5f8e20804718e416782170042075c4d38061131603cc0118027221e5534c24899304f646c44cb857b0b3d18e62388333004201844c581d7134e03744cf897f06a20cec1a9897b130625dc380803705b631c40fd91d11386650210bc47106660084030898b03ae269c06e899f042e264c2da8977031218e44bf8351067625ec4c187012fb23a3416d81fb2446480c647463983ae269c10b89930b6a25dc238802100c2262c055993512f60d144c182cf11f5085e238802100c2262c0eb89a7042e25fc887897706b60d1c4bd8865130511c601081d7134e03744cf84710dc64eec4cd447183ae269c01289ab034b1f8c45c950a8043263c010897f03ae269c01289ab0fc61bbc45c81a5042e26ea0d2c1d7134e00949dc89aa8043263c0108061131603744cf802d12f63b340d28cef12ed06960eb89a7004a26ac45c93e08043263c0eb89a7004a26ac3f188b90dde26ec4c781a5135e11c44bf8021131e06944d786390666075c4d38025135611c44bf991b00c2262c06e899f0bea4adc9b28da10d92266c75085b712ee06240558d49325a3b32364c1cf1fba1a7231cc1d7134e009487089aa89d31bbc70b402183ae269c3778021004e161c8dc849712ee16dc2744471804a26ac0eb89a70fc61bbc70b821783ae269c1a8821712f506960d28061131603744cf88cb173e1874d36938d114e10dc001421780c2262c0eb89a706760d4c4c18ba512ed069606e955d133d00960128061131603744cf88d10bee4eec0d2887b0eba6b9c5da41a5804a01844c583f307ea4e92012c0611316075c4d380f301ba267c468913f0bee268c7598987034a25ec10b897f058a18e42388b7d10e626bc3ee88b30ee200944c1964923a118e64cd81d70dc6269a238c5f70b0e01844c5899b227e268c39d865703ae269c3f28dbc804b075c4d380f3004a008c19d8312842f06944bd85f700c2262c06e899f005a689a0d2c061131623442fb8eb3130e266c0eb89a7004a008401186eb0c7225dc1ad81a512fe0fc44f689af042e06acd158470834b075c4d3835b034918e60eb89a70c7225fc1a881a48c7317dc030898b11a20624328913f344e02ac1ba92c7335506964cd81d7134e1bac82a406183ae269c0308983068218e44d580f3004a008c8a081a516f225fc20a8987135e0f9c024463983ae115483e81d7134e01844c1834101e603744cf8025004606941898b79082a)) (q (ReplayFast.packedGroup 6 0x29ac46981dd06d62f1c2148b6b0d7d077668a8a9f02a62a5c6418e39145e256453588d30432138454c8a45085a101c2118e411e8227f468a8a9f1c7228bc1bd8a1702a62a5c0da821933ca291419b82c30ff636bc2708a990cde213c3f48c8312ae028c25c8ec109120c4c17681dd012a025c2c688db353a1db41694e4191a60624908442d9a2a38e4517837b142e0864cf28a45066e0b0c6418ba31a2a2a7c71c8a2f06f6054c54b8219148a320c4ac8a6b11a6138454c8a891ada27f47ad818907061bf42408ecd085a61f271cc1531b5e213c54b8d15153e08642708a990cde5072713c153152e2a7c3f48c831c8d36be6d78a2f1c4e427c5354e2782a62a5c68a9975153e08641bd8a171162023c7194daf9536054c54b837b07a6285a68ac37b142e054c54b893117f632b67528a2e9907086401792b317f63ca2628c77d132d2f8e1bd8a1702a634521bdc153152e0dec4fe90a733ea2a6400088cd18a208625c0c5871f12162a4dec6ff06de649cc838e3886f7054c54b800104320dec46688d3153e29ac3a584e115324644656437b800208640a9982d10460e041b7837b14d6291451780a30586366c54444ed884640d20a9c9bd02a6234c535415389da2f8c50b815319062a6436d8b8082a711540a9876d011e1ddc3348a990dee680c36291dd145e076c5229973186f1fec8b44b8188aa26f45c0887d02a64acc4558c83153230dc3fb91e506e229ec3e98a8909761ab40ed8daf080e6024d224daf970226f443e8c83153222ac9598dae9907054c5c0887d256611544de88ab0dee4774641415393fa2f8c50b89bd08aa21f401c81531e8a29ec0198a990eee2e0495987f71156220c2038d7100360d5461b86db153e472c67d81ab03b6602440e81431b92390454d4c3795321fdc61b41538dee199c5f184551c4e1a640a990029c4f404c37b866717c626f422a88ab0e76389c5229973070e1fec7fb991b1c9d389e8098b81153e0d94656cb53145d2fbe4ba924697c766245f1986300762e0454f887d256626f44558bef145e4644c234befb51629125f1cb81153e67fc5178be3148a32b404a901697c70dbc4c04b81919a26f64018b8114d6000410c89bd0ff610545bb8a9917de3f945f14bef800208645c08a6b153e22c49598b77153269cc4dece27153e26f454c86f71af126f60008219137a2a24522983f142e389c54f8f9b14f61bcc25d85c503662a6a4deca450002389c54f8f9b04322e045358f4722c2023c7428365126226f400d8bef15313a165178a45307e000410c8b8114d622dc50b8e85200f403400d4e859c4e69f454f4e27948a60fc50b800104322e04535885511622ddc5f68a991d0a1fdc0a18e271db5400e0d59aac9c4f31dc54d4dcd82862a7a5c0c001213e3e6c79e8a2f1c4e285c4fe834f23022a642dc8a4503ca08645c08a7b31fe37345444b818fee1fec54c8b8114893fde8788a9a9fcb2a74017882900020f2c79482189fc364f416f4fdb85a24332078c83f001e39441d894e701e107ae47a890903d503d60bf80bb01e93f66036879926593f4e3bb86d933d90fae1f583c297272e4c9604fb9a07a12bc0334fb7a08a062c8eb88d49e4f2e54d124e2b87e231ba467c01b119e023c3de9a131d91233e75188cf16ea3d04c168e2b1d6e3c9c7344fb58f7e69d2580c7db0e064a820afc7dd250e057c0ae832a8f9316e446685f7208e208c2c3836f0e1e1f243478b009f630dbc37f992697232e4419990dc9f4b21345254f9797560e1a7c5ca4f0fd628922e0c87d0b82180cbc84f89b2be2b027bcd9d903ea07e481b800324c216a27bbc00308763fbc7ba99bb028a09441da4f758fba21c4099935b09ad24a61b281cf233a0c023ead1fd0b721f4c00087db16ee2fb440f88230faa2c2cb2792b7094e1a4c5608929064258aca30824d10a53dce7718ff69ee3291c3f48a4e9ec7427c51f48f385b223ca7a8cba933123d3c33584a71b222c2a7a7c0a5019644227a2c4ad0e06142c320858696ab12b4283850b0aaa2d549504f43a72a2b02798c37d04c113fe1be8825095213fcd524f2d8f7e38ac06a87ed13a53b267648a6c9e4f4ecc55187ed14653c4661d806132913c263018fac97532ea4253980c975360345a189288d0b1c1c7e38ba9176a1a12437c0ab1c1221bc74b4ef98c5e49ea76fc00521193b2e3348e4e9d931fb45144eb7946a1fb45524ead837e557a750c2cf30913a5e1bc932a929b10fc4a68bd09d27018c2c54e85953e1fac5174e6fa9d661a2735c06d00d263da734ca190fda282a435c86b2c622c1271dca2f0fda2a5a71ccef926ba00ea715ca470fda2892710c08f1ff53806338906c9b7b0fc40169ab510f61f742ff80669b6310545d14da589a23d4a6d1c0ab06f2073448d4d858b524e840994d838de629e2225c2790895357e0fa97649ab702ac1b18b2a98f70d8463d4d57b2aa51ba666c445199934a60f996fa99df02d497b4cdf8b6e2b5c5034cb5815a2444b968052994b07343838fc88f9312bc028804f0f9108c640188c723723f142c3858b0d220324d0884af015a24440319081176a014cb0f81c70e220c046718f13046266f414092c1048a2e4a645d31b0d3931be4638f4298db1bbc5154c2b82d6325a609c8450d1a36d2490c5410a7a3d4482247818cee1cda1cac6d70aa2) (q (ReplayFast.packedGroup 6 0x36240ee8555811e32121fec31d04562a4c02a86f706de404c4ea866700022afc3fc98d9070e4c0487883fd20b50dbe115831d20260154000836f232262021fec005156d0c7655883fd167219a40008055063a63645588abf13aa4b4c2aa85e3109a35fcb2792931dbe32a417e87e133de0b7cbda455580aa2754000822b35810c761158ab100aa000455f8a930ff20c74aca855513aa6624969951f1a2a6b022aacab107fb2adc332822b2c962a14000986d157d0c76558805504562a4c0008abf063a07744ea9820863b567c2f18851094e30fc5a18c0a80ab46045588001157e08ac149805515261fe43328ab9144216e476189db149d0a4eb278baa84571994000822b1572288484f8bab0b721f4c51c892d0dee293cd2a8ac128fe2ac40f29a768457199400087d304561bdc382947f05262e04a9e9855313e17e4674884f32f90a4e11587050dee19943e982931ea21f6c3ee82d91c2624b216cd91b06ca4e947a784a727090a4e11586f7156227540008abf05b20a4cc8d93a500a224a493a4293863a2d0c33691fd04561c1451080010cca1f4c4ea8a75157e28e449684af0d26338c149858b02be192430d900d2b82298a149c22b0cca1f4c49686930d1e0c744118b430e0a593c37b86cd000218dc95b85a7096615541fe829310a51556558800128fe31dcb0a431d968608ac332881d0fa908ae33287d313aa29d40008abf104a207c5d48f21001a08ac8fe836f06ca2d0c5108a39063a18dc30d858b1eee006caca8f5c863b0b645a1882506ca47f43e985a90b4e0c8418e980d257212bc2aa86c5256e014c77e93988d8b071491c827328c10c7666186c51b0a4f34cd981c5273108ae79089d50cca1f4c5d48001149e636479485a90b4e033c035815d0456324432492b730d248e418e858523220b549704f29903e209401d86370c36187c5c0800331a2634c0ff959d070e4ddc94b4f218cca1f4c5d4881f104a00ec79086370c36187c2c58fc53382000c04580632ba266ec26b98d30fc241cc7ba838703963de411b4f218cca1f4c5d488250b523c841b7836531f6032a790c5a70b52275433287d31752000455f8a4f31b21fec1158d2b24c256d49de8d7f0b16634495985f50bf243c44418ab70eda422caf9422b80022afc3fd8665190208ac4414ba9904a19945428001157e1f6c334866717522adc5588b810db2633cba246658e0619947cd84ad254216348f4866b0cda56d42d44f0389ce4a82332c6651d831c0c4c093631e8a207a332c7031756293c0008abf14ea275481d80550cc93a9629087329d0b12ccac64e4185325ac271fc655215138ee21f8f1887830f0424044cf801a133c9f44e39909601a4221980a9ac719ac6b14e278cd6123434b4dedac86199c37b99649b5f04ec9a94d15909a5eb2676c2d10dfa58f4c848cbd0b1933761ba90e493d721042f696f1022641dc84e89ea99a312bc3fa4cc79e723ca45324be7899a38fa58fd4b52bad22d60548be683270d9c16d81fb19d904762fb814504fe2c7c02940dd916a200c06e8193023a24d4a854193809217dcb7988791082058456c8a8b154a637454b411d8bee04742c3416195b22aaa08ec8b501ba047458280a918b9047624f8541023a218c46888b501ba012407988031c4a31743b291ef013e09e413e827302c2064ca6f950b0d9a3e645628673024a2c1c00f8aeb806e46da0c9c09f0bee215440198c105be4c3c0c98def0c2a5dac57585cf01da630c409850882c3012427d857509de200ca858ac50ce662c208ec8b501ba01242fb880319ba31ac43b87db0b0e058427d857509de62c408e416198ba194432381611bd2000c076852f1e41317656c8bb281bb17dc4558c6b10f6389440180490bee22ac43d85870a82337402992f304f203744598a950b6a282206ece9b1e963c0c2ab80dc916b17dc66388ab116a21ec5da80a9171a317245ac9b10bee161c25684af172a33442d88a95116a29a2668ca67116a2a1a663c803171a1a44297952a995b17fc70485ed1082093473c4be786fe64ea5f1c36d2ce20cb24abc5dd0bbe23a240dc6e32a151226060881a88df00dc1b6846f00a647dc24f827503e659c4bf24275847209d411d446f895215c4285442d86da3a321bdc00103b90b4e33b846e83bb08640ee8489116e6794535909f05a62f9c5f18a9a83bb077400d82190ff629141bd8a2f12ae2a7c751842d077a29aa1bdc2190ff22a243fb8a990ff629146ef89fd05a60dec50b909f19a2621c53581ab30611226656909f091132b60ee821906f6054c71d8eda891332b44fe82d303ba006c10c837b142e054c54b8a6b348a0d5402f8a9b17ce1222656c2d303ba08641bd8a1702a62a5c7618a6b00be2a6c5f38a9f0fd2138476d8b65153112269e18a9e85a70b4c84f8489145d2dae20e8dec8913122454f895783ba006c10c815320ce2a5a244c2d306f6285c0a98a9707e244fc65642d38776077400d821906f6285c53582d3148a22dc85042d387760b4c216c1dd04326914535837b142e1de415688b7344227f2169ca6b04322a7c4588e2683bb320c0a98a971a2a2a7c71c8a2f198e07741dd837b142e054c54b8e39145e06d468a8a9f11a60f74ad2874b20920ccc1a7833713fa291401a842926e630ca0eece39145e36bc4278d15153e320c0a98a9712b2) (ReplayFast.packedGroup 6 0x1c260bf80c101f51b3e1c388248d1b006c10c8e63205919960008f4124e5082e5168a8b12b229a2104c209041669e41508f188cb749c4bde456798ca35cc255936484270f244cf41dd938239320d9c055119a084c0d981dd08aa17dc2c3858b07433dac29c892e83bb01544bc805504260e840ee80a30b7235e437b85668c23000410c8b970b4d159e0d985f71701077602a82130742119c0008d0303ba44fc2b3857b151635e42dc8ab92f51159e02a821300360e84233909f000206cc10c85670c2228c44ff8a8b2f4e291a308c0011c5a340c0ee913f011e086441b81b31572460432d8605249a27cc52091871491159e02a82130b720e82233d09f0cf6000468181dd227e086400d81b3119a35e405185f70b721b342c388231c5a125c1c0846713e228b45c88a2488cf023c3f697790c0a119c32b8a4b1722280a233c67b106e19f4445841d30690e8668183a108ce243c536446780020774466867b036627dc53380010432028c5348bed0af618142d995d4874306cc5338a290c2229c41d084670dca1fb439e894088cf29b44668d790bee21ec3478586874306cc4668e05074229b46bc86f70f9243aa1d0c67b036617dc2c58145138226620d9c8cd1876429c4118333070606cc1d08d030ace3b245088a29036a0f4c5388c6b17f6119a2b3c001043222dc0d983a1119a61dc41183830ef21f4c7168d790d9a429c61d81dd0ace2fecca6808f0e765df467b9a328acf00040ee8219116e38b400d8ef10ace172e5e08a2c8acf1fb489d41b3919a208c1c1877900021f4c71690a7187608647918d0316ee06cc00d865b0ef6445445b900d003e284c7e98a1a8743233441183830ef200043e98e2d214e30ec10c8a1914da28c445b9007000208644668bfb320a2a946928cf08427000410c8055119a33946bc88230e061c2410980d918760e0c3bc83a113a626921d0c0010432340c3bd8f2d0742159c51f85cb14dd159e00094ad043222dc00f801b17f66534b6383cc87430004a568d03190608645088a0d143622dc2b3421380aa35e438487030002339410c82132ee63a8c1d08a111416286c73488b70fee007c4bc801a8743015430882131d465dcc6bc87090e063394000821907422ab45388aa5146a3adc3fb88b72c66349c39d994c8c2321048b843a19d465dcc6bc8703000208641d08771346d0e866bc870319ca0e8422dc3d315450e8600082190e2a3a8cbb98d790e121c0c3fb83d314da22dc1d0801b119e007a1d0c001043222dc6bc87710d9a5fbcca642139af21c24381800119ca08641d08b75227e0f34109840710d2006c20e9835144a291c6938a0c842733946818001190635e43818709119a208c19983a116ea44fc1e6808f0d9a086422d8a1d14962a9451a81e5036a349c7fd87ad0425116e1d08b75227e116c6bc87030e12286439e8e690d9a687222dcce51af21c0c3848b75227e0f3422d93b3148d116e5ba8c3919ca35e4381870916ea44fc9d983cd954663e450d43a18002339446688231af21c2410c83871262686c00d808f222a52b4d09436f9c6e2ac218dc115076508ae0f98ae882ef1474001405582ee281c02a8aa900022afc18d88ab296616e484f8bab1046293c51c94fd0d9a0ccc1c082c31442563c1d08a93016a0dbc7a08a850b6608aa1d0c001063652cc4558823070228845d586cd0b72293c02a8aa901462bdc1b7cab1190238fa18dc17700aa0dbc18d83a10dfe669440f8d2b01463e7c5778b7b2b6a32fa1d0c31b06de05dc02a80391a36028a18dc36f02ee281c02a8aa900022afc54983cd14420c6c57b85b9213e2a145278a3929fa563cd2a85b3016a0b0c115c2ed012a35fc115431b80aa0f34acb8a2106de05dc5038a7506aa116c18d894b059e0d944d0899500c62a145b780330741116e1e68001157e2a4c1b7817700aa6274c6c866f0c221bf45e08a9f08b62672308c66f02ee2a4c412838708b7361c5278a7502ee6a3450343cd95260dbc0bb8a0700021bfc8c899a5175628e452798d91ad90dbe000947f00aa2aa455f8ab106de077464092252a1a000455f836f25663204a3f84b317d2169a1b7c001157e01541b799cd079a116c3b08ca928f20d94a60445b80022afc02a836f339a0f34acf849f092e35fc426953b1a450f360bb800117b6661c9ae870931b25baca82436f80aa2aa455886cf00023204a3f84df0146592c6004177800205dccfa947f2f0a1b34bff80550fa6184218ec68d0fc105de02a817706e23d1c18e836f08b60b5c1e6920f0e7632a222dc05529fa0004a3f88ab2a3d0f3618e81771e8e0dc41e681e315be03147b48561065a0ff60b68bf0879b00040ee8ab111562a4c0009821157d0dbe00081771e8e22ac1b8805522560b3c055954d1342065c69a88611526101c980431d82ee3d1c45591dd0dfa377cd51831b80aa000455f8e6335265302115d12303b905de0bb8055000251e455f41779d86293c5b28a390586288419b80551552563ca7e8001157e1fec06c8a7531b22754c4e82ad2a3a19bcd3784b9079a676c22d81db029e2bd4549903302ed01560008abf0cca08ac54987f900aa29d418e86f70cce0c6cd0191dd30c628e4c418a4f31b2311218dc31d202601544ea86670dee29d41158a930cca000455f836f14420ff460c8a3931065f3c18d8a631b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e9203cc2bf000252b452882d5149e085c524841309ce1ddc03c8ce905e6361c718909f00f10bce03c800114a20afc524877705aa293c2738383141a55bc8838f6280f30b5452784e7057e01e41c1800105e628345248a410dc22944585898f094e3c94af28a4a882701e41c188251f2e0afc03c838300020bcc17e8f431582325c5c08585095e209440f88ab14a229241bb92b7039e4b8480e897d1de2468452542fd904a2c2c2c682fd1b950bce01c870313022c042568f6d16aa141c1c384c31246500a16ac85503650afe15f86f70826028c17942bf88260bcc16a806b00f21b3c410861f057e65bcc8d9a110cce416c648815d1c9e4e94cdb86490b0a61a2367c38300f21fcc36744138fe6081420947f385aa0bcc4698af734d90bce16a806b0706283403c81b30002215427382f30302427c4698af717564b3c5129a551f164604366816702da1a34523874b036a41241dd8f9505220ed216ac2d50b9b06cc273c8af05db000452842d585aa2bdc52084e7144a06cc3f585cd148e1d2c43684970fe5025e04b82ec90db0e0c50686f32c2d1fce000997714a117368c082d489cf427c16ac38300f2104c17988210146557437b86672026000c1c382d53236416c7279111336e3e4403142f3882606cc0008a51042e215451f82f30dee291c2738a250b9a567c2f18d7f2b5a33b48148d808b9b173452142f380f2290c00081b314a2085c1c18825070e0bcc2e6c5cd14890bce03c8383036620941c38a0d10aa000451f82ad35aa35fc65e82f32c7a46ac7788456882706cc0008a51042e215403c83830072283437e8d1b132a290c1c38de70826291c7b885cd06f6567c6bf8497197a3afc7d287e08d1717b44f5886d25250e0e34586ff0366085c5d59191147e28941c1868b0dfe06cc5d582052322289451f82170cce1fcccf7468b8366000442a986515726b0c0a98a24870b6084522407980f228943458ec3147d01e6798807916ca6a8c788800130c901e67988a4701560e1403c881d0d9a43b4524865523721634437849723f2293a345c455070a01e440e868b2026049a345ca470d16139c527407980f22092345c8cd0709139e10b8958870b30ec5128f3d147e207c0d98127042e1bdc1c1c959148d081651f81b3000222c45284079870a28341c18a3f06fa28946bc8a4f00f2003c528821712b2291cbe787d5003501e66bc8a4f042e0e0c51f837d144a2564523979300f2139c3459ad9211501e61c2837d144a0e0c51f8d79149e085c4ac8a471f160f3c52281270cce5e4c52888cf1f8a207c45580793106290c7168e6b13720812467c217103e22ac85848b79f8a162c2c3809f015234dc257866d2365139e60484ad09cd222e1678b2290d319bc6c347f7895e3d523d4c83d28b25cda382c33326ae6654357d6792ecd160e50b800f144511763d4844902a3115c0a8845c8b0344c41da40258312009204ec09d27d5049e09381b2882f1e54bde42ab8fba41e20bbcc69176905d60e58fc882e705dc399415390aa000410c812702a661bc7608a67024e000410c8a6f0fee22bc3f5815310aa61bccc4801f003631dc5388a110db6137c9e495e50431054e0938a3f02e629bc161800104321fdc41587eb05c62154457986f1f46007c7fd801b080e1f540a98175167219a442782ab1e4a3f1425385f9256e1a7412794d70e6257c408f42ab909e095c72a8ea71cf105ce0938a3f0586000410c882b0fd62154457986f02e629c439f817502a61f54b05417594e23e8c4578a6f129e0aac302817514d10aae3fb882b207105d632e87f71056180c30586090b4e1f6425986af0b02160c4c94127824e05d455180012dae08620bac70500020aac093885510d205d420b986482eb0aac00082190fee1c1445887eb003e006c45b8001024e08643fb870511621fac00f801b055621a442782d71dba3ff444588552d9e233c8e699cd0e1e0dec25d91dd02ea61c2445c88b0431233e16b884f05c6215487d97690b16027ccdd921d087a000c0c5988e916f213c7fe82d71dba000410c87f711620b8c42a860311165da42c58c1f2439222e04497690b1521a600082190fee22c43f5801f0036213c17180a324fa3ff443482d723fa59f476e80031df6571c87d8fef0b1641a4c674869916220ac42a9865246a0b0c6d847058002086409388b110562154382935d35166192382c00104320aac09388b110aa028cb67870530ca2184c10837a90c3178cacf8d7f187e1fb6814893c8e0b028c0008417882e178c7e6441784322154458882b1a7a2472155c127000208647638b528287209c00082192b12545c20a8d3d30ca4d740514127824e050c0b9c705167219a4cf741438002086441588b1024e6624a5693152c6e5622093c001043222c441587eb05c6050c3f687f7003e006c3ea815318ee05cc4309315143a0ab436d82ab21461d343fb89250f0e321420b888130b62a3c30181270b16078c09985a8883310648d0486180025da410c47ed8002086450d97cf0036050c63b93151559050e00082190286286ca4b982e8fab178cacf885115f23f14795811a8287000410c94ad2ed2050a3e4c84f30f1050e10c88b10fd6007c00d8fc505be3f3450681431b12292a3d6d8ab2df90aae1559a608ef729a45218a15077e42b23bccfa124c24ef4c5e98d10769) (ReplayFast.packedGroup 6 0x2494cac407d80fa0dec4c88a9c88c30a8c187c16d0aca000a112c18913f9061e1bd8a9d044a2a7c4688461061e21144b09079152e2a84cae88b3030e2b62187c461044a2a7c468830f06f62a7495281870c6a22cc55092f11145061e1128a9f11a2061c2b38a2f06f62a74199833b06a20d4c5228a1713fa12640c4899315424f74496463586f62a742b38a2f0fce2834230863d0c6a291423d837b153a159c51787e72bf22b7454c447b86f611ec54e463d844a2a7c2b38a2f06f62a74550802932b2315231aca591f062a6a230c225227e2a7a039c255049e01cc001851125321e8a112c37b153a159c51787e70c6a0dec54e830f0ace28bc3f382251541061e1bd8a9d0ace28bc3f38187153e1184550863586f62a7445c807d15ba248a230c37b153a061c54f830f0ace28bc3f38225919655941bd8a9d117201f456e8a3f187a2a640fc8a16830f0c3c4688187005220fc453913f0c6a18f466d90bd323e50da0c3c30f154208940c38b950bf62d2a1f9c6ef16d9061e1bd8a9d116623442b489d70906061c321805310f61d6c3af8a9b12aa38f454b42258ad20fcc1bd8a9d11662be42b38a2f148a0cec468830f0fce0adc704846113ae284c43d8ae912ca1cec112932319262a62230c46113fa1e145ca446187e60dec54e88b315f2159c5178a4506760c3c3f3837f15d215dc2304af98ace28bc1bd8a9d148a0cec3f380f31db621144b08a1287e723441bd8a9d0ace28bc3f383f313fa0d4c57c8a170de2126470b8aa095f30fcc4fe88d1061e159c1b38ae90aee00ec57c95650f0a2a8257cc36715d2014477682b503ee2584924823295d323445ca970908fe061c6a1478586f62a744598567145e0d4c2bb8ceb14f50fce468830f06f62a742b38a2f0fce03cc1b4818918661204b849a2d07c20fcc2b985770a7a14c45508a5914f622cc00f82b500061e149eb8a9b03f62a648fe8c3115110c3e1bd8a9d0ace28bc187833309120cec1a88353153e291450b89fd11a210d421484312b9206245508cc7132624b42ab864a932723442fe8e090bf60fcc96a492d86f62a74459818913261932491ca9906f62a744918952861f0c3c550837b125a2a72491c6ef12466562525c6ef18a9275e2fd853d10f513a6215953e88f72b6454b446189d229ea187c4070ace28bc4658435085e10e421b8a451bc2000c1878029107e44fc6f189d315362a2454c93b30ede285c230857513ad118641f88cb1bc62a2421a8a45080e159c51784611c1217ec6b683f308f627f2230c43733e6232c32684611d610c3e522837b153a159c51787e701e62a7c18781db147f0dec54e88b9187a2b74a858a1715324c8ccac492d947e159c51787e7182a2a644968990947f0dec54e8567145e1f9c509c37b153a656470b4a0d987a285a4f9d22913f927ae1bd8a9d0fc601f4a854179829e05e24e9c8cb22f243644dc90788557232c3ee82ab22f243644dcc7970005159e4dc89d3152e0dec54e88b900fa1f8c4f58a992a160dec54e86f10dde285c53d83730acd27ae45c8be493a70dec54e89b9117201f456c49b9953e0fc44dc8049154126e61bd8a9d11662a7c4e987b5148a26e454b83f106f62a7466e8b5113f9274e54f89b903562a5c89f8a9b06f6272454e49b991a238aa4c7c0531c1236721a2caef16f6162c30f92be80fb0dec54e8333091221b4535898f142e0d6c1a289fd148a062405582612a9a0b3c6a4871f04f601f47669365256e381c2bb8e9a931f12244368a6b06f62a744c78a45068e27f44d2c0ab27320fb474b498f89120b3c4d2837b153a1f8c4c7886d14d6019c2fa896d179a0ccc0df994f06012696244886d14d61d2c39f8a971f722a6a4b6cbb71d250bfe17f858a90db0dec54e835706820d6450b886d148924767668d0a89132474517417d82fa122248ec37b153a0d4c4fe833b148a0d4450b834d14d60ccc5d2898f123a06244b689931bd2232c9ee496d974a2a244c7818906f62a743f189a5153225b453d8927116a395c54b805309c20adc64f8aa0934b2e94544837b153a07ec4cf899914f5267e0c480370e0222d472b827500a526663778c0693270dec54e80f30c0667cc5508881110a1db420389550eee314c54c498f86f622e454e409d8e0e073404e999522ed25664559564919b0dec54e88b90dc61f9403d8185142e233452c494f8e0e55f24a0cdaf0761023642288c3260624fc04688a50f3267ca497c37b153a0d343f38ad925ea542c54b8a99125b1bbc49149259532248e9dd8a7a923b215477988cfb5d24aca466c37b153a542c59e834d06b2291451789fd05ae4812437c00f06f62a743f188bf18962914a85834d06b228bc436cbd913f920261bd8a9d11722fda3f9ca97001e2aaa370c2dd2dbd1b3e19392028d171cdc39895f10abe47fa2f6c66d267d1736aaa9451299258d2273c1c10df64942209c04f10110e1650a8a0b0ff24b421c1c16b28bd0bce2c3858b095266ec02940f5813e03d2176c84f1dd60a1416f811b0c46425412a8002857f6a642f6868b05be3542137c6672ab2368c9ab4205b4223ae203cc2ed036601e415f95e9149101e62e68205144a0afc16a800100f2290c5288a4f1492054c1498384840b09bc84f820484df0afc16a800100f2290c5288a4930420dec6bf964f0faa646c488905b04de)) (q (ReplayFast.packedGroup 6 0x275c67b455594da6a5442a89d5007a20d45788a30841716e442a89d5334a08649dd86f71832678c047820b0aaa1b143798d8331ba2a02362c5550d8a29c45349a59225d1b166e4873f151e181491e4555943a637450a420b8dee3064cd293bb1bda477433382d723fa55746958c79275a3ddc7d3939906621b1406541438b72215410c81530286662476089d52f62082c5148fc1141631dc15692850f65082e1b2820b256e67040e393a3233d082e16b80511251050e2dc815301c6215410c803d146229b45518c1911625d6c3668143143233dc763884f2e8d050e551821926ba028cc1096ce81c716e442a803d043220d433d820b109e2644071935d01462754c498e290285038e105803d0b72213c4c881530cf6215410c89d524e6155460c992b0e1e47f44c1927d07c6004421d80e2932319ec3ed85b910aa08647d889d512ca1554534808f10aa275433d8ec72db9259622680a28417264c10c8965116219ec2dc8855007a20d4270820b334a049cb068e2924e6643495b903905ae3b7474981bf0455082e3a5821913262594458867b0b72215440189910cf616e459a803d106a200c10589c313af6a4c59649c3916232124c9c96505ae47f410c88b10cf616e442a88030e96028c9ae927d1df600e468d89919316049c71992732e8e2cb24b2c67b0b72086401e89911156624ccd289650146377cbe349658b7208644b28a68932319ec2dc8855007a086441a8bed1452054c7a089d50146082c4b2da590c0a25924bfd85d1e3d259616b8b2319e229c24aac01b14c124de10c8abc925f382417944898912162a496c58f1b9e12bc34a9692924b19dc61a492386c60b3c84094a733f9235e46384af1cb918be79f8ccd018a18bc62b48a38156537244fc66b11ad2226217926c832345ecbde408583220212300c83f118a45ec5fa99a687c319bc0fd89372b92474489c80a5019a4f347d740f1908a0f8497f88c5085e3acc43a8e090bfe180413980f090df0f6c168830706060dcc0e947a382b6120a2b3c35f2d750dee3a98cad038e5a4c2578fe6846304ecabc4187a7a2169a03ec8471f26229201ec03d0f4628ba01ec07d14d60dec54e88bf030e00f453d837b153a1bbc56c88192a162a5c3f18231153d061e03e8a6b06f62a741a6856680f71ab433081ea807b01ec54c8187007a0dec54e807d14d622fc5938a44807b0dec54e87e30079061e03d8a9900fa29ac1bd8a9d117e1b5c4448a970fca061c437933315420dec54e807d14d622fc44f463da20650320c3ca9706f62a7436b88a3030e1d6c31e418791462a5c1bd8a9d0dae061c31eca9f09c218f20c3d2b70e7601f4535818716090bce6e182f2830f0dec54e87e5117e061c2c888cd892e489a0c3c0ad030d228e1bd8a9d152e1f943b085f722c60dec54e807d14d622fcaee8aa1113f24bc2b38c14911301ec54c837b153a1b5c03e8a6b117e222439d889f0ebe1d5c54f8a9b072a18f631e8aa09113222444fd2b71f8d22262568a9900fa0dec0ba8889113e1a743ef866d0cd63314ada886d2211227e03e8a6b06f62a740e792f5145d22260ba8a17095a01f453593b515362e346e641758e0e05d2437c9eb153d01ee43793bb152e01f4535837b153a22fc444807b0bee257c1bd8a9d00fa29ac45f870103f624bc517880925860d844e1488980fa29ac9dd8a97119a2a7a437c37b153a01f45358a4506824eec1c68a9690db027c03183909013370c74947a386f62a7403e8a6b117e24ba3c2c2550cd21d8a31ec07d14d621bc4048a168b2f16c440c403d86f62a743f2803d1f8e2a5a2b3c86d145d1226208809e844b0b5c6f7818f9b5e0ee203dc07b142d061e4978a2e82470f3c61b82c3031d01f61bd8a9d01e6061c3b6807d0c06048c55088b30796089446892b111010f2e2b282a302da2222112c37b153a048c55088b3030e01f42b286030eda03cc1128de90f4222044148cc707964aca112c48906f62a740918aa1116601f40c38567145e1f9c01182a1052e0894a12848489130dec54e8123154222cc0c3807d0aca159c51787e7031206044fe897f23fe0d4ca85822586f62a7437886ef0dae656450b8a7b1532199c5b9412380fa061c1bd8a9d0ace28bc3f3861d33e62a243cc8a990dae048c4f9818700fa67cc3cc8a990f2a2a6c32e837b153a1b5c14b889f11961db40c48c33090a29141bf90a9142d048e0c3807d33e60a5c44f88cb0ace28bc1bd8a9d06660d4c112848480fb159c517837b153a01f4550812309120cec54f8bc51489048e31e807d1542232c0c3837b153a228c45c8a9f0f0a548c3d1818700fa2a8431e837b153a228c45c8a9f00522a5c0918567145e2f145228a990eda0b0c1bd8a9d0dae03cc60084b306f62a743f380f30fb22db42cb85a71511228e1bd8a9d0c7a2a642b38e95145d1e8e86792a48f0b44fcb8f463d80fa2a840c3837b153a159c51789d30f1a20a49788dfb15362a7c1e2873f117243a231ac36905ae3c6a23dd68b1c9101f623d807d153d11ee31a837b153a22cc2b38a2f11a218f40c489fd06a617dc43d8f2707760f8452c82c519a211ea31ec5f711a2192a31ac37b153a159c517807d153e234431a835106a6285c4fe89931e9518d603e8a9f06f62a742b38a2f0fce385ccac8b61176901f61bd8a9d0ace28bc03e86ef0dae) (q (ReplayFast.packedGroup 6 0x2d9c00887d5022d004602c8011109e3ff409f810f05be3c9425c8089022a19bc3949523076203a44bc92b707ba478422f40e9909e3ff409f810f01d1051e4558b66821f04fc008884f1dba19d41d6810f0e6e12340a391591fd9051e09f884f1dba0eb433a810f0e6e123416882ed0b19043e09f884f1dba0e8c1d682d100221cec15f91590a862c14845805329fa09e408781471afe234c3d1811e828f01542ed89d500020c52087c011027e213c76e83ad057e4564168810f012a27042c2959f028d0c566e08218857f161c4278edd05a2128c24f84a7057e2c142c5809513820c5476188ab00aa213c7fe810f00b2038c03c8001043238b40a38eeb239e50ec00186030f225fca18ac84f1dba0b444e080591046207c85380ef0e1e1e3c40342bf827e0eb4008884f057d04fe02c8011062204fc38e83b504fe46142c384a32c8d04fe427801100b20c4476e813f062a163425183ab00a50c56427801100b20c4409f8edd05a20bb604a89c1109e3b74087829f028f25e400082d101c601e40a38315306e0cd4cfa82ec862b051c00082191d8606cc16880e300f2470c68c42edb0c649ca0a3cec303660b4416080e300f228a43f5815333ea37b45088a6d066e33f209fc84f0022016418886751ffa043c3b680e3009e64640a28147015204fc1da82ed10f2034c12a803d00aa20bc75d849f000208647168165000605bc3018579175a19420b2c5650ab21922087c0590022213c0718ffd02ca0c540878310862b3aec026804f093e129c245962d06290c46427851a82cb0c444278ffd00b200440b28053333e0ea4235851b85be348425c446b82ca014c2518463a56e161a1d4c84f01123b7433a85151b710596188884f1ffa004412783a90b0e162c0b283ab8fbe0b7c246957e87530044188839f109e038c1d4906f0fbe0b7cabf9157092216ac2d38bf9169e35121d4c01106220e7c1ee83e907c6213c7fe805907463b746c48131022a548c22f439f849e213c1d883b50fbe0b7cabf8b0f092215ba188c84f00b2004438b871d0e3623bc3f084b9076a0afc84583111fc2130c0514311893e028a15fc04d22b224ea02cc059057e0b7c3ef824f109e0c443978ae30a2a3aec0294311857e0b7c188848b073e161a188c0590e4a0afc16f87df109e3d4cc9e849f12f26a72179c9cb14d10afe0088f1900b2093c4278edd0fc2362415f83b3073e3a4c2c382f319fe25e4753831111a650121cfc059049e4ada188c46b08e6208a15fc059049e4adc42780111e323b74074c0890b1501660088f19109e016407487df2ff60b7a074c84f1dba046c311405980223c6442780e900b2059676e80890771016602c884f0fbe0b7c39c848d0b0d0166074803d0022213c07180790bb645642c2816500a60afc13f8b0521160ec41da80550fbe0b449a98fef00021ce402c8ec30b560864a5989c30b86172a15fcf19109e3084398919d263e4c943ef867501124872074c58b01d205962a185350e6503a6008884f0b164564074933d264a0ec40b282de81d3213c07484b922a60596660858c81d30044427805323c21f7c337866926c2000422f4011909e038c07483a90756059476e83cb0236022408783111302162c00888c1160a17fc58e8ea48023038c18882bf0622038c42780e907560ea476e83cb02360224087816513021f843378d89073e0044231873325ae014c13e830708bd118e290915f0a6a163a188c84f01d20ea41e587e10cde3b7408d803d1b12544c0448407267a13a4217831104320154231992a862331641884463915e2f021e5c84f1ff90afe0008b1c81d3213c7fe872d109e038c1e584631dba19d41d382bf1c3a260439c848d0922161c75d858d0b4e16ac438863701d2208a15fc979109e118c76e83a70cea0f2c15f803d01c60154417851b0e721db44c0844313aa08647168b668a370154231867507961cb415f8407091a146c00882190b0e3aec2ed89d50b9700f42e589c3905e1fac0a98d3f30ea354c536401188861104008446392f2000423148c191826a62231c3cb097219bc792872d08bf0dc402a43cb8796270c231845f10450f2e274884f1dba19d428d83a70e720f2c2ac88d31399270e0718079085e4cf4274872d109e0b7c79284b9076e19bc1279399080e56d404f89c30aae4adca5b49c38b5249ccc508d6d32551cb642782d11dba1cb41ed953b2b091cb642782d11dba038c7fe8d871b1654ec04981690e5a26044e1824f073a451a4e1c84f1d3a1ccc96b919c9303548c87b472d909e1cb474e919d0a6a14cc2c742bf909e038c0078eeb0926114415f829b1d3a467428b92b48927213c274981f0a3a17ac2f785d9264a093c1e583b70fbe5c4215fc84f1ffa0afc02a800f0bc6175c28f8f25097219bc1b8c15324e5038e07183710bc630fa1b8c0e31a060b5c428898106d60dc41b289c3092635fa4e1c98106ca038c1b888511dd610ec00189c31fde35fa4e1c5e3212926060718d0313862604baa88249387038c16b88510fc2567cc848824937b602c9a98993809a04ec581499182921012071c00101c524a6425819f1cc236bc35946e1b3ea26f2071c0e303651b1633b86e08aab5fe481c420b85ae213c76e8ffd0195050e1cf809281c7215410c803d100616e40718143334a27541058a6d352a28642aa8365202a) (ReplayFast.packedGroup 6 0x608408bcb291efe306403c403f81aa000410c81b30022006c0518c7d007e29a45338a6d0fd267ecd5189f70b66045c302857b165201e40a3840734022ef20a3c0011782086208bc1b314da1d2c3f48011007a35fc2f1959f092e40a449e8ee514e100fe08b80d50146004400d81b30002086420783bf007e00f45e097b6807f004400d80010366086408b83bf081e035405188551afe178cacf9029127a3b1c3b08cf32b5a32a401f8c1906fa051c03c411781aa0ccc412870f01463b34008801b0366000410c811714d2299c5369a590fd267ecd519ad5166a27dc167894b0b662684031815f044e101c5de80b129724a2c0b5822d224600f2116c5e32b3e40a42e842278022006c0008219036620c444180010432200c596886102e32f0401e411781aa0ccc412870f014606cc00082190022006c401840f022e28541c287f93546477cba19ad5166a69444268b2c822f004400d81b3000208642078333104a1c3c63e80a310aa200c19e8355055a01e47318b8513fe27ec8c487f923be2cb43028861007903560d988550002086400880d5022e05c4199899530de262c19e835500f26284167954d309202ac964827b09fe16420b8c0d50022006c0d98855000208640b8899530de0efc2078d11131505c60008011022e0d94778807906fa006c0d9821902e2051e0a3877a82e3004400d811706ca01e48c780d50366215400082191a3661bc8d1898a828f051c8d190dd13dd051e86e89f6822f03540d9885500020864008801b29fa521c0718995066600fc346811726c6346a071c1b310aa00041b840d58022006c0d98831000208646f393bb02a63b0406a405983662154000821901461f4c334805932364e940288ce30106393c9f786f715822e042e0881d1fb9020ec8d93a5039e19a48fe8365059e30646c890132cde4abc16c86c9049a06a432481fd00450166008801b000208640d992d1290e00fe5058e11145100be20e8ba28023020c02c81b302a6234ca0f817101060b8c008802f10a2089c6bf402f8002086402c803f045a58340d98855002200bc071808f2c1e051a116c03d00b206cc041815317561b340008219007e00440718079045a15ec5478f67142908b602c81b301061fac0718079058600fca1c8011005e465401e80590366020c0a9817111a61fac42a80010432038c03c82c3007e50e4008802f1f3600844ed87d90c0a19745474171810606cc02c8ec302a5020e0418059000206cc10c885502e228a415f822d1e6261ba15fc1b3010605c451488550002086402c9ac330dd08b6041817113ee28a402c8a6f007e29a4000821901c6004403c8a1103ca08b401e857b210660ec53386d51bce29b2116c1b3010605c442a8001043201643ea986e82e3000410c80590022038c03c909f146a28cc5d5929f0d9a3d9c5054147a872220209fc1992cd5043e11697f48107020c00081b311620862041c8030106000449b408381c601e420a805901c600fca1c8011005e562201fc03f010625e44ea4083807e0164008808301c601e400081b3043252b4c338f8c807f0b54041801100aa023c01f805901c601e400080a31756427c46982190cca1b344c58e6708b62ab201fc08300b24f6402a80010146137ccc38153007d020e041800d0cd6129c0878f3130c63dbc3818170821f020c253858d1d760164008802f01c627044988d630432043c9608603213e2754c25410f8106129c02c866b1d7616344e0941d16020bf47e2996f00d6507458082d102ba05ac95b92cf103a4e12041c05901c6020c7958b01021e3914d518735019e01ac0b584d70b4d043e0418f2b16020164071810f16162b047a180ce821f020c7958b0102e1020e08795b50b1617e408795b5333e014cadf810f2b6a667c2c585db0b1a344c16f805901c604fc0a386cd0d26570c34788451096015415f815301050afe02c80e3295a0154008808f00f2426401185a709660afc39f8aad1b8e287215fc21900aa0afc4579822857f004402c8a35146622bcaf241479f2e209209fc0590022038c03c93d9157201540a9800124ee170c10c94ad30e5043e02c85a90b56158426b8f9b021312b48f44059800206cc10c88af057e199c07180590212043c08bc0a3132a2bdc9cd8386821f0afc333810f0022023c00082190212016401780e300f2045c09f86cd0dfa051c48642bf821e038c03c800104321fec008808f12f2042402c802f057e4eec8c0901313aa0e1c0b88b66857f043c008808f000208640d9810900b200bc071807912ca045c36686fd121a22bc0a3813f9d8604fa0a3c03d028e27c447d8a2c828f00f43fd8881190a5de4692413f821e038c03c800104321fec008808f12f200bc4ea8b66822f043c0718079000208643fd8011011e00bc40f8bab028d043e4bc8001002221442f1959f0faa590ca158c0b0ec21854338848b07fe62c2084c2d10212363401e410981c601e400082190ff6427c49889d5002200bc89985bb0c06038c03c800104321fec498909f13aa0044047805916ca00e40178b671106346c41085a91986169c203991b01463e849d286670dee0f8c1d7877880b36a1c37f897900b2207c0848cd70899042637f99f50022038c01d80a31042199c7bc99ef08a6112c3b340e9b376042202cc6ff103e038c008802f1156000410c8e2d011e)))) (q (q (ReplayFast.packedGroup 6 0x4414800f2cbe036c08d81470cea172408c8abf0f7e2aec3168127000e0a8cadb8543230a5a44b4b8e1705ae595a093c0011052003cb2f80db0236051c55d862d155219d42e481130f9a1efc2b18985092e14fc0298d1f2afd036e2e4800f2cbe04640898abf10520b7412b86770f02150c8c2800500a65a44554827d2c56076c5f898c506dd0356093800f2cbe035408d85c916bd035641480d50002036c53a800f2a42597c3df8abb000643ec4954127800220a4007965f02a6051c093415390522e6c007965f02a65a9c2f741538bde510c14f824f04fe0a8c1da41478232044c28f8675284261e4adb8053175e000a093d5213261035e000800f2cbe046c4148abb050a0014a90862d28ae0004007965f1052046c1429521000a473c28f867502322aec0938a9301ae4a2c2d891b92876510c542944104aa48c40fb803706da1ce4ca094d4824f147c7d44117b03e175c27485170a3e0b7cb5e40db801e597c41480db0bde124c2f58b4081b70004007965f10521efc55d85d70a2e147c16f8b33264a467453a916f0c4e28e206ac51d0c2a1762051c0010c06530c12f9494811f00042c68303060e123c0ce81c91a26032c1c7407995ae14fc4518d0526ce4674964405580022794539401980325c6c5144019869a30b44fb401180022a444d68b288003006484f80110002271c0d9401181aa0064d4380192672004200dc3c10909004605180db011e137c00c80110036282c50c8e690002119c346401b811e137c00c8011022e119c08b8011003601544d480a3145a0064008801b000216e4761821900f2012c4f8411781b628c405180110366215498480010d19038e0c886008147036c04784df0145036e06a91810031035606d80d5011e137c00c82931d86267206dc0d5011e137c00c82932fbe2eaa06ac0d50032000410c85b92906000410c801911a6023c26f80110036208c79e85b906662c2c03c923b1582107480040d5807a023c00c80e30002086406a8a2d13be3b0c3029a5681ab000410c801100360b1400c8f3d0b72208c03c8333070210748ad89ce811f045c06a808f01b62bdc00c408f8032004400d88c9268236acbf08f9b0666023c5168a15151626a402a83d3267a2a3a047c01926822324bf08f9b1e826b841e681271cd2286450e873d119a006446497e126823e6c50c9add00f23f447a09ae1079a1ffc047881f0d9a3aec2c698fd10e1049e00c9add00f24d0446497e11f363d04d7083cd1bb6023c40f86cd215103560008219022e29e400c80d50022006c0d985b9213e3b0c03c923b145627e420e8339115e2e8a08bc0190022006c08b80010b72234c761909f043201e441189f92476107484d411780322bdc00080db8032036c1b5801106ee0e0400d8219036622bc70f40e391a6006206dd33700310356008801b100620f441b803d001e24da045c00f00790166d088e5309860162041c5a700b330ac2d5403f90822c8a010c4a718fd00660d9885513aa004400d81b31062000410c8019004200fc041998930c601e4778923b1cda2e8c02c40838032008401f8011003606cc41880010432038c37090ed33ea1bfc03c8ef10666207c3fd80590146132c5f9876d0c2101660d98011290e21540008219003629a451689fb05e64bf406d8458807f06cc42a800123222f6cd6180a33255008600c801100422f6cd61803f1afe178cacf87ed104d00fe008801b03662154000821900320084d619191010661ba010c01900020864008802101c61b84778817133ea35fc2f188271fde267442695cb0dcd008600c800104320044cc48ef102e2662403c8011003606cc41880010432178c7fc8edf1c4100660d980010432004400d803f003201643fc92d100425f4451a866901aa35fc2f1884d1dbe3f143f0819b0115035600082190022006c041c40f02e1008602c8019007e020c79880010432164c008801b13de00844128c190666437403c40218366215400082190dee593c010408380020864008801b081e020c60c964f02e1020e008801b03660efc850807880b300fc06a8117010600f4b2781471832016450a4117803200fc06a8011003606cc41880010432045c50a8a0b024e613c03c4127836621540008011142a282c0a3812723fa057a08bc011003606cc00c83bf0002086420780d52f9e0ab451687d33056115a041c5bb0022006c0d98019077e000410c840f007e0354798811701062854d1189fa822f00fc008801b0002086403c82c91e626b540d98019081e20c402c8ba314290166008801b00f206cc68e8019807e19ec06a8011003606cc4188855000208645338227007a00643de87eb14523cc44fb811714d2054c7789ad5164201644299198822f1f0c3028fd30b66045a113ca11007e035400082190366004400d964f028e29a4d2c92d114523cc460c89f7009601e20a3d64f104a567c25785e31f8a35fc00887d30c26402cb3a847880330354533803f0022006c0d9883110aa000410c85bb028e29a43e9815300f23bc4d6a87fb16424b4402c86f70cce208463c801910a6500a0a9c1b310aa000400891fd010628a40a9815f8dee199c63c8d2b1aee3e9c42986391acd020e3e981b310aa0004008991b059e30641b293a52b5201443f08ce30106214a0a3c67b0022006c2c986050af667ec79889f70b66) (q (ReplayFast.packedGroup 6 0x2aea0a3c1731149036e0008007007a20bc33d92b3014e1e345588abb0dae1db43e3958c81af000406a867b000e00f441792b3014e1e345588abb0dae1db403a87c705a20b5c7f080db01ae563206dc0072566029c20b85a681af000433d80072566029c3c6803d105e125c6918795001a08344c68ab12a4620a4b2590d900de212206ac001000e00f441792b3014e2aec03a9523088620a439580d507623ecc85a82d1149e229451c833b02e503560008515014e001c01e882f25661e345588abb00ea4c948ce9658814f001c959807501b620a405380d50cea035a06ac0d501b6001c03a92b305be43d4cf940d5800e20a403a80d5014e064433a814683231cc4039872e828f036c06a800700ea4acc0448cbf127d036e0008007007a20bc0a38aa9157601d4959882926f2293c0c8866f11522284558842f11561b4406d8a7483230004003803d105e4acc03a9379149e029c06a8abb10521cc439780730322066e1a0833b14ea2e9c51c4191800e0644959803d105e051c5548173114d06460008829000e01d4959803d105e4de45278abb085e29d41a08147155222840b9c001115600f44178ad91575051e0038829014e19a43978075028e123479241479052001c053866900ea1cc40a383a71b11051e0008007007a20bc0b98a7515764acc03a814726f2293c05386690f7e229c45586970d9a2cf20b9c1470002001c01e882f256601d441480a70cd21cbc39880d500e66ba45278ba7147210bc55d88a7111222ac7828ab0828f001c03a92b31052029c33480d78e620954cf940a7800e00f441792b31052035c01889d3000e00f441780d70062051c0534153a77a4fa20a3c00115761bbc9dd8a84814f0004003803d105e035c8458abb14ea029caaa81278f7e542a088c2d7087e1e1408b40d781aa001c03a92b31052617406b843f26f2447c088811700d2095487d86371f66047c13f8e930809044600388ce81af0004003803d105e293c0888abb0c5a01d495987bf19aa22ac46580d6822f67cc45441118002001c01e882f157618b403a92b30f7e10bc53a95551679036e3df8b3c81af2cf453a40d5800e01d441482570cee249406a878916326174003800d00ea095c41486771d562d7c9598f19085e03543c4803d105e249429b919d147229d42ad84071c76293c3e38031188a454206ac001000e00f44178075256638ec5278abb1e3210bc53a834116be20a400682570cee3aac2ad84410aa61bac49287bf1e3e04f4d7980d501ae00c4d5b8c3d1441035e003897e81ab22ac32640079052003cb2f80d50232001c16f811b04ae19dc06b87390ec6249458b851d09d2591422840d7801e597c06a80070236095c41480db0b92035c3c040db801e597c06a811901b616ec00382df0236045c0a981110cee1f34a1d8003196e3c3208bc1190226178c08b40db81aa003cb2f800702360b7c08c811301b6049c08bd421022d049e06a80db001e597c08c8111000e046c33b82df022616ec41487cd02a6045c39d871b0b9e4f4c2b289c51c3206ac58441178cee5a9488b8053000660947864111800224dc4158aba81af0004002800f2cbe035408c95210eda001c08d80db230a5d644158e5504fa04444c086c503b608045984007824e00040078007126e16ec414965f01aa051c0a986e3157e1efc2e382852a4204443098a77152a462c2c1950b167a045cb108a5104fe5ba2003c82b000220a4007965f01aa051c55d80db0c5a548400691cf01ae147c33a81190f7e542c08b833300a2093cb53856508c2001c8ff969731d60cbc939833b30c9054e554882b0fe5049e414851f2e69045e007965f310a003cb2f80d5022620a42e38053050a1504acf40d5824e003cb2f882905be03541db824f165d03560a9800f2cbe20a40cd81910002003cb2f815301aa20ac0cd916f126e20a451d8117124a0674002821715561b8c7bd4117801e597c0a980d503363a9c08b82df1052178c8e7981f02e643ec001816d02d62cfa0b9c829303e473c007882b147629dc16f87c7042e05cc0298145012602c40b5800304aa0ee42038cb882e720a4007882b147629dc49b824f04fe1cc43348aab0dc66b3a08bc00f01aa20ac49b965f105205ccb1083dd0bde045a0b9c00f02a6597c41483db032103560008153001e597c16f8abb036629d40b98359069a0d045038a39149e067406a8dc482e7000400781b322de054cb2f882902e606461f1919d07ca145c16981908367054c007965f03370f74992851716be06420b9c153001e597c16f8829033643ec0ce80d50126051490e9829073a10f40b940d58002003cb2f8153033a43ec55d88292ce200ac0658a0700062a4cc0f85b501a906765af8e5b0a3a59120cdca7514720eec0a9800f2cbe0b7c3df98d9149e066c0ce8b5f0a3a5e84007965f1cb61b147758bf0833b003cb2f82df0f8e43e4049419b80023a9c51c8abb105205146c7921d18aa014cc1482d3073a1b3413b87310cde19a4baf94f1156221248f64153801e597c16f882902a61474393872b0e360ee4a488eeb0005054e41485d91052003cb2f82df02a66afc0c8c5ef0e91057e1ac8a0882a741bc151830f0bb1049e007965f1052147c5cd85d70bde5a9c2b28675049e55fc13f83b5216a0a8c00340db801e597c41485c901b6046c33a81472832) (ReplayFast.packedGroup 6 0x36e00082d7087e036c19881db157603cc55b817327f6080c5108ab10dbe2c520b9c0d3027b67cc9bc40db887e0b5c425800f137a10fc16b884b001e01b4112824701b62b1c093d51326a604f47e240db801e212c21f806d044a0a646a6824701a6447c16b8e0701b6101417d8bbe81b7003c425843f00da08941238145177d035e7e2967081a701d421f82d71096034c06b80db30160a7435940db801e4d4c026813b1c163eca06bc0010eda2aec21f82d70662076c8ff87972d422ac2069c075087e0b5c425800f01aa067c069833081ab0ec411883b881a70b5c007843f1252353403a884b04960a7400192e901a20da41b180eb014f05944c89a3d2af22f4203ac43f05ae212c007806b00d201d40b58163044a030406693792b162df41d9813f115600344948d4d1c0e5c7c8ae80a71c961bec961823709aa6234279869e814f00041998abb1526281c2da93a9144101d621f82d710960cc403a93792762059c0cf86b280eb000416b843f0662076c55d80f3156e212c3b680752c8207cc6ff8a2115621b7c6fa407585ae10fc1988069109600343358e3902165c7c36086b9094e1a5c73e83b104fe014c29b8f52800f001c5a6800f2915001e00087cd0f8e001c01e92b300ea20bc55d80a70eda548c3c6844315621b5c06b82d722520004003803d105e20a49598075014e548c3c68443024e035455480d301ae2aec16b8ab10f9e02c40b180cd07662a4c06d92f709422a1206dc007007a20bc9598075014e548c3c68443024e035455480310d3a001c01e882f10524acc03a80a72a461e34221812701aa2aa401880d301ae3644006827b03a21a5c111822f1a99035e00080d3000e00f441792b3014e1e3403a95230886049c06a8aa900622ac43ca8abb10521efc52780db01ae0b446a783b10216056c1278053094a1a740e68a210572434c455848321b5035e003803d105e034c95980a700ea548c221812701aa2aa42538007007a20bc95980a70f1a01d4a918443024e035455480310d3a001c069800d2566029c03a9523088620a40b980d717dd05ce003803d105e01d405392b32a46110c09380d51552072c003803d105e034c03a80a72566548c221812701aa2aa495b8fc481b7001c01e882f149e05cc03a80db0776034c003803d105e01d405392b32a46110c09380d51552129c0008007007a20bc9598a39014e1e3403a95230886049c06a8aa900622aec3e88afd0d3905ce00080d3000e00f44178075014e4acca918443024e0354554878d15622aec36b876d0f9a467425285151fae5c5a069c007007a20bc95980a70f1a01d4a918443024e035455480310f2a20a416f81731cb60ecc069819b149e065c20b88a502de362c04984732439066e16f83310656081c114821f0d31065e0008007007a20bc54980752566029ca91844302e6396c040878d15622aec36b814d0eda25ac3e687c70d521a9c0f381e91355034e003807510524acc0539523088605cc72d81270176498401580d282e7001c03a82df2566029ca91816702c6045400080072566029c3c98075007a20bc3c695230886049c06a8aa9006242ec8af8ab115761b5c41488a511561a740cb81c70662534a093c6770cea045418840d58cf6001c01e882f2566029c3c68ab100ea548c221882901aa1c74c2e80d70762505c1dc918504fe056c02981910a7a293c06d81730ca10356414800700ea4acc05395230886035472a8127028f0b7c18d412781aa001c95980a700ea548c221882901ae0ec4127814681ab049c06a80072566029ca91882921b200040cd8007007a20bc55d838d14e9066e00080072566029c3c6867b0e1a01d4a918443007a20bc06d8a4f05ae432c0b1819a81b7000406d8aba824f000433d8007007a20bc95980a70f1a2ac455d86d70eda1f1c74240d78002001c01e882f2566029c3c68ab11576548c03a882905a228e497a90d914e9035600392b300ea029ca9184431052035416f80d71caa0c6a06bc00101aa049c003807505be00f441792b3014e1e34558952308862aec06b8191149e036e1a0833b14ea0f6c51c40d781aa049c003807505be00f441792b3014e1e3455887932a4620a40ce80d702ce045408590bb08f6457c29885ad01b6140cb2540d7824e001c03a92b3014e548c2218e5b0102035c20b85ae81af0004003803d105e4acc053878d15622aec36b9523029a1db44b587c701ae2a4a093c001000e01d416f803d105e4acc053878d15622aeca918829282e058c12b819b0176498450397811525035e9f189e281ab0004003803d105e4acc053878d15622aec36b80752a46110c41487bf01aa1cdcabf80d7028e0e940cd812702d6542c45588a4824f000400392b300ea029ca918443007a20bc55d81b302de049c0c090da824f0004003803d105e4acc053878d15622aec36b81268367001c9599acb014d0676003803d105e4acc053878d156201d4a918443149e064400392b3007a20bc52780a72a461e4c414816b02e6562a0cdc001000e00f441792b3014e1e345588abb0dae01d43b687c70666066c527921b1a99066e000819b1575051e000800d000e00f441792b3014e1e3455880752a46110c55d88291c1a3a040b1815b0322293c0a38333068229d44658480828f001c95980a700ea548c2218829028d0646000876d0c7a))) (q (ReplayFast.packedGroup 6 0x117c7978a2906a627dc2308a6900aa2662230c0c508c104e601b813887fb4b9c1fe848c82731c0409c446183f64dac19787df014a13447d784610b5d13de2ec803c827307ec16d8bc904ea444c71a4005800a117c7978a2906b227c426a84f3145a124c17c800f33e64de4a438139145222ec243c999145504e645d8a27090e06142ed8fc714610016002800b89aa28a41ac89f108be0ccc0079523088e03040bf934306560b5c052800b027203da002c76d08be3cbc514835913e213542798a2d092622ec00380f32c42220c4408d71190a101c3018a27007a56c47f1851d24e600144b790bb239d13ce06281e315be008c0fb8cb1091a0a6c15187df0fba0294248873889ab28a424988bb06b227c479780f308be0ccc26a84f303c6180c30e80232c4249dc90f916c89e713548b284f289ab28d4514849311765bbc00784d52c4113ce5168a29092622ec22f803d190a28ec037948711760be42c444d5a50a0e52249ca39043e0d3453a448d818a0db4196447b8cd619b40654479818a32c2239c66f0d850006000886c88d700043d4446780022de222fc0011591116e0008ae088b3000458f425d8002097222bc0012c6911460008fb6889b0004432444180024bca20bc001200903fe00080fe880b0004d7543ff80021a42064c00101910f36000993887830004a7243b380022b921d6c00112690eae000896887530004a2743a78002204a1d2c0012e610e8e0009470873b000483a4391800253221c7c0012aa90e2e00094aa87130004a93438780022b421c2c001238d0e06000952086fb0004a614377800254e21b8c00129790dbe00093d486d70004aa3436580021a0a19bc0012bb10cd600094c486370004a6f4315800251f2188c0012aa10c3e000931685fb0004aab42f980025142179c001291d0bb6000943085b30004a3342d580022c4a169c001285d0afe0009326857300048f5429f8002410214cc0011da50a4e0008f4c850b00041c4427780020e3a12fc001072108de00088d48463000450f422f8002259a116c00114e5089e0008ab4844b00041c542238002293210fc001157508660008a82842f000454841e9800228da0d9c0011409069e000871083470004557419f80021c2a0cec001154d066e000871283330004386419780022b120c8c0631d2641642c6418f80024f1a0b9c7ad0d8501e603c91b8827b16d4503413b91764ee2093c00126ae2934c018a7281ab001c42d40d3b3e65c72053c0012a1664e2037c06f087e0b5c425800f014e01a406983310c2e0a6410183b10772336409d811e81a7029c036843f1096003c112829d26f2187400080a7001e212c036843f044a0a749bc829901a618dc46580d5157617340938d4c81ab029c007884b00da10fc112829d26f2034c31b82991a9a0354093c36316c50356053800f109601b421f8225053a4de406988cb0c6e0b5c06a94e9300d0356000884b014e01bc007806d087e089406982991a9a0ccc45591c712d2542a069c06900da10fc16b884b001e447c96e829d0449029e16b800f087e035442580d3014e069c3f041098c5a03ae000931c81a7602c069894081ab01bc21f82d71096003c19880d503f607ccc0594e719b2264c08f40d79552064455840d585ae10fc198884b0fc2068c10386bd027901d600091c70c5501be21f82d7109601bc19880d51cc23ecc14c8075299e081a03ac00100de0b5c21f8331109603547308fb3053239f409f8bd106560ccc03a81fb06c2432c1b699df29ce1a7caaa81170b9a000c2b285630b5e12b43488bd281ab0b5c21f806f0662212c06a819f05320e94c0540d585ae10fc037832b0662212c06a827f0ece15040758dff03f6042406b8c7e81d7000442582d7087e0ee4a73817301aa1cec1dd8075000e1f84075955510b103ae42582d701aa10fc0c7806f06560cc48dd846d26de03ac0939888831f1a1c3f041738002035413f87670a82616416b843f00de0cac03a945905f6163a06ac06f02e60354084c2d7087e0cc442586b90406045a06ac00100de0b5c21f81732196212c1dc8331001e539c38880d5040e01b415092dd02124de20b9c00105ae10fc42583b902760eec037832b06660cc403a817327f607ec1b0836d33be539ca288405022e555400185650ac616bc0ba869100022f4cb92417385ae10fc42583b9027601bc198800f024e05cca7380d5023e47fc96e8089197e4de20b9c2d7087e01bc425832b1bfe199c06b8698824f10fc16b884b001e01ac03680d5040e1e5c33398d726f103ae16b843f10960ee4198800f024e0354075806d1fe6081a093c2d71096539c9e08b3681d70b5c21f833123fe18749bc40d785f22fba037c43f05ae212c007806f031e0ec2037c2d7001e212c21f806f01a60a7488f829901d60ecc7038d4d26f2091c31b861d01ae4e4c90e8bbe81af035c000806925163a4c1c840eb80de003c09340db8002553c55a40d3b016096c026935280df10fc16b884b001e029c128806e814f505c06a406f90963b8442599f32e3a4de412582d7001e10fc4948d4d00de030407580a7000501be42599f32e3a01bc9bc81990496034cb8f92e901a1034e00082d7001e10fc4948d4d072200349c6879727821eac37d894d09aa08dc4c884f7070501d621f82d71096003c03a80d326f2036c06a825133e5) (q (ReplayFast.packedGroup 6 0x1c2477c8a2a8e1307a426f87090b6e27c4396c1891d151c2628197c503d103c60458a2d0af6289428185d9107e44fc4e98a35146620e4078923b34f518f62ec913f146a20fc4e99165146600a47e196ed14621734516850303d203cc481845b0c7a499c33e8aed1a66125c51584b3006e15d4282463d88b607a448181890666176441f88cb0e5a2ba22e2c45b119610dc15a84fe89831734465850303d210d42608a2d0a365214be285d9066620fc24c86a901a6436461982a12fcd146e46581e90b6a27c40c4821508f34f7423c80d2898310d42e688cb0a0607a49af8c0d25b21764a2b84c12ce6542a281c2f90052116227fc3331cca240a260c7dd086a0d9c1958b831dda474442384790926189c4658d6933e61e7cb8f85592516191c24695b50bea550c31e89f089275ef406694b0891b211c3f382e301e61f74a8592f5001e0d441a980bd091a276423c81db162a280a246c7e72a160cec41f8a4f108e0b8c3f3950b08ce0cec425889d147911e63ee8eed1b2a000c0c488cb323a35a219ecacd04460cf411841718ce6080491b400f94520d4c4fb848d14de117c0078a6709fe05c425984bb15be29a20b8c00f14ce123453786d714520d4c4fb8f2f08be05c4036849314d211e42798ccd14e2171453b4493891a29bc0078a670dae015460341718dae27dc02a84c1180e29a2007ca2906a627dc797845f091a0ccc27f8171001e124c53484c18046078a249c0370e12000c26084ad0a06124c53b450381e629bc36b8a6d33e6508c28144c18b2615d4282850b0ac6130477a87070a0729b42498a7726f2126452995af14e9124e5378c0314d905c622f8a2906a627dc1998f2f006e1c2427f848d0966124c2828ec50aea000c28181710a35124e2468a6f095a29b424b8a2906a627dc797803709663b6422f8adf14d213fc02a80f30f361664913873b0e961cf42498a71108217dc999887914ee4c7c7d1930514a51e6e2468ccf14dd146e28d8a7688db11b43cd47ad909e3bda043c35f010d1ea6334997c823b0474999426d885209b2137c6fb04dd009e465802686470c7c19143958e7e0e52267c797099d06be17881ae811b10fc0464633809a1f222ddc5bb0c651e9e2dd8852801316ec00445d78b7655e208fc5bb023d14962dd85248a4316ec29041218b76048201ec5d70079173e2e7803c8ba7174c01e411b823600f228cc519007917ce2f9803c8b93172401e410d821a00f2089c1130079046608c803c8a27144c01e45f18be200f2314c6290079186630c803c8c2b185401e46138c2600f22f4c5e90079179e2f3803c8bcb179401e45e38bc600f228ec51d00791896312803c8a1f143c01e451f8a3e00f228bc51700791e8e421803c8f27214401e4785909a00f23c0c8bd10aa001c57940d58fd60f3c42a80d48ef719c400684d1252111b633999b2810f0b3c043445d8f4e11721d0c5850741047608e8048808711b402147799132274a3b1c069347d09b61b4826c878f0bf4aa24061871644ca02cc06100b109be63d826e84270f1c1094027859e009a3a4c04f35cd1d161b48f348e6b476c10f472d8bf6647a394c38b1c611c9eb50821e8e4b50f410f4723871e49d238ed70d03391c6e1c58eee8e2f2c1c49b47138cb64d1a388c38b1dd11b3e463892c86470c8c367439591720e52387ccdf043d133e03684ce8e1b4eec5aa470b814a2f8a280c0a51c8501c6c5c807082db05b428041afabf26ada00bc017035d06e600b81b88e070144c8a4431804653e216ec43124a508ae16e822a8c6b572431a46ff8cea2f9a37ec66735551bde3808dd283271c040c946eb8ce23eba370c7fb239115ae423856a8dbf0b5c6f746d591964bea1ccc66707311b261b099288d7b4614d5d46b38df61c8a354c8c334591a7e3808b988d230dccc96468d8df664fa343c84b1f751a0e337917c8ccb19bcc75464dae0a0e0231ed27f03d111861b684608c77213c492409d86f20272039c25700e518e65d9819c8c5b17fc5ef46279786068a311c75712f9185e30f92208c23137c9e5449991861262300c66d2b3917be3399a5c81cb03941114405880a0e3a2f5c6672f311766ccd81e88ba3211c49945cd9f3207a22e5d699042d171e42598e08b8718b410f45c1ab4e25522dcd73d12a916ce9a681a28b5b5ca41134589ae76089a2c1d669043115beac0819c8acb540c49b4561ab32068a2add621126d150e9aa82268a7f2b2c111453195a607a205ec0bd04610e9e2508ec482e3117c7978a2906a627dc0fb80370666211c90c8933271e18ec76b80a4801f117c7978a2906a627dc28184f314d207dc24680f3066605c43ee83a714ee003c01e8445126615ec197860321dd0e9e052849f0a6105c622f8f2f14520d4c4fb850309e629a40fb8037091a0ccc9c796210652101c14a823b074e05c2298c94f0a37161c2fb986e8a07140c259848d2dde1b5c0798d3314e1140e24696ef14e21b5c0798d33091a5bbc02a8afb08be3cbc514835313ee2b7c5348a71091a5bbc19985032c4216646bd450383ee01b401b800f088a3fc419783292ce21f7c24f8ed91a8d13fe514835313ee436c4db92de891b28a41a989f71e5e117c199813914ce123445584ff21b64b7c41f8745322626e227fc33308be3cbc514835313ee04e4533848d03f64f6c96f448d8666) (ReplayFast.packedGroup 6 0x227c03145f1a766068a28dcd970ffa3d3a09fc069027e01c2280c6290c4a000a278c7a310ea21cc2f88b9489b31f74439434f869e06ca255c5cf2b7200f2250ce231baa13642e944478ce619c404f436383d2088c22f82c329dd0c96339957a81af0b5c1f398488143028441f88472939028639d800b0142247ca4e861d0ba10286050800b2f7a0c9406b81e3064a5274d748405032e1d2c0ce8a6d09e227fa192c73b123d035ebde80a100160b3ca4e83851562035c9d5843514ea087c4d9859d140d035ebde8ccd000622a406680d68143002c167851b0c7a1f6c41f884b01421b74389888d293a3fac36e865b059e55741b1856715ce0c9430081c7273e000a1b1c6dd1e7e0324167871311564b0c32d82030006033460285af0d76140431b8734814318f441f851b0016111c36380a1293a01ac03687970fe212ac4ac83630fc61282255cd5b07fd128696195eb29090d8e96195eb15262a142d88d5b1021028628d863d107e527431e87db0e76002c1b1879900061c1437c9921094212ac34c81c701411c16005844706c61e6400192e5019218f444687db2586146c41f86c72bd61c142b3838f10211c1697280c90f324b0c39d86b90d323554280835f224a3012280d5eb0e0a0e3c40c4363801618f43ed84472586146c41f86c706c63fd4361800312b21b3497280c910210d8e16785010006493c1018e2f0df20cc41b1928c8a031cec96186c700d24b944ac80c90a0253aca6898ec8a031be4c909283098a12ac34c82010143073c02980a10a01111e31e883f0a36111c363c637043d111e31e84471136111421a8407109620fc28d873b001652742f587f10d8e2a3c39f8a928d8f1b1c39f8df714e239d450e46c7871e57ac53a8a21150a0d5c2cb463d8c7a1b1c4da8ccc8dbb33343cb865b09a65d8c2d746c78d4618f2360c2270e7a0672351c8c304a518f628d863d0cce527234fc65b1fe622a494493c1000518f66c8800a8c6f1cfc113451b80160b3c75744f186b24ee2005c2d301e207a450586f10c2e18dc2788005001619c441f88c3093224fc28d44f185a6282c07881e91e5e185c005800514521e643cb99f309e218f441f88c3114a101c6be9383145a1a7c8c58a308d3f6814d04463d941607a4378863785f24092278c1e9098a13445158a2d0b62311a169c00501e228a40f484f10f321e5c00182d30d8218dc22f835926f627c231bc1e90016001416984c51456134451685b10dde185c40c42d385a60014005867101e228a40f486c703f6117c1c68a310c6e0be42fb89b11a1d18de0788005001619c416986c703f6117c0f48a29071a28c430b84392a150b4e00284f10f321e5c001861701e228a40f486cd0e021ae451582d326f6238c4f842d3800a1bec30b80f105a513c630b8005001619c407881e90c6e1b2c36181af03f61b3422c84f08c6f185c002800b03d213142688a2b145a18dc46182f9133118de0f4800b000a131451584d1145a185c31b86fb08b2266231bc005127e07a400584c514561bbc33880f114522ff451297d518961f8441f8a388c2f03c451488bf03d1146ebea87e089833b1caef400b83d203c451488bf098228c4005851b14561bbc17c950b0c2e521228dd3bb0009002e0788005098228c4005883f0df6230c3338f233412381428d8c42801703c45148a0b03d23cbc2608a31117e002c26f8c3d05f24ccc02485f71186524a005c1e9141603c47978005145222fc515800b187913060f480f1145222fc2608ad90c2f00140788a2903d20ccc22f8f2f06b2029471a89f10d3e118493745c78c3a557459b85c7000513060f480f1145222fc72c400ba7761162002c00b146207a40788a29071a001426080f1171e117a002c1e901e228a445f800b1462116451c874b0c2e0ccc22f8f2f000a487c9224617801628c40f480f10a070e3451444c181e228a400584c103d20e3451844c183d2002c07884d50982230c41f82e8898303c40f4845f011a135209dc6dd2efd002e51980f1145207a445f861705f2002c26a8adc8017185c17c81e901e228a445f8a330016140a088c5a71e4a3f142488633256d002e09d8a271096185c17c81e901e228a445f8a330222002c56e413b8c2e28e429880f1145207a4aa4863d146a18dc260813a8c6f03c430b8a392a9218f451a81e90a6228a46258a2500fa28cc04586030c3a18dc5168d751f8e28aa03ec07d243267ca31eca3905f207a451488bf1ced185e41f88c334124ccc28dcbb5028a411a281c45f15b9130607881e908be174400244378d2e1a74383897481e3140c0f480f1086a13042ec84370556474410a8a0b0de25994a8544c181e200a4260443781e210dc30e8a2d0a3614c4281948503d110de07885310a0607a45e285d9086e28b428d9484886f03c4d748bc514724a1446585d922ca14c40458a35107207a466987b10bb615a4cb540f1886e232c0f486a301e218f448185c50312185cab2991d00051a8e0f485310b9a10e637786a2886f07a421b843924ce1c2448180f10a62173437787970fe228aa384d267086e67cc3848a2b031207a43778e8b0c7b18f407881e90b8a67cc22d8903119613fc15b97948c7b28b4078863d03d21714cf989030a06499c24387098aea49a2078c7090a0607a4078950a8e13140c0f4870926be1764a854709a4ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c10887bb0ada23a41eb885883e307c45278159009107c611181590ade240c512845f066621540c488cb090210bc0f883c51479137628b85ce82b30eec111856f144a1f9c0ac845f172a693c111890308be09d62c3818911a25012131c83f13a503ee07d98e90c95083629f80230c9507c61118a250fce05660038a4f1172391a087d0f108cd015e111890308b600dc111845f0666062428280fd021e15dc574805714a2232c27f8481056e0514992840280af088c2828575021e116c01b845f18ea0624199887d00ae07c405f80c31492000c15a815883e321f402b822308b6117c199810f0a0a15dc5748037031203f463a81f1041a619438383a704720704ada420d806e31d40c48d4b02d6267a0f8c45b006e0ccc22f8189044614142bb80fd09ea09d4131405788b6117c1998223021e14142bb8ae90aea00dc63a818903e2000c06180570b8a1374106405788b600dc22f8c75044614142ba83330312043c2bb8ae903e2000c285870103ea141c24f80568a17116c01b845f18ea088c28283330312043c2bb8ae90bda07c601b806903f207c46a598650d82344a282c903021e116c01b845f18ea0624199850b0aca14143278069056a07e40f88d4b090a292468988d12fee1b0626183a68c9f00dc63a81890c9e05ac0118d4a8c9f00dc0c480fd0db6193c46885c50bdb08342f698648b8b062401b80bf03ea131402b8d4a8a0b00dc63a850514921c04c9985092f06267a285c90308be1714cf992688a0b00dc0c480fd02b20adc11d97f70e0e2cec28482390a16014c0e0848b013508ee4688e090ca1056611d84850e0e2344bfb410f8666116c01b845f031203f463a81691a9602fc52486c102b22dc428485050db61594383861b00465fdc5f882b511a25014087415988b6117c19985770aea000c0ac82b50aca2fc4087c23b04661c1c6c797f711a2043a36dc037357a161428246c188b600dc199845f031231d40b48d4b017e292426184c70b4a344c0018bf102b20ad4b7285650476070427a97f711a2193a329c1130079170636d86d7046116e62f18fc682eb02240ba82cd0fce00e45c6870d070214ba166c2e306a202f20bad3bb06fa2e341c086c11f8d02265c68fc70b8216e40ba8abf2776194c16c80890b820be42dc86c10cd605d45498ab1140e16d41664175a776194c16c80890b8216e436085db000e4adc4a881748d83089c49b821719e218142f145d9a90a14c46168afb1401170638384ad194a2b543ef89110b1e4b84c2c45b9a7760224329866b05f2002c2dc85c10bb21b049dd80890ca619ac3138bd28d8317642e093bb01120be456e45d9a776194c00582f90116001c16c82270346085c32e857b0bb201bc68b82228bb34eec044836e8b834eec329808900160be433585b90b8206cc19c85d900de0dba2e0c00b06a6581c501806f0e7e33cc2e04685842e0d4c4fd466b8e0e4eec01b8b548bb31c1c25682231e06581a2dcc21f0fa62ac2044c0070ca61c1c2f688ab07020e3c2d9858901163f1c32e92a1202e176c95b87db0fbe19ac48882b702ea022417c85d90e7609cc13f969b076e16e46ae8a93215e293a329c6850e0e4a8480b85ed0cd656d42d486030d8220ac0798653173e341a415c5ed202e1c1c950866b2b6a2e7c49b46538d0a1c1c9508653202e17b433595d1096656d42d486030d823df45cf8ab28fa7281c382c35315b91b06003887d2b0e0df41c0888083a31cec3e986c10c6e087c2fb9333126e0744382882b171a411c8fe8b431f8a10c4ae8806d09ad20ae0d18b2d044e085c5c6980f04311c1699985f710f21c14aae88270d2d1c169dd86670d421c1411882b90df662a4252470590f2083c34bc667024a365c5a18f85113d074699989370bee1f6c42289550d2e20f40e8806b00da20ac1188587208e3f142578f27045a675cbe781e90e0a018c0688dfe83a34ccc41e8371171a24dc59685f7094a08c441881e92f9e08b4793804f00a212bc0e8869c90634ccc49b85f7106120f699989370bee557482391fd0006161c7e28203095e3c9c11687a103d2209cbe78230904f57e4c5d8f608f43018cc8d8601048a4e9234bc84512aa4ccc49b8b2d0bee0df42c384af104d12963338adb0df653ac34b41d18cce2344ae484a5131e136461781d1265a0ca419887a106d201a40684831b44e20bed09822c9057199c3e486fb0f85209e793822d088235c2252c00d344e129479348259c5e614419548238f26173c3368e27103d208619f83fe903f1e4c08d85d2903b11643ec4813990a085a408c67109a21252403c5e50bd2014a401c1fb22711ffe10c865d130d1ff608f95128ff7047c04447f78f26046430c85d28fe3185432447ed8bce305a3f5c3390365124624890088fd3589c2d347d5a122085a3e9c7d3044e1cec31b821f266624dc1c4839d088243c23e9c6c10e7618dc10f87d18bee4e8c79347cf842e05ec0d947cd9bba085a13bc303060e073413b469f8dba1a7a3e4c6670df619b4afc81fb15b61a5c3cb848b16ba3334052802b06611f1e29a8524894b129444347c383f649923dfc389073a367a336c66d1be11e6e33584a70d2d1cf67c182228e6b3a2410b47138cce1bec74347099782085a382c0ab118e162a363c7f712451aee161895500de088a31ed01112a918a63d184aa8c4b) (ReplayFast.packedGroup 6 0x7448187eb03d1011e02381830aca01ac07d810d03d215bc22d845f066602da0d8c1ed000502de0c4814b016e087c1bb955d0362114c3b541eda66a19920d8c2b704fe11f42748159a0ce255205bc75b02b1011e0c1856500d603ec086801d03d215bc22c845b08be085c1538047115617ec0c48158808f117c08681830aca007403584590ade07a407d8389042e0a9c02381b11796386c05b41b1808e13b205bc45f021a060c2b2845b003a01ac22c856f03d203ec1c48217054e011c1d682c3045e1cec1998997016e1f642be857f11b606c433f40b7841e23d44848997042e08bc20b89a703da1d6405b8ae9080e0c5a153c3ad043208bc39d80070702087c11d90211b822164173868109362dfa11dc21f000e08bc10e85dd0bbe408442c88e705ce1a0411d867f016e196211dc8e904761dfc3be8d41132d08ee73884e52245087610f800710ad060e035810d08be060c10f856b0ec1060e0248453172903ee035845b08be0ccc0c180370312232c2fd814b197644fcbac80fa8307116c086806b08be0ccc0a5913f04760dda0a5c189043a1d82023c829106620dc41a822712aa2c1402381830be6026a086c06b003a117c22d833306760b4c086814b24e608ee05f803703125f646a5970b02d608ec8c297032eb108ee380864b0c92010c2bb97030ed5052e035845b08be052c0c4821d91a217ec3b2853d0475052e89f845e8137044c3c4814b0136083628f803c821b043422d845f031223442fd81599c12234411d87490a7a014a086c33308be116c03580f3003a0cec1698a3b1472001c0c4810d02b222cc86388831b5a180c2038a270c9214f43b593252e0505668c2975930e6101cb81410d88be007419d845b00d617341698a3b0b0628e493988b30eda664c2e5955d0db655741698a3b08b21cec6e085db21fe000c0fc86eb1c9a161a07bc0371d1a397c27395b5098a0e9a035c45b02b201ac044858280d7137c22d801d021a0cec0ac8467120601ac22f8333031203dc3af875d0af208ea07bc18905a628ec51c9815072a28cc37d8667274a0adc13f94fb30d211f40fa84a717e205a404f80f682b30434481820d211504361fa86bd0702001c1c48565003a07a419c81b300d6116c22f83330312043400182b5043a11f42038158843b1af41fa838105f2159439d9897043d0566441876d0eee0bc40d1410d87ea087c35e838105f2159439d989708be116c00e806b03d20ce40d986bd0aca0e241fa8381043e1eec0c483332e060434845805308ce616429e8e8f19e1043622f8333003a07a419c81b30312116c03586bd0aca0e241fa80070702087c3dd847d054e01a4c0a8159021a008c38693a10b3d043610b810d1b5a32144aa85e90fed04363bb81a30df61db410b8669021a107443f89552ff2051c76a9323098a53ac10e869a821b22145e086030bd204342e947bb8e7613a42feccf312a90fd600e81e9067206cc035845b08be0ccc5da875d07ea1eec46885fd2d560ad40018b1102d25f642bc47bb88be1d7422d833315d11c360618e5e8d7b117c03583a5003a07a419c81b308b60ccc35e46e98f320bc235ec1891196121435e82b5000667ccbe946db8a7a15e2035c01d08b6117c035800b06760ce40d9862111965e542fdc2b704fe5aaa087cc0f034501ae2b2801d08b6117c199810f12060cec459806b14720be4106908b08ce02241ca85831466154eaae899914590836026962c80d71d74035410f8712159400e845b08be0ccc0f48339036606241068bb521160e0410f8467165a48fc087805330b215ccd5e410f8712014415b810f1d210836026801d03d20ce427a81b282b31cec42787850e3203fc4aa841d23be428c5e086030346141410b406b80da01ac4b0914515d1043e203841d08fa4c944aa40578a3a1cba00ec1590446117c00e88b91166293c0148a50803b088c481845f0312015c2c186ef144a1f9c00e8a51180e3a2c2e5401d841a015c2c182230dde00745278b5b0eda1ddc0878a488a17014c08985d28a0b1bec9b8932303ea27b2087c15900ae088c51287e71206116ca4282f10a090076111845f041a0564079801d021d083602b858304461bbc0ac8a250fce240c22d845f0666101c2858189005223445748565090a17ec45982b50419142e1118a4f1172001c20380570b061bbc51287e70a16154ca4246c1900e193e28e85ed8c2a173a2a9c2231206117c0c4815900ae116c199853f1d1613d42b280512e064c9413f87131f79142e111890308be062452788b9080e015c2c186ef02b228943f3845b0666180c60385cb1d16159427a80512e064c9413f8271147a1c4c524839508ce3f3c0b2c6490af2154c0b2873289eb58b49d241f187ba0f7c9d2415980ae160c1118a250fce240c22d845f066605640f88565031213d4203848108fa234415a98651a12141629f84ff8046435a27ac2231206117c0c481f10aca22cc0ac80570b0615bc3748a250fce116c27a88d12d560adc15a8e09041b0834a4244f5844607c42b288b3000e304430182230ade293c3a581f130ca15944598159120603cc512845f21e2119c27a860f0b9633ccadd8a3d0b4e16a468984d309d2395227ac22303e215944598007144a015c2c1856f149e40844a3845b041e117c22a88b301e6220c3bf8bd511e2244c4cb874b0dd2)) (q (ReplayFast.packedGroup 6 0x5260e688e11f71043e3ee803d0b9e059c6cc410d8f260f6c02b90b909d2000c08c8d4e8177107462d406b8f0a147c33a872e808719cc586401d8176010c49b801d00d6116c22f83330312232c6b598ef056a56f205bc94f0111010e05d80b7003a01ac22d845f066621f40218377017f22d405f8701006e062408697d88087010c22d80890039010e0c1810f0bb6010c30180bb016e21f4035845b003a117c1bb80bf042e1814bec87852826174a087c0bb016e087c45782f9030642942b74043817602dc10f88af0716001c00e806b08b6010c05f810e808702ec05b887d00d6116c00e803708be0ccc0c497d91a9605a40b581490bb65f4c324857703060ddc38080432e0622d40294183803a253c22d4149803a01ac22d833308be02ec05b821f115e0e2c00381490e96067407b810e829302ec05b821f115e0be46e040479b5a255200ec04700d6116c22f801d031223440e59a4f19f1051e02b8517255a00f42e78167036104167c1895481f7093cabf84e90b92394200ec0bb0432117c07d814708ce0414035845f017600740c488ab01f6116c1998955030612042429411056e0ad4029895933e60524a6d86210ab249a20c1c0fb003a22ac05d821f08be0e94310814700d63d2c0e8808b0bb611aa0a3c45f0176087c2b580fa803b03ec05d821f08be15ac05d80fb003a117c10c8467020b212c21789d31f961cd40d14101909610bc7e5401d81f602ec22f801d212e0dba00ec0bb028e067410f81e912aa03ec04580070432007411780470746068c36c818303a21d343a7873f108e19a408081050eda1cc411f937e820b25541e282c303ce4dfc612824305120c3420d88f92036265a080c6d90206040408288e911d611240f388df0cbe12dc353418381760f0410f41478176087c0f495af12a903ee05d821f05f200740f4804700d6116c22f85650702051c3b68b2d0eee068c17381830ade03ecaae8159047742e40b240fb8432087c3a58217047603ec2fe42e7875a060e19d8713256d051e1c083890aca02ec00381e9008e01ac00e845b08be051c17386cd075a060c441821f000e1074211842512aa2fa419c433b8b161c4c27543398bb6062411783831046177c47489970b0e151c825864885cf051c1c080bb043e001c0f482e720620e242b285db00d6117c0c480bb043e001c023801d08b60ccc27688811b5a180c4aa83390ad2192219cc603070608bc107845506760ce21c1c5db0bba1e4c7e28f2b103d0cee2ef87b1055e074219cc8dd0f710b9e1c083890aca02ec10f82f9003a07a42b7874b0f62087c3a58007043208bc2b6818310b20f5c47484ed110226bc4414183843e001c8184147870202ec10f82f9000e060c0a38d530add051e2b283890702001c44080bb0aca0e042b481e905f2087c64c895500d6117c0c4804708b6180c324814705a64ada0a3c0bb043e0be40a34183817600740f482f9043e15941c0806b08be0e240038219008e116c19981830d9a1b641d681470346087c64c8955000e0abc18b82e711010c5e0e081f50d890b9e3018605042e34ac4f6418399322554107845510ae07443a5819d055e13b4440860b0c12060a169c2b707ba093cb9942af8cd206240f684e9055e0f74b8142af909e062440382a70a2e4c9404d8052854f213cadb80030c32173a0f6c84f0a3a18cc360418390ae1d3c02d8917055e1ee20a3cb2508cd03ee85c866f0f0a18ec397851d0a3e145c2748003264a051a061c77f18a1015e337878f00ad02ee05d8583003a0cec0618a27016e28e417c818301f60eec22d82d300d6117c199818903da11f415a82a709fe172a153c45b003a0cec16980b705f228e405d8583147622b44cc41ed947622b42a984e88177007419d80c3144e116c0c180fb077601ac22f8333006e1c0405f81892fb203dc0f68d4b28260ed44c6823903ea171405d849f0a0d07b601b80bf2e16352a07bc18901ed030e00e845b06760b4c51d841d016e28e4456818301f60eec023806b08be2d6c653876d1f7e180c0f680bf2aba14142d385a902ca13440618d13056a5ab499a92b720561cca0f6c06b003a0cec22f81890592116c1698a3b083a02dc51c88ad05f2060c0798333145a26642c180372fb2352c058816b062e076c4cf41cb91a25aac43d82b71c11060e00e833b08b60b4c0c180b724e5060e03581832c5e060c25784628307116c00e833b05a628ec4598fc101f60eec023845f056e072c140818308ce093c92e418388b6007419d82d3147628cc1ca80b7147104366a5816b02d2395c0298d6b00865c0a07dc10d0ade116407d801d0676116c1698a3b08be3efc459913f000e391c51c416580465afa086c0fb08b6007419d82d31476043437d8fc0821b03ec00e833b08b60b4c51d804700d61e6c336809f1f821c4c9cc40fb803a0cec023806b08b6117c07d86cd101e20342e6879b0cda1f4404f8a39021a162a07dc0b705f2116c00e833b05a628ec51c88ad00d6117c1998189021a03ec2c180372fb23f1c2b792730e9602fc3d88d4b0ad20e0a07dc45b003a03cc19d80b705f228e41698a3b115a043400384df17d203ea086c2d324f228ea07dc06b08be062402386490ad21ec43a592850ade13d47e2858b00a2027c1268164816f011c035845f031223442fb8587280a3c9a023c04700d7) (q (ReplayFast.packedGroup 6 0x3cc25b816084531e8c25584a10b0d04fe2fb80ad00be035c4228c170452140427f813f07562062282c24b318201c436f96810bae15d43f844ff81ae017c42285f7182e08a402a8809015a13fc68045018c721f9406e44ff801a68440e1824b00e2672c036963b032e13ae62e881880ab17dc02a431d90221344292855d0b4d015617d804900a90a56366831923da0d8403b829514fd0156275831d108a20a402a8ea100be035c82380ad23fa161c0c583a110c64e043248603004613fc276816089ff5ebc7e28ca10f42018c10081a689db03cc18d90111f3a2202275c0551d420ffc02f80d710321b341d68c7b2bd512de25b84ea863b01541678879063a161a275ca7131ba29a225bc4b7151e46f452b44b797826374ac9437b8a3217b202ac055096e46e41ff87dd0fb6017c06b84eb18de09dc431837a89d701548dc84e587fe017c06b83ad103112de02a805f01ae21e411483ad23de0ffc40c449b906a18140304365951e109452142299e6e1b3a02ac05500be035c8dc8587092e08a41d68365167a20643f289ff0b6e29f2114c587208e02b44888fc5274a2ed4b0f84af3422073c187830119c608a4cde87a117250dee05691212c3d015602f80d700aa243c53693af14cd017e1bd845f00bd1266055994488bf21041678f73208d0beec8d96f080bf17dc8dc837b045a117c1fb83f91a0208b41bd845f044e00ec233819d07ce4204167822d208e4c6c17d896d08a60e9c49b823300be08c2233d08107ce1d7425788d71916163a22fc227009224dc24c819d08be202402f8231037e3c4a22fc19d009224dc596845e88974f9c118413f908a0124167836108ce3c4c0df83030306542409f811f0895117e0248937044e411c0568587092e126c4aa840f33d23afc118846708be3c4a24dcc13182d12660248937165a0744bd78b8d046211ae5a2821886f70dec2fb8841208e02b4b78908108b73b8c4b6417398921e340b944499dba54ec183437b86f6116c49b883f0bee4ccc02488c32f4a2484840408f96f632f4047437b918e683c49b845b10820f0c1bd844888b7089c111822d0716109620a90f086470b3c0df8232852b1b34c938610824327e41ac8a668127013c1678ead0b1e128c0658c610126552c0904239859e38d49b58cbd0e020c8a06bd1ef08d617dc17f8295009e0144199842501ae1abc680803b08d60b3c88c93a50076067c22d823903ee4572235c5f7052a013c06b8425059e0ccc75083012de206ac2a186af039a11ac1ac89c913fd11ae4e48a6c852b035c21282cf066642047508303060202b402981c90d5d035e21282cf066608b406b849b03660d54118846708d60ccc212822d01ae126c0d983550462119c14a82cf009e340427284b72a0e13ac9ef8499197a116c14b915c89d7110406b44e58092110225bc5f712f625b224dc5f72a9a3a844bd844992da420206bc0d70156109475084492a99035e1168425059e0ccc0d983550462119c06b846ba102014c056830281af109411681b306aa08c42338e09052a035c05882cf0666317c4b6445b8076067c11e42958d8e06cc1aa82312e560734bd78911015a3c3c84040d7845a109406b829504620d540d9954d01563a8413d90811c12651214ac333084a035c2338e09059e0a540568d00852b651c18140d7884a0b3c06b82950462481421280d7052a08c42338e09107e0b3c199803b08d61a7c22d819f015a5f04193446b884a0a54118808b0432085c1ff857b08d6447415c446b8666109401d82cf27be4e3c15d819f0d6212621ccc1f311e50a56116842506aa06ccaa680ab1d4209ec99740d7833a08b421282cf0666035c10b82950f461f84235823107326ac41aa80c5036511ae2f387a3084a0b3c1999367007611ac1f390810936163c75690290946032c2e7832d03ee140224dc2cf263612ac119851300c511ae21282cf0fc20ccc1818183091e161a14ac425043208b4167833308b602b405581b300760d5411884671c120a5442283e7232e3b4418096f1030641ac09f811e88cf0fdcb744295845a109422d80ab03660d5411880ad059e0ccc14a83012dd2117e0df832792da014a14ac22d084a116c05581b306aa08c449b82cf0666420498d82950466018c19393b7065a068c0ed86d31996089c4208edc864f08c449b82cf019a0c9c194939303b60ae400186d319961bfc1134327864e55a4227423383e608cc5c14295859e128c4b68c6103e608ce196823302d20a54227445b859e0ccca838303089309ec704858a81af24dc11684250b261fe4224860522460ffc06b863c889324dc3fc822d06661e8c2f38449015a02ac0d983550462112c4aa84ab081e43c411396f10a2e4202225c0ad0bce1e8c1f396b50fda21dc0c180530a6e128c8f485ce8893179c2c54425a3de049a19ec33d159e08b2172c7e701e61f6433f82e52a1509d613a8b948837080447943f58b163fbc01e85d30a6647a21d3c83f123d0e963b2833887072bbc4478799260d0ce60298e090b16051443c430d844621f41c4924d12a90c26c5d956685cf288c5c38aaa8513078c7ea8ac315bd09d62ff8274847f127c70041e78a3a173a0e5cfdb07b60ed42eb8792836302b42f586fb1ae612bc253805300c607d42254183b4224cec031416b8fbe19dc33a8d9282cf1e14bcf84ab0611) (ReplayFast.packedGroup 6 0x21140bf82a50346119cc10827082ff211410b8937043206740bf90470912453c0d1417f842e24dc1b8817f304218140d19a9319e2089a0bfc8450bee08a418f88791c4a0d8a0bbc68f02ed00f6af5944d204a16c43f38a2a803300f400485f705aa00647e29047116e161c052809f01521a4c34484af057e4e940d48245191e113c0bf8e02803301541ff801905f50b5601e85f708ce002401e8845054a17dc02a827107d60ffc1b297bb2b0e321434282fa854b199c6da42719e4621142fb8229078621e41528113176900f622f85f700aa411c2c380a9092e00f416a8841160a5bc470283fb04e20f9a16ac3ad08b20b54208d50b180e4aea01ec5f708be161c8149047001201544228091007a1224250886b082211b2250d7bb2b0e0d946428a691f0e2a2a244c4471b6900f62fb845f0b0e002416b88452052411c244803d0c321854001843b09364c7c251809f03fa323a24dc84510f22f7436f445f875a015422c8ebc88b728b43428c5487f3163c814803c863f6a6442085f704520c7cb78434d869a003a1b2d68714590d8e16b836300a215042c78fef1a5e43ca1b1c2d700a609cc1db83119fde162a0e1c3ff1029002600480e58bee04742c540dd832e542a004c31101ca0e242fb80dd0b1618b42c38fc70152127c04f81c30e2e0d8c0048ef107f1070e2fb858b0b0e127c04f80a90c5a014c42083cb160a19dc12687370e622ee4290861315de174caf89488801303942fb80dd0b160c442c3849f013e02a431683630386002422f436380a6211416f931f049601c41d88613163a148c2e740dd8622039402a80dd045a088c49b81e906c64eec33581a330a608c21b1c36501ba067402a81e9045a0c4407285f7208e0f2c04a8955077a0d8a1b2c0dd126e0e741c483f881bb0c4406e8b8d0e2d037618880e500aa00742fb8b8d01ba0d941e585f700aa411c5ef85870152014c24f96f104f6027c6f28c550d9a065c57583aa87976a644208bdf10d64c821b2c311171a015400e8503146103761c485f701ba0ce625b81c281bb015422c8311003a17dc8238bdf263e037440a431180aa0c4411680e5073a24dc00e838904460fe41e5895506ca01542fb83c31c0a1d4c3348fc5106e0ce21b2c1e912aa0ef4161845920b90c4607285f700aa0d942c5858701520c4442096f1160a0f2c70283fb04e20f9c7e286690e6e2ee429085790c261924b5b85d287cf40a467f87368623015400e845b01ca17dc1888ef100aa0d942c3858b07120f9c25792a50e225624301955d0af2626c2d443118bee039402a801d08ce0c421b2c055003a0d9422dca3b14962a1a1b2c5f701ca0d9422d8467107601542fb83c31c0a1d4c3348fc5067321048238339013e0934398876d0e51122681585ce879717dc1e5848888db42ec04f436581ca0e2402a85f708b60d9451d8a87152a1f9c4cc436588ce0d940e14467908a161c45b84af0d1e4c8222dc05507cf0074188c459027f0eb4a8540e586220e2402a85f701ca08b4111839d126e0f9c10b9047027e20d422d83e912aa1c447c0860315de068a1f3c1e90586366c0d940e5862201542fb83e7208e3f1c09f8fef08be0fa4778845929361734072819719365b8222fc0551f8e161c24f862d071200740b0883507ea3bc422dc061245e56221fac845263e0b7c1d2907110f10f9e1888b8d00aa0f9a1f4cfef07ea05141f48d2f125d0fd6b788789009a24ba1f3c459074f3c04a4d86e30c71023e2fb87a30b0e411c7f7808e86230e242fb8055074e0e7449b8311208e04fc2c3883508b63f1425783f510820f0c334875307ce0ce222dc587012a01540ce83f91082116c43c83bb06c5116e726848b1a190fe687882268623015418843e784e21cdc5dc8520874f17dc1f383a70b0e0154823803b044a4e04cde9287257e19242d580230c364ae41fc86cd2bd645cc17843f9803a526c3f393f514550fde62a8a3a87eb5624030955d0c0636121d3c055003a0e9a1f3c05508b20eb4a4d41dd9c4a07721d3c3ff05f50c7e3298113205247a42e942fb979e31b440c42f5811e163a152c5d3011e47a2114c7a30bee4c7c1fa8b4920f6408c01e413f8f4617dc82386131fde174a02ac13f00aa17dc45599d1045220fc8f783a72d4667244bb42298882015209fc0550bee22ac2338c6e81af088c3e7893680bf2aac19b940f150d015602a90810bfe46e402a822900bd028e1d586f7032d017e02a83f907ee34040518055210217fc233813f07f20f9c02f80d708be161c8fe92a50a72062c0b086490c0613b209fc13f00aa08a684085ff07f2230c4bb83a6827f015409f9081108217fc22d41c38452162a09fc055027e0fe41fb8d00827f01541f392a51de242042ff846700be03cc09f95890e2d04fe02a90810bfe411c17a8cbd0b0e1f8443383a08147015484085ff08ce139202ac5f705f601248f78055208d023e01e8e230ba501560568055027e18b4029805f01ae17dc5c685871012127c0e1816134220c04236849b106a01c425091fd2dd249f400181fd048a06a4a30808f10f209e4152831f014616a2250c0d700be01545c685f702c203cc1a28ef12b1101c6422824b318201c42eb449b8bee161c31680530f46184c11485053182173c7d08c591ba90d9624d836514d104fe02a8b8d0bee035c02f813f0452)))) (q (q (ReplayFast.packedGroup 6 0x23442fb845503b209d41778a230fae25c2177c3ab05dd09d64af8193100a488c2c541d983a617dc004913f11a2076418d8a3b1fbe0d4c504814b84ea052c43d431b875a074c177c459052b22cca4241d9875a0bbc0e9c05f074a002489f88d10bee3acc95284550fde0fc4d1387b50e7606ac13e8983052a074c6ed831b12e20764555431b9166327454599791545074e167800906be1ed46de819b02e2074a02fc5f70012234402f858706362e34257841306932ed4793431b80be0c6c22c801d06c617dc2c39047001223441a48189088e1944a028ce309de13ec63c434988b2007482383370c3e4afc5bd8348866f55745778d84863717dc2c38497001244fc8dc87ef344e1f74229806707563c5440c88b306690bee0798a6511660c6a173c5f70012689c2298587068a12c42688d0c80bf0e9400488d105ce017c5c683bd02ee0bec4598a51152a28245598a870af633ba02fc2e7032e017c00e82ef88b25f1202fc009227e0b9c6ed8197074a17dc3f783f1344e1f74951873b066e0ccc78a95ef0602260c0d591a91166327455280f300be27241778cf0866f03cc40c88b3066e205a173c00911a20b9c5c683bd003a0bec4598a3b07e62a1a17dc01d05f505de00487d102ee54aa1dece2b00110b9e1738459003a2054459894915550b9e00488d10bee1fbc1f88dbd0fba4a8c1d58f15103222cc17343b99f063a7a1d2c00911a217dc759913f0f4613c44b090df04fe5ee45ca862930ad0e1e0e890fd044d0d8e0cb97c486930eb4be24339ae3e2cda196cfa12b6a1c0ca844329859e0d8463143258bae1fea18fca2d24ee3212184c34114a10ba611885c119ed0b5652e801f14650afe37c8d2b014a1be4651895c85630cf4a8542a995ba30f450d42a38c2636d423d85a8853b2b74559429b941e13cc4fa4283801e13cc79742718c26169a12fc25f04e21e44011427184be2eeccce425f8cde132c7fa802315dd08ce12f882484531b340cb84cb08e50836337870103f631ca0fec22d06960e1c14f81b3011e08c20eec4cb15de17bc380861f004634ac2d590c105be544c065829d21ee0ee20ecc65716110716c6e8216837b5f3c0f44199841a02920bfc0f3068237ca0b9c20f034d047641b8dd08123199c37d95f91ec20a8c3e1405583b61eaa024c44114da2a945558425148d002602a800911560124d4c8c6b02e617dcaee962307f501260248173107e002445580550bee04742c884ad01220ba2024c009115605fc791805502e617dc02495dd1c0a4e1c1fd417f82e620fc00488ab0332067410c9233042e05fc0d182d90da612ec6998226833306f40b9883f001222ac91980550c2e0d340cb89b7033106f60b9817f907e002445585f700aa1a8c0bf85d483330ffc5b6417fb38e1e5c49f4173888200220b0c09529dd05161588a5c827319a43c68731189205cc83186fb22a225d4720889f014a1ad2077c6fb1abd03b620582a881531a7c32d86dd014a22a426891270b5d027e0058333003a0d2415c8d4c811b147c11f407f8b4e16a426883251a2501c61b68b8280330774582814518d5002602a85f700120064024808d2bba336c4618b8f1c0a014c3b281450282405c7029aa6809f28ac5168a330af64c4200cc0090bee006482391fd0b0e013c56f89b3018a122c00180a5013e07f4647829b00e22e3427a9409038a06a2038c0090032013c06285f70b0e2b7c24580a523fa26cc0019047013e07f41968333191e10ec0f183fd00aa11640388fab06fa02a41794071983a066c22398bc809f006482385f70b0e00248fe830b00aa3fbc943804f171a3f142579381074202943249a170c06008c30d828300e201fc26b95d1031a2d0c43180ed034603fc116893703d225540e882272f9e332c2a8841903d503b600780ed07ee03cc9528fac81db1b3433695ea81bb28ac2db89f080ff199c101882704be0cb419485a5061101c621d8892809f0064823800923fa4a1c02a85f70b0e0254027807124fa257c24f800300fe116400780a90266032c02680dd099617bc33981d919c102a65bd80dc80e301540048019208e47f4943804f012a01c403fc22d03d206740d9895506960b141de94ee80e30eb402a84592a16003e00783592da9013e8238fef0bee161c8fe82d700e201fc9c0848f19fe192402780231a5e04cc438843b21f64d6c33c408f86da04e201fc45915b218e440a40198bee002400c895f06e201545c690470b0e116424f8071007e2554179822d03d2067416283bd011e02a404f803706da34040de8232811f07a404a81b3069653ba01fc0550012006403885f70b0e127c8238b8d12be0dc4076808f0152027c68080ef108200fcb788b050cee093498d868b035103be00c85f706e200245c6805500e20ce4076c55b02c1023e02a883b011e12dc01f819708b618147d6408f9076411c02a8fef0bee1e8c04785d316463c22038c5f70b0e127c2549047171a257c422931f10f205fc1e580a9013e12241fa83a5093601c413e82790aea18542e78649092203bc07685092e0206620bfc587093e12a41f48fef07e9006602a8019126e08b41b880090bee05fc1148955081e085c5e089550f46103c41b9a13110a2cb43bb86030ea60f0c0d181e7094a1a5a114c22d12aa103c10b85f7208e161c8148bc10c5105fe10b89370bee) (ReplayFast.packedGroup 6 0x58e00383ad0bc61cec3d28b5905aa566c13a960480933ad4084403f827e04241738eb501d60eb400f80f3007e098c047804880af418c8a140298f0a015cae491d1100606640148163316d04fe004838505f604fa186ca57227a290a11dc0230b4d01fe004884f07c219bcd4e823b30ba04c4229807f23d217ec029423b909e557433790b904761cc40118337049e640212bc84f1a561a0c16f8023000616a49308257282d0bee00481b7070a0b9c380810910360bec186866f09fa001c5458605007e023c773430d80120e1440d8a6d262a2a9217dc009070a042440d82e70e0202fc4ff82fb0cde13f413142fb81e62a94b918a8b247e2bba173c009070a047216ac7850fee015c7f442bf8fee1b9a14acb4714cd0a4e20a812284f3147c39c426380120e14a85803f0d9a0eb405fc37f116a5f6401b80bf32660304237800283a712cc877416fa4c205ba0dbc00914723ad451840eb801203aa09ac1350cfe14b4134899a832741fc3cf41778666007488d82cc82130024084412580120ccc00e82cd06a6064c16d81fb041a19cc33891d10e16101c5038a0933622d6a08ec3ab2a15038e00482c50d75017e1ea81b7209100a63c2806b014a2c8a00fc61315dd006e004800714da63d455440078012001a00cc2bf1239002600f800911a2006401499d1003608c41138369126e17dc8dc8eb3036625540e98223089a10741a193b303460b9c3ea40298012234400c801b046207a40ce83d305250066004801900520dc413182d88053002400d805f01c600a449b40e390fa017c00c801b042e09e45c6822704323a240718223074a15ec302817701cf06cc1ff8b2881c7006c0d186670df62e3413c820f00120d9c15c82d50d1a2b6c1978c8d024a00ec24580e70b19017e00d80190012017c0718937107e231421a86a90692034a071c05f0012038c22c83f1059e1ed4b748067037e38244b640e3803609e4004805f06ce067407181a30caa006410b83a50af62344b908955023a07a41f882fb059e5ba478b8e991a02086208ec2271066375a02fc01b033a038c0d186550032085c1118279044e017c49b808b0af620e41b481e90586207202fc01b01c6068c13c82270032085c419801b0ede0024468805e81c7006c18d81e90012234407183672e4225541628263126e047422c8019042e09e420b8ddd0749038e00d800904c624dc4688019042e09e41138b2d1066017e1d285f70c0a3acc186401980be0a5400c805f0012038c1c483e10121006602f8009052a038c00c8388852b00241be83a3107e44d20ecc1810866121202fc365003e002489f801b033a11640e8822700be17dc2c38363092e0a54772405f832e006c0d183b9126e2cb40ce800911a217dc823805f03b2300431684b31e4e389443843b98012234441f923287373e044aa402f906e00ba1b4c5bf00110d2686c996701cb410c61997e28037039400d4335abd6542a18fd5c910490b561b386670df664cc3e14289ab923c6a0f3ccbd0fc1021641b8f810dc23d64164841d010904660f385d30232000a0a5c5cf0ba60174abb41318cde04c43f0808389a2020a027c9c10b1d006e00f8009003617dc89f8587092e0cd200dc01b003f002446885f7171a161c3a484af0691006e00f801b03a6116200dc009227e007c00488d10bee0e94027814b03120da41448f4b0ca2155cae485bb00d2006a0a5c3ab03a6385c0a2d6650179013e027801f03a617dc00488d100be05140a5904723fa0d8c0ec927d1dda000a0a5c04f003e017c0a281d3074a189c459814b063e6084342414b916631720a2c5f70012006413a83fe80bf17dc00488d10295007e027800911a2007c3f2880b227e17dcc648aa5148e3acc52d841d33d1007e02f81970012234407985f71d660e6c0a288b3003e0ee400e923b05aa28945b58a0a877322cc2fb91b90e410e6e02f819706ca007470b436586c61f742fb80090ed2689a17dc5f700120fc41b991ef0fde0ffc3ee95ef2865017e027805f0fca11642fb839b237218e202fc27906ca017c00488d101e617dc759839b003a22cc17d801f25510e6e2fb91b905cd017e00488d10bee0e94759805e86cb09e418d801d001223442fb83a51d66017c1b182951c2d0d8e2fb800911a265ea18dc00911a236f2177c8b31a122bec53f89270bb10516459814481ef0dfc07b405f91661c6c3028a8f00be295a14ac6cd19460eb213cd13f0011031e4598efe80bf22cc3b883b8809f002446885f7018e2e340278413274a2ed4b62404f8012031c4b087dd11a20ef45c6805f074a44fc22a827927e632ac0278971152a2acc6838d31150d013e65588b32556013a13cc009018e05dc46883bd171a0e9489f95eb04f228ec5438a0914461f9c5ab427991660a543f38364818f017c004913f11a217dc063904723fa00640e9845903b2257c316927d172a3c9c3b295c9000609e416e847f06660e6a0ecc58708264e0432386510c36062460e887083a7411c2fb8009344e1ed40568453306500668fe90470bee002489f955d2b92000c1018567171600643168b7b1e4e3894099401980125574ae491fd0006080c5c585670bee161c82388d10826006409984d90661031e1d28009227e23442fb8eb3254a03cc0e9845903b2376c17780c71bba2a52177c197052907660e9805f0012)) (q (ReplayFast.packedGroup 6 0x189a2adc2f90552002c2acc2f92a16155e05b8caa85471fdc14380028297178c3c98fc70546052a2a9c5e30f2614de7958dba873f01343ab839e8297178c3c9814a855f67ccbca409b8f260dfc0c482af0eae422c40383df013511b62bd86050162168c23685370966213cada8ed9023e596a073c5e308da14dc1ea828701ce1db4c4580028843183c2108c5a8a9731dc03745439956542a1a7d665069e07a229fc2d905c913561e485df29950a0e00e8283069a1352263c01d059a2e941a643d78986131cae49624852b10249048cb882ff0a5429f817f07ad149e2618e8286db199c5fe8adb06da383c75443f597820c6a1ebcc1b14a90dee30280ba867f199c5a187e10d563dba188c43d226d0a362a9821e82ab037440a4015858a10746d68155051a00520a5c6130295055e3a3815711cd074639d8522836b0d9c40082db04ea38d410b8199928a178a085c5db057d017e00581e9033a087c02f87810459039e33a833e80bf0e0402f4097842e15ec30280e680eb01d42148543099a5892040c311076901ce16b87f70f2607dc0f9800330160dec08d405f88aa002c49b81e9033a087c040821700e60744113805f165a33c41fd87b30c1e102c478891307a60842039c00b0102085c49b81e9033a087c117838506ee1d2c02f81990972155c11881b520920f5c0398223001217742a54073843e06743a58557046206d482483bb109e19bc117838508520b5c35f83b1049e0a4403991050366025c29383f500a6042cc5b40978e9641241eb857b00be239c2ac83eb012e19622acc74b13d1155e10f819d0e96017c1178385227a088c00485dd0bbe152e47480c3990a0fc406144b9909e19bc2f187f7050e12e400141998016087c0ce81e902b224da014c5e3050e5724014852d03310a1e3c2864e83331e148e88803245a06620abc5dd057d020622a800b126e07a40ce821f045e02040e8822700be0ddc5968cf121e21ecc73886030a96055c14389af15de23c410c89130e82084447481b507ae4122040c00b03d2067410f822f070a155c02f83772aba156c274807f046206d482483bb1caa0afc2ac83850bb617742ef88e71bb219640408d2b1b86066a03fd55d0aa2095c01187010b4e1adc03f455b926e07a40ac821e8ab3178c30981df003e40aa2abc00b033a1d2c10f45558af60faa2a9c1d107ed12e612a86650a3e12e22a8c1f90f2210ac12a90c288471e0c47884230795151e0f48cf3043d150e16b99df05ba614229ec3c1043d001e0038c0e85cb001c3e6421d800e0b92004c00904390a3e003828e8a7300243d344d580121352037c00900dd14de00385548a670024387452d8012617212ec00904b9115e004845683ab001c0ea445180121142291c00719a51466004964a8423001c108450980123d9200ac0070029141e00492c88a0b002479d450380122772280c00931411016004840489ff0024c3744fb8012664a278c009325513be004961489db002439344e5801253d21d9c0070765136600496ce89af002439244b7800e5622252c0071ff512860048f0a893f00242e1449b80126192248c00924e5123e0049814878f001c1e3448980121c8a23cc0090b1111be004864c88db001c931438f80120e3a233c0092cf501860038060870b00241c2438180120e021bbc00906ed117e004952c88b70024a224459801252721b7c00906dd0dae004836a888f0024ad14243800e090a21dc00729511096004945685f3002417c44198012504220ac007218d102e003919282ab001c0aa4403800e40c2200c0071bf10ff6003902087f7001c5e54045800e01121fbc00715e10fd60048b8887e7001c38843f1800e386a1f5c0070fb10fa60038b5887cf00243b343d5800e22021e5c007110508de00482368787002455b43bd800e22121dcc009149d087e004821e874b002453a4369801228e21b2c009140d0d8e0048ab08693002455f432f80122a1218dc00915250bee004840285cf002420042e180122aa216ac00710b90afe003885684d3001c42c4263800e217a11dc009144104f60048a62801700241c2801b00162aa486a8aa28233213c2f181df0232147c28b82550279077e2f187850b9d05860b0858c82c74434504400b8012006c1c281630da2002c8a5413f887e53a487a400b8012002c00d8163070a4352005c009027e006c0b186d101e60e1400581df0c3a32ec2d389dd31f9077e00488cb0da22a4cbbf8a85196616d4503818908f235aa005c0090016232c510958f03bd08a600482c50586298c527807d00dd077e00480f307a62adc03e8ad9149e07940ef416380120e140cb85b32a1504fe004801b189904f616f82e081eb001c3a8885904d219fa03ac2d705ba08ea01fc00900e9006e004801b007e22e4554403f801200fc00d83810093002484b838e807f006c45c80090092002c00d88ab070a03d41c785c316da00fc542977f0b6e2a4c503818908c900fe00487010bc202fc01f40f580122adc024800b07a62882024c0090702006a01fc13d1525006e0048ad9007e0e1400d866f0f1a0b9ca8588150d9a0eb4114863900861b0c3738037098a03d200dc00915b200fc005838505ce542c1d685e104c6006a01fc009007e04a455f403f85ce04fc01f804901d60eb415f8a5b02c60b5215fc5e3057d0b560848cf3036d) (q (ReplayFast.packedGroup 6 0x1cc33386fb0d1a2b6c6388c8d3152200c83194eb145661a405885b1256e448c255858e80e71734039813b89f628aa039c00705b647440cc82748053034c00e80250702001c0798125059a44f40398189020e04ec0c980290af618148ef840707aa4744401876d03a655020c9c3ad09f61164cb6413b800e0c2c18690671515034e069838105f204ec19a40d381a600941c082f9038604ee00393bb003504ae37d866703f631c43468adb191a3d5c89c906322624a2c30c84f681ef121c51640d3800e009400d80f707020be40698a8713322a52069c007004a006c0c480f7020e0e0417c812b0276001c00d80d30bb64adc0e8871281a7055433380d282ab0c5c6dd92b70eae1c4a09dc0f32eee290453c837b14a904ae003801b01ee178c0778dba820f1bec333913d03f657e43468adb27ae3d5cc54848b316e000c284841917d5034e6dd8587067607d40e0962b095e0f9a012c381000e0094199801d019e0b340a28a3b221a00642828a26819f001c3768ba503f655748fe95c9104a000c6308b830fbe0ad426892eb0b4e4bbc5f5863f08fd00961c08107004a001c00d82f902fa0552012c10701a6001c00d838105f200949dd812a804b001c00d82f9019e001c00d866705f21bec09d817d2a161bbcaae8025192229540f8825715021cfc92f80072aba13a487f808131a2000a0becaef0996187ccc6413b80360be49dd97771481041e1c0810682575ddc5434107800e006c17c93bb2aba13d40b2833505660dfc37d81f929f5039e9c0864880d306249dd955d09ea07c476684e902ca01341238069076a175c08f95131635039630985e3066e162a00cc6ed0031034e003801b0dda0e0417c80cfa7760cd2039c35305f21a144cc89f8806f1e4c15240319e4a147c6d2402f82ba033a012c2c3005d001e17c803706d20d8c36b800711560e04114808b004a0c6c2bd8073059a002c06983b9080204ec1e1832f0cd200c442397c5095a10dc34e873117721e5423799f301ca16d41b240e583125cfcbca40d3806e01cc11d8369059a001c1c0802506360d8c17c821506ca16d4b7f4073806e009418d836305f201cc00e800b0276034a039c037004a0c6c00383630dae0da417c836700ba06241b28353245100960038381006e0d8c65d847900e60ee401293b30475009601b836300e60074003838100160da40128365192a034e05b832e80e700dc00383810c3a0da4455843525b2229c1b2835300162e7c2d3856325723f1c0399016800f00dc1b1836905f2001c3828364818b0f5c2d34007806e0da417c8007059a0aa2003c03706c60be40698007018a0c6c49380dd93320cba003c03701a60c6c1bf81890016007400388cb193e4f7415b82ae800f0d8c17086d701e60be41a48007290a166460140d3806e0d8c17c8ba5018b007456e4037917200da039c5f9026501761c088ab080a10d40b18c9f27ba120415b895933e601ca012c0250c3a49a429d80b719c500de2ad8333003a017451982cd06a628040c480371566232cd748435193e058c09593dd056e67ccab2807383260bea01bc05d0ab6007451982cd06a628045d282f905de01742ad801d14660b341a98a01174a2a3419980f305f2065c5518073018a00dc4cc8a7e806f2e9454681892fb200dc21688b502fa11b2062c42905ae2e9418584550bc606542f187f707261d2c54695870f660fec07384b70816183c213407380ba2a8c519906714b9017602e8005092228ec1ca8a350ab601cc51680c5028a0624b2a8005092219a451d85e30b720a1c51581a719223a3c4b940c5945a0be44cc80b7145501ce02e800514760e5451a84910dae156c00e833305f2521403981451a1603147668c592b921d140838ff109f22b7a039c4f3016e037202ec6d70ab6007417c82cd06a6017403980d301ca058c54a857b03d6084455541eb8dae19543a5821c82c76ba403740e58202058a069c55b003a01cc16b805d059a0e5406980e53042362454740e58ab60b3402e807301a61ddc64284d881a7156c03a801c80e7156c1a982cd0dae007417c807303d60394069821194122a544938c07150d03962ad801d00e607ac16686d70422034e4658435091a034c86c9967056a0392108ca652b5e2aaa0f5c2cd174a0d4c36b8a09091a44d2039c05d0ab60d4c1a882cd0dae007418580f308aa0be43bb80730516521420a98210f0e182c3428a57124e107c53c88f11226084427181ea8423099c10887b885171ddc1ca86d7061603cc1458415083e1e1c301860b0b4e12cc0f5428b8536297a039c4e110fa0d4c1a8801d061627fc263852880bb156c00e805d059a10a419985e3051601cc01a428b8bc6065690f82a280bb022c2ad8353059a1b5c00e82f900ba29945048195152a301c2b295af0fe5065630981e280bb022c2ad83510dae007418580f305f20e543bb805d0a52159c2b4860f0c1a52142cc86ad0d4e2d6c14581948ad31ddc07983d48acf0b3400e8685151e062449384150c06178c0ef8649050e145c2bc45298eee1b5c079852909e2109420a841f08420fec2cc81eb8d5a1a9c0cac19503d501761a982cd003a184c0f18a0304e20f5c02e81de84cb1d3c3d9826504d1157628f8f5285df15741774565950e19ac504456183120dfcb8184f481f71e4c1ee80fb1caa207a2aec561124e) (ReplayFast.packedGroup 6 0x7a417c801f002a085c2bd805b02c6088c16180310802089a034c3dd1cfd016e00480070346007c00a821703d2087c17c8955078a00c41138d6f1d12025480b82188063001c004856b043d005600388cb002a48cc36686d90fb64a8410c401f800e068c004808b03d20be40ce81970caa007c4aa81630202088c10b82c30aa9007e32a808b058a0b9400ac61d1976169cb138226801300241b8838906fa0054018842905ae0064aae801f004a47f40f8800304060cc404092b70bea17e41238525076a36942eb9512806300241be83710712005400c86670702001c10f80310c6e0f02018d55d23fa000c10195c9316e2bd47fa80a50662032c2d29175066e0acc9cc401580120df41c48007126e07a410f819d0e96004c4aa913d04620eac1104013833a419c10f40098026001c49b8069042e0e040048c8480234adc6dd400980b6002403d93bb1d9a001c10c8013126e01a410b86050af60054333876d165a00940188223010a4adc008807f1b750216427928080ff18ec3c4908b28265d22034c00700b60054009800900f60e0449b8007043e5574034807f03e213a431b8227010a0c2c6788603066e169c2d4939909a23e84d80824b07690216aae84e903e2001c10f82f904460b5c8fe800304060cc408580818b163f1404082512b6901fe4278c7700d204c202dc0150026002403d8381000e24dc89e822300b6085c9dd8c85165a055404b4011802206ca02dc007126e0e0403d8009002a01fc1138cf10c06016c89e955d01e20cdc0f885a909d24e647d086630e2501fe2a880230221016e37d876d165a4dc4239804305e2134c9de802309d2060408a816e802b004c004807b0702001c49b82f905e6255400a82170c0a321405d876d2bf2088a00ac6fb0cce1bb41118dad173a1b82009c00700f6002449b8013165a00543c9822707024eec2f18037044633c430185d30b9e044cba89abd1fde163c25784a7264a014c16f881f049605f41d8401f8f26178c29b80e4802b0e04003893705f20bcc4aa8dad04461bb4638812b0312041a009c07b0972001c0098217001201ec1c0893705f20bcc4aa820f084241441fd805b11da242c47e8015010a088a00ad5f90d1a07ec09593d7316d004e004807b0702001c49b81e905f2164c05382f312aa1bb400a8222801301ec1c08007126e017c1d6801300122cb464283d5245e085a004c013000e0be410f838100be0eac49b807b03d20eb40da8223033a419c4aa874b00fe085c00485df0bba08bc10f80c307fa23a2009c00705f2087c1c0805f075624dc03d81e9075a06d4111819d0d9a02fc0d9906712aa0b0c372829908aa007c25c8217044e2cb420b80b507f60f541f8842311ca23fc00983eb013205e42ca80e081f7179433487550a2e07b415340a78c2619a405380510c661d5c28f851d09d203ea053c84f0c26201c26e850a80f7001c49b81a30eee0ddc1c081e9014e085c03d809b046217040928119044e05d43ff4119800e06cc03d893703461ddc1c0813b043263fcc10859b0446180c21481188277001c0d18377070224dcc1085b8824b001c0d182173042154a04dc007042e01ec1bb893703461ddc1c080b704321b6404d81b33042178c3c9859b0c06174c0898fef1d12163c11384af0276014a04dc1a30db2085c49b8777013634c4113409bb042026a03dc93703461ddc1bb838105f20bcc4aa820f016e36b410c86d909762bb4210905107f601ea053c00706ee068c1c0893705f2033c0f88145046217040bb8125032607940534193800e087c49b838106ee068c06781f1028a05dc092822705f2088c8fe84290326069cb28842903e2162c2c380811fde12bc4ba86bf0fb61a6413983e68327405c7e3927d1fde4adcd828002824b1ddc63b812504464adc1cf817d880e12920bbc007034605142e0823106ee033c0f889370eee0e0417c910d09ea088c0f284a5080e0e7c0534145819e001c1bb893703461ddc1c081e9043e0be403a8223058603c40a58145044e2c9432e8d7b0b7a0faa0a2c1f1024a4adc09dc75705a50496427858b1f8a3fbc16f8789076e66ec12793a481e307c42b084070795033e0038377126e068c3bb838105f20bcc4aa80b71b5a088c1ea83cb174a0d9c30184070b4e318426684a71b0a1632018c84f07be4c9458c908b095e2da2012c84f0549006e37d80310f2612844ae8da505bd001e003802501e20aac0bb80cf004a001c00d82f927760cbc03986ef2efe0c6a067c8b9019d015605a8e1523c612cc02a40dd8c3a2bbc03940cf800e006c17c93bb019e0cd2069c8cb1e9636ec7e299f303fe3f62067c02505f2001c00d93bb00e6232c37499f303865e542fd8712817b5ddc53c407391961874aae85a734da000c5ae96e6804b001c17c8381004a0da40398333003a049416680cf065e266418d4073800e006c039802506360be4003838127760372039c02505f2001c1c0801b02fa00a6bbb832e804b0e0400382f9004a034c0148a3b152a04944cc8a868053034c00e8025070200a45168073000e0be405e93bb090d02f605e86f1027628c40a281891286001c00e83330326289c5e380350c6a09b410093252ce212a42868e008327001c199801d03261d2c1fd8bc105f2322413485dd0425064e2f1895f051218542ba9abc80e7001c0fd913d145a))))) (q (q (q (ReplayFast.packedGroup 6 0x260058005036e10e4004400b8022001c1a6800b000a0e3c17c93bb005100460088015079e0014003834d0016199c9dd80190062212c00986cd0dde319c520869b05860af200cc019000e0d34005800527760044333838f05f202f440a950b007a0ffc0bf86cd01de006e0ed8dbb0f5662a473792b68033001c1a6800b002200541e7800500aa006c0188019299e258c160805a806300c4003834d001600149dd838f150e1bbc9dc405b899e129c6d287c70fe901560188005000e0d3400593bb00220054079805500261b34af586ef0dd2290452a80410812089401d8c4505750156543979b14a100c6003834d001600149dd8011002a19ec350838f05f2004c37782931481006e003834d001600149dd838f003657ac9dc4017908e04e2008c007069a002c00293bb002e199c1c782f900261b34af58d5f2bf22b6c2b194eb102a61a400883fe8013001c0044017800e0d340058005071e0be49dd80172a1657ac3778f610dba2a1a00bc007069a002c00293bb002657acafc8f610eda593200ac007069a002c00280130dde4eec5334013800e0d340044005802a0be40098005002e0e8c10f8007045a068c11182c3011600c410b857b0f0206741c8822f071e100c1fb828f0e7618dc3a6866911d6241402a83eb0cc234b40d581bb02e61a6202ac0150026087c003822d000a0e3c06a87810b420672018c013002a087c0038391071e0be401880550032115a02ac013000a005c00a8223000e08b41d1829512a900c60098005002a087c00380350459006630e8110802f004c0028015003201540188333000e0a7c118822d069606cc00b8847087e0b5c09f832b022e0304a914017802a004c0028007045a00c41a581b30032087c4aa829f046206140ce866b00aa01f43348847071e0fdc06a873b0bb63f146dd8017014a07cc0e08897112a5b440d4872f095e0934ba8971500a500c600a81a300621b6410c85c1016e065a018c03100ab004c00a8007071e01bc1b740318026005410f8007045a0014018854b006b1e040ce40318026022c00a8019042e087c0038391045a00141c782f912aa03b401a81b3058e02cc00a8019042e0b640d1821f000e0e44116822f00260014045838f05f2100c1fb80d5051e1d3401888e911ce12f44cb88d9097e19843534035802a255438a801505f2087c003822d03460064009808b042e00141628185033a0e44117838f08060fdc06a828f0e9a00c42ed88e7097a36ec47b818d1376090a00cc015043e001c1c88013071e0be422b861d173e033442385d11ffe10c200ac013002a0012009c007071e0df400c81a3126e1ddc0098019126e068c3bb8377000e08b40f4837d071e35c44aa8c77051900c6673845d025e23a200cc007071e0be400a84910a6200641418f2f145a02dc2084019802a001c2988008802b001c1c782f9069a0054154401780e236ea00ac007069a002c1c7855880270e741e54009871e0be4a854007800e002400e801700260aac03d8231042a0d3a009c0170012007400389370026085c00c8015069e08c43468c710256200c1ff9a008033001c49b8017001200740f4821f033a00541a78231227a056200ac01306e20e04004801d002e0ccc00382f901b2062400a82f304da18d401a8bc7264a0804b3884a30a1a19c4c5f4015800e004c10b8371070224dc00b8009003a0c2c22a820f227a0d744aa891907f6414421088f08027005c004801d000e004c00c86ed0029004e00389370012007400b833303d25574ae4882505ae004c4aa40178012007400381e905f2068c00b808b35d2089c071865d0a7e002400e801735d210d402a92d90061005e003800906fa005c1a782310136001c0048017069e08c400e807506fa033a00bc37d0702001c49b80550346002400e821f05f2062400b821700b60bccc10826d07764c9407d86371229016e1be809b002f0e04004801d000e0be45d2801680ab001c0d18009003a0ccc1bb843535d2089c02a834f04622e0c02d8219033e00ec7449941042e07dc02ec61d23fa53e202dc009003a001c1bb8055069e08c410f9ae9044e06743a581a30caa065c17c805b05b22c540ed867d13b2125c6d380a480b718740624055800e087c004801d06ee068cd7482270ede232c21a819d0e96065c1998189042a30cc02e8e72802f44341794015869e08c2004c007043e07a4004801513a6212c4aa83c5212e18dc17c8263000e002400a89d31096255402d93bb00e60be40f4821f078a005c176909701c618dc2ed853d05d602542c784a70ef201fa00bc009000e005410f81e913a6212c4aa83c5212e18dc17c82630012022c003801500b64eec03982170af6086410f81e913a6212c4aa83c5212e18dc15582f90bb6177c2ee80d303660ffc163854700aa08c437980331ade02542c784971bd63e3c25a87af002e086a03fc43512b2080c7ec4055a7e60154111405b800e07a40048015212e038c11382ab01160be40ce841707a608c400f82170af6016c03dc43523a1016e17683ea803f274c3ed959100e500560048007043e005416c83a3086a15ac96c801f0063232c30e88a7173e169c2b192b90f3e405c14b91490265007e003821f03d2005416c8009020225541e283a3086a18742b582270f9606741e981610b4e08c42459624802b001c0d180090116) (ReplayFast.packedGroup 6 0x14167835f1e2e1f846d080d587da3402069c005059e35643f040c1800a033c00593bb1d8e02cc1c080c101a6178cc8d80131a0203541d584ea81ab00141b9870103ea08d2069c0051f3e023c40440c180164eec1c080c1000a0b3c03280670a1e12a42b885e50a89033e1c087e300164eec067811c815f00142658aef16f649f476c80230c3e646c68097410a421e4405740cf800a002c38080cf3422646c68084c5047e3b5400883ed056e1cac14040cf800a1c041b9866f00ce3c5c2fa84a90aee25b4008854503ea5c4c02140c587024ee2061c7850cde01442f2814681830eac9dc40bd800a4adc24c8052811f176c291407d877609a2014c0770009002e05e802906c6023c197807d06ca002c36b80c306c61464197831b0b6a022c2bd80c11c2a0ee2060c005011615ecba68c04811f00a403e8365017a0c6c2da800b06c61b5c09e808f071e2062047c3650b6a0d8c36b80f3011e0ee416497c5070a02dcbf8823a811f00141b186f535d2023a05ec02900fa0d941b186d70016030419780bd01870e3c6b240c1805201f41b28363001602f400283a50c3a394c5cf85a73236130c6808051018202dc80b84ad1222018c9c28cb5050a0c84139860081830e142ce40bd86c61b5c0798cbb0c3a0d8c2d384b309dd01f601483630dae002c05e838f00fa0c6c0608597065d0306002807d001602f41c7808101f200fa03ec00b00fa02fe002861d01562e7c56b91b90b4e4e6424585f53422344c258920525c2069c91c407d800a002c30e8029017a0e3c03e8e53000a0204902838506d502f60598026817700140c48375119610d40438c9e8167075c00240a5800a211c3d4409f800a2e7c066858732364e04228409ba372001204cc9f7030a27fa04bc00506c20e62014c8b90051025600288cb004a355c049c0511a0100a63f180290a8502460028027119618745cf8413203269b45d892bf039e0fb4183402981224ee43668028804f001405583750312009c07e92051d9902460cb81a4811f076c28184ec810b0014a0581cd06e6227c0c140818e86001203fcd5b000901f6317800480e3368c002405b87fe5f1201ac3c904c5002e01a800b06c612241a4400b80b61f8c01a84410016254c2ab82a8806b00d41b18381069204f40388f81077101c60058035069201c41c0836300be14e403e9821063501f6002835f001e2d0c28d4071800a00d41b186d70702002c2dc85e3065e46e46b28364803b069c00e40578cd21e1400c40358fc600d402b8ab280bf0014167835f1e2e01546ab405b87021f8c14e405787022b7202ac4af00a219a43aa8d010081013e002851f02cd0106002961f0d3a07340d34017800a12bc2538693002d00f600285e30cd21e147718287040a136c2ae40358016254c018c6cd195600a64ad8004804b00141af82cf009a0fbcb6997af33ed0086002801b2e5614e44888d90803b0014167835f1e2e466c6ab8f4f0bca3f1200dc00506e6073448d80ad2116052200ccd910009005ed0880632a290056002837504c1004e4048004802300140e481bf256e0c9a007c00506c247f416782dd00ce008c00185f50126169c2b984cd2bce060a005c381032e03aa004c5e517bd001e1718005800e00143508009043e07a4116800b003a0a7c1a5823103661184007809f126e005401a400f8012001c0f4800b053e08c400e8005045a0d2c0d9821f12aa003cb008034801f00240f4800700160a7c118801d000a08b41a581b308c2085c35082b903fa0e3c49b8371081e40446b88bc10c061db4596805703bd002e00481e9043e001c116838f07ee0014004800f126e002c333801100264eec10f873b002e18da009c84b0c3a56ecabd4011800a002c0048955000e08b40f4838f0022088c2048f5d04621bec33393bb0026085c17680ef212637cc00d81b28027002c00293bb0012003c49b86e90df600440038b9f2aba01046958003044a00ec2739260802300240078937000e0e3c005854b00221b3407f80050152199c9dd833f03f657e4b0087c900323d5c3c6827d091e1a54962804e80230024005800712aa0e3c00789370022004c1b74019a776199c37d81fb00423d5a009c00b000a4eec004821f000e0e44116838f01da003c49b86a10e2a1e3400b95f90e7608c41568dc91b7e05442a6878a8023001400380a90cb61b74aae87dd03c63d84119400f800e0024009838f0022003c07f800500160054366833e8023002c33d800910fa001c11681e9043e0014350838f05f2088c1ce8122801f0be40038009002621f40058015001e0dc41c7801105e50056004887d06e2001433386fb17fa1db400a895505ae07ec56d8e0f066202c41b68217277600dc1ff9122802b001c004882e802721f40038009045a07a410f80050d420e3c17c801900260e2c111839d197202c4012800516f60eb2009c009000e0e3c00c80ff000a00a40098231002a0a944aa4029800a0eac3e083ac803321f40048007045a07a410f80050d420e3c17c80190716088c02f80258cf60a4a00cc0090016004c118800f002a00444aa40158012001c0de822c80270014333800710fa08dcafc8f610122654c0b698b680230094002400f8012087c0038b2d01b5002e004821f000e08b401a81e880130014003838f05f2002c004801d1e5e003c047846101ed)) (q (ReplayFast.packedGroup 6 0x19c02889830211007e006801f00b70e1403b800b032e053c063813900b654d432a88b9016202ec0058139190e278205dc00d0116002c0798347059215544fd40b1800a0034465861d2032646c0678bb080f718745d84077800a00340058333059e01ec78b806700ee1edc0204077800a0b3c033805100160ccc78b800d00ee3014058807b011602ec097836506c60c6c2da857b210a340428c412f800a02ec00682cf00ee002c1998f1711720014167807b032e019c0288d01021102ee006800f011501de05d800d800a002c00680770d5e03e6567954d1d42141c04d4077800a002c00680f9024e0ccc03b812b839a5cac3db97af08ce227c056803b00c634a41734077800a002c00680f9024e0e041c2812525864edc03b99d71afa0eb40658ebc824b049427f83590a0103e6002800b001a051c0988da3015604ac07c920523724e641d687dd3422163474b871d22ae125c8fc86570b5904ae005800d028e04ac1c0812e82ab0014aa68ea10a0e161a042c6d727150036002800d00160ccc0428f15059e3c5c0aa8d5700a24e920aac005001a002c0428f1502661f8c01c80b307020ccc1d58149026a106ca7f80631d7a054600282cf1e2e004c68085f507da51bc2628ed70c82190cbfa4135aaba04d20a4c13330e20d6c4c54085801a002c19980851d9a03966648004810b001404084711d9e0fb405e4065ad66370426a85dd11d100360028065010a0e04005833304de053c1c295350dc6003475e8083800a053c07292b70bea0fb4af7808308d10036002800b00ca053c09c808504de54d43a591a9070a0e0419980051b8209a42ed83bb00265c1c006818280cb001404292c308660194167880506520e0400583332aba053c78b806701e20e6494580510bea56d468088212abe0eb40d589e109ad016e02d800a810b05240058333029e04ec05b803b000a073448d80ad274a014415b83ed2d82019c234808503423f14baf84e50c8a5c0a0a7c9a50009052600281492f5e4d941f780b700810526002800b028e0b3c1998f1700ce01442fa8d01033e00ec364896c828f2f640024145800a02ac027c005005a19bc06180670d2217a4027413d800a00b404680c308d104ee24d83470a010106002972b122212bc229804082730ee41a38364826b0014167831e826708ec1ad836482630e941a083b8825f00140058127159e01e456b9a110916169c30183f282570c2453b412582be29da089c3a506ae08ea03cc0790009044600285e30026161c2c584a9291904263f18ebc818f28041a38a488167288c1ad8a0880b727d41a38a3c80b30164002400b81e6002c02d813d018e0424045811106360e3c22a82ab01660cbc2d88113018a0ee41648123047604941b280b50066037c070812d0252042e7a4814f021504a62bd854e824b02cc19785b1002a044a091c00506e6318a062c2ab00f60312059c0b306ca16d49dd8113870a127cbe241118016042406380dd071d04261c080c780b6031c18d8109065e16c461340c7818e044402d800b02120cbc37781131031018600285eb005a0182089c0050cce03242998b9f2aba18740b284f5094e344c0c381cf048a4902088c05b00160d24084832f018e0444223811307ea0d240028667065e1bbc07983bd21e20fa430183c30eda359440c83652aba14cc05581652732169c2578757049257ca089c6ef0226165c18d4113869203cc87881130785044600280c700b60424197800b065208ec0028c471ab60322077c005059e03bc1f0819a819700141b081fb276e1184375803b0646032a084c00b2776031e084805b82220bf402d4061800a0ca42f58d731b46123c2a084a70076014cd0881b104fe09da02dc05b00c21f8c0058335000a368c063411db236001208cc5e90b1504561dd826282271e14002971904e10446002805b00c21f8c00586fd2bd6005406497c4821f4664002410b91da24040bc40c5800a232c0624107800a12bc9b284a7342202b40318053038e5264180847708ea3d7a07ec00527de118a060c0050f0a12ac28f953a80b7018402d83ad018103161af84350dea1d8c73d405b80c20eb406287e301fa009c02d40fd80c20314039800a806b177c01a40c580c20eb406240fb8cae04d207bc0052f92161c0c885f5063903c6002802d059e019416e80670f1e01442888733211e0964aa6809681df0014337835f02e2313c5d0882501961e3c9b8404980920e02072c00532360044aae83732372161c01d938121fe000c0fc93f0809f0014d08851f009e0fbc087406180164eec03040c185fa4ee2030c0c105fa1f8c08e800500c20394077406180c217840054061800a0304072806101ee0bf43f180fc80c30394060871701e2030407282fd00162bbc301806081e3001406082fd0fc603c407d80fd81f2047207dc0c101ca03de17e87e3074d03c6005866f01820bf43f184cb0a5e31e2077c0c105fa1f8c07c83a681db00141b0820c81cb030417e87e3001601dc08e40e38e9618e203bc00506c21c0411c955f00ee141c17f40d9800a1e1444540c180164eec45c87e3023a001400580c10556260c067c05100cd031e0648bd28183001406083810fc6002c9dd802d0239030606780b30702002c9dd8ec7018214e406c80e302520e043f18c5d018d038e002805903ce036e047858a81b3) (q (ReplayFast.packedGroup 6 0x2160408385001a0212047c131024205fc0b0820d08522f1c1888c41076a072c3fe4081800e0e14006808f012e0e9c0478385001a002c09880c703a205dc0404097801a002c09880bb0312060c04b843d2516018c0d2814702560042047c007070a0034005808f293604c409080c7048e019c0ef814700c6128c26884950a6a0942047c0070016002609880bb243e0c44aae8002800b038c1c2800d000a1c840058ec7000e023c0594005800e038c0028385001a002c00483a7005704c412380670bca0942004c793017602cc6da81df0bca0602002c00b0f260034015823904e2034c5bd80090ce2060400240eb84ae002a071c00b026234e400340db805a0432059c793003208e411f867102360bd2042c6af2a1500ae098879304e2079c11c8671023609ca003c02b071e001c042800b1096022c098812103e210bc1158c41029e02b414886d5064900ae0428007001a002c015806f1e2a4ee2058c84b026209b2034c84b02621f842c58675049d00ae0038085001a0e14015800b109604c409081f1085e3954034824b0f3a17d41284085800e0e049dc800d029202ca015c6af0c55006e427842b04aa08aa003c075071e021403a8385001a002c003806f2935001e0428075000e0e14006800b074e212c09880bb0036006421f813f0cea0cac08b802b2a45021603a8007001a110428084f10b6a2782040cd011d7901d60058027826201d2003c0070016009c0408085071e0034005806f070a526a042c00b0262212c3f08675071e093c06d40818262212c3f0808b0242031c123817703e205ac33c94e7023d009e0058131004e110403ac0c7041e05dc0084027870a003401381252a15009e006800b00ea04ec07540079172003400380e30849001e3a58aa31d8e0e14006800b004e001c09d8c1530bd001e005884f001a04c400387e10cea093c9cc8b9f00ef3e840e44027909e04c405d801b1b6a082c33a816b0656093c0a1400d801604c4013800d093e021437880b10475003600680770015007e7da8c14801b0e14013800d071e007c089950a804f009c005813104220eac04095ea804f009c3f1800d071e002c09882110561027642581310cde1e3431d8260810b065c655809d010902c6058824884e71e4c0e4880707f109c609887930fc10016196800483cf079c002426f865200120e5c1cb0009028e0518004821b04340024187830e0012136c449000905ae0b5800484cf5ebc00242638a3600120d8c1b10009028613b8004800f001c050419183220012102c2050009098675c800484b3308c002425790d20012128c96d0009027604e8004849f54ec002424d9d260012125c86f000909266318004848f2f34002424593ce0012121d3ef000908fe65e800484735f2400242359aae0012119ce97000908ae7ed800484531c7c00242258f6e0012110c6f500090876b718004843714ac002421588d20012108d2050009083e6148004841b68ac00242038c460012100c983000907fe488800483fb3a8400241f98f5a00120fbcb2b000907ce364800483e32e9c00241edb50a00120f5cecb0009018e031800483d3553400241e3b42200120efcda10009021e043800483af0ebc002402d805a00120e9c5eb00090326064800480cf019c00241d1b30600120dcc0070371073eb958004839b4b8400241c98e0600120e3c3a90009070ec0980048383443c00241bf800e0f620ded6c1000906eeb5a8004836f5a3400241b5a3c200120d4d5ff00090696aaf8004834354540024199a03a00120cac30f0009064e9ac8004831b4e4c0024189a76e00120c1d2c3000906068ce800482ff2bfc002417da33e00120bcd19b000905de78b800482eb3b8c0024173934200120b8cdfd000905be6cb800482db353c00241679ae600120b2cc05000905861af8004815b02b400240ab815600120afc2f7000905661678004829f0c1c0024147860600120a0c305000904c61688004825f0f8c002412b87ca0012090c3db000904561f680048213073c00240f9838e0012079c1c9000903560e68004819f06fc00240c786e6001205dc361000902c61bc800481330dd4002407b800a0b4442786690412604c75c4077800a02ac56b84f5095e56fa02dc0050bc646e2013c00501565534750827b2731007e002800b05a2481200dc005037e08aa006c0052bfe002e002800b0666006c00f86af024e04ac00640258c4a0012006c01b071e009400683ad08490096005801b003e009c00681210b6e02644fa400d800a002c00d801f024e1abc1998027070a003401283991012176c1e34027803e006c00583a506b20d92012c005059e3be46668b832726124c195401f800a002c00d80f9000a368c002801f0016006c07c401f800a02ac902801f2732162c2c687dd3422455c74b401f800a051c005801b02623b1c1c280ab2732162c74b85db0229006e002800d00160ccc00d801f1e2a10d401388cb010e009423f83ed2749009e002800d0036002c00f8f15086a04cc19980270632232c043848508fe22e40a083ed13c201ec1ff4027800a003400d800b003e3c5421a83331196021c242847f0282035200fc005001a075c013401b800a01dc006800b003e09bc6d1801b018e04e404486d70fc622e40488ebc803f001403b800d0016016c0a781392a6a22e4371801f0556) (ReplayFast.packedGroup 6 0x10d4110800f0432232c00181a702f2081c15088a70c3a1cd2001c8cb02c210d404381d902ca056416e8d69039e2e0c001855f2b6a158c7a9400f80160254006c0010346006c11381970042003c0068230801f0004a328222801b002c46580c7001a04c4425812127fe5faa006c0010042002c045800f042e15ec16c83850346006c113865d00190086000800b001e0b640cb801b0442076c1e6400f8002065c0d1801b044e002c00782310042232c30e84130b4e2ec4259811500460e8ca1682228047232c0b08435010e11fa010c001001e08c40cb81a30036089c3b7865d004242a411140218016059406681b727f9003e005808b018e008446581010c3a1cb4919800f082600443ee9a6d25820502010c00b20322f84033401b801615ac002400b8002068c49b838106ee006c10c86d90016088c0108227004605c47b382308047000411195a112a9008600083770036068c0058021034e080c04240218002088c49b838102e20e6a005c0010016068c49b87770702204c000837702c2006c005805f0042069c0bc82630a7200fc042402182e2008200ec16102b205dc0f5400b8002068c00d82190db224dc0118227007a08c400580010046089c00d821903461cd400083770036007401ec0010046089c49b838106ee05c44aa873d04ce045404240238002006c1bb803d0002008c1bb80a70002068c49b87770702011a011c00100ae0dda00dc001034624dc1bb80930446006c11380890165006e00080cf034624dc3bb8381102600040d183770cd2034c1188093044624dc3bb838106fa02ac00d8023013206cc1a18001046207942e090a90d5a12ccb4186a4813304843348099048a087410d85150a4d034e00080c7038d024e000837702c205640bb80930469017e000805f06ed033e00085b906ed02ce11885c11ecd011e0008047044502ae000839b0445028e1d989548143471400240378002001401b8954804f00041ce8389088224dc050811b004d0286002818123be180c086881e813b03dc06798c70fc1023e0028001000e089c0ce838503aa03ec12e40558f2603641388239016608fc33885e50bd2046c0e48052808331040478580806f13040ce4031842e0bb42aa40298156084404d93990fba078c2c691570465003622683ea80173d9c1114007800208ba002c21f00030004002849f0de200a411d4005800e002c0008005277657aa005c00507560002002c02900020eb400280a3000e002c3f1800d013a0e0c1c783a6800b1f8c003800d00160e0400280c902e209bc78040298016035400381d302ce15040cc800d277600ec0d8400580020eb41c087e3001a001401483a7000e0004366800b099631e43ed81dc805300041d680070d9a002c05d8029037604ac6804005800200141d640278f2604c4b65816d17ae174a003c00700620002003c19700010016005813103a2031c0bb8d0080030004002800b0262533c003401f8262533a003c00b0002212c002800d0262001c00f806f0fc2009c0ff80a0804f0014005812f0109001e00383630016000400281710476009c1e1806f0a06197485483b8800f002c000801f00de1f8c01b800d000d007e01b8001000a003400581310cd2010400f80a1015a015402981090161007e4258131087e007a020c1810256015201bc005001605c4000884b085e08ac14881f10242022c46586d5090604dc2eb811f00c606d495b915500a5009e2178121109604c4334801f9caa0982000c027001a007c09c8005000203241c08818803f009c0028001001a03241378133003e110440c401f80020014075800b01f200da000c027069200341b2836300820e941ac8001003e0ee2000c041046e009c0068365074a1104002800b01a6044c08b80e3001a002c098808500a204bc084814f03fe00040d383a10a1100060988085025e04240a781ff23fa00fc028927d0a4a57042938000822f02ec0dd80848227034c0068027000a002c2dc814b08b5034e069800481c74be418d4041804e001400581710692010422f800b02e2082407e80850386005c101404181c60012013c38127720ccc002800d001604c4013804104923c5435780eb01f101069dc8333000a003400581130d5e049c06a8225039e05f4056804082274ee4002800d001605c40718f14804f00140138333000a003400586af01aa05f425785e50b0d009e0058333001a04c40908171028e3c540ff802681f304c4091812102c210a40bf8229041a00fc5e38e2f01f23554ada825b08fa0ed40ad811e821b1e4c2f285130b9d038e005816102fe00fc9d240d398ee002a042c11d274900fe028810902f9009e3c98db4804b04740fb802502124e92002c00505c200341b28027074a0d641c640278016009c01f80759096274a01fc005001a0e141c0807501a5009e0058005001a0d8c0138163020204e4042831a804f002c1c08027007d034e11d81331879021600282e1001a5e041b2403f800a0034099803e800f0e3ca4d4005801602144258007000a22ac17e842f04a5033e0f3858a813b048409880c703be358204bc84b011604c4337809d0f1a09842968f1903f2110c2eb408587020012040c66f0262033c0fa96de800b0e140068081000a0214390800d001604840b0820d08522f1c6208580800b02040028385001a002c042808f0e41)))) (q (q (ReplayFast.packedGroup 6 0x10a4090913d0352010410640218006015400ec017003a008429c816f00050076002800112aa06740078021003a000400d893707020712010c021002e000c0008005003209bc1188937165a4eec10c86f300463724116402382b205840bb823500a20212010c005000206744aa800f002e0004003800500360e1449b8b2d0702007410b8371022208641d683fb0e8243c4109882c803b000c0b081348037005c00082268033005c00280010c6d005e00182570002001400c823112aa007411680172346088a00bc0010006001400b801b00461e344238f3302b2255400e822d077e0064118866f00fe09840d980d11bfe101c01040238006000400280190462007411682ad002e211c4aa80490152088c19e8f1c803b00142b58017800a00044aa80190462005c111801d234608b200ec001126e005c111801d0002000c00d93bb002a06cc064817b042e021408780510212090c3ab87dd03421614083401d8bc603042c54017800a00044aa8017126e08b420783bf003208c400d807f004206ca00bc01900463b3400181610036039400e81350836005c07e402380064eec00dc0030046025c001800500022554011801b0339008e0018257000a00044aa819d001e000c0008025126e0124011821707f6000410b893717820004002800712aa24dc0ce874b070a01944d140238002001400180190046066c0ce874b07560e1402480ef0ef607b4aae8191057e176c2c3849727021a0487f81ab0939009600180010046255449b80d90712113400180010032066c3c28025042e0364111841d0462016cbc681b2804b000c00c81ed1645008e002800112aa067400780030002008c4aa893700920094111841d0e12000c00c805915de2dec0e0861f00720d1410092bf039a02ba012c0030032056412f816102ee009420d803902e60544031402583d207f413d80bc8047000c3c2808d03c62c8a00cc0030cde0064423878d00461bec0b381af0086122c10240238006006404b800112aa00140008003033a006400dd097001d00660008003003600640e9908b02ce09bc37d8071094e03240f180d712ba1a0c35980e90e32054a00dc0190006074c84580ad023100660018257000600044aa801b070a24dc00c80490046088c20e80a1045a031c01280830e11009600080030e02006c49b80490cde2f0427e82168047000c0ac80ed0312060c0fd80bb02d224e4c5b802333ae113c06594eb02aa4a32011c00301da03bc078401b8002000c002801b126e012402a80db07120e74d1780030036036c02a80810f0a19bc2f180270546095413c401b803600140008955033a003c00180c7028a00b4027803b018602b4033821500a6057c03582b7037a1ae411e401b800603b400d80230102000c3c2808d00c6046c01381c9100d008e0028001003608b4006819c8037000c25c813d00050066002800300021cec3a581d30339002e35080038002006400180230462022418a80010036068c00182270032008c118808904321b6400583a30c3a1fa2011c001044e002c2f882228007000400580030046063c03d80188047000400c866900e206cc01182190036009410b80070002068c001822d001626fc1114025810a013405240238e0e4a8200dc0010006002c1d1838f034624dc1ce877707950066000801b00320c5426f8001000a001c0ce874b000608b400581a3071e006c113876f032e0e141d18549008a39c200cc005000206743a58003045a002c0d1838f0036089c3b78e3304620ddc00c884b02620ce403c861d173e4b047d081c92731006e00080190262068c0ce8655032e0e1400582230006006c10b8023046200940d58195030204bc09585f51a02026c10c98ff036500964e8800480470004003801b042e068c0058223000608b401481b3004626fc10c4023800200641bb884b026204746808011025e09b200dc00106ee00644258131001601a476e8175173e4adc1278d1300ed00660008005033a000c006822c80170014000801b0432068c01e8637044e1dbc39a80050002002c03f80230346006c10c86d9000608b45cf809f010a47f408e847b0bea04240c580191b92119411888910176064c5c18024807b008c00588470cd20062011c0050002068c49b8777000608b41c7802312aa00f431b82e90002002c011811712a900f663b800a804700040d189370eee0df4001882e80430004116838f3445006e000801b00160564001822d071e068c11282310b820ab43188386803700040d189370eee002c001822d071e02dc118910700020014256863704860802005c0050002000c1c781a3070a06741bb81970e96195400d82190016085c74482270cfe06ac010895500fa02c2010c0050002000c007400b800a00040018197034606741bb801b001608c43a5822d0c3a4ba405f895503660efc6e483552ee21db43b784071152211c113400b80020ddc00580bb0036067c10c81a3033a065c0ac8003042200ec0f982bb03b6017416c8bff042d006e0008003033a0ddc1c7801b12aa01bc21f8001000a06743a5838504d20afc1dd85db1caa004a00dc001000a003e0c2822c801b06144aa400b888a0632001c0010346002c00d8227001a000c00780010432024439a400f8002088c113876f0cba022411885c12151000e000800d0036089c00581a302c2) (q (ReplayFast.packedGroup 5 0x17742ef87750ee615ec4738013804623c2008c0030012003c0398005000200640088db3045900460018009001e00342ed809b00e618745cf809f1f8a161c126802f01cd003e00193bb001b005c002838503aa002400b8001003a0044007806f05da085c2bd8417070a0fac0048017003a000400d80050bba177c007806f0446004c20b83ad033a0e14165800d01ea06e467a400f802e000400e84170022085c2bd8385014600240028003000225540ce80c5001d004e00080170006002401083ab01fe274c11680370262004c95b85f501e6066411f8d608027000c000802101fe08e4009400d80020064012822d001a38cc0ce4025801201d40014021800a00641c282bf0bb60082008c001003a005c0018009004e01cc30e8b9f030e08b42d3809d005622345ae815d08c9003600b80090002000c3b68025045a003436683ab075a010c01b81311ac208fc009811d0bea00440cc400d802e00240028001004a08b43b6819d005200ac176806f001900a600d8005002e0024000801d000e1db4012822d005200ac10b87750ee606741c281851b5210ec4aa85df0bba0eec1e8813100de239c11188f10c0e02e400080050036007410b819d19ea06ac12c83ff1a7500ae00280010012000c0ce85c7001900a60008017000e001400e801b0012000c012822d0eea1dcc3b6819d070a06146d4843b12aa176c2ef83bb07a204c4037801302ae19cc478814d0d0e01b42648caf0d9648540ca40278012178400140258002001400d8009000606746d485db13a603fc01040238c0e2ca2010c0170002006420b819d070a241a00ec08b0013005c000801b001224dc59683810f7e005c00d8001000600740048389126e2cb4010801500460e04c6e8d9f19e2085c2038603010a169c2d484d11f42075cd804023802e000c00081b3003a4eec0308231001224dc010822312aa14e4025810f042d007600b80010036002449b8b2d07021efc22a8023075a000400d8017000e001400e819d070a008449b8b2d070236a421d85df0bba09940df4023800a000c000801b003a25540048937004206a40ce83811b52176c1a281c48043000c0118793004204c44ae40238002006c0048223126e0e0408240218002005c00d8009126e2cb41c087bf0002006400b801d12aa0e0401583ab011d0076000801b0012088c49b83811f05002600b80030002006400e822d001209bc1188937165a0e049dd846a803b005c0018021001203e400e4009802e000c0008005004608b40128183080e007449b8b2d00120dc4c394025802e000400d819d126e2cb41c0844a801300240014023803a00840018161178e) (ReplayFast.packedGroup 4 0xd0c01a8022802f005c00680010022007420b8031003f000c00480dd00150046008800d0002113200dc01100022552008c01110960022009c00d0002088a008c0030016274c004400f801600241558002801b002c00180c50011001e00388bd0009002e1c780078012000c006800b003e001a005c017000600040078219001a1bcc0308230800f005c0018001003600144aa800f001a004410b801300c208c4013822d055a00a4a39801b000a00641df87730eea23d44cb890900160b5400e8005000e255a005c0050006005c00d80190002002c007800d00c208c415683bf043209044c4822300fe09ac0d981ad06aa00cc0f78cfa8053001400e83bf020610341cb4027802e00240008003001e003403082310f8a1ef410c8455018a005411181b3019202d40198343004a008606f80e1025a042a009c01b000a2c9400e8017003200140048003000200840078955001a177c2ee8061046237241168015018a06cc064844d000600640048001000a001c00882171b9208b406282ed044602d401283431e0e239c00981e106250096094801c802700742bd801280430004002801b12aa0044012822d00422c92012c01923e20012010c00900060004002800d042e255400a80c5036603241118f070041008e08580e08043006c0028007003a))) (q (ReplayFast.packedGroup 2 0x7c0008216801f003c0008218801b003400082308017001400a800a801f000c9dd8004801b0014007800b0246000a002c385000900263de8004800f0044003802100250016007800b001a00240008003000a006c00e80190022001c0098017277608640488217002a0ffc17681b3016a009409182310066) (q (ReplayFast.packedGroup 1 0x1a007c0050012000c0128010801b00040068033001d002e000800d0686004a002c001002202d400940038016000c06480048003002c00081b28023) (ReplayFast.packedGroup 0 0x680090016000400780050006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479041 : (runProg 6 (evenMask 217) (s2479041,get4 s2479041 0) p2479041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h105 h106 h108 h112 h120 h122 h123 h181
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2479041 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3015 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z939,Z4026,Z939,Z939⟩,Z1531,(R u106 Z2374 106)⟩,⟨⟨Z368,(R Z3232 u191 191),Z368,Z368⟩,⟨Z1105,Z4108,Z1105,Z1105⟩,Z1636,(R Z2564 u178 178)⟩,⟨⟨Z590,Z3472,Z590,Z590⟩,(R Z1317 u122 122),Z1844,Z2683⟩,⟨⟨(R u112 Z775 112),Z3948,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1419,(R u57 Z2081 57),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z4046,Z980,Z980⟩,Z1550,(R u112 Z2416 112)⟩,⟨⟨Z453,(R Z3258 u123 123),Z453,Z453⟩,⟨(R u71 Z1155 71),Z4139,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1722,Z2594⟩,⟨⟨(R Z630 u69 69),Z3689,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1356,(R Z1900 u69 69),Z2733⟩,⟨⟨(R u65 Z832 65),Z3968,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1459,(R Z2195 u171 171),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z3136 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,Z4065,Z1013,Z1013⟩,Z1575,(R u112 Z2475 112)⟩,⟨⟨Z506,Z3291,Z506,Z506⟩,Z1216,Z1773,Z2639⟩,⟨⟨(R u70 Z673 70),Z3906,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1382,(R u70 Z1950 70),(R u56 Z2756 56)⟩,⟨⟨Z875,Z3986,Z875,Z875⟩,Z1486,(R Z2299 u173 173),(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3184 u190 190),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z4087,Z1057,Z1057⟩,Z1616,(R u57 Z2503 57)⟩,⟨⟨(R Z552 u140 140),Z3325,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1263,Z1800,Z2657⟩,⟨⟨(R u71 Z721 71),Z3928,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,(R u71 Z2002 71),(R Z2800 u120 120)⟩,⟨⟨Z903,Z4006,Z903,Z903⟩,Z1511,(R (R Z2351 u42 42) u48 48),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3059,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,Z4031,Z948,Z948⟩,Z1535,Z2396⟩,⟨⟨(R u65 Z399 65),(R Z3236 u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4123,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1640,Z2570⟩,⟨⟨Z607,Z3501,Z607,Z607⟩,(R Z1321 u122 122),(R Z1850 u108 108),Z2693⟩,⟨⟨(R u112 Z784 112),Z3952,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1423,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3105,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4050,Z986,Z986⟩,Z1561,Z2421⟩,⟨⟨(R u106 Z460 106),(R Z3263 u123 123),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u56 Z1172 56),Z4151,(R u56 Z1172 56),(R u56 Z1172 56)⟩,(R u106 Z1730 106),(R Z2616 u179 179)⟩,⟨⟨(R u6 Z641 6),Z3756,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1370 u123 123),(R u6 Z1918 6),Z2739⟩,⟨⟨Z840,Z3974,Z840,Z840⟩,Z1466,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z3143 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z4071,Z1034,Z1034⟩,Z1581,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z513,Z3297,Z513,Z513⟩,(R u57 Z1229 57),Z1778,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3910,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1386,(R u7 Z1965 7),Z2762⟩,⟨⟨Z882,Z3990,Z882,Z882⟩,Z1491,Z2311,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3192,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4092,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1623,(R u121 Z2519 121)⟩,⟨⟨Z556,Z3373,Z556,Z556⟩,(R Z1291 u154 154),(R Z1823 u164 164),Z2661⟩,⟨⟨(R u71 Z729 71),Z3934,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1407,Z2011,Z2804⟩,⟨⟨Z916,Z4012,Z916,Z916⟩,Z1516,(R u112 Z2359 112),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3073 u188 188),Z35,Z35⟩,⟨Z952,Z4035,Z952,Z952⟩,Z1539,(R Z2404 u48 48)⟩,⟨⟨(R u65 Z411 65),Z3241,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),Z4129,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1679 65),Z2580⟩,⟨⟨Z613,Z3524,Z613,Z613⟩,(R Z1345 u155 155),Z1881,(R Z2698 u120 120)⟩,⟨⟨(R u1 Z804 1),Z3956,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1427,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2845⟩⟩,⟨⟨⟨Z141,(R u57 Z3112 57),Z141,Z141⟩,⟨Z995,Z4056,Z995,Z995⟩,Z1565,Z2427⟩,⟨⟨Z474,Z3268,Z474,Z474⟩,⟨Z1190,Z4156,Z1190,Z1190⟩,Z1742,Z2621⟩,⟨⟨(R u6 Z650 6),Z3854,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1374 u123 123),(R u70 Z1935 70),Z2748⟩,⟨⟨Z854,Z3978,Z854,Z854⟩,Z1476,Z2231,(R (R u56 Z2880 56) u184 184)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3150 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4076,Z1041,Z1041⟩,Z1585,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z522,(R u112 Z3306 112),Z522,Z522⟩,(R u121 Z1249 121),Z1786,Z2649⟩,⟨⟨(R u7 Z694 7),Z3914,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,(R u7 Z1978 7),Z2771⟩,⟨⟨Z892,Z3996,Z892,Z892⟩,Z1496,(R Z2324 u105 105),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3204,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4097,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1628,(R u121 Z2528 121)⟩,⟨⟨Z570,Z3382,Z570,Z570⟩,Z1297,Z1828,(R u56 Z2665 56)⟩,⟨⟨Z739,Z3938,Z739,Z739⟩,Z1411,Z2038,(R u56 Z2808 56)⟩,⟨⟨Z925,Z4016,Z925,Z925⟩,Z1520,Z2363,(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3077 u188 188),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z976 u148 148),Z4041,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1544,(R u112 Z2412 112)⟩,⟨⟨Z433,Z3251,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4134,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1696,(R Z2589 u122 122)⟩,⟨⟨Z622,Z3581,Z622,Z622⟩,Z1349,Z1889,Z2728⟩,⟨⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1453 u157 157),Z2175,Z2850⟩⟩,⟨⟨⟨Z188,(R u57 Z3122 57),Z188,Z188⟩,⟨Z1001,Z4061,Z1001,Z1001⟩,Z1570,(R u112 Z2465 112)⟩,⟨⟨Z493,(R u56 Z3275 56),Z493,Z493⟩,⟨(R Z1212 u120 120),Z4161,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1752,Z2627⟩,⟨⟨(R u70 Z664 70),Z3901,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,(R u70 Z1944 70),Z2752⟩,⟨⟨Z866,Z3982,Z866,Z866⟩,Z1480,(R (R Z2249 u42 42) u48 48),(R (R u56 Z2884 56) u184 184)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3180 u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4081,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1610 u160 160),(R u57 Z2496 57)⟩,⟨⟨Z527,Z3318,Z527,Z527⟩,(R u121 Z1257 121),Z1796,(R u56 Z2653 56)⟩,⟨⟨(R Z709 u143 143),Z3922,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1394,(R u71 Z1994 71),Z2787⟩,⟨⟨Z897,Z4002,Z897,Z897⟩,Z1502,(R Z2328 u105 105),(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3209 u122 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4103,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1632,Z2537⟩,⟨⟨(R Z577 u108 108),Z3388,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1306,Z1835,Z2676⟩,⟨⟨(R Z763 u48 48),Z3944,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1415,(R Z2060 u120 120),(R u56 Z2812 56)⟩,⟨⟨Z931,Z4020,Z931,Z931⟩,Z1526,(R u112 (R u106 Z2368 106) 112),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z4027,Z942,Z942⟩,Z1532,Z2382⟩,⟨⟨(R u1 Z370 1),(R Z3233 u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1637,(R Z2565 u178 178)⟩,⟨⟨Z596,Z3488,Z596,Z596⟩,(R Z1318 u122 122),(R Z1846 u108 108),Z2687⟩,⟨⟨Z777,Z3949,Z777,Z777⟩,Z1420,(R u57 Z2083 57),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z4047,Z981,Z981⟩,Z1552,(R u112 Z2418 112)⟩,⟨⟨(R u106 Z454 106),(R Z3259 u123 123),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u71 Z1156 71),Z4147,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u106 Z1724 106),Z2607⟩,⟨⟨(R Z631 u69 69),Z3696,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1360,(R Z1901 u69 69),Z2735⟩,⟨⟨(R u65 Z834 65),Z3969,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1460,(R Z2196 u171 171),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z3137 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z4067,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1576,(R u112 Z2476 112)⟩,⟨⟨Z507,(R u112 Z3293 112),Z507,Z507⟩,(R u57 Z1220 57),Z1774,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3907,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1383,(R u70 Z1951 70),Z2758⟩,⟨⟨Z876,Z3987,Z876,Z876⟩,Z1487,Z2304,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3186,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4088,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1617,(R u57 Z2505 57)⟩,⟨⟨(R Z553 u140 140),Z3328,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1269,Z1804,(R u56 Z2658 56)⟩,⟨⟨(R u71 Z723 71),Z3929,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,(R u71 Z2003 71),(R Z2801 u120 120)⟩,⟨⟨Z905,Z4009,Z905,Z905⟩,Z1512,(R u112 (R u106 Z2356 106) 112),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3064,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,Z4032,Z949,Z949⟩,Z1536,Z2398⟩,⟨⟨(R u65 Z402 65),(R Z3237 u191 191),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),Z4125,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1670 65),Z2571⟩,⟨⟨Z609,Z3505,Z609,Z609⟩,Z1322,(R Z1851 u108 108),(R Z2694 u120 120)⟩,⟨⟨Z786,Z3953,Z786,Z786⟩,Z1424,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z2832⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3106 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,Z4051,Z987,Z987⟩,Z1562,Z2422⟩,⟨⟨(R u106 Z463 106),Z3264,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u56 Z1178 56),Z4152,(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1731,(R Z2618 u179 179)⟩,⟨⟨(R u6 Z642 6),Z3757,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1371 u123 123),(R u6 Z1920 6),Z2742⟩,⟨⟨Z845,Z3975,Z845,Z845⟩,Z1468,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u56 Z2868 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z3144 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z4072,Z1035,Z1035⟩,Z1582,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z516,(R u112 Z3300 112),Z516,Z516⟩,(R u57 Z1231 57),Z1780,(R Z2646 u123 123)⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,Z1387,(R u7 Z1967 7),(R u56 Z2764 56)⟩,⟨⟨Z884,Z3991,Z884,Z884⟩,Z1492,Z2316,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3198,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1079 u150 150),Z4093,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1625,(R u121 Z2522 121)⟩,⟨⟨Z559,Z3375,Z559,Z559⟩,(R Z1292 u154 154),(R Z1824 u164 164),Z2662⟩,⟨⟨(R u71 Z730 71),Z3935,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1408,(R u56 Z2017 56),(R Z2805 u120 120)⟩,⟨⟨Z919,Z4013,Z919,Z919⟩,Z1517,(R u106 Z2360 106),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3074 u188 188),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z973 u148 148),Z4036,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1540,(R u112 Z2409 112)⟩,⟨⟨(R Z417 u105 105),Z3245,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1142 71),Z4130,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1682 65),Z2583⟩,⟨⟨Z616,Z3545,Z616,Z616⟩,(R Z1346 u155 155),Z1883,(R Z2699 u120 120)⟩,⟨⟨(R u1 Z806 1),Z3959,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1428,Z2170,Z2846⟩⟩,⟨⟨⟨Z161,(R u57 Z3116 57),Z161,Z161⟩,⟨Z998,Z4057,Z998,Z998⟩,Z1566,Z2434⟩,⟨⟨Z481,(R u56 Z3269 56),Z481,Z481⟩,⟨Z1191,Z4157,Z1191,Z1191⟩,Z1746,Z2623⟩,⟨⟨(R u6 Z651 6),Z3866,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,(R u70 Z1938 70),Z2749⟩,⟨⟨Z856,Z3979,Z856,Z856⟩,Z1477,Z2232,(R (R u56 Z2881 56) u184 184)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3155,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4077,Z1043,Z1043⟩,Z1586,Z2488⟩,⟨⟨Z524,(R u112 Z3309 112),Z524,Z524⟩,(R u121 Z1251 121),Z1789,Z2650⟩,⟨⟨(R u7 Z697 7),Z3916,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1391,(R u71 Z1988 71),Z2784⟩,⟨⟨Z894,Z3997,Z894,Z894⟩,Z1497,(R Z2325 u105 105),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3205 u122 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4099,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1629,(R u121 Z2529 121)⟩,⟨⟨Z574,Z3384,Z574,Z574⟩,Z1298,Z1829,(R u56 Z2666 56)⟩,⟨⟨Z745,Z3941,Z745,Z745⟩,Z1412,(R u112 Z2039 112),(R u56 Z2809 56)⟩,⟨⟨Z926,Z4017,Z926,Z926⟩,Z1522,Z2365,(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3078 u188 188),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z977 u148 148),Z4042,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1546,(R u112 Z2413 112)⟩,⟨⟨Z448,Z3252,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4135,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1705,(R Z2591 u122 122)⟩,⟨⟨Z625,Z3602,Z625,Z625⟩,Z1350,Z1890,Z2729⟩,⟨⟨(R u65 Z826 65),Z3965,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1454 u157 157),(R Z2191 u171 171),(R Z2853 u120 120)⟩⟩,⟨⟨⟨Z189,(R u57 Z3123 57),Z189,Z189⟩,⟨Z1002,Z4062,Z1002,Z1002⟩,Z1571,(R u112 Z2469 112)⟩,⟨⟨Z501,Z3277,Z501,Z501⟩,⟨(R Z1213 u120 120),Z4165,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1754,Z2630⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1379,(R u70 Z1946 70),Z2753⟩,⟨⟨Z868,Z3983,Z868,Z868⟩,Z1481,Z2276,(R (R u56 Z2885 56) u184 184)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3181 u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z4083,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1612 u160 160),(R u57 Z2497 57)⟩,⟨⟨Z528,Z3319,Z528,Z528⟩,(R u121 Z1258 121),Z1797,(R u56 Z2654 56)⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,(R u71 Z1997 71),Z2788⟩,⟨⟨Z898,Z4003,Z898,Z898⟩,Z1508,Z2329,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3210 u122 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4104,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1633,Z2541⟩,⟨⟨(R Z578 u108 108),Z3390,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1307,Z1837,Z2677⟩,⟨⟨Z768,Z3945,Z768,Z768⟩,Z1416,(R u57 Z2076 57),(R u56 Z2813 56)⟩,⟨⟨Z933,Z4022,Z933,Z933⟩,Z1528,(R u112 Z2369 112),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3057,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z4029,Z945,Z945⟩,Z1533,Z2394⟩,⟨⟨(R u1 Z379 1),(R Z3234 u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4111,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1638,(R Z2567 u178 178)⟩,⟨⟨Z599,Z3491,Z599,Z599⟩,(R Z1319 u122 122),(R Z1847 u108 108),Z2688⟩,⟨⟨(R u112 Z778 112),Z3950,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1421,(R u106 Z2161 106),Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z4048,Z982,Z982⟩,Z1553,Z2419⟩,⟨⟨(R u106 Z457 106),(R Z3260 u123 123),(R u106 Z457 106),(R u106 Z457 106)⟩,⟨Z1158,Z4148,Z1158,Z1158⟩,Z1725,Z2610⟩,⟨⟨(R Z632 u69 69),Z3727,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1362,(R Z1902 u69 69),Z2736⟩,⟨⟨(R u65 Z835 65),Z3970,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1462,Z2214,(R u56 Z2860 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z3138 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1031,Z4068,Z1031,Z1031⟩,Z1578,(R u112 Z2477 112)⟩,⟨⟨Z510,Z3294,Z510,Z510⟩,(R u57 Z1223 57),Z1775,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1384,Z1952,Z2760⟩,⟨⟨Z878,Z3988,Z878,Z878⟩,Z1488,Z2305,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3187,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4089,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1619,(R u57 Z2506 57)⟩,⟨⟨Z554,Z3351,Z554,Z554⟩,Z1271,Z1810,(R u56 Z2659 56)⟩,⟨⟨(R u71 Z726 71),Z3930,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,(R u71 Z2004 71),(R Z2802 u120 120)⟩,⟨⟨Z907,Z4010,Z907,Z907⟩,Z1513,(R u112 Z2357 112),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3067,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z4033,Z950,Z950⟩,Z1537,Z2399⟩,⟨⟨(R u65 Z405 65),Z3239,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1673 65),Z2573⟩,⟨⟨Z610,Z3517,Z610,Z610⟩,Z1327,Z1879,(R Z2695 u120 120)⟩,⟨⟨Z792,Z3954,Z792,Z792⟩,Z1425,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3110 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,Z4053,Z990,Z990⟩,Z1563,Z2424⟩,⟨⟨(R u106 Z466 106),Z3265,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u56 Z1181 56),Z4153,(R u56 Z1181 56),(R u56 Z1181 56)⟩,(R u106 Z1733 106),(R Z2619 u179 179)⟩,⟨⟨(R u6 Z644 6),Z3823,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1372 u123 123),(R u6 Z1923 6),Z2745⟩,⟨⟨Z846,Z3976,Z846,Z846⟩,Z1471,(R (R Z2221 u108 108) u123 123),(R u56 Z2874 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z3148 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4074,Z1037,Z1037⟩,Z1583,(R u112 Z2485 112)⟩,⟨⟨Z519,(R u112 Z3302 112),Z519,Z519⟩,(R u57 Z1232 57),Z1783,Z2647⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,Z1388,(R u7 Z1968 7),(R u56 Z2767 56)⟩,⟨⟨Z886,Z3992,Z886,Z886⟩,Z1493,Z2317,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3199,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4095,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1626,(R u121 Z2523 121)⟩,⟨⟨Z564,Z3376,Z564,Z564⟩,(R Z1293 u154 154),(R Z1825 u164 164),Z2663⟩,⟨⟨(R u71 Z732 71),Z3936,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,(R u56 Z2023 56),Z2806⟩,⟨⟨Z921,Z4014,Z921,Z921⟩,Z1518,(R u106 Z2361 106),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3075 u188 188),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z974 u148 148),Z4038,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1541,(R u112 Z2410 112)⟩,⟨⟨Z421,Z3246,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4131,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1687 u105 105),Z2586⟩,⟨⟨Z618,Z3546,Z618,Z618⟩,(R Z1347 u155 155),Z1884,Z2700⟩,⟨⟨(R u1 Z808 1),Z3960,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1450 u157 157),Z2171,Z2847⟩⟩,⟨⟨⟨Z164,(R u57 Z3117 57),Z164,Z164⟩,⟨Z999,Z4058,Z999,Z999⟩,Z1567,(R u112 Z2463 112)⟩,⟨⟨Z484,Z3271,Z484,Z484⟩,⟨Z1194,Z4159,Z1194,Z1194⟩,Z1748,Z2624⟩,⟨⟨(R u6 Z653 6),Z3868,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1376,(R u70 Z1940 70),Z2750⟩,⟨⟨Z860,Z3980,Z860,Z860⟩,Z1478,Z2233,(R (R u56 Z2882 56) u184 184)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3158,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4078,Z1045,Z1045⟩,Z1587,(R u57 Z2490 57)⟩,⟨⟨Z525,(R Z3312 u120 120),Z525,Z525⟩,(R u121 Z1252 121),Z1794,Z2651⟩,⟨⟨(R u7 Z704 7),Z3920,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,(R u71 Z1991 71),Z2785⟩,⟨⟨Z895,Z3998,Z895,Z895⟩,Z1499,Z2326,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3206 u122 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4100,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1630,(R u121 Z2531 121)⟩,⟨⟨(R Z575 u108 108),Z3385,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1301,Z1831,Z2667⟩,⟨⟨Z751,Z3942,Z751,Z751⟩,Z1413,(R u112 Z2042 112),(R u56 Z2810 56)⟩,⟨⟨Z928,Z4018,Z928,Z928⟩,Z1523,(R u112 (R u106 Z2366 106) 112),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3096,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z4043,Z978,Z978⟩,Z1547,(R u112 Z2414 112)⟩,⟨⟨Z450,Z3253,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4137,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1720,(R Z2592 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3610,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1351,Z1892,Z2730⟩,⟨⟨(R u65 Z828 65),Z3966,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1456,(R Z2193 u171 171),(R Z2854 u120 120)⟩⟩,⟨⟨⟨Z190,(R u57 Z3124 57),Z190,Z190⟩,⟨Z1003,Z4063,Z1003,Z1003⟩,Z1572,(R u112 Z2470 112)⟩,⟨⟨Z503,(R u56 Z3279 56),Z503,Z503⟩,⟨(R Z1214 u120 120),Z4166,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1760,Z2633⟩,⟨⟨(R u70 Z668 70),Z3904,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1380,(R u70 Z1947 70),(R u56 Z2754 56)⟩,⟨⟨Z872,Z3984,Z872,Z872⟩,Z1482,Z2277,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3182 u190 190),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z4084,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1613 u160 160),(R u57 Z2499 57)⟩,⟨⟨(R Z550 u140 140),Z3320,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u121 Z1260 121),Z1798,Z2655⟩,⟨⟨(R u71 Z717 71),Z3926,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1400,(R u71 Z1999 71),Z2796⟩,⟨⟨Z900,Z4004,Z900,Z900⟩,Z1509,Z2337,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3211,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4106,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1634,(R Z2562 u178 178)⟩,⟨⟨(R Z579 u108 108),Z3446,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1309,Z1838,Z2681⟩,⟨⟨Z771,Z3946,Z771,Z771⟩,Z1417,(R u57 Z2078 57),(R u56 Z2814 56)⟩,⟨⟨Z935,Z4023,Z935,Z935⟩,Z1529,(R u112 Z2371 112),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3058,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z4030,Z947,Z947⟩,Z1534,Z2395⟩,⟨⟨(R u65 Z396 65),(R Z3235 u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z4112,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1639,Z2568⟩,⟨⟨(R Z602 u5 5),Z3498,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1320 u122 122),(R Z1849 u108 108),Z2689⟩,⟨⟨(R u112 Z781 112),Z3951,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1422,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3104 u108 108) u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z985,Z4049,Z985,Z985⟩,Z1555,Z2420⟩,⟨⟨Z459,(R Z3262 u123 123),Z459,Z459⟩,⟨Z1163,Z4150,Z1163,Z1163⟩,(R u106 Z1727 106),(R Z2615 u179 179)⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,Z1365,Z1905,Z2738⟩,⟨⟨(R u65 Z837 65),Z3973,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1465,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u56 Z2861 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z3142 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z4070,Z1032,Z1032⟩,Z1579,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z512,(R u112 Z3296 112),Z512,Z512⟩,(R u57 Z1226 57),Z1777,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3909,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1385,Z1958,Z2761⟩,⟨⟨Z880,Z3989,Z880,Z880⟩,Z1490,Z2306,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3188,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4090,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1620,(R u121 Z2516 121)⟩,⟨⟨Z555,Z3372,Z555,Z555⟩,Z1280,(R Z1821 u164 164),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z727 71),Z3933,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1406,Z2005,(R Z2803 u120 120)⟩,⟨⟨Z913,Z4011,Z913,Z913⟩,Z1514,(R u112 Z2358 112),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3070,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4034,Z951,Z951⟩,Z1538,Z2401⟩,⟨⟨(R u65 Z408 65),Z3240,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z4127,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1676 65),Z2579⟩,⟨⟨Z612,Z3519,Z612,Z612⟩,(R Z1344 u155 155),Z1880,(R Z2696 u120 120)⟩,⟨⟨(R u1 Z795 1),Z3955,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1426,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3111 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,Z4054,Z992,Z992⟩,Z1564,Z2425⟩,⟨⟨Z468,(R u56 Z3266 56),Z468,Z468⟩,⟨Z1184,Z4155,Z1184,Z1184⟩,(R u106 Z1736 106),(R Z2620 u179 179)⟩,⟨⟨(R u6 Z648 6),Z3825,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1373 u123 123),(R u6 Z1925 6),Z2747⟩,⟨⟨Z847,Z3977,Z847,Z847⟩,Z1475,(R (R Z2222 u105 105) u123 123),(R u56 Z2879 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z3149 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4075,Z1039,Z1039⟩,Z1584,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z521,Z3303,Z521,Z521⟩,(R u121 Z1246 121),Z1784,(R u56 Z2648 56)⟩,⟨⟨(R u7 Z691 7),Z3913,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,(R u7 Z1976 7),(R u56 Z2768 56)⟩,⟨⟨Z889,Z3995,Z889,Z889⟩,Z1494,(R Z2323 u105 105),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3200,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4096,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1627,(R u121 Z2525 121)⟩,⟨⟨Z565,Z3380,Z565,Z565⟩,(R Z1294 u154 154),Z1826,(R u56 Z2664 56)⟩,⟨⟨Z735,Z3937,Z735,Z735⟩,Z1410,(R Z2033 u48 48),(R u56 Z2807 56)⟩,⟨⟨Z924,Z4015,Z924,Z924⟩,Z1519,(R u106 Z2362 106),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3076 u188 188),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z975 u148 148),Z4039,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1543,(R u112 Z2411 112)⟩,⟨⟨Z424,Z3247,Z424,Z424⟩,⟨(R u71 Z1146 71),Z4133,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1693,(R Z2588 u122 122)⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,(R Z1348 u155 155),Z1886,Z2727⟩,⟨⟨(R u65 Z821 65),Z3961,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1451 u157 157),Z2172,Z2849⟩⟩,⟨⟨⟨Z187,(R u57 Z3118 57),Z187,Z187⟩,⟨Z1000,Z4060,Z1000,Z1000⟩,Z1569,(R u112 Z2464 112)⟩,⟨⟨Z490,(R u56 Z3273 56),Z490,Z490⟩,⟨Z1200,Z4160,Z1200,Z1200⟩,Z1749,Z2626⟩,⟨⟨(R u70 Z661 70),Z3896,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,(R u70 Z1941 70),Z2751⟩,⟨⟨Z863,Z3981,Z863,Z863⟩,Z1479,Z2243,(R (R u56 Z2883 56) u184 184)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3179 u190 190),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4080,Z1048,Z1048⟩,(R Z1609 u160 160),(R u57 Z2493 57)⟩,⟨⟨Z526,Z3317,Z526,Z526⟩,(R u121 Z1255 121),Z1795,(R u56 Z2652 56)⟩,⟨⟨(R u7 Z706 7),Z3921,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1393,(R u71 Z1993 71),Z2786⟩,⟨⟨Z896,Z4001,Z896,Z896⟩,Z1500,(R Z2327 u105 105),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3207 u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4101,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1631,(R u121 Z2532 121)⟩,⟨⟨(R Z576 u108 108),Z3386,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1303,Z1832,Z2675⟩,⟨⟨(R Z761 u48 48),Z3943,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1414,(R u112 Z2048 112),(R u56 Z2811 56)⟩,⟨⟨Z929,Z4019,Z929,Z929⟩,Z1525,(R u112 (R u106 Z2367 106) 112),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z979,Z4045,Z979,Z979⟩,Z1549,(R u112 Z2415 112)⟩,⟨⟨(R u106 Z451 106),Z3257,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1153 71),Z4138,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u106 Z1721 106),(R Z2593 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3613,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1354,Z1895,Z2732⟩,⟨⟨(R u65 Z830 65),Z3967,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,(R Z2194 u171 171),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z3132 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z4064,Z1004,Z1004⟩,Z1573,(R u112 Z2471 112)⟩,⟨⟨Z504,(R u56 Z3282 56),Z504,Z504⟩,⟨(R Z1215 u120 120),Z4167,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1763,Z2636⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1381,(R u70 Z1949 70),(R u56 Z2755 56)⟩,⟨⟨Z873,Z3985,Z873,Z873⟩,Z1485,Z2280,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3183 u190 190),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1056 u69 69),Z4085,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1614,(R u57 Z2502 57)⟩,⟨⟨(R Z551 u140 140),Z3321,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u121 Z1261 121),Z1799,Z2656⟩,⟨⟨(R u71 Z720 71),Z3927,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1402,(R u71 Z2000 71),Z2797⟩,⟨⟨Z902,Z4005,Z902,Z902⟩,Z1510,Z2339,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3231,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4107,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1635,(R Z2563 u178 178)⟩,⟨⟨Z580,Z3469,Z580,Z580⟩,Z1312,Z1841,Z2682⟩,⟨⟨(R u112 Z772 112),Z3947,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1418,(R u57 Z2080 57),(R u56 Z2815 56)⟩,⟨⟨Z937,Z4025,Z937,Z937⟩,Z1530,(R u106 Z2372 106),(R u57 Z3014 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479041 ok2479041)
