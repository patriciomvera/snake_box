import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1672642 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203773485263) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 3375473) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 119311441666201)) (node (node (lf 117108525670547) (lf 139104060407996) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (lf 1035945575865442498) (lf 69825364451407)) (node (node (lf 120409073901723) (lf 3424537) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 128657088397396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 59930162520133)) (node (node (lf 1008911880453079192) (lf 3424585) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 35738221977629) (lf 14698569923) (lf 1941613))) (node (node (node (lf 368669) (lf 13577312605488510795824) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 3195259) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 12765696388194831515674)) (node (node (lf 1252047977422446610) (lf 2089185) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819226795) (lf 1736788) (lf 12819226795) (lf 12819226795)) (lf 110514274869385) (lf 122610245099679)) (node (node (lf 14832345243) (lf 3227941) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163456660) (lf 131956025983066) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 1892455)) (node (node (lf 15235080355) (lf 3424597) (lf 15235080355) (lf 15235080355)) (lf 106115557138605) (lf 121510599237829) (lf 68726792429613))) (node (node (node (lf 1812111379) (lf 679987) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 92369177608216) (lf 102816082665643) (lf 102816082665643)) (lf 125907840344261) (lf 123709890977997)) (node (node (lf 84122774184073) (lf 3326211) (lf 84122774184073) (lf 84122774184073)) (node (lf 11216124835161333678124) (lf 125356808634426) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 58829979623499) (lf 15101321437)) (node (node (lf 4228112407) (lf 3211569) (lf 4228112407) (lf 4228112407)) (node (lf 33539064487963) (lf 138553901154406) (lf 33539064487963) (lf 33539064487963)) (lf 62128917192781) (lf 62129454243941)) (node (node (lf 99517145063587) (lf 3318163) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 103367511432038939215052822) (lf 9298240007368016167116))) (node (node (node (lf 7748434236364146507923) (lf 8523833435) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 98967321215016) (lf 3288703013) (lf 3288703013)) (lf 12027736546106405347394) (lf 9298167940976811278492)) (node (node (lf 7969822190145161576584) (lf 3293453) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840803) (lf 139650862661696) (lf 3959840803) (lf 3959840803)) (lf 1053955576194228418) (lf 6913024067)) (node (node (lf 53328528793625) (lf 3375425) (lf 53328528793625) (lf 53328528793625)) (lf 7010609527555859234970) (lf 6107603027) (lf 61030076801067)) (node (node (lf 56627600613411) (lf 3359079) (lf 56627600613411) (lf 56627600613411)) (lf 35738356162593) (lf 48934106603545) (lf 69826438324327)))) (node (node (node (node (lf 1597587) (lf 9372026984762366017742) (lf 1597587) (lf 1597587)) (node (lf 89464347826474012186542088) (lf 3482023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644359235) (lf 123709622493337)) (node (node (lf 117110136316053) (lf 14093884496544902529118) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 117659824472116) (lf 7449485359) (lf 7449485359)) (lf 57729259987013) (lf 105784551419033653416149022)) (node (node (lf 981886983952621714) (lf 3162395) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973740181) (lf 119861129461846) (lf 101716973740181) (lf 101716973740181)) (lf 1695823) (lf 13134550210374361710628)) (node (node (lf 2885984291) (lf 3162443) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 48933972369429) (lf 62129722712109))) (node (node (node (lf 1417373) (lf 16175194321) (lf 1417373) (lf 1417373)) (node (lf 828759099802173576) (lf 3416479) (lf 828759099802173576) (lf 828759099802173576)) (lf 55531042021443) (lf 121510733439131)) (node (node (lf 118208171532435) (lf 2072769) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 1867876) (lf 16040583343) (lf 16040583343)) (lf 114912455598217) (lf 140202699579551)) (node (node (lf 12684861589) (lf 3408169) (lf 12684861589) (lf 12684861589)) (node (lf 31339638497305) (lf 126458870415456) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 61029808136231)) (node (node (lf 1351717) (lf 3359063) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 990910679573217476) (lf 132507057873101))) (node (node (node (lf 3422740499) (lf 1728691) (lf 3422740499) (lf 3422740499)) (node (lf 129205167038635) (lf 105563317338136) (lf 129205167038635) (lf 129205167038635)) (lf 1026932878649893058) (lf 139103053766869)) (node (node (lf 101715094462601) (lf 3482023) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751766697) (lf 138550948364346) (lf 106114751766697) (lf 106114751766697)) (lf 12175328513094859710530) (lf 15101305049)) (node (node (lf 10805829783) (lf 3424565) (lf 10805829783) (lf 10805829783)) (node (lf 94905178115550791936065562) (lf 139653681234026) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 123709085573325) (lf 62129454243881)) (node (node (lf 125906229436579) (lf 3440993) (lf 125906229436579) (lf 125906229436579)) (lf 11732417495893935505438) (lf 122610110881943) (lf 9298226494919463764140))) (node (node (node (lf 46731190509587) (lf 8255135803) (lf 46731190509587) (lf 46731190509587)) (node (lf 90673421238059478307651620) (lf 109962437656616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007083520195) (lf 53332690034775)) (node (node (lf 50031738740763) (lf 3244303) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170915) (lf 123158724870216) (lf 12148170915) (lf 12148170915)) (lf 5167996997) (lf 106993846205060452603936802)) (node (node (lf 53330676293661) (lf 3506497) (lf 53330676293661) (lf 53330676293661)) (lf 846779546229620890) (lf 5839151171) (lf 109412288167125515646877738)) (node (node (lf 1324114368627269666) (lf 3506535) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 11806208975238779502624) (lf 53332287332425) (lf 69826438291535)))) (node (node (node (node (lf 40134926082057) (lf 9372026984762097385646) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 3391859) (lf 101716168335525) (lf 101716168335525)) (lf 14161584323) (lf 15101272265)) (node (node (lf 954862087250813074) (lf 14093884494345342271550) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (lf 44535120437257) (lf 123710025195727)) (node (node (lf 4093878299) (lf 3490077) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447589) (lf 128657222615126) (lf 103916265447589) (lf 103916265447589)) (lf 7449747535) (lf 130307497681061)) (node (node (lf 6644129827) (lf 3342667) (lf 6644129827) (lf 6644129827)) (lf 106115557187765) (lf 1531272257522515988) (lf 68726792478797))) (node (node (node (lf 647215) (lf 974947) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 3539325) (lf 32438613270563) (lf 32438613270563)) (lf 55531042086981) (lf 122610245001371)) (node (node (lf 117658348609682) (lf 1144052859925168320) (lf 117658348609682) (lf 117658348609682)) (node (lf 35737416622121) (lf 2064508) (lf 35737416622121) (lf 35737416622121)) (lf 936859236700815496) (lf 1843297)) (node (node (lf 1302559) (lf 3522857) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 139653010145376) (lf 101716973658265) (lf 101716973658265)) (lf 16040714439) (lf 108203214755541699262988326)) (node (node (lf 55528894275619) (lf 3490135) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697948) (lf 990910679573102740) (lf 130307900350637))) (node (node (node (lf 10403094675) (lf 7986798679) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 119856968712216) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 123709890928845)) (node (node (lf 119307280490633) (lf 3178761) (lf 119307280490633) (lf 119307280490633)) (node (lf 1080961229026328744) (lf 117660629778496) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 120410282221763) (lf 15101206689)) (node (node (lf 12819095707) (lf 3359035) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 123709085556937) (lf 57731139051561)) (node (node (lf 125906229502117) (lf 3539297) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117039) (lf 999917878962176198) (lf 69826572574827))) (node (node (node (lf 46732801155093) (lf 1711436586065690684) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 123156577386536) (lf 15906218155) (lf 15906218155)) (lf 118211393151171) (lf 53332690001999)) (node (node (lf 87421711769747) (lf 3178773) (lf 87421711769747) (lf 87421711769747)) (node (lf 837768498751226002) (lf 131954818023496) (lf 837768498751226002) (lf 837768498751226002)) (lf 7315497029) (lf 15369789603)) (node (node (lf 106113677910173) (lf 3195205) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026797) (lf 102157552558725185994768402) (lf 130307900334251)) (node (node (lf 127005338427555) (lf 3359083) (lf 127005338427555) (lf 127005338427555)) (lf 12953575609) (lf 12691760790363645214744) (lf 132507192090831)))) (node (node (node (node (lf 110512261243017) (lf 62129856716849) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 3252619) (lf 101716168335497) (lf 101716168335497)) (lf 15235342531) (lf 1794139)) (node (node (lf 47830433718291) (lf 17114587327) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 139650057355316) (lf 11879702695) (lf 11879702695)) (lf 99135754527527676485877768) (lf 140202833862871)) (node (node (lf 10478020867438799962132) (lf 3326241) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 846777897163571364) (lf 123159932829786) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989319) (lf 129757741858980)) (node (node (lf 12013838499) (lf 3342673) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 119311307530437) (lf 62129722662957))) (node (node (node (lf 1695919) (lf 1007699) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 3441023) (lf 58827831894059) (lf 58827831894059)) (lf 125907571876035) (lf 999920078253801626)) (node (node (lf 84628054252200188107210772) (lf 3219847) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446957) (lf 116560715481146) (lf 62126769446957) (lf 62126769446957)) (lf 1663051) (lf 1585320401457315872)) (node (node (lf 6375612447) (lf 3260715) (lf 6375612447) (lf 6375612447)) (node (lf 12953526425) (lf 138553766936676) (lf 12953526425) (lf 12953526425)) (lf 53331750412361) (lf 130857387704486)) (node (node (lf 55528894341157) (lf 3391835) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 103367511432038939215151174) (lf 132507057823949))) (node (node (node (lf 12013723795) (lf 8389615723) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 128653061865496) (lf 1417261) (lf 1417261)) (lf 56630687899719) (lf 139103053717661)) (node (node (lf 6789122479188201341064) (lf 3178765) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466419) (lf 126456722931776) (lf 1466419) (lf 1466419)) (lf 129206509461699) (lf 7181475939)) (node (node (lf 14966841503) (lf 3277117) (lf 14966841503) (lf 14966841503)) (lf 105015911276715) (lf 1080987069898670280) (lf 1925227)) (node (node (lf 1026919682631049378) (lf 3424613) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019871287689390) (lf 999917328870719638) (lf 62129856897103))) (node (node (node (lf 86321931657363) (lf 208915598770236) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 131952670539816) (lf 12684992677) (lf 12684992677)) (lf 963883583378350274) (lf 69825498701855)) (node (node (lf 120407060603027) (lf 3162391) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 119860995244116) (lf 29140480991253) (lf 29140480991253)) (lf 15906480331) (lf 15772442819)) (node (node (lf 106113677893785) (lf 3227975) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860085) (lf 14295916691) (lf 1071986469458690218)) (node (node (lf 1384489) (lf 3309933) (lf 1384489) (lf 1384489)) (lf 12953526433) (lf 119311441764505) (lf 132507192058031))))) (node (node (node (node (node (lf 548883) (lf 140203773485231) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 3408241) (lf 31338833158153) (lf 31338833158153)) (lf 5570601027) (lf 14564384921)) (node (node (lf 117110136283283) (lf 2089087) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 105565196386356) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 69825364451359)) (node (node (lf 120409073868947) (lf 3473689) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 131955623329876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 59930162274341)) (node (node (lf 1008911880453062808) (lf 3457353) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723839311925) (lf 14698569875) (lf 62129722712165))) (node (node (node (lf 630813) (lf 13577312605488242360368) (lf 630813) (lf 630813)) (node (lf 828759099802173604) (lf 3219847) (lf 828759099802173604) (lf 828759099802173604)) (lf 46734143692867) (lf 122610379350219)) (node (node (lf 87421443301523) (lf 2089153) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 1753174) (lf 16040452267) (lf 16040452267)) (lf 114912455614601) (lf 140202699612367)) (node (node (lf 10805813397) (lf 3211559) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 138553095848026) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 57731273482311)) (node (node (lf 12013887651) (lf 3473749) (lf 12013887651) (lf 12013887651)) (lf 106115557138589) (lf 121510599237781) (lf 110016382146554406048989228))) (node (node (node (lf 3422724115) (lf 13651140118577370775602) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 98966247473176) (lf 129204361732267) (lf 129204361732267)) (lf 125908377215173) (lf 139103322218715)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 126456320278586) (lf 97318524526761) (lf 97318524526761)) (lf 58829979639883) (lf 15101321433)) (node (node (lf 6375596055) (lf 3227955) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550665770) (lf 139653412798566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 62128917192777) (lf 57731273498697)) (node (node (lf 125905424130211) (lf 3342687) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 103367511432038389123694614) (lf 9298240007368016167084))) (node (node (node (lf 1220629) (lf 8523833403) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 1376296) (lf 7315267629) (lf 7315267629)) (lf 12027736550504854511682) (lf 9298154428528259072156)) (node (node (lf 7969822190145161560200) (lf 3326221) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840787) (lf 116561655005256) (lf 3959840787) (lf 3959840787)) (lf 1053962173398212802) (lf 6913024035)) (node (node (lf 53330676293663) (lf 3408193) (lf 53330676293663) (lf 53330676293663)) (lf 855787295844221098) (lf 5704933443) (lf 109412288176133265261609034)) (node (node (lf 56628003282983) (lf 3408231) (lf 56628003282983) (lf 56628003282983)) (lf 35737953509409) (lf 53332287348809) (lf 61030076833871)))) (node (node (node (node (lf 1597603) (lf 9372026984762366017710) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582280) (lf 3506545) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6644392003) (lf 14564368585)) (node (node (lf 117110136348821) (lf 14093884496544902529086) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (lf 40136939708425) (lf 105785658228184424664121374)) (node (node (lf 1286173) (lf 3195163) (lf 1286173) (lf 1286173)) (node (lf 103915996995749) (lf 123159664394326) (lf 103915996995749) (lf 103915996995749)) (lf 5436465227) (lf 13134568224772871192612)) (node (node (lf 2886000675) (lf 3195211) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 46734814781461) (lf 68726792478821))) (node (node (node (lf 1679517) (lf 16175194289) (lf 1679517) (lf 1679517)) (node (lf 828759099802157192) (lf 3441021) (lf 828759099802157192) (lf 828759099802157192)) (lf 46734412161093) (lf 121510733373595)) (node (node (lf 86871620378770) (lf 1974497) (lf 86871620378770) (lf 86871620378770)) (node (lf 8781505959783715651750) (lf 1884262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502109321) (lf 8265145767599913156766)) (node (node (lf 14832345237) (lf 3424553) (lf 14832345237) (lf 14832345237)) (node (lf 35737953443865) (lf 128657893703776) (lf 35737953443865) (lf 35737953443865)) (lf 14966972619) (lf 108203214782563847118798918)) (node (node (lf 29139809902627) (lf 3408215) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 990910679573217428) (lf 132507057873069))) (node (node (node (lf 5570224147) (lf 15168323762) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 109961363914776) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276696404162) (lf 121510733455517)) (node (node (lf 119307280507017) (lf 3514795) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030833321) (lf 139650460008506) (lf 132503030833321) (lf 132503030833321)) (lf 113813212455107) (lf 123709890961569)) (node (node (lf 12819112095) (lf 3473717) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124557991190806554) (lf 138554572243056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 132505178595533) (lf 57731273269289)) (node (node (lf 99517413531813) (lf 3473761) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 119311441649815) (lf 9298240007367613317292))) (node (node (node (lf 46732801122323) (lf 114248139091603012690067514) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (lf 118211393167559) (lf 53332690034767)) (node (node (lf 50031738707987) (lf 3260687) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170899) (lf 125357748158536) (lf 12148170899) (lf 12148170899)) (lf 7315497035) (lf 15504023779)) (node (node (lf 53330676293657) (lf 3522881) (lf 53330676293657) (lf 53330676293657)) (lf 855786745484361882) (lf 5839151123) (lf 109412288176132714901618730)) (node (node (lf 96218610196643) (lf 3539303) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238511067168) (lf 53332287332377) (lf 69826438291503)))) (node (node (node (node (lf 145138219417609) (lf 1974385) (lf 145138219417609) (lf 145138219417609)) (node (lf 92919941079177) (lf 3424627) (lf 92919941079177) (lf 92919941079177)) (lf 15235326147) (lf 15101272217)) (node (node (lf 954862087519248530) (lf 115457101795695841518534718) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468967) (lf 128654940913716) (lf 7449468967) (lf 7449468967)) (lf 57729796874249) (lf 140202833862875)) (node (node (lf 2214830101) (lf 3178785) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447573) (lf 131955757547606) (lf 103916265447573) (lf 103916265447573)) (lf 5302214727) (lf 125909316706469)) (node (node (lf 87650737709102135901454371) (lf 3440975) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187757) (lf 12544182333624451366932) (lf 68726792478765))) (node (node (node (lf 148439304618014) (lf 974931) (lf 148439304618014) (lf 148439304618014)) (node (lf 58826892337187) (lf 3359103) (lf 58826892337187) (lf 58826892337187)) (lf 11953868503918762827842) (lf 120410684874907)) (node (node (lf 1253401) (lf 3162371) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 2080894) (lf 62125695688745) (lf 62125695688745)) (lf 972888033719779464) (lf 53332690018385)) (node (node (lf 2214846491) (lf 3162411) (lf 2214846491) (lf 2214846491)) (node (lf 12416622761) (lf 126459138850916) (lf 12416622761) (lf 12416622761)) (lf 16040845519) (lf 127008828350631)) (node (node (lf 29140078370853) (lf 3178841) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 1761367) (lf 139104127639757))) (node (node (node (lf 12013707411) (lf 1777849) (lf 12013707411) (lf 12013707411)) (node (lf 837765199746654370) (lf 123155503644696) (lf 837765199746654370) (lf 837765199746654370)) (lf 47833655337027) (lf 139103322218709)) (node (node (lf 119309428007061) (lf 3211529) (lf 119309428007061) (lf 119309428007061)) (node (lf 1080969475564880044) (lf 119859653066816) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 129206375243971) (lf 8302034753247350751392)) (node (node (lf 14966579355) (lf 3391803) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 132505178579145) (lf 62129453998121)) (node (node (lf 810742502202319010) (lf 3195235) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551866543) (lf 999917878962176150) (lf 62129856929871))) (node (node (node (lf 46732801187861) (lf 208915598884924) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 125355600674856) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 69825498701911)) (node (node (lf 102815008792731) (lf 3227925) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 15772475619)) (node (node (lf 123705863954589) (lf 3227973) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311931) (lf 14430150867) (lf 130307900137643)) (node (node (lf 95668787273890) (lf 3391851) (lf 95668787273890) (lf 95668787273890)) (lf 12953575601) (lf 123709622509781) (lf 132507192090799)))) (node (node (node (node (lf 11275534473) (lf 62129454063665) (lf 11275534473) (lf 11275534473)) (node (lf 97318121808009) (lf 3449251) (lf 97318121808009) (lf 97318121808009)) (lf 14161633475) (lf 52232909905995)) (node (node (lf 47830836387863) (lf 140203706269886) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 1523770) (lf 12819243183) (lf 12819243183)) (lf 99135754527527676485861384) (lf 123710025162911)) (node (node (lf 10805813403) (lf 3391779) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163571348) (lf 125358956118106) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449731143) (lf 125909249589412)) (node (node (lf 15235063971) (lf 3342675) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 121510330785989) (lf 68727060930637))) (node (node (node (lf 13825851550) (lf 1007667) (lf 13825851550) (lf 13825851550)) (node (lf 58827831861283) (lf 3473791) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 990912328639266970)) (node (node (lf 84628054252196339615170568) (lf 3227907) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62126769446953) (lf 117660227125306) (lf 62126769446953) (lf 62126769446953)) (lf 58829174317131) (lf 1585320401457250336)) (node (node (lf 2080595991) (lf 3309867) (lf 2080595991) (lf 2080595991)) (node (lf 12416524441) (lf 139653278580836) (lf 12416524441) (lf 12416524441)) (lf 62128917192783) (lf 127008761233574)) (node (node (lf 10773132750418941878306) (lf 3490139) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738356244527) (lf 103366625961301253300994070) (lf 132507057823917))) (node (node (node (lf 14161207443) (lf 8389615707) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 131951596797976) (lf 3288703019) (lf 3288703019)) (lf 56630687883331) (lf 9298167940976811344076)) (node (node (lf 7969714099905612644488) (lf 3195149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959857203) (lf 128655746220096) (lf 3959857203) (lf 3959857203)) (lf 129207314800843) (lf 6778806339)) (node (node (lf 8191210140627843104918) (lf 3309885) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 1080987069898653896) (lf 61030211084363)) (node (node (lf 1026919682631073957) (lf 3457381) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019871287689374) (lf 1777753) (lf 62129856897071))) (node (node (node (lf 99516071190675) (lf 16980484317) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 138549740404776) (lf 15906218149) (lf 15906218149)) (lf 1035941177416278210) (lf 52232909938767)) (node (node (lf 120409073885339) (lf 3211543) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661720085) (lf 123159530176596) (lf 33538661720085) (lf 33538661720085)) (lf 14027432133) (lf 15772442787)) (node (node (lf 123708011454617) (lf 3342663) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860077) (lf 14698602707) (lf 1071986469458493610)) (node (node (lf 26940786663461) (lf 3342701) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 123709622509769) (lf 140203773485287))))) (node (node (node (node (node (lf 141841429446674) (lf 140203773452495) (lf 141841429446674) (lf 141841429446674)) (node (lf 57728185999397) (lf 3441009) (lf 57728185999397) (lf 57728185999397)) (lf 6644342851) (lf 123709622493385)) (node (node (lf 99516339658901) (lf 69826975227999) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 109963242962996) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 69825364418639)) (node (node (lf 837756402579759250) (lf 3490073) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 138552693194836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 13134568226422340206660)) (node (node (lf 1335331) (lf 3490121) (lf 1335331) (lf 1335331)) (lf 68723839311917) (lf 8043744303020015894674) (lf 68727060930667))) (node (node (node (lf 630829) (lf 13577312604388730732592) (lf 630829) (lf 630829)) (node (lf 792726454291169416) (lf 3375485) (lf 792726454291169416) (lf 792726454291169416)) (lf 55530236715075) (lf 122610379350171)) (node (node (lf 118207768879251) (lf 2072817) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 1785946) (lf 12819226791) (lf 12819226791)) (lf 119310502125705) (lf 140202699612319)) (node (node (lf 12684894365) (lf 3227943) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542185) (lf 139652607492186) (lf 35737953542185) (lf 35737953542185)) (lf 14966989007) (lf 61029942616135)) (node (node (lf 15235113123) (lf 3490133) (lf 15235113123) (lf 15235113123)) (lf 139101174472885) (lf 119311307415701) (lf 110016824868412175078228012))) (node (node (node (lf 5570207763) (lf 1859795) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 1245208) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 123709890977949)) (node (node (lf 88520954929289) (lf 3416479) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 128655343566906) (lf 106114751783081) (lf 106114751783081)) (lf 58829979607107) (lf 15101321425)) (node (node (lf 6375858207) (lf 3375413) (lf 6375858207) (lf 6375858207)) (node (lf 94905178124558541550665754) (lf 131957099724906) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12396644407632502292552) (lf 57731273498665)) (node (node (lf 99517413499043) (lf 3375457) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 119311441748167) (lf 8855504637150434525356))) (node (node (node (lf 29138736029715) (lf 8255266907) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 102265856147496) (lf 7315234853) (lf 7315234853)) (lf 113812943986883) (lf 9298167940976408625308)) (node (node (lf 1269787) (lf 3162383) (lf 1269787) (lf 1269787)) (node (lf 11289668610479358230546) (lf 117661166649416) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1679437) (lf 7181459523)) (node (node (lf 35736342732825) (lf 3440961) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844221082) (lf 5704933395) (lf 109412288176133265261609002)) (node (node (lf 56628003266595) (lf 3424615) (lf 56628003266595) (lf 56628003266595)) (lf 11806208975238779568176) (lf 53332287348761) (lf 69826438324303)))) (node (node (node (node (lf 13020446866) (lf 8855513644349823500462) (lf 13020446866) (lf 13020446866)) (node (lf 89464347826477860678565896) (lf 3539313) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13356277955) (lf 119311307448473)) (node (node (lf 810733705035423890) (lf 14093884496544902398014) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (lf 57729796874311) (lf 105785658223678075989245982)) (node (node (lf 2214830107) (lf 3244315) (lf 2214830107) (lf 2214830107)) (node (lf 103915996995733) (lf 125358687682646) (lf 103915996995733) (lf 103915996995733)) (lf 5436465223) (lf 13134568226422339960868)) (node (node (lf 3422871587) (lf 3244363) (lf 3422871587) (lf 3422871587)) (lf 95507501207548606221221916) (lf 48933972254741) (lf 59930565189709))) (node (node (node (lf 1679533) (lf 1085498367919390896) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 3473789) (lf 1400875) (lf 1400875)) (lf 55530505183301) (lf 122610245066955)) (node (node (lf 117657945956498) (lf 1974465) (lf 117657945956498) (lf 117657945956498)) (node (lf 1450033) (lf 1917034) (lf 1450033) (lf 1450033)) (lf 972891882211819716) (lf 9371954918371161129118)) (node (node (lf 14832607389) (lf 3457321) (lf 14832607389) (lf 14832607389)) (node (lf 106115288703145) (lf 131956428636256) (lf 106115288703145) (lf 106115288703145)) (lf 16040714443) (lf 108203214782563847118798886)) (node (node (lf 55528088969251) (lf 3424599) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 972894631594852500) (lf 139104127639781))) (node (node (node (lf 3422773267) (lf 8523800679) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 116558433779736) (lf 129204361715875) (lf 129204361715875)) (lf 1026937276964839618) (lf 139103053766861)) (node (node (lf 119309428007063) (lf 3547567) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607913) (lf 109964048269376) (lf 132504104607913) (lf 132504104607913)) (lf 120410416455883) (lf 15101305041)) (node (node (lf 14966595743) (lf 3506485) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559987) (lf 139654083887216) (lf 105016045559987) (lf 105016045559987)) (lf 123709085573321) (lf 62129454227529)) (node (node (lf 125905692598437) (lf 3490145) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 122609976631495) (lf 1957999))) (node (node (node (lf 29139004497941) (lf 2072701) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 117659019165736) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 69825498701915)) (node (node (lf 10404224882845128286226) (lf 3293455) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 126457259802696) (lf 12550824099) (lf 12550824099)) (lf 5436448837) (lf 15772459235)) (node (node (lf 10625612834976808796184) (lf 3547567) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1548349) (lf 6107586627) (lf 131407546245323)) (node (node (lf 127004935774371) (lf 3178857) (lf 127004935774371) (lf 127004935774371)) (lf 11806208974138999439392) (lf 48933972287513) (lf 110620845065368920025317422)))) (node (node (node (node (lf 145140366901257) (lf 62129856946257) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716705222823) (lf 3473779) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 14564270233)) (node (node (lf 954862087519273109) (lf 17114718431) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7449600047) (lf 131953475846196) (lf 7449600047) (lf 7449600047)) (lf 99135754527527676485877828) (lf 123710025195679)) (node (node (lf 4093911069) (lf 3211553) (lf 4093911069) (lf 4093911069)) (node (lf 101716973625493) (lf 138552827412566) (lf 101716973625493) (lf 101716973625493)) (lf 6375989323) (lf 130307497435301)) (node (node (lf 11208532131) (lf 3178833) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 1531270608053633044) (lf 68727060930661))) (node (node (node (lf 1433759) (lf 974899) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 3383707) (lf 58827831877675) (lf 58827831877675)) (lf 11953940561512800755778) (lf 999920078253867210)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 105565599039546) (lf 62126769446959) (lf 62126769446959)) (lf 972891882211819656) (lf 53332689952801)) (node (node (lf 2214846487) (lf 3195179) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 128658162139236) (lf 12416622745) (lf 12416622745)) (lf 8781650092566125297862) (lf 131407143297191)) (node (node (lf 55528357437477) (lf 3277145) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 52232775721043) (lf 139104127639725))) (node (node (node (lf 14161191059) (lf 1769656) (lf 14161191059) (lf 14161191059)) (node (lf 1053937981860438178) (lf 125354526933016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 123709890928797)) (node (node (lf 101715631349897) (lf 3227913) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564880040) (lf 123158187999296) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 129207314784459) (lf 1859683)) (node (node (lf 12819095703) (lf 3506491) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 1080978823360118984) (lf 13282160193960348811304)) (node (node (lf 1026915284316102818) (lf 3375461) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551866527) (lf 972895731106496662) (lf 62129856929839))) (node (node (node (lf 10182836931263069331474) (lf 1711436586065690684) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12685025453) (lf 126455112319016) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 53332690001951)) (node (node (lf 120407194837147) (lf 3277077) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 139651399532616) (lf 33538661834789) (lf 33538661834789)) (lf 13758980293) (lf 15504007363)) (node (node (lf 106113677910169) (lf 3342661) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 14698586323) (lf 129207851638955)) (node (node (lf 126455515512999) (lf 3441003) (lf 126455515512999) (lf 126455515512999)) (lf 12953559225) (lf 119311441764553) (lf 140203907735783)))) (node (node (node (node (lf 13423018121) (lf 13577312605488510992464) (lf 13423018121) (lf 13423018121)) (node (lf 101716168319113) (lf 3162491) (lf 101716168319113) (lf 101716168319113)) (lf 15235375299) (lf 12765696389844703002698)) (node (node (lf 47830836371475) (lf 2089213) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040468655) (lf 1572928) (lf 16040468655) (lf 16040468655)) (lf 114912455614661) (lf 122610245099727)) (node (node (lf 10537361557) (lf 3178789) (lf 10537361557) (lf 10537361557)) (node (lf 828761849185206420) (lf 126458467762266) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449862223) (lf 1062975421309026468)) (node (node (lf 11476983971) (lf 3375445) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 121510330785941) (lf 68727060930605))) (node (node (node (lf 1204243) (lf 811091) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 3506559) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 999919527894007962)) (node (node (lf 84628054252200188107210760) (lf 3260675) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11215908654132681343016) (lf 119859250413626) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 50032947060803) (lf 12986944728738332016672)) (node (node (lf 4228112411) (lf 3522861) (lf 4228112411) (lf 4228112411)) (node (lf 864792845361676440) (lf 128658296356966) (lf 864792845361676440) (lf 864792845361676440)) (lf 53331750395977) (lf 130857387475110)) (node (node (lf 10773348923201055662114) (lf 3211615) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356244511) (lf 103367511432038939215151126) (lf 139104127590605))) (node (node (node (lf 12013756563) (lf 8389615675) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 138548666662936) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 8265136760400524181660)) (node (node (lf 7969822190145161576596) (lf 3244301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187619) (lf 131954281152576) (lf 3557187619) (lf 3557187619)) (lf 129207314768067) (lf 6778806307)) (node (node (lf 1318945) (lf 3277119) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 1728595) (lf 59930565173323)) (node (node (lf 1368103) (lf 3506533) (lf 1368103) (lf 1368103)) (lf 1144019871287591070) (lf 53332287348821) (lf 69826572574799))) (node (node (node (lf 117108257235091) (lf 16980484285) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 139649252048936) (lf 15906349229) (lf 15906349229)) (lf 1035945575462789314) (lf 69825364451415)) (node (node (lf 102815008776339) (lf 3227927) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 125358553464916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 8634112179769926238370)) (node (node (lf 1008894837821505688) (lf 3375433) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570860061) (lf 14430134467) (lf 1062978719843958954)) (node (node (lf 31338833174565) (lf 3285391) (lf 31338833174565) (lf 31338833174565)) (lf 1597507) (lf 15101272279) (lf 131407411994831))))) (node (node (node (node (node (lf 1335443) (lf 140203773452463) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 3457393) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033746499) (lf 15101272277)) (node (node (lf 117108525703317) (lf 69826438225983) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 116560312827956) (lf 4228259887) (lf 4228259887)) (lf 48933166964805) (lf 69825364418591)) (node (node (lf 981871590655615122) (lf 3522841) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973740197) (lf 139652204838996) (lf 101716973740197) (lf 101716973740197)) (lf 8707854109071898132676) (lf 13134568226422340206628)) (node (node (lf 2617548835) (lf 3539273) (lf 2617548835) (lf 2617548835)) (lf 68723839311901) (lf 1744981) (lf 62129722712141))) (node (node (node (lf 147339658756124) (lf 16175194349) (lf 147339658756124) (lf 147339658756124)) (node (lf 828755251310133384) (lf 3391869) (lf 828755251310133384) (lf 828755251310133384)) (lf 55530505150531) (lf 121510733439179)) (node (node (lf 118208171548823) (lf 2072801) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 1835104) (lf 16040452263) (lf 16040452263)) (lf 119311039013061) (lf 140202699579599)) (node (node (lf 14832378013) (lf 3375401) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542169) (lf 125359358771296) (lf 35737953542169) (lf 35737953542169)) (lf 16040730831) (lf 61029808365639)) (node (node (lf 8338730055520019054755) (lf 3539285) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472861) (lf 121510330671253) (lf 132507057873125))) (node (node (node (lf 1812127763) (lf 1859763) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 102264782405656) (lf 129204227498147) (lf 129204227498147)) (lf 954875284611965122) (lf 121510733455565)) (node (node (lf 101715631349911) (lf 3449251) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849705) (lf 131953878499386) (lf 132503030849705) (lf 132503030849705)) (lf 12175256455500821782594) (lf 15101321377)) (node (node (lf 10805829787) (lf 3391797) (lf 10805829787) (lf 10805829787)) (node (lf 94905178124558541550600218) (lf 138554169589866) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12396716465226540220488) (lf 62129454243913)) (node (node (lf 125905692565667) (lf 3408225) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 122610110881991) (lf 9298240007368015970476))) (node (node (node (lf 46730922074131) (lf 8255266875) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 105564391079976) (lf 7315365933) (lf 7315365933)) (lf 118210990497987) (lf 1826911)) (node (node (lf 50031738724379) (lf 3211535) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550840499) (lf 119860189937736) (lf 12550840499) (lf 12550840499)) (lf 5436448843) (lf 7181459491)) (node (node (lf 53328528777241) (lf 3473729) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844155546) (lf 6107619411) (lf 109411845445267746617638954)) (node (node (lf 1324083581899038754) (lf 3457383) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11806208975238779568160) (lf 48934106505241) (lf 69826438324271)))) (node (node (node (node (lf 1122313) (lf 9372026984762365821102) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 3359091) (lf 97318121824421) (lf 97318121824421)) (lf 13624713411) (lf 14564368537)) (node (node (lf 954848893111279762) (lf 14093884496544365527102) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (lf 57729796874309) (lf 123710025195735)) (node (node (lf 1946378261) (lf 3277083) (lf 1946378261) (lf 1946378261)) (node (lf 99517816152213) (lf 126458199326806) (lf 99517816152213) (lf 99517816152213)) (lf 6376005711) (lf 130307497681093)) (node (node (lf 3422904355) (lf 3260747) (lf 3422904355) (lf 3422904355)) (lf 95509714830349899919622172) (lf 1531272257522516036) (lf 59930565189677))) (node (node (node (lf 13691617436) (lf 1007735) (lf 13691617436) (lf 13691617436)) (node (lf 58827026571307) (lf 3506557) (lf 58827026571307) (lf 58827026571307)) (lf 55531042054213) (lf 122610245066907)) (node (node (lf 117658348617879) (lf 1843393) (lf 117658348617879) (lf 117658348617879)) (node (lf 26941189365801) (lf 1966192) (lf 26941189365801) (lf 26941189365801)) (lf 7969930299079227113608) (lf 9371954918370892693662)) (node (node (lf 8117414157133615939732) (lf 3506473) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526453) (lf 138553498501216) (lf 12953526453) (lf 12953526453)) (lf 14966972615) (lf 108202919607636519910162470)) (node (node (lf 55528357404707) (lf 3473751) (lf 55528357404707) (lf 55528357404707)) (lf 9298023808194401697964) (lf 990909030104334484) (lf 130307900350669))) (node (node (node (lf 10134659219) (lf 8523800663) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 117657945423896) (lf 129205167055019) (lf 129205167055019)) (lf 1026937276964864197) (lf 139103053766813)) (node (node (lf 101715094446217) (lf 3383707) (lf 101715094446217) (lf 101715094446217)) (node (lf 864788446912544936) (lf 116561118134336) (lf 864788446912544936) (lf 864788446912544936)) (lf 129206509478091) (lf 15101304993)) (node (node (lf 10671579287) (lf 3522869) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559979) (lf 139654889193596) (lf 105016045559979) (lf 105016045559979)) (lf 132505178595529) (lf 62129454227497)) (node (node (lf 125906229469349) (lf 3514795) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117051) (lf 122609976533143) (lf 62129856929895))) (node (node (node (lf 46731190542357) (lf 208915598884972) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 119858042454056) (lf 12684992683) (lf 12684992683)) (lf 127008023060679) (lf 53332690034719)) (node (node (lf 10404368998033204142098) (lf 3326223) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 128656283091016) (lf 12550824083) (lf 12550824083)) (lf 7315529805) (lf 15369789635)) (node (node (lf 10625756967207516225564) (lf 3178821) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 35738222026805) (lf 6107586579) (lf 131407546245291)) (node (node (lf 127005338443943) (lf 3309929) (lf 127005338443943) (lf 127005338443943)) (lf 12953575613) (lf 53332287234073) (lf 132507192090855)))) (node (node (node (node (lf 145140367032329) (lf 62129856946225) (lf 145140367032329) (lf 145140367032329)) (node (lf 97318121824393) (lf 3506547) (lf 97318121824393) (lf 97318121824393)) (lf 14161600707) (lf 8265118743802991411352)) (node (node (lf 1237015) (lf 17114718399) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 138550545711156) (lf 11879702699) (lf 11879702699)) (lf 99135754527523827993837576) (lf 123710025162959)) (node (node (lf 4093878293) (lf 3277089) (lf 4093878293) (lf 4093878293)) (node (lf 103915996881045) (lf 139652339056726) (lf 103915996881045) (lf 103915996881045)) (lf 7449731147) (lf 129757741859012)) (node (node (lf 11476967587) (lf 3211601) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 1531272257522401300) (lf 62129722662989))) (node (node (node (lf 1695903) (lf 1007715) (lf 1695903) (lf 1695903)) (node (lf 32438747488291) (lf 3408255) (lf 32438747488291) (lf 32438747488291)) (lf 117111478853827) (lf 999920078253867162)) (node (node (lf 48930482233365) (lf 3195139) (lf 48930482233365) (lf 48930482233365)) (node (lf 62125695672361) (lf 109963645616186) (lf 62125695672361) (lf 62125695672361)) (lf 972891882211803272) (lf 1585320401457315920)) (node (node (lf 4228128799) (lf 3244331) (lf 4228128799) (lf 4228128799)) (node (lf 12953526441) (lf 131956697071716) (lf 12953526441) (lf 12953526441)) (lf 1712209) (lf 130857387704518)) (node (node (lf 55528894308389) (lf 3359067) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 52232641372183) (lf 139104396091621))) (node (node (node (lf 10403111059) (lf 8523849851) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 126454038577176) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630151028807) (lf 139103053717709)) (node (node (lf 119307817394313) (lf 3293449) (lf 119307817394313) (lf 119307817394313)) (node (lf 1080969475564863656) (lf 125357211287616) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 120410416439491) (lf 6913040483)) (node (node (lf 14966579351) (lf 3522875) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 1080987069898670284) (lf 13282160193960214593576)) (node (node (lf 1026919682362613922) (lf 3391845) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 864796144299262110) (lf 999917878962077846) (lf 69826572574823))) (node (node (node (lf 10182981046451145187346) (lf 1711436586065690684) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906250925) (lf 128654135607336) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 69825498701903)) (node (node (lf 102814874558611) (lf 3326229) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 117661971955796) (lf 33538661834773) (lf 33538661834773)) (lf 14832738507) (lf 15504007331)) (node (node (lf 123705863954585) (lf 3162439) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 14295916739) (lf 1071986469458690250)) (node (node (lf 126455515504802) (lf 3457387) (lf 126455515504802) (lf 126455515504802)) (lf 12953559217) (lf 14564384981) (lf 132507192058063)))) (node (node (node (node (lf 13423149193) (lf 13577312605488510992432) (lf 13423149193) (lf 13423149193)) (node (lf 101716705222793) (lf 3187075) (lf 101716705222793) (lf 101716705222793)) (lf 8338874188302428700867) (lf 12765696389844703002650)) (node (node (lf 1252017190694215698) (lf 2089201) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11745452199) (lf 1638472) (lf 11745452199) (lf 11745452199)) (lf 119310502125765) (lf 140202699612375)) (node (node (lf 12684861595) (lf 3195173) (lf 12684861595) (lf 12684861595)) (node (lf 846776247694688404) (lf 128657491050586) (lf 846776247694688404) (lf 846776247694688404)) (lf 100949364644900102929465414) (lf 129757741613220)) (node (node (lf 12013854883) (lf 3391829) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 117112149942421) (lf 68726792429645))) (node (node (node (lf 1543675923) (lf 811059) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 3539327) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747322053) (lf 123709890978005)) (node (node (lf 84628054252200188107194376) (lf 3293443) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11216124826914795126824) (lf 123157785346106) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 58829040083011) (lf 1585320401054597152)) (node (node (lf 6375596059) (lf 3178801) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (lf 62127843418185) (lf 1071983720075411622)) (node (node (lf 95119098552483) (lf 3277151) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 103367511405016791359471638) (lf 139104127590573))) (node (node (node (lf 14161240211) (lf 8523833451) (lf 14161240211) (lf 14161240211)) (node (lf 7315234859) (lf 139648178307096) (lf 7315234859) (lf 7315234859)) (lf 12027664488512367419458) (lf 9298167940976811344028)) (node (node (lf 7969822186296669536392) (lf 3260685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187603) (lf 138551351017536) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 7181492323)) (node (node (lf 35736342749209) (lf 3350935) (lf 35736342749209) (lf 35736342749209)) (lf 102816351084699) (lf 5839167571) (lf 61030076801099)) (node (node (lf 25841275035683) (lf 3539301) (lf 25841275035683) (lf 25841275035683)) (lf 1581121) (lf 48934106603593) (lf 69826572574767))) (node (node (node (lf 99516339626131) (lf 16980353213) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 1474612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035945575865450695) (lf 52232909938719)) (node (node (lf 120407194820755) (lf 3277079) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 126458065109076) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 1876069)) (node (node (lf 1008911880453079196) (lf 3408201) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738221977645) (lf 14430134419) (lf 1071985919098699946)) (node (node (lf 31339370061861) (lf 3309935) (lf 31339370061861) (lf 31339370061861)) (lf 4765294659) (lf 14564384969) (lf 131407411994799))))))
set_option maxRecDepth 524288 in
private def p1672642 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x349e2f58d2582d61ae2691c071060134862f48d1f8a861ada68eca3913cb286c4f24d1b836e0bf46038bea9a3328f460b858e9a2f1bcc3bb48cb99ce232c50548cf88a2233a68ac00700121bf2689c9ab14522842688c8510abe116421785b91756163a687cc8319f1343615d820a9a170aec40f4d09885e163a683c55f0b1d34160cd884a9a071f444444d018b06041267fc451096133f6632870699f70db44404cf98abe164267bc1610d7931c60b58c7099eb138431e4c1f877e307a4b5ca3f07ce2336466896a99e71f843954cf18ce62222677c55f0b22316c43b4ced82d6004419580be99d721dc5aecb5d13b133a62a1881c99cf150c4124ce588b21cc2671c7e10e5933862128453092d337e3c5887099bb158c2b28b7899b71b643c684310e0922de51188b6974705ac1f648b9917210a45d14b87970e00ca5bac4590a8620745008a3510a22dd266cc76b0eca13ac2634cd780da0bfa618c0711861236646c802699ab157c669c0710b2133462178704999f0b7c45948b5982a1c12459c8b51165333622c85b8999728bc60b8590999301c417f4cc7885e30ae38289db0b1d27fe2bd8c2a8fdb00cc3f688ed138227fa11ac2350476187c30e80e701d613142608b78998b0efc4474cc3906a01c40db83290601262650f89888763103c27a844c875f0ec401483ae998315d431b4cbf80b202aa65ec4ff09f61c5a65dc7f9197307c439c4c9588ee325265bc501088d32d639d87f903e532ce6588ae90bfa2b92658c5ff0c222c2a657c501089932966528caf14d21d3c5754caf8ea61d345394cad961a1d045874cab95ea1d4459d4ca5994a2cda654c6eb0e35329e58b85f7160d3296578875114f1328e6508aed0ea229d2650c7430e8a29a25ccc64f17310e961d2831a993f11b439b4c9d908a16b264dc8050075322e333888c928f322c4a34bd78ff22f5a64cc27b005d325e164822a930728244c14c958fee1cda649c7810e2d324633486b8935309e401748cf919e26a42dc4c8f90de32366028a24991728a44944c898ce63154643cbfb0b71321650d89ac99072eac2dc4c81946a26a263fc2bb041925765f689d4879300cc1e488eb13fa257263ec5490a0d31ee22c872a98f31bb44254c7782060182623c50f188d31d61738391063123be4e188c38066230c4774c7386f20d12638c5430d7931be4f08a3512f9310e2bd8c429897312c2cb499f933e28a44e348c7918e2602636c40d08f531ae42687e9111131a6081836a98cf1ee40174931919a24c2495ca1b1255319660289d498c731744394c618cee224262fc4430e2d31765ae894898b72d744d04c598fae1b5c3954c578dae1cc262ac673109e2232629c46f0e6d31464448c4f980a2712626c2a50075312e4d086bf118f231c4e44ba1974228ca624cc4512c5311e2888888988b28a44a34c438d1e174a620c97f13af28a44eb4905939e241261fc4430e35242650f8908987b223428e888a91cf00cc07788e71217288c4854c3b89ba18ea61cc5b90a36222261bc7dd111130d61cd8364925b0c5c38e48c9925a0f944648966986711140174c318abe164a617c37310e530b6464892c98571a74614c4db0c79309e3df802e984b28a451348c5918a289c4394c23980a2512610c5f710a9307e336888c983b1a842ec4c1b8f9a1ce260cc4dd0c79253e466894e982f232c4d24c158b26276e4ed8a091345304e1808c11934a303e4e7894c981b25fc605ca29133d30261998854980f2eb44a54c05946a28ca601c8470631300634f85d8924b28644924951919e25425ffc46f17e92616465898497fb11742dc851d0e552fee4d68a1b14712fe6237873a97ef23a44bcca1912f119ee42885670cf611742dc4bf58ae617d42ea4bf388de17fc39d88450ba92fc6487893993fa24e25f7c2db06f20bf25f6ca3513c12fae217870897d31b5c38343a1874200ba5f3c5730bee174a5f2c28304792f8e20084e9098e10d44c48a1f12dd2f8638d87190a061eec0174bdf8e361c642818446979f14c45e74bdd900e14c401d4bdb84a21dfa5ecc6d90f061d925ebc7f700752f5636c878b0ec52f4e36c878b16d61d8c5e8ca2513e328d44f84bcf855200ea5e6c4f90c752f2e42483550c6d2f26080803a978f09041b34bc587aa0f4c01d4bc38de2212a5e0ca5300e22a324f3ca0913cd2d865b08004977f018c2c84bbd83521c725ddc12f005d2ee61ea86a911352ede0c1815a976b04b41b24bb386ca056431b4bb1820618da5d7c52b00752eb646489da97572e844d44ba98d4a2e9e351803a974b1bcc4254ba3916e00125d0c8cf13392dde00281b916ed2e7e31d8b9d8b062e6e2c0800c973319340174b97873e2dca5cac39f073a00ba5c9c2ed17230bbc0064b8f8ef21dfc13e8b8d89f200ba5c5c0fb16e52e2626a802e970f239c5c2c02711b722e446d4b838f9e1cb2459c8b300092e0637c84dd0ef92dfe37c86fb00192df60358b7b80e62de60028b77804e22cc50f88d896eb27843954b738f6a1ecc0174b7189b61a8c31a4b6f85ce0e441b24b6d8f2a2dae1c1887096d311bc2e84b67885e2ba25b2c8510e5511962328b6389ae107a5b0c033116e288c4734b5f91ce00ca5aec8c714552d6e209840f0eed2d662be857f00192d5e0f6873a96ab10f42d64b5383820c725a8c11d005d) (ReplayFast.packedGroup 6 0x248650c892091fb286447e48f3943223ca46aca1911a921ae511886a8dd3288c374498b9446262a49aca231269247e511891e9223287c4884933943e24ca47cca1f11f123b650d88ec932728a450841939452064a4b6ca291371254e514895291d728d44754957946a26da134c96d04d1250e4b68956920f25b44834119939e046249ec9cf1375246e4e789b090d728844354911943a21aa421ca17108523b6509884291d7283c42148e3942a210a374c9d30dd115c64cd85708a3f264c28f42e592860b92134c93d04d1064e48d81928233244408c403391da00ca46fc8eb0065009e471802691bb237401348c191be009a002c8c1000922fe45f8004917b22f400248bb91760012746c505005d2f6e37d8bda846b219c11a4d978e82365a6a4c84f1a9138564288e149a371d4468d4da38f2a368a6e2c6d71b89331e3a18cc697fb21445fe4d2f80ba34ba67ac58319e9362e3a38d8a9ab7160c6ad4bd390b22f4a732c6ed1cc936de4278db698b3213462c4cc590c63312702c7411c0938be19d8e2e986b0b9c61a4d2d8e8a34b265dc6f719753a2e37b8b569d13215c5b54bd590b22f5271bc26d1c6d38861978c7497cb0cb4710425b84b62f926e3c4f51b8d3a1e0e081cb04a93a1613582d29d0705ac19383e69d0304b43328e7f805a0eda73ec4770e7d39ee519888a9cf3136c3bb4e7789b61bcc3fe87769413103439d49f7941227da73ac46f0bf612b2739c01901c539c60ee84510e7539be6028d029cdb1dcc31d494994362522735c67d15f127ce51489f29cd3083c39c4e6788821c7a732c7af0eee13d438b4e6382a60d92730c7a90f5600ba72fc24906c5239647280329cbb09c412a4d3588b234d272dc4f50e3939661c588729caf19e44464e5580da0e2c17f4e53832e0d8a470c02713822382728c67d0ace16e2727c83d0e09393642c8e4b8f0a21c26a4c5431a9236da724c2ad0455281e5038a091395391e61289aa9c23384440e4e459a06390e6468d5c9c83215c43848db91a622de45b8004857b0af401388db128125ce50c89729c7f093c1b14e3d80c60bfa4b8ca2312e126b650d89ad0b7938ee3c18b009c73014408e80929c6f065c0ec4e35833e06741b14e338f9a114439b4e319466207a717c0190c2a0382716c85b10dd38ae1b382ed04a938a627c87c69c4f1f844444e2584a20d8a711c4670ba938860e78c749b130bbc6c44e1f88ce174270ec69f1135386e15681dd044138662bd884a82fb051c08d817c9c2b38543954d47903a27866a389e09c2f159c57c4e15907a16fa709c81f1c2321c4707cc251405383622087169c170dac1b1811f171d319e01988e511a11f0e3dd8c668f831f0401687c29a5f017c6974e0990b22f624bbca1f12ed381e383870d0db610ca702c6d7109a1f5c3964cfd99fa340a701c74f1a1538064458dff877e2a726fecaa3109e2aca6fdcb43109e2c3a6fcc02b00521f121edc15502b22f9a1ecc3db006a0f626fbca2b139221cc08a86b89beb1a1c4464df388f2148c298882c9be30a8c12a4def8cb2195c0174ded843a12da6f5c6710d7a14342dc4de9805600b41d64de78a861f3c3a38785103937962ee8d069bc70c7418c8129011d3786562837315b5331e36b8cc6985715842f48c2a942328444214ddf83861c626eec2a503e5376e35486a7007537662f485611a11375e08f802e9bab0b6c54d4dd3864a2a726e1c5731b8537260db8dc91a5937460aa85d89b9f00240058d849b9b18dc31c841b09c1372e36b86d91679239650f88e49b93301c17e4dc7881e13826e2c72b12ba1c12689c8431a2616e26e1c5f70b553706019809f11d627f447f4dbf85b60bf26dec58f13b61c226c3c8511b0d30363a0842f092a30342c74dbb945621da6dcc8590f1621ba6dbc85719e136d642b886e9b670aec4124db18e821c126d7c3150e3536b63ca842f1b5721bc6d4cc5b0b1d268650d89a09b4f16dc24c4da58bca34926d1c74d10de36865ae870693b3286c4ec4901943624026cfcd931475367619e88549b371dd431e4d9985760faa6cbc8570f2a31646a6886e9303286c4c04d5f8bea357a6cac0830635364e4f3872a99eb002402b8cf49b23217c4454d8f80ba04126c6c00908ea02ac2ec4d8b8dae1e546684a279452289a6c4c05706c9361e2dc872b13ce26ba6c2c2f11095360e6ba89669b031d044268c591a3a223268fc5e31a3d35fe68e88889afb0aec3c18ce69af707b439c4d798f9a1dda513ca2710dd35de1c188729aeb28245034d738a8612526b8c2eb109535be2b985d0981f1bac0e7871a934b269460782fe9adb0efc4454d6b8f0635926b4c7d708b2321c4444d67800e002c2c24d658db21c1a474c8e90065358e62786b89ac31afc4e6c9cf1399357e2b98b689abb21643c2886e9ab700240818cf497a32f443b24d59909213745c0835f0c79355e6a886b89aab0db44394d5390ba0de44394c2f90ba30ba6a8cc811389353e3eb88889a9b2fb45124d4b9462253c17e4d49903a28ce5198d47946a28026a2c8110eed350e17383649a8332344394d3f991a222269ec6b91a7721cc69ccc25138d34de3e78d358dbe1caa698c0631a61232e46589cc9a67020c18f4d31884216b2697cd15109534b60db8be89a07217c6814bf797ee00ca695c46f0bfe12d2694c5ff10a9)) (q (ReplayFast.packedGroup 6 0x3bc03583029fef30f47faca371fe730946a94ff180e60c0a7f7c2db1f360bfc03580ee9fdb159403585909fd7279c4714c398d0a30e27f4c51b0b71321e3428c8718d53efe33b8fbe9fcf1b645494fe5952a1f5c5484fe395261f4454a4fe193162d7a7efc6dd0db622da7eec6731f413f6e59687d116553f666698fd78ac6159445b4fc5929a305c4a58bad0bd63f127eac4210e353f4e37687189fa31bac798847517bd3f3e0ce82529e270f1c7894fa586de3e927e6c55f162d26964d28cf89f9703bc1a24fc98c0211bc2ea4fc78de62fe27e2c42f0ea2163c41e8bea9f870a2414982069f83108438e4fbf988e1ada7dec9c71a413eee217870c9f731f5c56c4fb781de2fc411f4fb5966e1f4459a4fb395b61f4456e4fb18db22c427d7c42f0b2d0dd61ba81b31b7d3eb62ff84b69f57207c40e82b31dd93ea6486890f127208fc45d85630dca23b27d3cd7513453e960388e8318920bfa7d1cb730df6091c3bc4fa18abe16f27cfc36f02c60f9a7cec55f11d93e6e16d837700e60bfa7ccc2ff021e0d127cbc90b126a08fc1a4804101dd3e5637687b10e393e4e008849a9f231bac38c4f8f8f2e150440e4f8d836e1c3279eca3f119a28dc4a98a3912920b6c1df836f1e793e2e08788e7851e239a479c04111e53e262958dc69f0f1fbc39b4f85928628fa7c1c9a10842164a609c405086924566038300855f01c46098cd284d3102c51b896d147e08d437384c109861d7445b88b311b22d7c1ba81b3055e09a2273c40b18461b6436e88b7000a24544c8816d0d76139c28584c89f03158c2b288b29eff0ce45224f7d8a8617bc35b4f7b8ac22a82669c5eb19a53de614288e49eef15bc45d4f758cda2a927b9c3ff08c53dc63c18f6f8a861f4440e4f6d8bde00440b580bc890f121c24286b69a63275c62287091a620c027b5c6e50ada264a7b4c16d0d7d3d9e0f181e116c13d961b782fe8a7b14f435b4f638e361c5c13d81d29ec30aec1f241e9841a082c0c381e89ebf0aec4fe4f5d954a19b45534f5b8ade15b40748b609eb32d142a18aee9eaf13244c488d89e4717742af8a39147a26846428f2311d93d564cf858e9ea7273435b4f518fae31446904f4f884206a46544f4d83e6002c0ca8bde9e9716e46a88d1e9e933d2457d85df15d13d262ee85e315c53d1e2af8d689e8b2fec4444f43919a28fa7a0c4591b0d3cfe15d832507c93cf617f83451d060f9c0868041026623ce077807711e6243279dc6df0fc2264c79cca3711113cde29884789e6b16e448d8a3d1d793cce22187ad0e2d3cc637587369e5f0aec6734f2d8dd61c5a795c3c7078a2e1a794c8b711f6027a793cb27161a19a458d4f258cd22a92791c9cd0b72102435b4977886a00144ba4409881214342c8858f00d6121427689769e430b6c4c94f1f92ae27c411a87649e3b0b7445d890c9e372c1c4278af69e33213c5844f179676213c5864f158dae1b7478543a7874e2dca4bbc43512de25dc45986e308c13c4e1e28dc09e232a8c2ee8aa69e1f264c51b4f0d9182245a785c51308c200144bd4f098862163a783ca8b0cd22a22782cafb15f219a457b4f03922605b2611c3bf1436308c4464f019dfe3be250dc36f14353bfe431886115793bf64318ef89df73bec77e8b190cfa2c2a77ec66d0ce62c2277dcb31162e19a45924ef99d822a6a77bc2430ef53bd62d6840d0ba93bce292852f09693bc600684190ba93bbe1288e0a9ddb150429d8b869dd7129c4164ee981160e8c18d4ee7955a1e2c5544ee5888a1c72771c2a3054e069a770c1f10e7d3b7e1288e610ef13b7673087769db700e42958ed98efe283c1294ed790ba21645624ed58a5e14ac20f4ed394b6295c6f38a4a9da3055c0574ecf8a4a1562766c16b0d753b2e52d8db314813b2629784809d8f216c42c8b1e99c71b7c4268ce29d8b2a6c7608ec3909a2aaa760cdff11193ade75b8ebf96921e2c59d4ebd955e340c5564ebb8f9e1d8a75cc15302093ade5a48eb316753ad66e5878b0e093ace36c87049d2f3a5c5a2878b166d3a4e3768a211d253ac65158981154e298c5228a9f0bde3abe2a1801109313ab629988111d5700d43574ea98df63a9e174884a9d4b217442b8aca9d4715dc37c884a9d43055c0584e9f8dea1cda74ec2e91096066c18c4e9b86360c8417481d49d33298c1958a449d2f1e143ca8b349d2b179435c4e938aea1bb421e84dd0b5e1ddc507863b0f5e2d42514caa9145229fa748c00b0346137c3bf4e8f8b5a04ac2d44e8585d615e44254a218c8e28826e4c85b10ba2af2168c2d104ee09ac3bc4a1f800e0bac50f4d8d90ba354c4378795151d34461bc885d0f2a28a462e887099df00ac0824c598eee283c3e549d3832e274a51ac6ed0ef21c640d189d2945306dc5f74a238e8229d2510c6230c96283c0174a1f8106287618e831b04f2075250dc2db14330c9450bc1b705f928563768575087a284e26e841e9423182c42a4a0f8eee09c43bf49fd82d60cac1f649d384da074a4e7c1b517d127063a28dc89377177467749b98afa36324dbc5df1a2126c63a08c589337216466f495f852e3a12013c95f004d00164af80049233257c48c48f792be23da019c9c1006522fe4e088be91af270446b48df93fa237a460c9fd118122f64fe88bc931f27f44c742e594320b9245dca191175) (ReplayFast.packedGroup 6 0x6dc6e98c132066307c7df4c13934225c47eb88ed182616526e9c8630bd240c42c88fd72065367e43183bf078a0f1c60f8fbf02761ae261fcd53145e27345128c0514560de416d894905fe218c1df83c5078e21542ed8f0291e70de416d83291aa628ac4a482ff00e22a82010c07706f2218c16d8587004230fc33686791bfe367c6e98f991aa628ac512894912a20bfc47983449d6315cc2ba8efa9b3f218c16d8329202e19b480a4c3f8b0e218c6ff90211e7a22324dac7e908ae367c6354955888616b22f8c5690b71008603b80210be23dfc339900910a924e66948a9e8be319e433688ad06f2218c16d8329202e2abc0898d53145628944a4895105fe2fbc1ba8345068601940d580ef121e24e4602888b0fbe1f4411f41138652218c16d901706f2354c5158a2d144a25244fb895105fe2fbc1ba8065035619b443184be804301dc7fa8c3f10c622243ee888d078a0f1c6818077022625541ef858706f20b6c6a98a2b144a28bc4a4895112ae273455288df206626d449a898b0be2008409d45f18d761ae42a185410be2159c476861d0816132261fc8ad155d25564568329155e34444aa4c239aa634e435b4955915a3fd475e8aa90dda354c5158a2f129227345f78f7d035230fc54f411380ee25547fa8112936732044be411390c6223444488ad07be2abc68187dd1846354c5158a25145e25244a889cd078a0f1c2c3837910c640cc472893513663fbc758802180420b6c089810d06060d240d5823e9fdf23944d9858702763ac635d86b90a8617c2611c8631efe22b4557888d1a0622243ee87d7200e32143e683c5078e21542ed860f14b2295c46f86f311fe1cdc2289010946b04ec35e495580ee3fd403b88ad0c32255443188890f9a0ca4059857506f22abc68887d71d7a2a8c5548aab0dda3cc4629884b08a22a7c51a87530f023ac44384c1f8bb621524aac863111222342f28aaf1a061f74811832917de06ac1ba837905b60bfc1e283c710c6405c8198eed1f2e3d4c4aa4269864e40da03bca6300ee09a455844e78abe16e2158c011207909a643182db115222941588c1f04d20efc1b7832505760f944b2896312c225244a98c0505fe36fc1ba8345111a222c61e810f035604fc33687df0fa23e5c5af426990c60b6c5678ad30cda15846118a39146e28f44d088ed12da273466986d501ce187430f84b901d603a413484e715b62b5c3d690510ef9308e3369060983f218c16d8b0316422b7460f866d0ac20efc1b78a371846264c4a9896d166e1b541a182350c3a08b45a284b90f5a1df2158c61920c628e451b8a3f12a62334158905f15393ea630a88548563252443182db16062b741df836f064a3e7c1f282ff1b7e0d141a18375056201040d58fa91fdd418e30c886305b62abc8308679153a0efc1b783250576222c1f287df0fa225944b1894912a60dd417f8dbf068a0d0c020810f03563eda830c8631d8140f67c984990846118a7d1c5ff16d101de7d1807715613dd6194837706ea2e1203bc5871152229481e8f75147228dc51f8949119a01dc7b5905f877e3cfe1b78f3e9ed722a454e407792a6218c16d8b2115ba0efc1b7832507ce0f9417f8dbf068a0d0c1ba8169056201040d5807711e224cc4598f6b047d3dd6431905f077e3dd4446505f9152218c19f8ad30cda3be260fc8631642307c56e505d877e223281ec8a9207a28fc466904f1539416e2918556a07b0ca445288a91bfe218c16d888d111630f4336867915a62c841b7904f207a1f7c4b288df1292243c1bb82ff00ca03ba7d1cab120b618642c3886311523e8c79e888a9f4722a430c858710c60cfc3e6905d1f463cf679e8a9c9f4715d4324888d18aa199c8048635198216ac2d484f5081e40fc043807d16a2041401b800d1f46371a82ec8a9153a192430c858710c63cf481e888d01ca199c660505b956222a46ff50598c16400a700c8631c01415e6e1903f1981410e8218634a0ab1e9c38b505393a61df2828c9d30e313c3635c86b7026a05b42a08f0ca09f0efc826c36f1d053cf643183251e791e1e29f87871039412e37d884a81cf039c30f50498022125a823c15300c1411681f863aa087054c31d504189721dda81fc11d00a2023281ec2db06de3a0c1a2903b92a6258a7b9c01109323dcc24d48e785b60bfc1a2834300d604fc47350398f5a220266bc935047d0dde16d837719ad40de16d8fa4a06b24044e44f699dda3da2819c3c7078a2d7a818cc470a361262817c7a1139d40b61df902b86e640a60b583e6a04f02d435c44bd897a1872812c6eb18bd408e4a78a311aa53c0e7df86b911ca044c78150218cda406209dc16d11ca244a023c13b008e03ba80fc1450ce22d7a80ec6d70e8a1c2280dc94b1306125280ccff511193e6616d83791cb228ac512894912a23e6280bce5918ba395280ac6770cf20b6c1bc8d53145628944a48951180a0bfc1a28343111601944735013945e273435c50118b8216e4025809ea01f1f5c557500d807e15ac2de500b8a721af225fc3c5078e0b6c1bc8677110e23a45af88bb170a3e5c25f87910dca1d8a804c5f70c1e293a803ca2b1aa54016221871ea007110c2d4500183562de27ffc56b008e16f27fec43d0b513fee48780ee9ff304dc35c476185b628ac512894911da25441a2834303221d8411f80210366))) (q (q (ReplayFast.packedGroup 6 0x1ebc01750b181120c6a3e4c02b00521f22637cc6f093142be20b8523090142b622d845d16c142ae1d483ab005d42a6281802ea14f03ec31d50a5881a1202145c36504de0daa0c5c28b031608f2851cd4306d20a8472e50a1839e1c6284fc383064a06dc84a509d8e9e1b643e887052137380c84cc9d7140505961c3816507d9425e3ca886ea12b27644a48707212720fc17e5091998a28cc701508f89d210ca471c8e30e0942360e787b10f5e0c6418e8129005d41ce36e8f8785ba23b25bbc1b116ed365e3798f86890b0e243d0887088bf1b7416e8992828b21346cb88570f2a422442b87d7109a42344448519090a222c83981450e821b5c3ca881d11ca230c4ca897b210e14641ff84ed08be19cc2a2508d90ae422e3ca8c8e890b121442b87952113289c50144858fae1d0436b88570f2a207424290878e0a42165d68a2d10dd41ce3eb87410f2a0a441438e0513c2207a608c37905fe30442c8506b8d4e201444d5019829e02aa803c6f51fef1bdc0064f97828a2d7a72ace59107639527adc06505be0bfa789c383064e25244ec830505fa01b4032883f05ba1c1c384879f0f4210945bc4ed9803212ca5c1c6df17051ba64238ed882f705ec071451b8fde1ce225ec5d50a5e31b2101c4450e2d07fe33e8b0c8323158430f416f809e0232089c07714c502ee0c4825d047d01de0898f030d6202ec55784bd00ee184c30385fd0c220b6c1bc886302de0ca45268a4f0a361a1c33e820282df0b6c1bc85db10c605bc28d8d53145628944a48951180a06441a2888b149e04fc33e81fe82df05bc7f986e880ef3c4c03b46e992c641aa03bc37910c60b6c3748d53145628944a48951180a2fbc1ba8343068a41d444581ab027e01da374c8631fed146e2ed86850a32143c6598a4f0ea600440c89073093105be5268af715c61d4c6a98a2b145a28944808949130235d4602816e897b02ec4438d53144a30144578e00891310f400640bb90c612f42ed86130c0e17f430880bb20320b6c1bc8d53145628944a48c05154206443748a4e81770de443182db14b62c0c5898af106520644038855f017600444a58945129a23ac5158a39185a320460b888d111216e42c983c7078a0efc393851b0912401a25ec86320322abc25e8f138646215225ec3c5078e0de443182db1aa628ac512894912a2255c6028bef05fe0dd44448d0303561f745af8935047e0d240878041170a3e5c45b8f5b0979080e1018d52935b1e5440e46e9a046157c43188891a061f5c3ee86e91aa601ac5158f1313591ba6819837910c60b6c18181ab036e354c51589a111da165420286e8a10728944ab861ca103250c51841138226298a421cc17108533261938cc8a0fb157c535411390c60b6c781907d115e229c5a58adf077e0dbc1928112a0d70efc835507f881a11226b5c5750c7e16aa477c74f1ad51a264778688a0fb41ec83e40bb8022157c038832905b62684480894911da164c05d830106ee0dd421584050132400283ecaaf153a245e1928916a0c7279464285e720c541ee4578f029ad706dc6b550799822164a83bc69b0d2e00ea089c11320d5238e5d688e2a0eb218c1e287df1115309e3de8c26a0e726144a6507188561252837c5730b5541b636f89929eeb009c4cc4dbf88621e5c7c64da78f061c124b0c6eb18a5245e43183bf20d63d0c446416f86ee00441ba88630d0e1a144b0888b0fbe237c5af89171eea05bc29f8da7017925864438f2b0a7e20742788f92822725944b189611292254c60283751b7e0d140898342a0d70dbc7b0506995b2357c56850678c0a18fc2ba900296d317ec5b450658bc6418e22c90518e5620f42dc503d865640b27b9c5ef1ee540de80b902911b240c63cd886ea0530df44395027856e2092810c9c91bee14f446c501786f640563ce8870816b32144d08fa1016a33e2808c9a1190a273467c90271f41401e47288e9127e24940f482c104c60dec4384f039e0629fa7f8c32b02d60faa7f7c799103d078637181e10e593f0682887789f33103c27a84489eff40fc2d74f69877e40a279ecd390d7d32763058443193a1c6a781c0211565374e22c84949b3f235446e4cd7919a274261fc9b30929307e35b81390d7d304e2a084f110391d860d48fc08b1315842c7445388a617c225fc1690d710a3e2fc85aa846315d432485aa840b252417f402180422a9a089cc3d111606ac09f828f00ef2d7c3e88cd68043298c03b837910c60b6c010811320422a846a98a2512a230141a2888d187a222c09f81fe84072894602888b03ff0b6c512895106860a3c1a28a2b129200cc46f8b5f1276243c3b085651fae03bc0d58ff08227044c6ff419186523322089c8ad0406044c550866d155e0b6c1bc8d53145625245128951145a27dc6ba89a1110e19dc1e283c710c640cc474890b182607fc035807301de0d240c8879d056e08c44108fd711761acc47684050b1d064616d8d53144a25444318379078e01cc33b9033121619b403580ef06920f1446f8917145628bc4e68a2d13ee0efc25f8f690322162447641ff860608140ff81ab1fae16443598823155d304e16d83790cda218c5f782ff06ea3e6c0d5806b097d23ce62e82fe840723cc7bf8c3f1aa628bc4e68863144a301444482db06f228ac4a4898113422a846cf802300e60c0c10282030356) (ReplayFast.packedGroup 6 0x163a8c2c2b5230948ae3ce82b9103d48a62c0884aa44f01c4182522581361a1c2de4fe98a3a3fa261ccc81180a30e25d8c5831761488e0e4831ea4431d4c63fc011065631fa90fc4210e2d487651c8a37134230942c7921b90de324e2108c92a433217490bc37310e148560d48be8a427137431a521184a61dfa907c2bb07d94836208884aa35f1d1c36f91ae82c3058435c520b883211ea40bc81707d1482620c8480a40f040c1b452058f161c1a901c38305fd3dd67ba8546a403265c2a350878f2a421a6d5c7851b5547fe4f38a3b1b6d3d062af8f40a3fb214c11451fb8d5a174a8fcc16b1ac547de209844c99a31d3466851f58e8e33a28f9c1030c7547c66f391ef940647b66128d5ca3d7150c217881d21321c128f4cd1d1115479e2f491e5885e331c38288392109478e2098448a3c3104c8c051df9c6a07ca159c05b00b2212a0efc2b303be082a22acc81180a11543ee91dd907222228edc0e301c2013c05851d98f0220b28ebc0890b554756384883f0601474e25a90a5096d47463d7843b0eee14c420f51cf86e62a6a8e6c39b05ce0d8a8e5c7830ec5099642c8c25181620e42c78fed00e6099443c51c985762ab455987cf077e470c8e3ca3f238b23341f251c3909a36428e0c12b196e0024047503ba0760d0a8dfc2510ef946de18e8319025246da8dec2e7063246ee1cb8399005d46e617486f1063a0c6438c871b0252140c8dbc27d005d431e5f68c8120a216e42e087e9107a15a42b590c6a0a32fb46409050a36b0ccc19a801aa36703ec09751b18c2e006c2584cd58bc233528d7c5e71e8133463c18cd0a35315cc8d451ad8de21c728d5c6ed0de62aa40a28aaaa35317dc2d44f778a0a04b4017456d8ada3dda8d3c2e72161469608d8104a34725b4430861d0322223428b813d0082043c14a88df11d22d7c48788bb1fbe03b41708992a12727644a490930e1146860f78738822b14f435b86b90a7204545c34f1f90ca3c7a8cfc6ef0de200328cecd5f17fe055c055519b85d24666175800ca32f222c61e913905122d7a8cac2eb0de60ba400682e70dd2105439b426584ca273c2789193804e27ec3d151918106022c08350bb8aea42ec660518f8bba01cc25f899f19f1263e264898f121d46362a09164a15f12dc85784b2a31701540485189825202328c3c7cf1525461615c8b868be30ffc2f84fd980e205ac8af80bf1fb2234c00b5183825a04841b351818a0611228bfc8610cfa22228bec4f909c145ee30680da86a713d426f426f84de0d4a8bcc27505a545de1568224a2eb047c08251738f2a2fa28b8c26d04a545be09081069f2f143c7cb516d8de61cfa8b5c31b063e0ccc0ea516992ce35d467351678d0e0f0c44851658ce61ada5bbc38310f1273e218842916ed14662df85190b7906b65f489cf03593f0e0f18fc30e59458e04d85bd027202e28b0c1b5035b06b45bc50f38abe164c0db915f08520c04182883f05be43cc38388bb04ce23728afc1b105ba0c0260ac0711829408e8118beea2bb1bcc3ff90eca2b7053c08351598cfa340a83cc74f213d30563a8842f182a41e28abc37f03720c128aac5670cd216e28a9c6a10ba545461b782db13810e2e1c5806d0609453e3428c6aa297159c8a55079836e41e441f8beaa29b109436d8708a29719f42de514982d602e28a3d1091082334a8a2c3c122870f0c5c3514190c219f4446513f8ace19a42de4fdd909e3f7289ec6350a661dda89dc8010d46226a89cc1370272223289bc29b05a544d64268f02a2670aec1c18e12a26330944b1512f90ba21c2896c85910e544a61489128a25706340c382fca2530a141f2512788462de2892c39b063d448e42d8872a24315842c8511f857644762a18822a2370dfc0d982fca2330dfc17e826107c9445e44e83b69b3f367c009511592c630946bb5113849e1dfa888c2a907b9443e12783d306d544361c183e4a00306cc80044558d0a11542dc510b8fa23642884c38300e217ac17f894d1292305c5158591107235da883c2a306d544163ca88789f5f17b47d74fc580e23f12881c1b71b4541e60db875120f144064798870a1ff1f4470450fd83e61ce287dc7e511c943e602080eca02b0e2480a50f78aea16ba7fcc66d10c2223430f83b901ca0d920bdc61302f53e7e20084c692b319d47fc438d918225641c643bd877a3e7a1e3c863078e395a630c7dd18c143d62768d06a1e7045c67c50f18c02174a67dc78119f50d4e1a98252a1df19a468f50ed849e1de26b6c8631ad91c06612870110dd43ae3f78c528e03302c4c987010b1d43a642b8d76a1cf05640a98366a1cb025c0ae80d8923b3e0448e81baa1c726144b450e18db61b744594fc5836e3f1418050df844e08ac14c82d2a0f310bc5f58301107a41e286eccbf006e11ea86dc8570fae384a86cc45916cb1b7c5b250d7836e1d3c15d909512ca0f9286ac0e301be05240bf50d38abe33346a88d20a1a312cc82d84b6a19f17740b58cd5219b267c35c50cb885e06dc6de50c99a3e27244e38c85184a16e441c886ea18f1cc4862c09b1ecd430e03990c1886210a45bc50bf91d6289285ec7fd0dd142ee295863aa17305441eb50b79d42036485ac14d02fd3bf63398efc9d1b09ec7464ccd90a233325b2c7cf16c941be3d0838510f117ce2f9906e9acb06e46b250b38f62)) (q (ReplayFast.packedGroup 6 0x7629a8c02b011d286641a8a18a69f0c9c7ad534d84f60c7a8b9c78b22e54d2e6f787c6a693140c28285aea68f073c850871b0a0646da9a2c5cf1da14d0e2bf80aaa68304b41d9533f84fa09ec190533da05a44c490c533b82c619d48095339896212b430a801aa66f2dcc3bc5335873e0e741a8802f1732135431c5333839e0c72998c7851aba4cbe707881ca65b0484959532ba652174c2b9857f011d4ca602780aaa64f0f4c1b182a31135398e0ac8e62a64b211c39d8e9f26470a9c0f953218ca21954017531f8bc63332927c84d0fae493c702531d8c8e18ea98dcb9d26334c645a7885b16494c6642b886116454c5e5a5885716994c56128916aa6271df43bb82a304a53fbe15c8feea6230a841294e8d8886400c38b871b1d1e3a32987c33710a947764f38a3b13d2246c3eb884f0bc619cc8ee8ccca61b19cc6b45047908e21140ab9046a6171c5c38f84b70de200640e953098a52105426f530789aa00bc32280f50c6d4c16176800ca607201c44d52b3829e4aca980c78515254bfe0ac81510c6d4bf607d8368a5f711ac2e852f98032476a97bc6df0ec54bd61c282b907c943e6310861d027e43e2979c0a900194bc601d8cbb00194bbe0aa8060a5db0294053800d25d707c401d4f758ce626dc2ee855f109a215c51c8a37147a26846428c25139a341c67c85b91b6a21cc8b28431022e11743d08f74843f087c00d52e9a032174a739c33b1ce54b9e2af85df1b594b96051800ca34b1b4c0a7805723494b8e0a28a94a5c302d435c52df8c2a46c296ec831105e1d3484352db8bfe478296ccd6d191a486296bc1ed044d38262fe85d084bb216469f8db8823336e451689f71c122f5451289571aea28ac4ec8a2f0f161b6442c908719b61c1c40e881f0852062412e853b05063bb45af893513163f5c45b825b098e03ac03480e706fa1ad408c52d58d2200ea969d21925a3323482e47ed980a255c44688890c3a0a5428b87eca59f201c01d52cd9c9e25fa965c4f709c14b262ee86690d6d4b1e56c8add15ae2b3c56886d70f2a4b162af92c3a17e21ba960cac1036e2992514ca2914c54afe1928a62a57b05541eb52bb8c7a18d40908104a57300a433252b7958e1e5456052b580e249ca959c057020935ce3a6842f0bd235ca958c7430e822bc2957ca95150e2a446c58a84a5571b5c95552ad8dae36c28c3ca95230e2a42955c72b0e8a1d0453c52a98942128c2834b7b8ac606c45bd52a78a4218f431a812109fa1992290c52109e6155a952c3b10c7a18d409085010cc94a8e2f5816b219a334a8a4c071064e4522950c129076d30fe2ee855f0e8211642178543187e333294fc4b3096a13ec226529d853608a294dc1b7055d49e600c8228a4df0a9c01d525d953a40a452251e7a052293a8f2c8511555099617d8264881320f420451738e86479281bc85d206d01de0fc8076a13b1d0c8f34fc586523f1279dc783213930462b08c109dfb0f7c77e41139106044a010c2f300413ad64268f3a89971be42654d658eb23ad2679c74122e5202e3c78d6490132134679465f901200e4405465b8cb600ac32f42b18bda0ac28f2c6d723c947ae3a691eaa1af0c9486b4077910601da912c7951c2536ae42c8daaa3a31d3492e506590a24192608c2db18213bf64278efc816b178405a411385e6044a79dc85f1e7546be3e791aea0a3214482844cb8996474261cc84f1871418e42890629fa325847e84e91908e3a4277ac5771de9472e4279278a2a31b648e5511b909e489282ec86320b944261929150a0530c9c8845017864a446a78ac85d2051080e3dc82029b7f1d3c6df486990ba405a073c86901cd14f62f4853c9e17101c785440b88163c5276dc5331db533ce36f8cf29de32114778523790ba49ba817c745205d43663a390d899a31b6466851c38fc2470a8a0c84f2281452e427914a9dc31bdc77051bf8df646fa8b6c7fb22d9423e200908e9f9f0a7c7e751e18a5248da387c70f23c109be0d1826ea2e3065c8b8501980ae406294ccdad153d4a5e64f803aa52b20dc444529380c60c6a948c0070392378a947c1f30e754a360318596a51710442b98446a51321343398459092a41444be528785da212a942c57310954a0e43986b904ce44e408a52818cda1ada93fcc0b1bc949f6008832b041949ee20d84dea4f319cc6815277800e0232808ca2b202228ba7b7c7531edd49d66b3884aa4e721741bc910098d719dc635527186620c72937c37910e149b66e1804f17cd49ae0cf81f2a3cf1b5c8f35269832e0752933c39b1101319e6338012980315ec6004e4f9816275c7275265800e024a46dc01300d6236a931c3e707da0a1c15f5261882e120292fc007032a378a727ce4f0b1d49762179086a4b71b740c38706a4b3002c23c52578fea1ce292ac4210e09494e2d885ab0aee1122928c0090119493e68e8890a49b3504445524b8ea20044195816b0576150c35e89c9139624ac4c08d75041a3e4c3818ce6a493183c42a5247909e19cc2af85b91c8e36d2922c26304ce0fb2805c6772015490e4698014a4831b5c3965147864e451a7eec5dd1fb948fe3c586d913361c1c1b6923d83520c6291dc79911b139ee3e88e7b1c0548e66468db4a46f105423d52358afe212a919c29316bd385622c8e14a46322340a085bca45f0e1c439522d8856) (ReplayFast.packedGroup 6 0x34ce1758d32a97f52ec55954a5a872157ca5254bd96922d3c57a8b4d168647c459854bb94fe044c54d54b985b64202a5bc5d90ba2180c80c54b595962d3c54c949b246d52cea538b06a9632b245a78113152d3f8e7f18a98a95f13d42078446a95b2b0c3eb8ac6a9574acc31c54a99576044c54454a795ea177c58b54a58f0a2c42a51cb4915ea2d3458b8b4308b2157c36f87cf1b0d528654b949f84d22972a4ecac50f0a2b1aa4dcb490f0a2d32a4ccad1159a2b6486c8adca92f0b6c1b78344a92b2a545488a85151a47c45495493969e21345a0549180720f5aa47c57510955236207800ca9174b04540548995d62cd45398b271ede2cda620cc411f25521ea2285aaa90b11646e25483809e0032a40c083001951fe2068478a8fb2d1c3f08b40a8f70cc418d5479980a32044468839154e217c5778b3d263e2c42a3bc5e9161551d61ad884aa8e71a8ca38cb9d0c6951be59d8b0716922bd45a78b4d0db24742a36d46d10c6217c562546d9596219c5a4544580a25112a35ced71592219c5a34da796722d1c6d38b4aa8d33a5c4384eb79d6e2d3aa33cac9152e2b7c50d8a7a99df112c227800919dd5196015802d0765518e56b8383151d31966329204a8c33b5c54e8a9b155a298c1b982bb0f9e1e14709545f8b8e11e2a2ec2bb15ad50c674b94311671516e17682a528b3092c0d35431968e1e0c5a55417a82e50c2a2bcea510c62b22a2ac88d111650943eb9426a8a70aa41508778a86350c45a754519d862acaa27c8cd26ed513653193771489512e0ac81510c715126a248f03159151267818acb15822b0c0a28ac6a88f07140175445823a0412a21ca9115122a3454c8a95150a4774a204ce5a8262c5c5a18ce515e931ce16d8c7293c327846f3544195222a2454990d9150950fe0cf884a81bf037c0708123012550f65948ac315b22a448268a56a8772b1c56e8a95165a09a452d54399606157c58954378af61742a0fd41f162d50d655d855f157150ce01c803707b9504ea098dfb162d50c642b885f168d50be59a87e116654dd61999374a85b2c3459990d915d550ae1998318a8532d3c58a8673165d5036a068b0ca84f2ca43398b0ea84b2d3458986731659508e37b884aa35f46bc58b54219e864ddaa0fcb3115ea2c1c8698b42a80f35d4a034ed39da62962a0ecb3f08b22bc28d7caf5169a2d245a191af14bd37ee4268dfaa83731948e54dcb9b962cd436f8b32a8332cc458385dd162d5056a0a8b16a82f215c42c8b48a82b2cc46f28b06a82721446fd541185da3862a07cc650e0950363398b26a817502ca068a4d0bca2beaa06c5dd0bc2294aa05cb0b15ee17ac52751e5a3ca2a8aa04cb951101501e54f8aaf155a2aac6f38aa6a80b0e7c017540389f6111aa00c2e7207d4ffe2828776a7fb00bc26a8edca7f70b9c3bc87a91cc24bf68dd92fca7f305540a7836aa7ef0a941ee53f5829e015c05853f38c96370a1dac02b005a0ed2909c58124254fc60e7832d06414fbe42286eb0baa174c297920a96f72fac7f6859716f6163a892c2e722494fb62ba90bb27d7371c31d53e99a0e163c2b08b08a5af070496b53e785c623aa9f2c7fb11354f8e8cd884aa663150c99853e18f0a1d8a9efc84706394f760388a7ea7b715fc05485d8a7b31bac649c1c317bd12566ba8983103a324c24a53d7a00e3a9c00653d583960c829e9c5d10ba611dc053803a9b3f05a40b58d9ea7a302942ec53cf8dd61ce29e6c46f0e794f2e9d68736a7930ec425853c79bb6357a9e2c8331a114f0e0528060a78310bc6d453bf8dd64a5a9dec78522654eee3758e8ca77323bc3c1909aa5f729745a58eaf165d42061bc923721020d122fac5f525f54ede2d68e8f01194ed60d28e5ca76709a452b53b18f0a44029acc80526b14ebe0389100982301c455a8c1115bd4eb623a800ca7570e0c1f353a9a4de1cea9d3d0cd0b214e9649088dca747137498951c58576471451853a18576384a9cfc47700754d7e1b9902b12c630949af539d8256023a9cdc229044e09cc16953999002226a9cbc02f088a16a29c9c02b02464e4a9cac125025a4e4e2aa86d2a7231bd4006538f8a4611e2967c805259d4e366ed857d0bb14e2e23585d6a7132d0c53e8a99181e2cea983c695260d4e1e62886baa1f7067c0cc82249a27157c4278d128fcf1f9c87d5071a1ea41c29c2c08506350e861d183a0a153370c8d4812921512e265c48636a70715d46608b898c6a03ec5c4538190ae28ac6bb537f908a1dfc5078fcea6fb160c006537b87ca312417e4f558bee35ba72fc39d1cbd0df62178f5525910d1e1a5834705c20b8c1be837b16f135fe0e1871a99c71f846bf8ce2a6f31ebc7988739261206743bf537785763fc29bac1c106313cde39c8f370e754dce126803aa6e329b47af8a4ea6df1aac44d4ee5a6de0ea41d58ee4a6df212418f936b0b3a309c440536d86d20544083536b9092022c18f5369872a0e4c0174ee5908a00bc6138ee4972f21145ed8779172e09f427c87caa6cf1b644cd878b17a14d96299803aa6c70d7498853618fe21fcc01d535f8c323724439438d84ce0e328b7c36906c605448b7535d86c60d94124935b81f600ba9acc46d0e794d5e3258647005d4d562b38669199917e62b985f90b5942c60448125024e42c442485aaa40b1b64902535384f2)))) (q (q (q (ReplayFast.packedGroup 6 0x29eab10d46b2b21580ea1896031695587e34e86a100755876299880eac371a5401d561995e62c1453d8b39165e3f1452e5499a9322b6ab0bd41728de50c45578aab2c0605145545603968e2bcc5828b392c062cbab0ad4132bd55846b088eb31525584e5549545156158467598f8d14ed524e56494931e05583eb068ae50bda293ab06c5df0bc2292ab05caeb15fa17b452a56098abe2a8ab03c6d9168d37865a38adb165629645498de12a463a0aad4c6d92b52266aac3d587111158163c196038db21f448f55601950e06dc53555ff95262c0456d8b2b22922962afed1bb06c5557e2af8ccca27b1604821913d2abd57ee00683931c49528ea5994a2abf32cf45a48aef16222cac5a2951f23ba31eaafbcb91109557d65c88c78abe72e4c1b2435f8efa0d7c42555f1a3e60032712c2ed1c4957be31d95ed86ae1df2aebc2ed2bad57aea8f8888a6b718d431b84f526b557a6080836a9c63340c3e88e30abcf0bb437b92eb28b1579612281a6abc72abc4778a62abc3547c69f530d95de2d149868b2a97a321643c28bd11c95577e771880caa43548453d55dd90b22b6459f95db8706392aae7c849108a573aaecd5651545483e5a28adb241e29daaebc25106d55756173884aaba7508c00655d185ce1bdc0e081ed28b1573e01d81eb28b135966b28b5d13355736317836aab97040434a8638ab931f445575459a8b200eaae3d1bf001957163bb95591021570e6fe95b2aaff3c0cabf9581158229945408ab50fa24ee2ae0ca7115aa3cec59555bfa8a256ca755c0391d5556f62ba952d0b5556eea289448ab7305145604a2994522a6aadbc8cd2b6b2abc5318f3f1539528ea518b06ab673c0c54d55b18aea54b49f68dc7006e5112a5fd451297d56be23d85d49a8b556489e8d44a95752ac2e955ada82652faad5ca2b129228a2ad4cb5d0e09501ea038a2cab4f200c01d501ba57e406c17f55a58abe17746de55a394d62b3c54391098f2a4422ad0ca03103d51de7a48ae528ee2bdaacfc31f06320cd4047559d909218ec8218d8ea5a34b44617559b9d4a21caacccc2f191a35b2acbcea510e6538c5658a8121d22ad2acac87329c62a046bb8ab4ab27538cab38a80ab2321cc4378de10f0a2b1c6178adcab1f218c82e8fb9111156366b68a82aa4b2ca455f952515a9562e5628b4716562b6c53b903d14b1562655b83bf1599561e44695230fc255eaac2c52f08f5560e91b8a90ab032b1c0898a94aaff2b140898a92aafb015c0065301a6022a5260ec57b183955ee56183bf15b1053e0ab814f0c713f367e68b06aa07403c4444cf199e235b45649503157d55e60898a7eaaef0de453f5575810e16aa89ec4db227955ce3398aba9f733ee456e5571823e363aab7c4db0d2218d2ab6c6370c761a8c6e3556b9046098c40e4349949a29ac7af8ace851b2b649078a74847f0d241a2828d047d54d642e9534aad3354c55d556787062ad26e9ca9f154e2a8c2a18dd2aacb2a7c6668aaa9ba72a7c6e98aaaaac72bfc57b8afb263e2b8a9d2d3a5157155864248ee31739557eaac803aa74b0de454341bba74a06eaa2ed45d14e5557601d8ee10019552e34a954aaab70cb418e55598eee0a8c3be500fa01e2aaa129c77b0072094aaabc1eb034d55560df81a6aaa700d4408555190f221cc42e92b6aa9f2b1c6a98a948487200c1218778aa9b03fc006554b8c721b4c0a38104aa93072c18c5547955255160a28aaeaa8748dc54655418a5a371a96ac69525a954fea4185d4aa7b1bec9b98778aa771bec123877c99e32b845688ad528ae33c2a9cc02f2a6f0204006552d8c6a54b431d55358692538c55855339baa29faa98cb111656548c62a552f836e298aa96c15328893ade59d8b49169e3adc5ae8db8aa572b041df8ad6aa533e6422485010c69549e56483bf15bd54963f08d6caa472b141df8adaaa4306dc54b4d35a9be21cc6dc8de09a3b547c4458d1d1a69547ea8f87d70fa22cf269ac88b147635d44118b3f15e22c4c69a8b44aa3f2cfc3f08b44aa3b51046a694f2aa3734845665519865e0c6aa3ac6910a692e9e2c08ba728e90f3e1e983cf05aa0d34425550d85ce5432a8bc2a1053609fa9b2c78515b92d6e209840f0b021df4a298b5b06ba18f40ac9364974f0f4c5d35475a8ea18f2a8ac2490ef9544e5888673165554461ee94d982b25362a87cb9310953ec67d88b0caa1b0bb40eb550b908e1beca7054378d3e50daa69c2e729a55426a2982490ef21df426d8810aa0f2ab43c28aae86b31f3c899434d86b20d3413f54a9a9522c5aa82c6230eee14cc40855039b6e2aeaa6ac58129a954064258ea92331535600484dd29a953fe7818acaa9fb313c69054fb8c8a00baa4ed4f5293a21baa7ccb050abe2c52a7bcab9160e044c54354f59aa653ce54a8d5d152553c6095812d063d53be45183d6a9db35745625441a8822a52a75cb4715e62c545a090d9169553a61d093f0a9cf363c31e54e59d0a0032a71c37906e62a0aa70c0610019537e5608c2f15ad53761d0831aa9b7071400654d5a9aa18f2a6cc03702a2371c31e54d7a1563612a6ac12102a20412a69d1bb063d534621b800ca99f2ec400654cd9762484c00654cb82a200342c18636a993040c00654c79a3a470aa62cbb1291a18d2a61c03b0a5647ce2c191f2a983370c2fb804f0ba9) (ReplayFast.packedGroup 6 0x2aec55b943519995d1e57f8af72c7e2b8aba2d46b1a695d0e1e997419dde0032897d4e3225d5cfe124973aae7b2fbc53f4d9b908a040c6cd9206ae771de4423836aacf300a4b3c57398d725cba509c58114255cde58a8ad1185e2aeab9ac6a529955cceb728af2ae630294006572f95aa30bc55f536391324d8c31e524193ce35d43ed9241050a207a786cf0d1f41307e3ed8815183e2d7ab96c2492e3a2e04006572b80d6273ab94d52d21ed25ae4b591c2ae4f1b5c5f489cf0e095c962af8f38ae4716acb8f8fcaae4340fc2d5571fa07e4fb2b8ec249240d48563c1885f2bd6338c7188a3903ba0ab44ec921504413ce64318f391e43218c790571b87823bb2b8cc4dd00195c5e13c8275044155ce0438d6a9cdb03ec73692fcaa4b55cca925715899a13442405713910251ec0428b72ae230034b87c1032da627fc1e6970d879600ea9c1ca0f27054f0e2ba810305de4f0ab85c14516595c2612881a6ae0f048c092831a9c3f387c8cd5705948e29246178a5cae072c0c0a28b04a7cf2c4c0a28b149f0323647c093e711655c063d496e2adff07540cd81972dc1579617695e4adfb0bb41b456fb85420d92b7cc2db11d5340631a8d010c715bde1208362adeb3454b79c2ef10953f2e2ba85a89c4f217c713434b9732188c31282fb873a0924a8a884706d1011643186d7111628e451b89d9134227944a987090b2e163c92080451082158c1a58187117a0bec039890f1f955bc655f82db15195bbe572867315d12d7622c849890174da49ae448590162d74242508187721e0484053c380fa4f0a795c79f1b690d1e21786d70bd25b2484e87a12dde3cac5158a2513b226844f28951068d5bbe21786d7147228dc4ec89a113ca254c1a3cbeb0b1e215c48e8563030e062492088870a3a0d1c09f834a852310bc36b86770cf217a4b64909d05221e845158b7b93b226845bd429190ae1b5c2428e5911b223943f596d913c628dc920829111155b6621789d718162dea66ec5970b1e01cc66e56658f565b62795c8570cee19e478a8f2b11b2599444556ed872e072c17383189ff72a4c1bc8ac4869721042b2891d030e062492088870fd60d2c1a188df02223fea9d1c00b0df24e8ab75c55d0c6d5ba60df824704fd5b9e5618c2f15b15b9655b8c2f15995b8e26a91beace304ac01752ef85de59c4977803aadc34bf426a877cadbf1be426e966921da5942b6ec0fb0c794bf617392fd005d5b6e42286272a295b661cb82cb0492072c13f56d786563da2b6ac4bf0d6e2e1428696cb932e5b2ab69c57b02060bbcb3889ff06d65b46350824f00753bbe37d82ed1ddd5b3e8df8e2509aa4da28a1c2ef2ce126661e091428a8f009c5c289990a8d33de3f4845d0e55151e5af854719ed5b3681787a12d8d5b2e5af854702c61aeab64c79f2d725b1e5ae8db4ad8b40bc5ae96bca7074d5c9c156778df21374b3b56c3802a0832a02c2e723764d7272fd35d1cbe5012b60d0ab11013cae78a8f2aad7f26542a356bd8f420e147204a138df2284a0f1c1e30fd64902b5dcb991711599e26a85068c0b15d43029666a4d309b49345143a45e450ab5cc4310f3e1c12b5bc1690d7d3e7e28a8f9ea47f275c612923ead6b06dc90256b3984a36e2b58c54315e95abe04190f6ad5b5ab40e88b9920715ab613c87ad0dda072485584d526255aae5cc8880ad532d145958f5910395636ac68a80ad4f00dc34a8dccad4b27dc51d56a38dda1374b3e92132d4318f409090b2a7430dcc9d0569f810a0c82b4ec6e10e5515c60028570977b1e045de4f7fad164d5c7bf569b8b0635c2b3cc5752cf15a665ce8d71001959e60459678ad2f0de416d8342ad2b2e2431c88490ee60da2b49d5032d23215c558568f8fae2aaab46cc2516d55a2e9ab8cc0ad13157c550568789c247cab42ce471aed5a0e20f800cacbb5974a39551386b6135c31e4b918dda09e4a848b91207151e66029479284e470ca894bc985da0dac1558bc8a40f0bbc9035681a4ce07445cc567f8b0259f626e841f0eee14c4ae2567ba37e09440d384db0ef20a9c4084c8f991e222ab3cd3570b5d596617381032cb22ec2b3bc467083d59d60e69356ace7160431b863501f61344017567182062ec414583650c7a4d5ca7d812d09ee1992232c465001959be424836aacdb460c33250ed8fe643b271fd4531c7d53ee32094faacd747842ec566989b61fc43bb56678c7e16a2941c88d11120a545a38aef16564a0c6da56658fd62392b31c64729a559861459356acbf239449f82c0acbb135c006565b89ae00ea95cc02d2571596631e84f72376595e6a1836905420952b2ac279076d594e1978a1ca91328ac51689d91aea5844a4456518b0200ec080863cac9f2bd4598911d169959364ec89c8ac9719cc57b56499bfe2acab23c8490c520a2ab22cafb0a862b8ab21d1bb05ce567ab20cb49152643a456d55fda9a60b9c13695fcac7f1b5c63d4b91aa2a18ac5c8563d8ce62c42b13c63d2c4e0a2c177948cac772cbc2a18af2ac734da41b3563794d62c0457e8acf27722a1ab1acab7157e2ae48698ac2aaff55fca7f4b91ac4e2e44145563385460a7c39f563182c62d7a5e3c39d178d58be3f0825cac5b2d74902562ba13e28aab14c9cd1a3d589e176824506d55866b0c8a96ac4b220431d904310960d548ba56239c06)) (q (ReplayFast.packedGroup 6 0x116c22e88fd124e0db444087812f264264696492785760c9433987d70dae56948c78431124e27049bd87992289249e41d82df05ba222445d8a3911ba1e6484a48fd864a17743398b992b4a433c8c782590862237446a88fd002a08344948927181630146408fed22ce027c7ee57fd902653da689caf1165a17a45a68b13284a507468957f395822a3c0108b3aa1972a6457a8a7d1f9a432a872cfdd0d7a018c00790e49e8f5feca2888a9114e51dc6e98ac115d62ceca068afd161a218c7a34dd3a8a22acc3eb8dd315762adcbf98abe9ba71f5ca3b8e0114722794ba38a9f130210bc6e957fb914a2ababfccaf5160e47ac59857f78ce630fab33d6672d815fd63eb8acd15a22b54bf9d1dd2c7d42463eb867321215fc657f92e716815fb60e08de293c32a545468a852882278454955b7ab6e28c29dec32914894bee97d8a6ca0fb41f45348a6d2fda29da97dcad1277a2c42871cb4b05762cbc52e92fb21c627f2bf7ca81226a2a62bf6c6df1fd73fac63d4571836215c2be2d54515515e7e5548a7f15365e7c3ca912f145627646968a62aeeb3cfc1de83bb2ee95e7e5638a79152a2b740db83252045568e58195a31571386ea3b8e1b166e2bf45608aeb151e2c9c5868ad729be157c42e845905b6434c4288a2b0cea268464288ed19f216fc370979e9c3751dcbe488511c365f143ca97ed157e427455b57ed8f2a1b5c897885d145628944ec8d8b2e955f16563885d2f89386e70d8ab8afd710bc57857e98dae051458391d115e95f9e2bd86370c6a4784a5b57e5ab022d32bf1c46b08ce138499657e1854a07dabefcb4b0fae2d3aaa9c6130d9e0372082c63d141e017408280372aa55f765648b05169e5f6e5978a5d15be2a5ca93826884a71bec2bd932d0bb2482c2988252a55f4abc5475763aec62972becc5050f955e86bd08aa29d4f1bc4753571785d23a7442581a12e2d5f5ea8f87cf16915f562ba863f0c0e16a2be9c1211b1d5e5655994512a3e5f444578e0908a22abc55687851a6e279c4f28a3b140a3804bca57d1953e2abc55691f1154d31be637872aabf3504cafc8b11107a4c32b51c6ed0af65a8c7549698af9f10bc57a57cd90a210bc2ef963f2f62278a997d32f10dd56e6adc8acaaa8b55145594c0d965e2c542ee855f16962bcc22c854318195f2e5898b0313762cb2be4cb1316162b9457b97c78f2a4272be2caf1165a10bcbb58c5b1bc9386e4288afb16062b8c56785430f2a116490c8a2b145a27644c089e51aea33cc24c8c5719ce06a40078e1aad735ae455186d713b21c14214855f11da0b8c1708a63154e06b445b82bb0bba12fc0b4901f07d156e6adc8ac69c872cdc59a8b27161a390c8e557c38bee5e9abe0ca6d15a22a2419282db1a355efe0ca800caf7b2b5ca0692d0af772b34b7792d0af732134bdc8373077e32247c08af69913213422c8c88af732b3cbd98ad0a0fb41f453643b38af63aa4bdc91e10c7a18d409092b91cc20ecc0ea8c0326255e9e2bd97a70ba504deb6686d72d92213421785e905225b645f58dbd136a271c4f18a3713b2210435c81e3111a37dc7e2813702755ee62bd8ea9254a1764a5b8a13265a18dca4184d5257219940968e9aaf6f05ac05f57b5aa621f8467857b38ce626dabd8cc0b1a0d5ebe5158e40af5b2c145678ab916022bf458397a32f593716a288aa91b8a2bbc57a8acd156e5e94bd6c78b25b137165548aad085e51443c58dc50fc22acabd5c00901555ea62fe857b18865e9e2e891e126595e9657787e115e950bea178b3aaf472c043f08b06af43279463d8a9ea65b18d4996863caf3f00fc2af837310ba21cc51589a1144a0b6c66a88eb2f3b1b8c794579b9732189c3da953aae5701ccb9549f193e22802912c2b50fb64892bccc7bf038e1c72bcbcb9910f6074438e579595862b1c56287cf2f272b1c5328d0b15695e465678a831a462922bc7c52d09c124b687b9679184e24b4440578d965605ac52c4d8580161bbc6c2578b965a2c0c56e8a952292296abc4cdf91101524601b949089af00dc00484d7020a18f27dbd0390c6e375e13c8dd685070f941f3828302663eda5f8cbf101dd5e1e5538aa114fe334c5225785ad8213543bb5783951e1b5c54856838a6214b4b415781806e00d4406577fa1661db4322977e9cf3200473c577f81ea18e267ac05719ea18f427b8636aefb212ca808199001a074c07f92b90c6d5dee90992b92d415de61368b80aeef55a454456a189ba484cb5093a29f2b07347ca57758dc21b8c45b90ad203e16e2bb9c1c900193aee36f8ebaa9db53d4a76954eaee3136c5075759a1665d62bb7c4db18b103860a5815501c15db6bb594dea34b469431b576b90de21cc95b879506e62b72bb4c32d03820c82a6ec32d29b95d9e59f8b3315861e54bb2c85d10dd4ffe26a93fea9732174a5c5763960a2c5466a8a96aec30f54bafc00d2287160c8a1575d8dda59a2badc4f70c795a5e42e9696aeb31bb4a29877922e21c729c1c4db27055d5e73096689f031b5c42e887314562764b5c8a2512a226842f4842f17d642742c785970f4221042b183450686043c0c48f80adf3219cb7c57559b722c52ba6d74d15d559863129660aea700242705751a5725962ba7d0f7143a0c740e29356ae9b2ccc57e955f16195d2e5718ae5150a157cb7c57499586) (ReplayFast.packedGroup 6 0x6a47248ce697fb2b0c57f8b2915b22a44bde8a56877b0be4add8d292f4e180c1de8403154d15c65468a5329c61e5419393ae8807100c5608ad7151e5ef452a4403880628acaa797c72dc9100e4ec89a1255e606c8a38a5b1b16292a1dec2f90b6656ec30c8ab915fa2b3c5438b0329c621743ca86d70e822db416d8f81145629344ec894911da0c9c7ad8cf30e0a100c2b842f9ab760be44178833106a21542ed83bd167e2bfc5998b2915b22a446d6902915da185452b43bd906a21445868af716162b4454497c91f52479a17ccaa72b760be45618b3f15fe2ccc56c8a91161e217416d90292fe2295c7d48aec85f356ec17c883b10ba2ae456092b7156a2a0484e9029156e3ea452342f9ab760ef4aca8a2b1462268464288cd05f220f441f86d72f064b1c59b8ac1161a40a42ee8a551fda2ff453983252ee92ff659b8fa91c3615ae3a38aea85f356ec1de9595145e273451589e5190a26844ec966b108215ac5638abb15822a042ee8cf305f216422b5c84129c60b6c17082e3152a2a3c54192af151221543a086150bba341c9128bfd148610a40b588b70d7219d45af43bd95722bf457b8acf150e2c0cad194e30dae1d045b682db244a386c5158a2f14623ea44ec894911da2734466940b149a33cc2b4856b064e3a0c1bb816b037206c445b83bd1dda407c35e566bab2a28ac476855f161a2a24be48fa9302956ee44f8252a7032a748158a4499bf2ad456b8adb29c6337a682c323066a34127cecf9d14714ba65978b2716525c2c59852c1865e0cdcadd425384a62aaa91ed1d1107a36b28b9cb4f162a50a4b924f818c062152129cab104a65f12760d70315f9094e5558aa728a2094c5584dd784d20cec52e425384a622b46eb92c114fd375e19183351a0a2a6a6e2c5ff25d134165598a9d185e28c4466902d148908161938071040a4e02129c253154d0d1e2af905d057f3c8451b4253915a094c15f8b41168655ecb738ea5144a301462a8347161d0afe1298347057d2fc6566917315b50ece148831b063a51946eb434790aa17fcbf342bfa82622b4409980a8523014408e808e84a751445558253154d098e19d885484a72a6c1298855064622b430c82631e06600c960833b15325e0c5f84263b00a094c42a857b0ba24ae44569341236a5e9c70f8467195e12dc27e8665025653c4682916a84a7601495c88ad2682176c42985ff0c06098c55c8ac915822adc8b9909d158a1e0412982911501094e9d1857b1d520034175831b1096520cb35825284c7601430185ff115a18641319747052260347818a8515322a5c54181f90e860d1c968426395662aa455888ad25724d04c0288530bfe37fca2b82630bb615ec15f81f907660dcc6179599145628944d08951177e0d140728dc51d5218f48f084dd0bb2520c0068e9b85d645aa6e2d7a50e863e025dfc2d910822efc18d43b38dae0bcc30c8acd0e8645cc84e834715b61e047608ea9274628e400689d905d648f45f542bf915a4ae49a088530bfe180c2bd83b319423a6c6e2812b011e114402785d884c7601430185ff10a622b44098b0515fa2c1c56797ad149a2b8c1b98c2f25a20efcacc83b302d61d0c5158a310a3a19e43f581f913b2233447283e9127e0afc131826117d1603e85685b8b017602c54d5805902622b4c04980515762b2c5648ac10ce63dd4a2b8ef8af775eec5a78ae114be2a64bdec2db20515eeea2b97bb05b66054c0c57bb95122a5cc038a82af735eecbde87432f714b0619186193006603c5658ac9156a515caca8383145626844a49147148e0ceca9992c105f9603ec0183231e060cecba386d7301d600e55c980306766032c04d80915710a461488ab915962b2455a8a4728ae5654c0ecc5b228d0a46c068291293f2d3c56f9527293d0a4616d8ea52b2a28ac4d0981b2052292c3a18a5f05224b42c0dcacd149201c47d75819962a50a456f9817a19e2972c0ad595145623b42af91e715a1604e4db8af2b0232b0c5a08b4316522b64abd8a572dce44c4815580f95662fc6a2b8dff17e2297456f8269152d2fc66ff95332b2e538c5158a25129223b460289510aca470c1e3888b06860d1453f973d0fd602ec7cd8bf0b01b2c145838a4d159e2a1cacb9131209d6016a09980530172accc048ab12f7a2a8c54e8f751df960265828b0715ee2b3cc03c67325a160165618b411686509c9688ad8af672acc54f8aa32f662aa2c01cf031571600655d8af716162b441348a4eafff06dc9bd57fd958229945408ab527722b12bfbcb0d15122b4453693b916215fd65478783152550eea1d8b02afdf00242c1978f0c7941468288a0110455496a8f946d282657e436f97a114723af47009524af9b2bfc5488b2927662b626e9c8a91ba5344e5638b4d167e2c0c59b88630dae344aba3cad715822a3c59d8afd164e2954a45c3bf04d1521654c8af5160e2b845988a5f251310bc2a1807102d6312a872c9a1130232144e6859321ca126a8a2c6d728ee1f5cbfa89c129165d1ca4291450f321e5c217854325122aec6b696d9adb228daba3ca892fee2a12a42d4851381522e57497cd1615521636b9145085e47aca428b0aa28b2adc57296ef2e4927065718af715f64774ba349279e062b0a47ec8130dae5ff445497ef1e0653fc55d943514ca522c55f8ab50fae19cc2ee82bb1b0e))) (q (q (ReplayFast.packedGroup 6 0x1c419389a4917f2ac4555894328ee5f4445f921f15722afc55d8acb156e2b1c33990d2a43f2a9c12989432fa2504c45f8aa12d72603245fc8bf2fa2504c752894328ee094cb72921f157e2aec56586732f6a2fecba4521f84a6250cbe8941328ee487c55056e58dda1e9c38b8719295e07440e49312a43f5ae490f8aa2ad731bb4b85562180f60c6a90fcea5153a30bc51596f113421e9c90f8d06917f5f44b5c941312866054a3b82530c326024b1096e501662a9ca719597145628b45128a2f1342260464289cd15461bb445f56b992865f44a0996b904a56056a3b8abf15762b2cacb867314563214ba456b995363c0cb5c980b8dda1e9c38b8719295e07340e19312b013602457d5805a95e1c5a794c4590abe21444a48c8511da0c0caaf85bf0dc21b8c03581431e5122fe3ac8d750dfe21442af8d0708421c5c3c090b30216605445f84592abe48b42a1874719ce125433886750d7e1264c02974b9b66602a45fc95110ba2a14ba582db1fda1b8437188bd000a22fc4878975127610d401284ed047e308c09f80eeb02b157c4288d0710ba2a54578941d05b63fb4aaf84230b7e4b1433a979cafa35f4454d4a0d92622832be8caa11286094c44f8aa7301a1bb4be8580da8ee2a8c54e855f185e28ac5168a2f134226046ba89cd1a0e108438b8781153e2abc22c85430e8e48b424c8db3104a1afcc05c2b91b3d60163ed813aac43501cb10580391da5fc636f8aacaf8f07245ef57bb839e4d1c8508bdf10921ec4b5057ad8e2e5e96a57979faab245c43be577d8e8e116442e9595184628ac5168a310ce219d44c08495119a12643e687db113623941dc88d11e7e004a4a1c94315355dd6210976b9bca2a8a4a1c943154e2a746178a25180a2a8c77e8ab2ae173a94b789703985e2a72b78ca25180a5ed455956e5a52254ccadd95972f7628ac41e89a119a629fab5cd5331d4a5654b35ca2b144a3014bda8fcd16921b7c4764d8f9d4a502c84092911b1e569eb7895ba9b1f3a94ad397bb0dda1e9c41e87170842363aaddd4e315aa2a341028b30ab4f3a94acb97bb144a1b7c602953116914a465298a49149e601c52f508195f62bdc5678b07150e29341df8fd5a09e3d0c62a4b71866a3ea24a1ca9b10ba227c1298aa12522215419192a72b4646d44a1833b14fe3c445b888450aba408c6c78da983523f526c7cda92b292dc653f8f11254e569c376884b2ef654cca71885d2cd656ec0728d8f01f204841788b710076066440187192102226aaddc63d09b656542408a2b095a268421095baacd75dec376977d0e321c6c3c0842110f228ac4d095bb9a0e2a8aad3d53323ca21745578aad15461b7c3c292c49287502c4a152a7a54e211465e85570a4e4ebaad1c4b5096e429429893afa922226a948c253113e2a842ed861510a6250c9a088490b061604948800ca6833a9c9a086ed2ef65a629a0cea7244a4d041d9884705d6363c015802902421f1c9d78634a68318dc31e92b909ee19949a087c702560c6c42382eb275f523438b5225806e5e0444d815129b218dc31e92b909ee1f1c27091e78dde1c5a4a1d1e510ba538c8f388450aba160c2c080ad244a250c1dc8a45113644ec401803b001a4ebc38c90b30eda03d431c812702b54ebea9981a9038629fc5539029055e4ef4533494390ba4794a7191e70aba48948c58583108a250ca9983af06860d1411680e5275e226c89d8803007654cc4a1885d29c60d1407280ad02b6060c09386390eda1c5c2108a7f3002341c62d9594a75f211444b877f0ef2189c859812f258f052c0c05225aa665884515894911da1b7c53f8a5919922b6a8f3d4e323ce0ee444d9225258e29149d79545a276569a9d7d5332c4228ac4d0894914fe33546648ad0a58f5e0407a80ff0dda5dec859800d10964abe0cc8718a44b0ee444d86370c7a13dc332852d024e36143768803109600ec0ad80590159250e42e8943146256528f3c85d2b2a28ac4d08a7f3002407e2af97869eb70cec7d44d858c6e18f427b84e12fde3612129cab11552094c555493986e60b6c102425384a624e445095449c371e545574d8b88a214dc25649399156094a17cc3291829094e12988a305f22ac2201cb410c06185460642f995562aa455386d72b760be42018333154246d449c857b254a4a9c7d68d8b156e4adc84e4d8b90ba362a49cca9b23ca1b5c550885d153a5dac5578373145628b45178a310f2a1d044ec89cd119a4904b5c440395522aac55088550bb656ec201882f2ed628ac4d093c512724792201ca9b0dae2a84add885d080634a46c5caaf23a22a7a201d5bb15422174bb58a2b1342276417c88550bb6100c16c88410b22018c18e81a919e62aba201d5bb15422174bb58a2b0dae582447642f99b160be44179595077b28ac4d088332f0d0be6add82f91542362c1de8a5515822b5c59397bd151d0ef61de8aa10646100c55f8b2d2de22a3452987952569362eadd82f9077a0cecbcf4403864629fca9984030b172ad42b8d029148d100ea9986d729c621746a98aaf14561e543a088ed2202162c84343bd86462b0c59f8b3315222ff4688833b14e90be6add82f91a525e9c3018bfd077a20bc41a8aaf1b16100c5938abf0ae22b526c5c01d15722bf457d8acf150e568c5718a4d29c61e543a08b6d064e28ac51690951aea) (ReplayFast.packedGroup 6 0x4856557960915fe2bec57b8b0115fa1d043399214a56b4694102887b1732229c454946d254e4d0495a9587039a56faac3c57b0e321c7c3778cb70bfe174c2e8846b1bad4ad6a288a9b1e06073438c86d525694d06102864d114e22a48d2946d254e372c95a857b2682174c2e897e32f4d4d068d292a728da08144538dcb11524ad4ba39341155d549e52f8a9904d22b826e9c55f161e2c349588dd293832bfc58397a315fa4ac44e0549d9d322a72a42cb37152a296c5788fc514f14d062ed85ff290a547c9a08ab9157e2b1455b94938f0647aa9a0d2a72a3e15ec8d28aaf28a251b4b248e01147228dc51f890113ca27cc466943d13621144a5b85d90c7a025c25c91512bfd4ad6a99945128162a6c84096491f4a157c4c988eb146e2674a2a859114be01c454c52a7914a08128d2c89d0409094e54d953304a53e96c008a889c93160431e43c5966a2bbc68d8a7684a72a7411dcaa114fe2a9c7d28a44840b094c102857b047617f4457885511560f141998e490dda5ea470f884a9c93298c5588aaf15561d24a3043c5840a15ec11d85fd0ba6094c4558855115e228470483c50dda5ea4425805905e2066438d8719093a1ec4a7d91a4878b514419183c506762acc72494b0878b2ac4a9983c51c932a6ca8f94512e922a721e2cb0715322b2c52f949b256908ee1e2823b11462ff619b832f2b7d08ee1e282050af6094c11d91b510a6174c2e88bfd11624a9cbd3932d1f5a387c2358c791b8d2ff65588253040a0f144298bfd113e08ec19a83231c922aaa5fec57b2ef62ff2724ca9b15662a745538e49205b30bc898902c9baf375c9964e298e9629ea11dc3c5040a08ec42997a6847708142bd82530bfe174c2e8846b08ce08ec458932d1bae1bb44258059001a06640cf871b0e3212843c087b10eda226c1dc9137044a2ac453f8de1953656dc8974dd799ea371c270919f1e2908ee102857b0bfe17442338253078a227c5fe823b15922c145978adf152e2d3ca4995271bad2ff62bd85d30dda1e9c425871900b20664006423b878a2aac30c945104760cecad9423baa662d74550823b17fa2afcadd8a5297fb17ac7248a4696bb2d7458343c5878a2ac22c5c7171c52107a1e2caab0b16094c1028bfd1bc208141298bfd115a162c1e28d290af65decbf38cb72d4537861e2857b1bc1487e1fb822a9bc322b442a86031a5200746f097951faf3f5c3a5874714f13f5e578874914d137868dc81cf0456089c16281f697fb2ac45538a9b04a6081442a86031a5200741e2858b1bc22b645a1957b14ae6044b73837302d60cac5188a75119a2ff26f0c253040a34a41e2858b11625b946f08aad109a1f84acc8a9c9c9321345248a590fc256626f0c58b15652ff61f481cf1c91162e1e2820504a62154301857b1146227c9a043c5956208141e288ad114634a42c5820504a634a42bd86ed2ef6212c5ef819905e215ec02e805913fe11ec2ec458b9d4a501ca4e43c5840a094c42a86030bb634a430c8aa10b1622c445f8b5d04765f6c564423b97fa08ec55f95a714a508ee5ae884d28d6565c5158a2d144a28bc51889a113ee30144e688cd1f7e561c6f086790dbe1f84ac6823b156a451c523423b980a3644b7c83c50ac62d7c4c58fd7047633625aecae115322d3c5658b312f7a297a2c5cab1040a094c44f8aa110aa180c694953316ba487ca4a858b157d487e42e94072b292d762bd86ed2ef6212c5ef819905e2017402c89ff08f63002102c205115e2d7278ac4f90e2d2d765588aa3302a08145ae921f15420cbc451981b155e3c5455f85dd0ce658d67d496349e2b2aac10288a3243e2a84c0a8aaf303602cca0983df0fae606451c8a37147a321461289cd1e2a2a9a8dcc1c923713c5643485dd0ce63c54786581b9556502ca098aaf0fae606451c8a3d139a2914553867325c1605610288a31565602e0e7934730131c6c21c919aae17140438b503385b6157ca098d53243a28aca2a914f134223b48198fed0dc21b8c45b4e739aa6316c66a4e4b94a65c2c52c4013a8262d0c009981496bb08144578ab104a6487cc058ea51c961bb45ae8ab9157e2aec0bc8aca96bb2a8c129921f3016392c3768ea516ba2bfc594817916852d76129921f3016392c3768ea52a664794102801315422a9c0bcc5dd0abe48748078db680273c0c0fc86ed16623f34583941915322d346a98a2b13422604476941519aa33e47f686e10dc6108452f806311661c5c46890b3002605e47398af50a861d1c5ae4e738c2a39ca725cea52a66392cc048ac29c9747945518aab30362bec5838a8716062c04bd18db706f23234725581bb02a547cc0c8a37184a53d2c0ccdb7154d6056a4d8b490dbe4b12c05c8a30409602655f8abb286a2b2cbdacac52e1719cc75a521f915a08161028ab0917f602cb85420595362a7412988bf040a228445594132f6a487c5598aab30120c8c74c980d8c262152c04c3731bfe2abc53187d70576471c6b6521f8666487cbe8c61118115ed6a098ab32a3e5d26a8392d8ab5b073c19991b90456089c16381f69b5301c42f089a1129230c46d48304840b2a74ba497b52b5a22fc10297bb8c26098abdac8a1117d5d2645588beae171bb43d396f18e2e1c64b5cd4af20a50816a998a9b29c62a845598a7f040a291290fc6ed2f75250e1b782db0bba)) (q (ReplayFast.packedGroup 6 0x1f5c7008a3d139a28ec6ba8a3913ca26044ec82590af6186436b87412dce26c4217854317d6348422b849b104619e410080449f0b2bfc57d8acf149a59143eb816b0d7e313c6b64d13a54e2aba3bac57b0bfe174c42a932d236a14841d884b6843f0814953856b114e01dc8d288a9043e5e9c61885db0c065d1c6e295250eea2ae455f8ab5148e2a049448ab699bb10bc62541058af61be490984dd274638643278104923b1f5c36b91eb0f2e1e643a0884d10c65b6444548fdab122ba45668a8504d2292a3bad2a7040a15ac45488a7234a01dc10f97a70c063714a928c312e8e176ca2897e72c923c0c5cc81f904b25f34a9988630fae1b5c3a08e01147228fc4ec89a113ca23b44668e0515421dd42178beb0e0a061c3cb8cdd12391dd65748acd150a413c525421f8af6229c45485ff0ba6174442a932d08ce148447e83b11f5a032419e9019043e37b431b8b9910fe21ecb74827f001a1dd402c8e1891fb1bb43d687191c32016446dc19905e101de8d29413040a15ac45492a71b8a23f4a3b8c3100ee236c7c28ac315fe2ca4587957b284e2bb459988631a26150c2af94550e9a10bc19a8a3921ca28f27c2d2a7040a15ac8d28dc511fa30c445488db1e8f2a7c3a38f469a274a9c10288a9234a371447e93b311b751dc5638b3f10c63e1203bd477282650f40598d13195a3ce45618aff16522a44abd942715da2ccc431855f00ee51542a1842f0e9a28e44d08981190a41cc2c9849b08a6236a79cccad28ee1f5c8a28afd281a2bac547855f1ad22b0441b8f38a28b4ac48a24d139a262a52618c6ed0f5a1c5cbd2871891fb23f45b882050ad623f46eb84831b8a469445492a718622a6c9d9caab2403502ca098aa30fae5a8a618d40b28262cb45638b3f160650e45898add14b6509459b88630dae05ac82e8a39147a268464288ed139a3c242dc82e105c61af46f5845b116e480247ecdc5234a08142b592a7282623f44938f5b2b65249e45495251862218c49390811f723f943eb83bf27662ca2618cab9157e2aeca1a8ab5148e2a0433992a2924f1eb437687170842504c45488632102502c700964914723e944d08a7f1862291247ec483234a081495394132c9e3d6cbf997e5124e1d0447e564f9b8a469410288a9254e50f6a1e9746ab0f218c16d958715aa2b443399724a87b504ca998a9b10c6592484094551f4a28e451f855f11da233436b943caa4b4d045634dd78dda1eb4b5687189b8b4694559456ba54e469410288a9114e37142b5857b0c063e042e985d12f4e514419d833508ce11ac6eb957e9f3b2ca459f8b3d29262bb27c2cb2d158e50e45898add15e20efc6444c67877e35b47c294969807504c58b8b4316922b845988b4d15ea1f3c36f874708b243642a194a318de27943388675140a593c15d82b518cd15ae5558dc51f3a2dc42b58205234a4a9c45488a71b8a3e745598335180651dcb7281cf1fae5492b72d5a70c6a52bc38d871f108e1ef48db55a7908a16045ef456b840a4a9c8d288a9114e37147ce8ab3155e0cd47d494770ad53e7610288a7234a54cc55995a715564a9c8d2820511522acca8f94131c0228dc4a996492a66300ca368f9d16222b4454486df292e264c07296ea9f3b081445491a528264a9c559951f1c0228e4a998aa128da157cc014dc5980637147ce52db8ba64b6c2ec4f9d95362a8c8d292a7040a229ca369413115259245599455147232145578aa1147e2334a0596e51806157c7ce88a711522a745538a4526ee19cc5319565039e0cccb7c887d1cce42aab7cc3190642212414886369f3b51b4a0996491566515451f88cd2a3e50f4bf88f9cadcb300cb728dc58af618dc2bd8dc52fcd5b9654d92a7234a51b410288a91b96504c559951f114e502c7008a3914762abc5508aa315522aac4f289b10e8232142af845d08b623b417082e3148a2ab445b911b0f0649045af55a795862afc55d94352f693e76ad3953315364204b248f9d1c01374e27c87c49807081445388a9254e46945cc887f10f6374cb7283351f025be40e88c030e315be65558aa11e220cd455996f91f5215aea9287410ad55be6a8f9413165a2b1c59f8b0328722c4c56e8b45284a17746b68eb5147226845df56e59ba6081443d887f1732193445392a72dca074438c871f108a211c377942b06320c7c223801b10a60a4431e85211b8e14a425a56e59ba6081445388a9254e4694b72857b15362acca8f94512c92380451c8a3f13b227944668aaf15425be4bca977b0bd217acb738a54adf32ccc5948ad914ae2cf4668937715da5be453a577b9c0228e44f289d92f2a5ea456b977b15b55ea67008a3f119a28f44e68a3913ca5d245225795964e2cacbbdccd12dcd5d260b593770d7e150cb738a7315d65be62ff8c08adcf26c422885d10bfe2a7ab72c8a711522acc54d951f2816504c55196a39c0228f44e68aa70ce6582635c8a452b6f05ac54e55a7960e48545654cad961e32b48a28b0c9a272b1c16d8d12ab1b2b5456d94931599561e1df8d6d1f3b3e747d2534195ba4ad61df943aa42b2c5c52f8a9915c2250c5984dd3840a2e6443d864d114e22a495391a528a24ad46e995b30676073438c871f0dde3ea42234dd3a8a255fc19d8f8115662a6ca8f94512afe0cec6e5953328da380451c88ed155e485400c8dd31381) (ReplayFast.packedGroup 6 0x22243eb88ad158d004e4188cad01de22b441b866700262c5c5898b150fae34fcab44013906e20c441e8cad01de1b5c45682f31e062a8441f86d50cce143cac3947710d2250c009892722562cb24a1c83d106e2d3c5a58d6915e5249e17981790025143e2878b3130362cba287c50f124e2d3cbef8f231111249ea0582f32066004a434d47716725d341bc8e472b35143e59c8e7314a903be54d8cad1d561b7c36b88310daa199c4348ead0a1e03bc5868b11162a1eb46e291710ef1143e65682f3106221a47818837107a347436f86d7107e143c493958728ee250c618930d1691250e59d8f39166d249e17992152e8e249c56d8b2b1286392a287c2f310623c0c41b883d1a3a1b5c3338d8f2b0e51dcb24850f165a2cc4895cd6915d1143e36b883d106e143c5a78c8915e5363e41f883105e6527c948850f2b7521a665686df0dae20fc41e8831106e22941798d1d1e0621a4ac38d8f117e59ac6a98b469b1f51dc59c8b3b2f722c9a434c2f32e8e363c4344d1d95722b3c57b8afb160e3c0c84083bf2b0e32245714cad91462274550866715362a8c55886d7154e143e41e8831106e0bcc2ee9595184628ac4d08c85081216e21a3caab008a199c1798347115a228ca09850f15762c5c58988630fae222451b8c252eee22a458a450f8a1e2a6a4decac7157e1774b1a450f9542228c45694131152143cbef917292432b1455f946b15921e1428ed01310dd0f8e62d886e868f479454d8045137a2a8416d851d0cce0bccb0a83471e064d04ac3963f28ee2b945898b1716162b443a385430fae32b4431958f057e45141b783bf147228ec51e8563186225244f28d75139a57e468e872d0f0e55ac25f86bd07c644ac490563fa68202cc2af82bf166250645a68af5180630fc6188b3aab0f185400c8ef30d5e055c0a68e2e857f0afcac7534185e648549a087d72b0d585628e95daabfb1f3ca4955db913a2ac2ad8c3271489527e5978adf162a250c52e49c38f9e2c024deca9b008a2a8428e8667113e22941a3cadf162a0d1c5a74869a93e2cba391cae506de5f02345ccc91489147654d8aa11546143e2af8f84847f002400582f0828713fc2ab413f8d7a34e490c40ef962e4b4456840478dc61b8436f885d0abe03bc3ce82b910d228ac5168a25190a35d44a8813f0b7e16e40a180470fae4b620a1c51d0a1e2082023c1430d1626f44e1890b1186011c1dd9496827f1c8c393922a81df21741b782db0abe35dc5158a25134232144a88fed1176243449b823f008e03bc09f85bc9243236446e88b3124201ac17f8303064a06f2ac8cf09283e2e14ac4c0730b21507e3cc81b917d1468e2b091a29e53177c794477590a21dd20d6c74503593b5ea59941e99bf3b5c66f5455910651529afc33f26bd0df62ee837c9cf71e0c73d4455909e1152925c5ef2495321e4288c86925b5e5c4964ce390be338a17dc7b505f5542e3a1950a83c721340f154c18df25302310c5610c4150f6409943ca27b137489e50a99eee42a27ecc3271fb1239e28e88e69e1b177478647ed90c21fb24ccc857133152266529488a18f21448634d1d9bf634722c5c6ef0b15535e5ca94d6a193178c8644feb90a23faa736ce6d005d4bbe08192eea8f337eca3c554bab96552aa2ad41328a933c64418cf086fb157c1be53798dee4de26b4c84f1ad139ee42f8e7a93c31c844f04c898bc63222ab9c8832c294e8642e93a0aa6b21b4a9a54ab8af652aaa37d41728dd55c676b95909a6b3b5c69a4ba787aa2e9a838c5df20e111563428454a1a717a48694c8788ba321a4dac84d1369344e2ee8d1298cf218c63352418e824902ab0c8592bb5557e1739656972f09445cb539382564e4a671c84d19c546362ee918ca1470b9c8514205909a0812100c84f0401121642c8484aa4b1a54bbf4cf7909e33daa85c8512c7d11965ce846483c71d140f154d5805a57f2a65c5a72b6152962c394a4a9870564a6554c1908a542aa2cc2ed28b10be62f682f8a7b3002c9ec4c7b90a231ea9b3c85926cd188642d8620a29317ac8a4532580164c92939c2db24e5459e42791669dfb0cfc77e4e1f9092387a304c6092ae5389e4268e26a8bf177caaf545790065d0aa1ec7212fad44f637c913ca84f1604b3b53b38af253029bad4c317614d56a6a921298e72174639534b85d24dd2854c27d21514c762b08cd2a54f15cc2fa52938a0a4d2a944c5e326a947062ba931c9dbf1bec76f51a58de25e627e5c6491f953e7e2748f9ea2532114ab050e58a5e517a85fc5a72381080e375820286ab0d54ab84fd39106515a6fdc8831bf50d4e20783529eef09f47bb4f8585b6217485f8d529827304c21a4dc58f5a3f4a689c07313491dd60b186b5301d15ae33a845782c61ae210fc7db22521cb2102c3c10fd62242100c6731c4d04163d3975c80ef42fcaca4045840a4694953856b1152229c03b857b043e375c75487752f4e176c30188532fce21fc43d81051a262a9c0228ab9156a291c55b8ac1001a05ac217854305d60802022c205234a15ac45492a7114e087c6eb80770af63aa43ba97a72fce2e6443f887b020a344c55394511b8a180c2ed96491f0a5e9c42986030bb6011456c8aed16665a6452b842f0a86211c0b58201a526312a022c57b0fae380451c8a3d147e27944e688cd008a2b5cba48a54808b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1456f8b391696157c2ee88510dae1d046068f21168e50c420187cf13ea28147c78001903e207415c82b50a762e0c33a918f1b0e2384013845b127626442638767047a062c000872d12ba5c9a5c1c53b0f9e1d0436b88510bba157c5af8eed126a262c039918f2b1222d47cf899d0ece2fb40c58b8296cb00ec1ea8ff4880727944a48901134227642418b3916822d2c3a086d7165e17745a38da711de2d942108a7b1fb2114452e84031db100c63ba80130c322a8476b8b0d15ae2c9c59b855f0bba0e0c7908e97166a2ddc42c8dab145600c44dd4f2186ba3c82018cb37166a2164ab08a2d145e35d44fb89cd0ad600c2790cbc51fea00ec5f1cfe105de040c8874031990a2ccc4288dcb17c623b4018867105ba3c8276bc7751542004c5558aaf0f2a3b5c515886f10b221e45bb836d15b60d745e28e25206600ec12792071fc140ce01a86a51fde5d8276bc7950dae27644d08cf31b623b5c5688ad50bba5cac67c4ed7954e1e544ec8d2d1342451c76b97c914da3d6c5274ed7934227642af85dd2b123fb476b4ff5806a1a9408091432bae00347f7c4dd2ca13f86401824f28ae1be426e877e86bb1a8c89d84db10022f6c5ce94730c7a4ae4bec835d0ef53d1eaeb800c9e4321442dc900d21593b6e36b85dd0abe1d046c3845d1392281451c918d040a459c4728fef11b12f8e59b8b351d2e379c5f18eba9daf1e543a097269d834ae4bec4775914a1dd245cc2ef1cc60a2c95080608eeb29fc5588aa31542227c55988572826157c3ba8ad7164e50342ee92a31aee29545158a2f134232144e68de52e9a16e435b84210c2a362a3bac55f10ae504c409877516522b642ee8d77145628944d09073180a30e46f28fed18aa10bc1e088b88eeb1dd45534ead911a22241dc87cd1ddd1dd654e86730bba157c42b8d771456289451789a1190a41cc60289cd1fda081435b87750d7139ce37c92289c97136cb6e9756917319cc2ee855f21d228ac51789a1139a3c246f288b92d9536a601a81010c6e18f427b8e81257219941b4812b25de3634270800b04a9363626e8251001935569f38b0c99133b0458346939536229c45580450cce322434994132b1e28dc6128d1d953a30bc5584c89808a1a4c55949bd8c22215245fc85d10c62d3a434cc0b184a486c6f246e1839e46e4168c22b044e0a640fb42c3973221fc0e583190456089c17482c303ed011e3c187cf175a27dc9208fe1008d05e6376905480272aac45f88a91562004c45f86e110d226f445186df107a1b5441b97c515462a8455380450cce17746448ead1d560cbc8dc81791692602c1688edb1cca1abc1d08159029a0fea4dec8ad117d21a637088a9107a1b5441b8a89150e2a34bc188ad152e177490e88a315323f946db46e19556011433386e1065e22a445188ad10d22aec55c8ac9137a606c565486991522ac455188a3008a22b43338aa10abe21744349477191332245578d69153d322676b8b4c90d32acc5b8981a8dc301143338a8115122a1c428855f115a2a544518a9910c621a201fc5dd0dc61b8436b8831106e0dcc4398a2b145e268464289cd1bca33e4a2f8fa10d6e00fc87a8976917f2aac54d8aa3154e36a40098045154222fc6aa8a7f0abe3474b2494130cce36346eb946d155e2acca818c89147e233454f8a9d16e251326c6cda90026011455088bf1aaa29fc68e96491d5a504c7558aa9155e2a745318e4b1b1a0cd479087811ce6211c37d86f9143a3ce603d800c9e4342445594e73aa0a5e12725cab31cf62ab26d4c013154222fc6aa8a7f1b520ccc0228eab039e46e40fb822322f20b4c18c8277108e42826d4c013008a2a8445f8d551a3a2abc7a395871b1b48045594d55913a347602288bf0cce34725dfcc0b184a264c6aa8bbe85c717742af885d185e28ac51789a1190a23b44e68de519f217c417182e1097e1ae4459816b11e201d268ecab11a3a36345858ae516265cdc6c7cd391a4136365538aaf21a62a7a68eca7f15462a9c5b885dd153a29146178cdb82d6404a45fc045113e2294a09866715622a749688ab2857f18546044047a2a2336c2634013808a004c15f8a9b115e229c02340ef96761eb45a440478d26504c333804716862b649688b40808f186433386b10d26504c077883705e61b5c36f8d1d117e011cac78a39190a363458a945f15e53636a098ff52b1d011e0778837162e2d345708b4f15ea52cca2f80471356309491748bf9b1a36a445f95231622363c5774da9aa562c345758d8f911a2feca2f4d8d967622fc5a44d1d8cce1a4ca0980ef05e60ebc41f86d50d2a18444558ab32b1e044c51c8a371292309436386c11a3a363456f836f1992297419d92f89b1b0bcc1bc912f0f021c5c38c8441087206a40e681c3060600bc006806301f204ba68ec6d705e62ce46c68b36995b36a452249278d8e476a15fc04500261a4ca098667057e2bfc5878ac31686157c7908a37115e417456c42bf808a004c34994130cce0afca1a8acb114e3f4c17988ab158e21a63eb8889147254cc47642bf8026229c15f450f8e8e31ea15fc045057e004a1a3c459153d0afe3498667115e504c07782bf162e2b449688b14857f157ca0988ab057e2aca077cacf160e4b445824013808a0d1c555883f106220dc33386d7195a03bc454801315762ae455f8acb1e46) (ReplayFast.packedGroup 6 0x227400b818b145628144e48aa1002a027c3a58a62813f11642ee88510abe2ac41c18b7710e615ac41b883b1e8231ec814867113c627a4605891b2b1248b46f28fed19f216fc6098423013e099447d88ff170a22dc46f825f03ca064a00ac033002e062c5158a0513922594550801514c61d246d340158bba576c1c188730ad620dc41d8a631b4e40a41c189df245617742af8851064a0aec68989a510460fb403586b51dda2e1446c8d87043e234c22d89eb002a22cc49881de806729fc00b8aa1031628e45028033056a2acc6db8e2919c90ad624188a52ff63f5c2a18ce510460aec53e4033831600cc51c82b48f4b2d3c52f8383205220ec439475787063d7a019c01703162a8400080332ff5146698587170e3e09e413691a50dde481c0064033806610163a48a62806721b451c8a05139200cc70a81e1a19e2912019c8510dfe02cc5318ab3064a342c15d86730402459c4448205231a208c8c7883b0a7600cc47289f90f4a405c4a38404802f29fc0c589c91542146400b87471b4e078215acab31b6e2ac20f0c55f1c2a4c7c5d585dd1bca123c35b40179542062c51580010026005c45e81e0802f14640c589c912ca2a840008ed7148a05ac193807103f21774428855f0dfe33544ce89a71902241c6f59163017e005c46888d711ca27bc3ab82b507d60f0455945199542062c51c8a2b140a146473c889d113e3cf44ce8bed1d5d3cf62af85dd2b12116475789e9130a246c838945f0ce219d45578c138a86304a757cc7b106e35dc5584e79956633962ee88510ce64a547a0451995423b5c28c4c13a30a208a45ec89d1eb62bcc1c18b77225a1e0457786ed17c639e438c803b038640ca28cc1f90bba21445228071064e05ac76c899d134e2fb4483894f0a32452405f8099002e234445986e305ba1cb40c38d228d17451c52241e1913a07844d3894f15620e0c6bb883b0d15078644e8a45228e2ac20c5ca9d14fe2a9c0c581e10e923cf453141e1954e2a840c58ce5190a000479e8eaf1f3e078228cc85108b65a72202c8d111b200540d9820c83c327944288a6303c20aec192855f190a17744d0892b0dfe163c7f68405182622cc45e816311a223fc00a809f041614647b34f9f9342335279ecaa119ca32147578aa11dae268476cccd514893abea2f8e158ce62aca672cce514fd358622c8eae982722cc4b78977182615046b08a0a99cb2274558818b00022a845538e150e921d1c5318ce51daf3d6c54f4e158bba26847f688511bca451c4f28ed713be101476c84831c293b6637f897703c2298a202c85108b610143954ed78bba26847f6855f18ee3d6c70ac55f190a17744f29565153e19d463d8e1508465e7263bc9a12f0d062e64289a11542157c00080131b4e062c5468a95153217744528fdd152e025c6db885719f248740318845108e1bbc3788c770019062e5538aa11b4e00040c58e97aff62ac20c5c9a110da0e0c6f284211d2e05e498b8b4d031621ca74bc38310da505c4398a25180a36dc5594da7913e2aba6a3c0fb06d534b644f8a9499cb268480f49f5a27627d261fc32702d61af440d83ed07d60dfc1c083c32e35303679e8b769707207c6c183ec96cb1bb45f18e7916c927d67fa803a93bf1e6c2a0881d1223383c5bb400194fe0004554486b91c223644fc88b30f4a0b7c75a409d8e82177433986d70abe361c22d845d13b2268464289e5283e36fcac895891fba078c0f088dd16be027445d400180022a723bac1670d711d9e4e48a05104600c433c86772d6e4612018ca39140a272401886bc80032a8c0008aaa806322441f0882280032a9c3ba8aa10ece00c400989f5000219cc3eb918f187e21ac76d4001a8263394241800090d7298c19282bb181900062ee886d067e186453e8325057630344b289c9140a00043ac89110ce219d44ef87db16be21ac5c187970f322054667d6b717092e0e15d83250bba1d0436b855f1a5a36cc4ea89dd0d6a23ac60b83ed05ee33e24efc2bb064a1d045c188230f021ad41f683eb06da0ee44408e252e5a2e62488c325057630344e481b70abe1d042ee918f12221f6c3ec89df1a5a36fca0f8815170a58c435e49df93aa277c64089310b721ca41034911a31e0c9415d8c0d140a06dc36b855f0e8217745c18f8f1046361c3cc853b08b62e1446c88d31222333c49489ab13c63f0c1068fa116be026c00a4ccf9326117c6674c0d836e157c3a085dd13b2268449589491b7e43ccac8820d00e2490a4facaa10eea1d9c6068da713ea339636b855f0e82177457a8c3f1a8e19c433a897f12fa275c6058bed2b223394919950a9b4f260454f8d4788b235ca606caa10eea1d9c6068ab313eb19cc3eb89f4800350f4000867313eb463c76d40018e822814a1e8f8f13ea1b5c2af85dd16921e0c0004c0d89063d6c0fc85dd098e29123bac775155d10ce3eb8b830f321e5c15d83250e821b5c4ec892b13ca1c247e189b119ee07841ff843312de25d447288b3004e0f0c16f838126f52e0e84d8d2c92bb1f3c2a190d90e8e351a3b3c89d0061131e4d0890112923f62201c2b5103d00c63ba801300622a445448a87151a2a0c5478a97152a051454c8f2115222a543a085dd152653cc8c3933b023100c63ba803111610ae65a09613169d062e6468db680631dd4009833f0c3200c458a8b2f1682)) (q (ReplayFast.packedGroup 6 0x4045ce863513ce0032051c01300022d6c2a5889f0145152e17386fb04a2304c9fd87f1007604041b497012375028e000801305ce1c9c5e689ef1d562d6c009800105ce2294393854b179a028c9b089ef02060f7401d937505160d942928f77059e20b2051c9ef0206211417380a31cc6411ca058dea93df040c4228d9b13f218f22a5c727108a00045ad801305ce59945e681030a963aac127863d09aa4bf22a5c01300020b9c0828b5b114a1c9c5e68103066621542ed86f9282627bc9b083dd00764dd4a02914306ca32bc7bb854b0cce3b241b6882d1542399c9ef80631b0d399e42286d5062e086c03084b1012e157c7d089ab1cce2efc42b8b43167626dc57a4e679682604c59c4ce5ad2222224f7c01300020b9c5ad88a50e4e2f34081833310aa176cb328845006e028c4f78ce5285637ae031836d1bd538a62c1884a9a1f157c6874deb9542361e67c89a114562ac4559885710e534b608183dd00764dd41b28f772cd127be081858305ce00dc0518ce5062e481c73189ee99cb040c2c180611da24bba051c07b01460182644c36d1a81304e3f9824f27f52f36739800c96b72d6c0098105113a3c825adc01300022d6c42286f90df62e444584baba4d2075413c920697230e6c5c8971d00192e465cc92670f6639b25adc105002600043938b5b11612d966448afe96b7094400382e7073647349a5836901f62dccacf95092dfd1c9e0098727000127e626a91ba93eb1f2cbec8bcc93df040c2c182e71712450c31e834f09aa59c418d49e79daa1aba4efc58109ba3514b3e95592a0a4a92393c2e7109639cc9be4105820a227c39349af8d4a5d82393c1050026000439389df135e279a4f5d507156126be4d78aa093cf1bc43778845002600040c5919f13ce27ac19a88ff005a4ae48f98bb10a5613824f5c6f10dde211400982e727be0c648de885500f60e5c30b965908823b2438f84ff2361279e08182e728560ccc1cb96590d461a9444c803b06d60a5c14f8222935f277c37888450026000408287270316467c55385dd03a2479400982e702065964aaf86670d4a0db418b8061012e02bc7d08b71135626bc6428c2513ce2724a7586b7225a3d624efc01300020414393818b05ce212c2c189a5973a072448d48d1805623424a3cab10f762ab248dc7190e36140cb2188d180521f1a45ec95d15991eee42c89ba8e4f062c0c944cb8dda0b9c0e49708820b004c000818b05ce041439388d1117a132c42286ef0de2467c08188ff05161eec0e892b9072e530ca8b937491ff0b9cb2c81031da2557c189806089970b9c47d84cb001607245f0802b29e20e6407d92fd1a86092c1ee803709c2512a265c8fb0996234a47dc02903a22f82469d1bb005e03ecaaf48bd91a200040828727002646e4469802d0996211437788550c2e22f42208553039e46c476496590019234e17391bb237a0c6c0e882912abd132e3dc84ca91a32a8455987270026000412f87b9066a46e408282e709961b5442a8b710bb62344553867311a5235e5df8a3691a72ab45558a63153e1f843a58f4091a3073cad680d124e1132e38b84f5099522f68de88178f72399a393c105002600040c5872715651fa615d8e308e4f2a9ca0986731d7a087e51b8c251562541c6da4105802600040c582e70dda087c08281790f4e43b438c81c903a21c9ca0291bb005e2d6c1ee8e63001a160c03f92ee8e4f1354265c43b0a0257c210fc00100261bb40c59413043d097e19a825e856b1bb43d784d52ab257146a29505099618f408195c684cb0ccc9a3425f85ce46ec8de831b03a20214017421f95622a845538ab310ae157c2ee8673243a5a4a0f2c6ed05ce0724128967b0f621ebc97e418b85ce0e6c44e8141031621ec3278b992d02567c2c18103240e30d412081dfaa221c7a0c5c39b24ce309c3de87bf01f64bf461a90a304960f740ac80371b99050637687ad2d021c62077cb9904925454a84809f8c560d9a000c001154500ce3a3911c80030004555401585ba25da000caa70026000400a80331542027c56f8a8301de227c0c98add0f9e2b6a077c5dd0f9a21442af8ae10ce61fac42b87e11f722b6c37687a7020a05e487687770ef221a401d8421135604c46c68de50b7200f44ce8727215a0b74475409f8026000400a80331542027c5588da714fe1f3c2ee855f01de26846f291471fda10840a086ed1559050642880ef190a26843ec87db028216f42df867508b242b4bc38a9f030a3d6c7b14141870637040b1856b0282271c4e88c25119a205c5bb40ef8fb21f6c4e48a2b0ad62ddc40a879d0f361afc0b48b86813f2a8400a809f15661fa43f58a7f0ce6177487490cf145628bc4d08c85139a3fb47ee856b1b81027e0098001002a2ac4019c7cd114a227404f8b4d2a3e1bb43d68032813f227445287cd0dfe1f3c3eb943d01de1bb4019c033300a1dda00acaa10002004c0c58a2b1472005456a809f15be36dc570819315b6227c6ae8adc83271bb40c98bc510025dc426d8bdb0efe2e749b1419397c627d204fcad50bba2144452889d15ba2b848e5867315b6222441b8033159a1d1c7a040338f5a1bb444e8dc50e2e10e42208b91172a5aaa00ac015154d005e1458254802b004c0008033113a005c0c58a2b140a00545308d2d152e204c3a48d0b29e61e045b240158066) (ReplayFast.packedGroup 6 0x309c07d863b1b8e3d8a3f4caad153a2abc3f48a629e43399c000857b10960bbc176818b1d6a587c33380ef0c9a2e64a6b862504820d9c1dc8aa728a23c844f38ab29e4328f44e68aaf1daf348454f4ed5ac4a22042688b949d6b15ec00685d11d5f10347b14e67800215ec42582ef0316399c30185ff01222e4c73c97e70d4206047438c27073e46ca743c717110210ec5ca4e798c9e2e646138e6d839a1c62733c57b10960bbc1768855001a0cec0488bbf0d42060405585d5081a1c5c66ccc2710fa21ec8d94bbf8af617442e9841516f7406431e40ef800215ec07782e71d5231e44258e7317220034b69810313de27fc350803b2222093c90391bb072e13544fa877a81df00045bd886d01de1be437d800d15662efc6cd8e8117612efe08189ff0cce1a846e9803b06da093c90340ef81de2dec436800119b22efca08800c9c7f09e40ed4cd985de3362714c27b03b537ae2bd85d123c218d25dfc0ef16f621b44ef87811d82484c5598667177d33662bd96d3020627fc66c810313fe15ec5d88da91d023b0471f803a9ba7514443688571a825a4a6a2c29d0451345613e83b699b31a8401d824f28a6481c13e89f4977f51444368db5144a3014b494b7f8a06113a5bdc00115622dec4238b7f02062efc4ff83692da2366a5dfc87f172a13548f94b7b8af60d2c4254767885e17a42a191eb0f2e1e645bd8766869715ec17682ef001a13741a58b7310f6429a1a5d13d06963562077c0ef116123ce3768d45136e18ea077c1c50dda1eb45ca80ef1101210e04f951480030004551478f91e621ca009c84319a5000600988ad00010ae663b8a38802700044518012831f29f494d8a5e8027004c00088a9031e064e55995471555063e15c8013800222b400088a3154200044548013031e38840e481d1065e0b9c1c8831b03262ac4a0b941300c62a9c2ee8cf9133a26846028a2b10de526c33995ea83270e4417381c526ba00bc5a883cd079604ac0c9803a856b2e8467c419389b62e7a0c7c001115a00044518aa1000222a40c79413154e505c55985dd0dfe547c3398889147228dc4d08c25156221cca798cf905ee3c8a0c7c0011152004c0c98aa115562acc0c78aa6838b071415a418f8f1e063c00086ed00262efc1dc8cd92d9e26dcaeb4cd980021bb40c7878f177e0ee4a0980130dfe0ad49b4935d05b219cc53f8aaf0fae3c8c6db4bbf8bba157c90e9454936f03ec85942b5973a0ad23c7c18f10ae2aca3c6c3391f5107163d796e2835b18d431e80fb0cc9063e000810591522ac2051d0330075011e0e7942a80032a8c5508047113e07140828001008e229440980a300260b9c19f861915562ac4a0b94130abe372c55385dd031e0cd4554878d258a21bc5158a2513b226846028de51e1233e421480430f1e29f452f806f03591e3e1008aac8f1b1e2c55641c5820a011c45280a3113e504c0e28aff15f62bf458397a316022c14172c67304b907165558001008e22940518333020a204c00982e7067e1864553818fa82e47942af8dcb0bba07140c78ab1177e21bc51b8a2b13b2268467c8063063a06a438382e51565063e2ee818e85cb491c3928db6831f504c0e2818f16561e2c597418fa8260714a0b855f1b960bcc0c78ebf0f161e7c3d0867315b62efc4db8f751356271c10296d50b71063ea0b94130abe2b7c5a79429168e51f464388891d6a1e3c3c68a39146e28f464289f3139a3f742dc84bf0092116c46e88d905ca26240c78cd8838b505c2af8dcb164e2cec59c942f11ae36da023caa1014604140e2889d0c3247945558aa7155e2aa4a1885dd1562157c3a08aad0f9e357442c8dab265e28b451784290a76011c4e6856b1539304e56d978d241d2f365998ad714e62ce459a8749057621643e78e1293832d2c5a288592f951eee5938b390f762cd2393c7cf1559071605181050002504c0e2943125d2505c4e0872716862b8459d8b4d169e2d2453e943d1b722d967078e028e4f50c4a8f8673111228dc51d8c251aea36d456f8b392c462d2a0e2c72700260004173839b038a2d9455941c5800e193c5cc81c52b3d2d9608287270002004c1cd934b154e19cc0518aa10bba2aa400580072826372c17392670f0237e4acf81a9038a065c97e8dd3239a140c27f83b928960f747148039147212044ec8c85179a4b7c2564727a826028c082872728624ba4a0b8ab110de28946028c1293832d9497494131b962704609cab30ce65a4a4e0c3330abe1774a0b9413146e2efc5584727a826028c082801300020b9c1cd87271a2a1bf420c89c10fe2040407d959f24d207548e6802d0772361c60983dd154e00e42ab8deb143a018c67c899d180a2acc714c67313cd37ae55394131b0e46d44298aab096a5eca6c3cacf15fa2c0c5838b011cf629aa609c5dd28322b54601cb27165a2cac73d8a709383028c08287270dfa004c000839b2826372c173833328560c6c0d481cb1732557c933967305221e043338eab2b0e02cc743947718064734a8f83b9112251e451c89d5190a5d345e689c116052f362af85b90e0e50743a08b5b8e9a2bb2393c01300020b9c714801300020e6c051810505ce1c9c3f880fb2b3e075413d92670c5257524f3d51f11211fc6173955f06d200b401492692c851c9e009839b05ce50ac0e58b9911a6557c933850309f2))) (q (q (ReplayFast.packedGroup 6 0x199ca2880ef114a00042bd97e725723a0467183b92286467c715884b0bb24b6c176800d0c7a103407d87c30e2d338ea0b888b23865904a3e481b956235dc53f42c394562724713928284773d0400e857b0dda05e43d38c79295e43b4176877703ee20ac11440ef956608ec40d8aa70586006ca28800101de011434e86671b3e28f451f89cd119a2abc8a28aa11536218c6ff8aa91b0211446908a9f0bfe459a40dcab304760b0c00d9451000203bc02286a10d3a199c6cf8a3b147a28fc6ba89cd119a338c5579145225617fc69483231162375c8b18dff155a2a8454e916708a23f843a48a41154e17ac0b586bd10360faa8b3c4b5096613ec2ab51638fae2ae401d8abf156a0a048b1512b81de08ec16180450cce51446cf8a3f119a44ac8a25149903a150c553514596522b64abd8a7526ee295a895c0ef0476011433394511b3e28ec6ba87d7153e2a9c0198a9d1f870aec5314ecf82d62902671d4512fca451489a8aa1067a44ac6948fd70fae3c0c8a44beb866a3e02161c0010c060b0c3c3c33510a90b0e07795bf047703bc00082c30bfe30247a08ab31a520c8c11d453d957e2bec56a8a53151a0dbc664423b953a54cc54d8dff04750b0e16188b08a335d9c5a042c381de01143338fc30a322a9c61f80ef008a199c7e187870bb6146400e8ecf03f200042bd853d1d520ccc16182d10352338c5a18b0715c22d3452f8af516761b5c958816b0a862facb2686bc99c751445548aab2562338c4ea8c051b3f418454d4ce38dae2fa438487810842599a28cc01d1862247428c8aa6923b0ccc370451983f214623c3cfc301de01143338d9f03f221541998aa70a332abca288ab315423af451e89cd147635d4a8f891d148a17ac3ba8f9d11fa1d1c2a187870066338c28c956b050a05ac15e48fd91fa2ada7cecf9d15b5367e55380ef18623f0c02281f90cce302429ecab315425d1c48e92b10a7924768958ad88ecf2c9c5968ae919a22caa29ed45115662a9c29e8ab5159e2b6456e8acd15ae2a0c6ff85e9123914f65508aab155e1f5c8b39061147228ec51e89811aea27343b38a85151e17a421785430a7a126cab58d9f0d791d9e3eb8aa90ece2a7a8b3c7d7156e2a0456087678dae1d9a8b1ca65148e1d2415d8d0b26ee05ac2f58775104649141e18eeca2932adc88f8a64a26b2afc89a8b28a28b2ad489a8ad8a25755ec52b8a9104d22b0a077c0ef116144767eb8b3f14ea1d4c57650f3800215ecba897e6a15b2b348f88adaa1372b545968b2f16565584546421fa97a514410f96929c5740648cf80ab109600d40aa8e2aa02f09541b34fd9a0321fc631e92cb0c6d062e2f584c681df03bc000857b03165bd43f885ff187d3e76595978d1eb21af2790cad7164e2cdc59a8a5515d605ac2a18518987f3c8455049058c6a14d4326855a8fe303bc0c580010af61fc4a28909b0cce1a8405585d508a2241455489e99566547c66c8a39147627946ba92ab15b2405c59e4905a8a2372c0fc8c3f16862c1c5708b3b16622d3452f8b49287a1d04afe8c090e562a644f189e9181631144828fd8987f07e466c8a39147a28fc4d08901129227944e688cd181230fc57f8afd13622c0a61fd51f1b9630fc7ce8483215a26c456e8b2d152a3f6452d50ad96522b6452b8a911fb317ac7ec4f9d9f3a4ac43954c3f96662b5c5938b37151e295439585eb187d426e2bd85d3177e4064055863d0c6e00dc9655091ac6e2c0a209c4b308264a7a823cb2b168a2bbc52c924b14ed407e6528b27166e2cd45758a731a0628cc88f4fe1a98e20223f8caa101de062c000857b1f862aa47908fe1156615ec823909105ce0e6c80f83190fe20754312827b24cd4246a8f90559fba2aa2823d51f15520cd47ee5017967e29d43c18e029fc31744233800d202e3f8480fc39b1d39405e19a8fe19fc22a645a18ae1169a29f45a4943d27713f86a8f8fdd94fe2ab454e8aaf2772298a790cdcb1e422ab27e1c0011e830cec7c04f3d9732189443f824106d13c865548aab154e2abcafe8a9e9dab2b74ac68ad6873f5fd454a434d95522ab43c18aae8317062c1cf8aa083170d3437886ef108e062c07780010c0617fc0068ed50c9a193c5cc8cb7172a309c903826d0e3d3b56081857b176247cc34e85c909c2018401580949ccf073438f45198d7a313c713439f869a062c0778001073e3674377857b0de2003408185190d3a1a8401d8847014a4fbc0308d29019e399c8f98dc70a423eb275ac12901290e7e00080ef069a1bbc2bd86f1001a040c28c869d0d4200ec33388470316215419d8e6723e645f41cf4e67973221fc1209206873f040c440839f012a018404b8ab319b228e44808a7f153a2a9c8a48a4499b32aac4f3ce27155914662bd85d10ba633d4294863c869b2a84000857b10960bbc17682d9031603bc733834d0c06024428c86a103022e4cb0f8cd90cce514476a8b990c4a1c645e381a90772279a28cc5ff0af65f9c3268f63291a111c31e840d296d0d3673380010af6514442582ef05da0b640c580ef1d6a199c34e961f1e7a193c5cc8625184e2f1c28c83b905360d340d489e79566279c51c894914fe2a7452292bf1a45146600080ef1cce062c2bd884b05da0bbc75a869d1e7a193c613864d0aae003479084390a313cf62bd884b05de0bb4006818b1daa) (ReplayFast.packedGroup 6 0x34a445696170476205a077c00100f222a419b857b1a5203bc34e86a1115a08ecb0b88551fc2180c2e485c7003a0b440e6858b001a0bbc081803b19c601841ca80948b17587c1e5857b2c3e162c162843b04524da4017829f01f60d9a11dc00100f222b4350869d066e34a4454857b209608ec1f9c03b0796093cb69800d0df213745c0877f0f021f345559613169a2cec36b97f8847700042bd904b00f20cdc69488550476180c0e2801d26d20b440e6802f01f6587c1e5824f06cd03be0008079066e34a445480ef07e622b4b0b43f380020cdc69497e7115215ec42a8fe10c06007468283cb07e607dc1144d05800215ec7f092b922860b0c05592db0bb218f400680fb2402103433285050e2d0b0e01b803502020034b28825509ee58e2077c00100f222a419b8d292fce4ae42bd904b01de0b0c00e9144902f00042bd92a500f25f9c7609711240259fa161c0010af6412c03c88a9066e31e469488ad05de5f9c0e281ad8cca03ecb8c863c81df000403c83371f0101e603c80450cce03bc00081ad114a2fac40b85ff10aa2acca288aa123620b0c5538d050bd6291a8d8cb4f165e29742f582c2902f5144559881710aa176c161cfd31df228f44e68a37184a2a745588aa705865c1240bcab1102e2ad46828ad4902f51445598fd31df22ac451e89cd146e30945538d0521da291c161c16b2e7106b60008079008a199c07788a528a206b47a095b2835b2d74bee8fd31d8a04de51b8c252b2d01e60778137000217fc161857b114a215403c82e7236a0cd442581ad082611ac2338791282e3f64b7a8ab10dfa199c350803b0336205c1b691bb0aa63eb421091c3168629f45a48b3b0e8a359240bc2e72b3e03ec67147918af60b9c425904b001a040c4f786a1268a00ec030831319c506b619a82e70bfe15ec3768ea70dde3f64006869d0d42040c01d8ce323760c4440b4079826e03bc00085ff10aa2294161833d0f2201e45588ab3035a199c66c8a37184a158a0d6c5ff10aa22942bd92a50ba61744064846b08ce3eb42a984e1035901e645285ff0af6322434e86a100f23f8400686ef22fb10e47b14fe18de24a1a03cc57b05de040c052803b00c201e43e18ce31d0259548f98dc70e3d338eb7d83689913174c2e880a508ce23168cf928700191e4600081370bfe03bc42a82c3067a2294a28857b1fc2412c3c886670d3a1a843f9800d1566231455847f38df21374b0f87f32225231642b8c8890370db446247918af64a942e994272e6104de55980ef114a338c40d8001026e15ec173884b156246c4b7a920f0cce1a743508cd9241602ac51e85d5139a176c8be8acf0f222b62907c0010af65bd4173884b16f6480437e819b10a6378a900c41d083246ca8d8cd9b0cce336451e89cd153a45f655390ed21e71ae484ec16b1489366e37890f3233d338e00081370af60b9c07788a506be412c73991b10d3a1a845588aa1153e2aac5538aa9001a00ec84e9361049e1e0490389f993f21dea40dc00117d604de55980ef114a04dc5538ab1228e2a8209bca9d154203bc4528137282e338c3338cd9146e309440d4ce3858603bc452813700022ac43019417003e15ecbf385d10ba64ae48f080a5014e18f407d8e3902fe00bc07185050a020c8c671919f0e2d04de16180ef1b362a84000835f114a2a9c8b18a9d1d3204da8b1cb0514ba586454b8b3914f62bcc711c84105f1366e07788a500020d7c1618ab1154e3e0419181371541328600680a50ba904de42b8d9b15b22b345338ad7150632840db81369b37215c671caa9153e298c53f881b194610bc0db8383212628aa161c2c315652efe2638a3885872efc161800101de458c2ff8c091e822294a288fd9154e199c6718aa1225a2b6456b962f15b5338e5a08adf19c6279a5dfc00101de458c2ff8c090af63d048259451114a2ac442b8bbf0cce1a743508d2d19135b4c177810300760ee4150836919122232696c00d0156388a5dfcbbf001a2ec4740857b0ba62efc00680a92da60bbc6cd8d2d0542481a8b1cab301de229416180010af6458c17383331e82212c8be94172dea378c0e581c111a61bf4015841d0832023c18d836d156246cc33391c390e628946028cd8a36715eca5b863ca2fb00742bd82e710963aa4739917ca3630b9c739857b1d52212c4f7800ca2fb0034b69810313de27fc3508c4d00760b1c1145163a2c603ba2b1d6411b72158c56b5163954200047a088a5154e2ac48a3d12d1539412e176904aa28b0764168512d948a29fc5f8d81d21d11e465f88ad68ac736d487496410f162a3a161cab3000203bc7a088a50af60b0c24185ff18123f847ec866719b21bfc553856319c62b3c2f58a488ac728f44e68a37184a28e44d08aa719c62b3c56f8a4915b62a0c6da912d0eea334c03883890f22158c2cb912b804e25d421a4ce399c628e27ecc57b0ba2174c5df846b1fb13f860bc8c7908722e4a161caab000203bc7a088a5003a56b41af9417058628dc6128fe0a1db43b457185eb149543b62f485ef14993f864528e2a96f715ec5bd42c381de00041af8aa70af60b0c4f385db0cce2dee2e885d323c22dea1afc57b0dda05e43d394af21da0d7cb0f863c99c726846714e2b90362a72161c0ef114a0b0c4d08a9d19c72ac45508a45228e29fa161c0ef114a505ca288a2b0586)) (q (ReplayFast.packedGroup 6 0x160423e88491762079432f80a30002229c00684f301f618cc3448363048a092c017803b0a9251d2344c8450d125954365cd150e311a260e495a689e718e4145836b295e092c0cb803b235a13343e343959fc253145d8800d0dde0d74b3941e58002229c37681e50c8a53ec85996db2a2a54247f084dd2ebd07965d89213072a079407d86332166571a0f2c001072a21240e29213088e1bb405188a728261ac431c84db0aaa13cc1dc93f722220f741279453173a338c0d3878121660db40e181250da6184c5598a9d1562079442b8e411d3228945188c05119a44e41f344f38dda0dac3b98716872b484c5d888c486bb1c6c13d87168147000445380a30b150a2608083952b95028e00088a7006e504c1ae80a30512505c34483b915662a74a8f888b147228dc4f28c2529d6277c27946898202450c056815b0d96572c31b96a7295e134442484f9001a0dac0cb91ac85130004453835d006e00d4408810102621ac40e28519088e2d945e483b903ca00342c182ef18f10796a098a9d1d322acc376861905da09440f2877906d21e041b68ab110ae39045158a25146230144669503111630f41f28fe505121a245e6ccad15412f2628c810122863d1a5b2c5190dda2f7c7ca81c329f6533a28cc035006e3fba051c001114e0d7408080372826028ca0b8ab32a3e14641dc814b153a222c51c8a3713ca3094a7589df072a512a4efc6410c8a53ec6bb88731ab6023ca20836d05ce074418f4519914e04048a1919f015a056c0b98519109216041b5828b001a53ec01781972b9613e472d45198d9e18da279c1012b9618dcb5394af108a3c52051c037006a204408081c5014605cc0a590b32e7e00ba1aec0370002184c0bb80a304c6007c1ae80e102aa0cd406d939301262ec43208d5a86bb000430981770202229c8a1815b233e0d74424828b29f6053c1cac6d309e65a9a1aec61304c618f44258fe1295e0b9c7b140a3806e00d440881010dda07142aa86d30c8a53ec85982492a125cea000c0010af6031434f80451146028c2ff94370ba611ac233889d113e03bc01d83d317c638748a187cd001a0bb47f0932728620db40558f41044208ee5588a9d155e298c5b28878844350c45e68b36843f215406484b681470314451889f01460004062869f008a227410f835d187d087e00080c50d3e011444e80ef014600ec5f18c3e81df00dc5dc83d51fea5e02051c001018a1a7c022857b113a3f84bf392b901de087c11d8221014508ee00080c50d3e011444e97e72572087c1af8255072a467c6cd8e81240d08862bd8c7922760d6c4ff421f913a1a7c1e98be322860d7c8cf839481df0004062869f008a15ec7f0889d1e822dec00e80ef043e00e40fb88532735087e01d83d31c3a49bc14e91fc81df3f8401b90332449031603c8001018a03bc11040c580f222b407780c5008a199c03c88a9043d031600080ef00f20314110cbfd1a51031603c88ad00f222a44ef80ef008a199c97480c521da2ac475282210a3221bcb098b4d0f2a2cea062c0c513be01e4454800101de011434e86031792211c11d919a818b277c03c88a925d203bc0228667018a43b46508a9115322a5c9718a8e99434ba45588ea5044214646a995b8844351445128a2f180a2734a8186b72d622d32062c079000203bc02286a10d3a22a44ef803b28a2512416292c10cce15ec3018bc9108e3284178800b033e066423d82210baa03145588ea5226a0feca2987811a8221ba89acea528a20db4aa88d41944a3014a818aa916865fa45a64ca180120164ad74bc98af639cc425847b0df632824efc079115a000403c80ef008a199c454857b0dda212c4ef8bc91a820bac754832f0d3a21542e3800d09ba284cae2843b0e2a0e8419090bf2a5935061978f8097935144a7f94f72fca3c0c7e991352a0653f455b49df80f222a416c86ed01de01143338001066e2154301801d123a587c162822904560a7c15381a90ef21e0455889df2aee2a6a4efcea528a221c45158a2512923014a818b0714be2a64181c071060508ee26e89df1d8256740d6c02b00521f2a077c00117921a8434e866701de06b411d8079115a3504a18941728a22ac45599145abc236d26a0c5ff0af634a47f0878d1a5a0bbc081803b1a0b0fd46714bc9800203bc2ff81ad00f215ec7ec85d10ba622b4053846b08ce33d401d865f001a0f2c12582ed06c615ec42583f703422f22077c079047606b40778667115a087a40bcd4111111fce6a6880881df01e4456823b00025f9c95c81ad01de01e42bd96171fc20d7c1ca86ef001a040c8a1863d079613dc12a9369240d0e562bd8fe110960b9c0e9871886bf14143e341ad800201e411d81ad06be0e5435085ff0af6412c3c68d2c8b172accb098aaa86bf17fc2bd85d10ba611ac233904b0af60034a4196d307964bba0d6c23b00f200042bd835f035a1fcc1ca83f3a09600321cac6a10d3a5c34b6941ad800215ecb87904b035a1ea4b6f800c86bf08ec1af8079000215ec1ca869d0d42412c1f9439586be08ec000857b2096205a1afc001047615ec7f0835f038a31e417781ad0d421a7403c970d000208ec2bd8fe106be071463c82ef035a1a8434e807926d200ec127800d06ce137431288f2835b00042bd81ad2fcd08ee454807881df01e40008337115203bc1c88be52696) (ReplayFast.packedGroup 6 0x13cc8dd87c7072a09c490344f38002028c0f58bcd038a077c32084f923e626920efc2e711a62114378919f16e226f408188ff072e074467181de838b000445381c509e627bc8dd87cb00525c746cd49ef8c821354ae591f322220f745ed82a1001a1be43bf44f385ce13cc37d86f9001a040c4f786910d2a00ec88882a113f2338a0e2c6ed038a13cc3d894fb25fa093c3b995cb07b913cea29950909e65b841ee94fb0b063634ae54bcd979a07ac5fe8f470736162a5fec1eb01462ff46a348d38e321c5c0e481d10882234a7f2cb3f1d6a2d127e1cadb1aaa29da75ac6df0ec935563a48d0a9a8f0b9c0008b71137a2694003858302060a2c47f49a58002229c173919f134a212a5fec1c528092f360f580012fa2028a279d4532a120f74a7d869517110a26268850683d72ff40f583b90002028ca0988a705122ac455988571a8e1bb41dc885709e60aa415094530efe1e0485984dd01f635545e644f390ae071437683b907ba00dc34a8101102213cc3c087b129f65a546aac36d137a39041918a2514623014466888b1fca3ee48868fc3155d0a2600088a703d60ee4a098ab10512505c5598d478a9228dc61296411b6a53cc6bb9364851300040f583b9114e2ac4a0986ed05120aa415094530efe1e043d890b309ba53ec07d86cb0c6e199c5e6836d1cb62aca5e6cce3240e4c12365c03500722e740e195ce85130714376800103d60ee445380a305122ac4a0983dd006e1a54080881109e61e043d894fb2d2a0db44de83231566215c7208a2b144a30144458fe5179a2a8a279c6952a1253ec6aa42898c22006419d80e107ba00e414443578e9244ca0f5c1eb17f90a2630880190676474c36891da83d700040518611114e0a240f5801b06ae00e48e986cd0d8a2ec4365435783d60a2400088a701460d5c0fa84f300761a448a18fea86af0004453835683d70a2400088a70146351c01a80af03d6160c177810300c23ad467141eba33e00d401c907d001a07ac0e19458a0fb10e438b835d0f0253ecb3986671566504cb498ab11feb28dc6128a9d1d1229fa6efca912bba2cf26a3c0a300020a24453835709e600ec3489143233e1b3c6a381c311a22e7c38d8e35088257940174d479bbe1b3a5cfc8d11a291b3e89a846489e7229c30886950202450c056815b0d9e1b44b5395cb08825c54256435786ae00ec34884f286af1a545e442898002229c0518611173e0a247fa803920fa1b2c00482ef0206338c145836b076e00aca7d84e106ad1b2e8cf913905da092c1b1836b1a8e03ec365507d80721bb4127907d054e436489c8c6985de31a286cd0d91c4944e67b191358872003283ec24f0dda382c177907ca1b30bb46a39458a0fb093c3768eef0efe52347b14ff583ea1844453828900761a448a18feb09e7136c2798645187a53ea7f5d19f20fa43647f5843908821c547fa800c9fd71c6c7b189d31fd5436638b87190872274c5c98362a0fb41f438d871711a2595283ec43908822e4c0068d470e323fd6af287c69a8f274c6a3965485131a540808bc902ee450c144919f29f6591cb13835c973f000430880190676229c5cf803523b61b1c8a180b101bd2e7e9cd81f7038638d48bc822a86af092c1ab8b9e9fd70bb41b140a3814622ac0004f95a3760d447bb84f90c713d1e1738d4306c603ec08192692b3d328e6518aa89cb7215c4468c8d1c81366e13d96429aab04045d895cb2d4e18dc6c688450ef1350642b924c995b0b3c135827506c532865888ad115122c345e98b14987f1a4cb378636924f00d401c82a324de0dac1b1822501f65952479c00b1ec51a4e5d8824b048259cc00640a38002028c23ec8af0d25028e00088af000223cc321858b000223cc32194fb0146191432086230c4a1a543488667187a249c23e82e72376338c01d4c3d8dda0924859877c91e723cc5fecb8d00010f1641d885f16020f14549492796862bd45a68747294511f655894172826541c23e48f38002229c05186950cce504c49388f3282e2a845fe95eb14723214551960d0abe55925fecfcd235d11f6af58a39146e2794612847c924f000445380a30d2a199c3098bfd04c6007c88e94a31562336451c89e5293230f419a8926987b28dc6128a3913ca5104a838e8897fb0004051869511e72ff463c904b11e60bbcb8c4bfd8b02160c317862d001a2f6c88895d6971b229c2c54b65803a08aa4efc35d171a1c5a051c001115e028a4dbd6891545231642b8c8e8fe73554587468994ae296c0a28a5489e7484c5d895c7136e18e223ec4f329310e560e8964283cb53ec5c440a38002229c2c580a300020e54a7d847d07ba07944228b9d038e516a0f2c001072a19040f280a308fa0f7401c8d5b29f63f8400686ef10960d6c31e94af06b91526a8f888a88fb00041ca94fb03ca229c8a196471fc20034377884b05b20b9c23e81cd06ba1c6421087810a922c1c7e694a70cbf2d345a48dab169d1526a0b951f15562abc55686df0a9221bc51589e51546436454f4549962a2c14579855f0e8e3faa23ecab3223a505ca09951f156254745558aaf155a11f483e92fb0f0a11648998acc88fb2aac5578aad0fe635721cac001114e0794a0b80a328260e54422847d07722e741ee945b03922acc55895072a3e222c51c8a3713ca3094a4c94eb09e73a24a20447d872a)))) (q (q (q (ReplayFast.packedGroup 6 0x1141ce857b11a6450c803809f254a119476091ad250e241695c800d275a107c27b8665230658cc12a48d3808a0e74232857b013e19345ca88d308ee17442ec85ff1b12401c48248d38c9a234c3798d8c91a719344218e191ab60bb49d6907c88cb15ec5d88637200e113642582ed275a52da1cec045073a211c37a86f7001a040c8a18bb105162e621cec39d007200dc04f80451e6a11b494b8527089a234c8a1846500163a2c657933888cb2e74952846491a71134022839d007200dc79a92970ffa05044d28483013e193c5cc88d302fe591c0fc884b0c7a4fd41738e2f177d11361ce8045007200dc79a92970a4e1ff43e6814108da027c5d891df001a38d4745836d26721134281905524ce470a8f5c65f160d470ea18823b15513cd6a3b839d013e011479a8f47120a450ca0b943128de580c6da8e43145a28944fb8c05238611cc0068b9328461574314836b045a37f475e94252dde36b487f8b00a387027c48280451e8e51bcb0194311b6a28b46ba9143007200dc8e185812cb64a9420f51c3972600344258e8b0c5232941b2836b06da08b40ce873f0f9a4d9cb544905808a00e401b864d1732113cb23884b05da0bbc5c9968308e6596c4824f479cee210c7604f35873a027c0228bb12362477c006844b1e6a1f048f58f47271e14a428391bb23853d1ea3796030f8250c4a0b80451d1632947a38dfd06da46ec43984cd0a0e28b451285371aea301475e9425103a3a1c3e8963ca3d7027c022839d236251bc3e091df08962ec40068b9323fa4e3c29485070c7203ec017824506c65954af281ed1bfa47aa8fed46f286201147458ca51bfa1fa28f5d431194a1fa28efc039006e1604b2d86349e6b01141ce91b11762027c5c9800d23be3cd41cd91c3a6963d1a79ac4511096157479a47e995462a9c33987e89e6b05040f68ab31bfa51dc8e18b13284a3cd28e1caad0fa2470a8efc04517620e740068e8b013e46c40a087371c6a1f346fe839b21223b548e18b4d15322d2453e93b91675470e8488ed51fba470a1e2c8370789470ea06901ea3632ec43fe92132e81441e42590d90c52441c40751ad9792457401d439d873a22c283ec73b0e6e0a9c40749a983de1cea349c04517260034225884b20fa203c61f8693225203ec31983630a0e26a28bcceef22731ffc01d439d808a0e7489ac6f3178e19346c6cd5b200d2f1e0228bb1200d0e766c68045073a2e64b23884b17262f1c865c4692649351ea428b2c978f0e7442180451732591c4258b93013e3634a86864d172a3d1c5e393252ca211441208d470e721f3414e827f0f022f2a6a3c24128ee0a6413f878117963a1c6a38b03160e3f6e3e88b009d0f3f6c5984d479fc632946a38b1314f22cdc5a28af1036e1b6421795a49a8f351c3e88b3b0db2432a6a3caef166a10bc9668d7297973a1c557439d9b1a027c0228bb11796351c4248581001a4364407869322520d8c1ce91cd03b5436639c81f1033a57a401d507d8e7e55740ce95e89b1b011483e8d8d008a43645cc96471096210c5c98469178e1cec0f79650908719345ca8b990c9e2dcc1248842a1b301146c6848303f2027c5d88bcb1a8e160400681ed0e72203c01a829d2ba207ac5dfd40b155e2a745508aa715522a8c5598a7f155a29145df91ca9cbf215425282289a8f212c31a86371a8e2e4a5e5cbcb1092397c3d984d5110257b431c4bcb90965aec5e587b5110136360228d8d20fb1bcc8038d5b0c9a2ec27f5c7d129253636022809f1b1a193c5cc964710960bb4177800d1ab23fac5e3cb99082a18ac39b8bc7101d3fae022965103de1ce43e68fea9dab2b5c56d86d91da93fae557834d1d0f2a845538a9f155a2aa436c91ea9b4335cc5774d9b95fa2c3459d940d09cd35665b98d589b1b2ec45e685810c6a18dc6a3c41502022ff639d926f0e6d2f3623c8e8b0019027e02286eb013e15ec7f0884b05de00349d6873b0e6e46cc99281ef0a5a1374407409f813e22c248dc6eb2ee6246a509c4690872284a5c6c41500191b3e2c0800b298913ce375847913f22f7a04fc0450dd6027c01b803902822694279846d277e149c5c688d326722ec422086cf172a38d25c6c6eb1cf207b4a3844f3807213cc46986ca934b14b4294873691a719345ca91de8d972ec431a85812f7e569a0a0c7390a621cea04fc0450dd6234c36589a50282027a4d2c6eb134a2e641ae96470872543a4d2c9ef01f6309c38b89a51101027e3d68dc5171a21fc4e9809f0ef91b2e3758e79171a27bc08080fb0076309c36587171fc253125c6c7ad20721c5c4d2c4411729234e02286eb11a62f345c6814113492f3602286eb0c9a2e64b23884b06ba111ca3f9324971b1bac5d889ef01f6309c38c87171d0e51fc4fcd7bf0e7527be31c8dcd09ea3c524d2c7ad1b8a5ae438b48d3808a13ce37593d91cf22ec400696730f7e3a1a23ec38308f9011602288a1000111f6a188dcb10f2368411043958c7a040c1ad919f109507ae19d927883bf0e0c54e41c58a5212b206fc02d0c822e22051c0190676037a022c00111560004051868f008a229c2c5857b0d1e38242fe8fe1038a322423395f51fb107162bd8fe10d1e38242fe8deb23c253ec31e8103001a467c206835c8147000423e8001115e00044558001171a07ac5e681c50146000445381df11a2) (ReplayFast.packedGroup 6 0x704232513585da1cdc39d87cd033a0da41b68f49956637f4a0b888b1e6b28dc6128873156139fe051809f057222941768045195a0f346d4857b1bfa040460e94170772392c1b4819d0e721f3479a8ab2994332845824e4b9d023734714c02b1cfd307605182ed05722294022809f07721fbc1288edf22ba1ce43bc80fb195a07b43c087a706d20f34714836d0af630745594ca1965e177458a4c1d9bfa2ac472d88d3954e0b0e3398aa28147011415c8b9d01461fdc4d287370c7a11cca6440a38572229404f8045195a0f340aa81010586505c1dc95d51b52536431e82d905de12e400684150e6e4c9460e87cd1bfa2a844698ab31942392c2ed8f490146502a725c88b19422aa451c8a370abe23b4380960691a7209c38b42c3914a0b0c5ce8e4a8587011465683cd11a50ae602282c300720ae442286f50dee1bcc0068103176218f427b9135178f4ae432fc66504aa04b490342b98586027c1dc865f226a2f1c900804522ba505c2bd8dfd0aba00e401b814103da065471091eb23be11b494b87cd0a4e4ce4210878d057147aea0b857b1bfa157402295a719524efc3c684210f9a0ae6a0591eb0572222a8aec4db22b9480632f91fd85da508c0224b8b8db21f445c551df9bfa50c4a0b946f2c06390c4378a2529123014365888b111a10bcb258e86a36321bc5158a25134230142c7842f0d9545763fe8bdaa26b22a45e351299e36361a883c24506d1197e04f865f05852f1e04f94330585197e5ce835b1096544c00642c3808a0b0c42286f30cbe2f1c0818d5baeb6356a714c2ed008a57546d4803b2bce38a48ae42c3813e0b0c0228cad079a22c27a3cae11ec229f279ac88b1cc328dc729cc251c5536a6aea8da891a7040428c800d0b06234a656cbfd189a2f3c39c48d3abaa18dc31e8e8109ee1374332800d02560bbc67192ee8587011489a809f008a0b0c176942311a6368439c8c4d020232b26d0c2a9101d32b6022809f05860bb470c942311a60ee40ce8369172a19344f7863909722acc6568aa89b2335645564b8b90be2e2a6acd5c91fb932b66fe8aaf176f2ab43e8885f0f061b645c5c7632d4a3642469c2ed266a5e6c128888117160da2161c2c306b7160cb7942c3801a1604425890506b6193c31e8d5911a5027e022809f114a450c5db857b200e325422688ad05852ede04f88a5228601148038bb7006e00e43fb8141252e1cdc239800d05da3bbc0f6819d1c6a0dac07d88ad06da11446568df30f021f0c425855d1b422c1c57a8a7d167610bc6558eb69b4337f4a0b9477156221cc51589a1190a366c5508aa7248e163c61fc42f15c93066a3b85908f771eec5864bb7915a22948a180450586002c1768cbb21b200ec3f7810105160d941b58197033a1cec23c8bb7005604b46e64bb7876e119419a89bb815a2eda232cfa91bc50b0e4529143008a11940068581120a0b0c20a96510c7a1fe407d87390cca0a6428284fd1059241631a863702022e345fe4465a28646b4730800d01f62e7460c42c3914a4ae4022873b0e6e00343fc926f0b02095408095d503b73a041b3409f808a027c454914303b615ec232804503b615ec161844d85da508a1cecb2b168a368459a42c3808a027c45481db2286197c161839d0af64a94482844d0c6d0e762bd9143008a46b4760863524261db4ba042c38af622a48a18fe1089a4eb431b839d20f9076e022809f1152450c32f81db058630fc7a38e530282002c65788a91c6a07b49b484fd137611b499c49bba82e26eca374e538cbe01145ce800d254a2d8e2398b62987f00e495c8141187e0d7c38c8717032a140412a966c987f1ff47778f3108e6003232fd00700890b0e0ed865f05860bb488380448587197c022809f1152450c0ed92b906be1a4c00682c30b0200ecaea943120fa1144234947728de2efcb018e431b72289461f8c050d9530fe51589d903b230fc6529489240a10bcb004c3f866e07bc16282228d271c6438b907d081a14045c9800d26d2394a32fc1db008a027c454839d1d8246b21cec8a9235a1ebc859880b01f6460c42487730c79076e04f8045176222a45e381db2362477ca0b800d073a1f044d286350aba30fc23681410d263a2cbdf8e35084238841b68f35160e506432f4f35a8622ab45588e4310e628ac4ec95e32c222a543a78a60987f22a43e0844b0d2526eeb018e4328620db41c88873144a522460286cb085e2bdc57d8b0323962c02365cae515d22bc48e58aee8d27050471a93690a0e149c2918736873b477c5d8804502822694bdf8e350d961c6c220936883b7027c4548bb1008a0e7442485811e6a00344dd87c10d2641f486c8735101e0a7489482a3187e0d8c319839126d20e4c95481db066e08a2349c09f11523cd44dd87c1073a16045d8855908f21a4a4ddc045073a16045d88f35001a027c454941710921574279891b13de41f486c878d01f6114440791290546071c1b1802f06da110455787170f0247f45838b1716622a645a78a5f00e226ea8fed40b177e2ac472691c398ee28aa82accd315112efe5df8b009e6b0e7404f88a9176201145e4917917350e765d880450c6a0e744698b932ba53636a348ab0977f2cac5889247168d234e20a907c873b027c5d892132bf62e2204fc045073a15ec4699143013e119601b84770ba2176430180aa813f)) (q (ReplayFast.packedGroup 6 0x40400b8b9305de09044549417006e1a54333907d08a211a420a947720862a8495c835f0d2650c45599603177e390c12e91b10fa250e2125c093008a079401d8cad0c8a092c42495cc84970114226804501260794656803b0c8a31a412088af1b5109060498667008a090445281e504960bb465d803b0d4204040ac8e632bae43641b687cd156637f4a0b8f3519c9092e0228093048207944528667173a575412587ef1b2e0ae422893fd01f60d5434a86a11172003426e84690eee51dc3c08dfd0c5e2c5c7e68ae115322d3c2dc8e4716ed18be6fe96910c5d26ce51c8843990a0d6a317ce5313560d6e55189b70b710d566568c7d0075092e0228241173a57544528093049600d434a8101117200341aa841520864ae4740825521cd0d5602280930482092c3508dfd114a2e74aea94170cce1cdc3e68ab31cc23392125c1e5195a092c006803b0c8a31a2125c1e5001222ac6d4424181260114120835505da508c317824b006a0564aeb880f21b10d561ad8b9b06aa0d6c12080931e8e04040ac800d1366210c61d49b386aa024c1208f470d4237f434a804506b6003401a8667101e41f439c845108d210540f99477208639e43268b9521ce08b44d98b171f9a2cc45a68f4b15e926cea3b8fdb1072217c588839d136616e27edd4771d7a2aa451c8a37130232144f98f95073a1f445ec439d873a2c027dacb4d16761d3457a4f95962650e42dc4f47808a024c1ad88a71b510d561208093008a0d54424862f1e8e092c01a815906d6575c0ce8f49901e1ce2125c03b049632b41b54f47973a0d56022844d06a939fe5568e3f9ab22aa21aac355116136a635793ad17f922e60ab815911713646439879528c518a65c98017802e0daa1aac0452baa0904049868f0d2a2ff4656961b18fa19143148c69001a103438b87811562199c6fe835498fb1ffc127877f18d25c6248dc29d05321ce232fcb3b19a22bd2322c29f05461ce2314c0930d1e37f4a1895d50cce2ac41aacab31fea3af2120c093008a079629785330e6d037e935884a81ab0954903409f81460032049c09f115e011404986f3108a0354051900681ab027c453804501261bdc37a8037007200341ee91428127027c455809f115e36442bd835505da002c0038045013e024c3228039006e229c0a089a503da06540ce83dd06d638d431480d512362e7c38c40d58f82035422580df18fa46ea06fc36d2862505c6fe8ab110e228ac4ec80df10e2289460281e50cbe119206fcca501be361a0f2cca5155e079412040d58c2211b42a68855253e1b4c06a801a9b2347f41aa4c1d966e296c53c82f915e12e5e7ed8b028c8311dc7044355813e229c0228093173a57543228039006e05044d286350c7a1904a7d81031c7200341aa8473083e1cdc29381f30842505c0588da91562249c22781cd0e321e044378a2b13422a84551960d1a0d249e30884b5043221523d5c1df156119168ae84db0ffa5dc45ce94fb0c69024e04f88ab01250ae612487ab0ef1024e04f88af0125037e15c84651b225f3cb08409381260bb406f80450c8a249caf380350202203c1b4819d0e71249e1768195032e1ce46d083628c8b1914022809f0af6024c00580df20fa11e43088855000e229c5cb892723760e6418891b50c821544af3954b1b8e12da493d43106da0c8c1769417124e38fcaf38035101e43641dc8dfd15620ae44388465146223346c88f471699249e17681ed0e72203c14e8ee31b4208744934b97813e18440058007114e011448d8b9f0e321c5c0e39655093a53ec09286d28c8b47f40494355a75a3822120c86f144a30145168d751456276440f84652c22197c894842f172e2bd2049c0df013e229c0228b9d20fa575405193ad001a2414206841508d21914a7d96510c7a024c01a8cad183a0d74457809f114e1f04a1880450e720a74a7d8241173a5754a0b835506c609fc16c81a903ae4fd46d4801d04520c8c73f8ab128c621bc51589d912925e441c18a95150e2a4c6688a849cff2ac44398a2b12920bf453f4da98676554a1aac03506a9307612080352baa0a640f78f630f82075c13f835586aa212a5cbc7d115dd197e6fe8aaf0cbe2c1c7e694a71b5a2bd232fc8871d7911967da8b3a83cb3f74a2e40df808a027c45380df08ca094417681e50af632b4080836906da197c3e68b970772307215cc2b9153236a454742b9955236a45a68ae1057229f26d4c857111628dc5578c250f2a390260ecdfd183a2ac26adce1b155130765598857111628dc5578c251c822f263ca8aa8972f01144538465195a052c2bd800b000e13cca928611237e1c6438b8627032a1b4c24e873a8cbf094417688a708ca32b40808369029615ec0058bdb0e6e1ce45cb862708f2065465486110aa712743694465979245e20f2d1fd01bf027c4538045173a037c0f28465195a450c8d6800d0f62137401d87ff18b111965ce85192bed0ae63ca90d6813f011415c88a5013e211437b86f3200e040c5d880a30c7a4ae401c84cd0cbd028e0818d5b1761027e02282b9013e028c65d8465006e22b41ee4465983a011415c80a319760bb400588a5013e0ee465683cd020236a42bd8e7f226a11e423291df23760e5c7ca8553059e3d2439a882c9e930db439c87cd1e91477e176800706d2065cacf802b29e23732232c0070666) (ReplayFast.packedGroup 6 0x379c54f4c298d4630a2682c5e50e923582634c1e5134a18f261dc7ff2341306623c8bfc978f2f7c7b181d3005a111a493c14108da15344934b9b934a10545fe49c18d8621523ddc7810e2e50c23b5c7ff0efd0356022809501aa00dc35283d50202228c9f288a1113a450c3b5800b0dee0bb4a11836506d615ec725819d073226ec5b884790e751dae08083d50d4a00d401b89af002e160417386371c964ae480b40d5812a227c06a88a301290fbe56f8a7b15e62cbc9258a5c86a3002c01d8479100e3b8214bc78319a2076e84c8db281ab02541a886a30d3e0354022876b03b600242c182ef020600ec671880707a62f8c1b68c690516227414b829f0c8a0fbc39e86eb08f222e45b888ff0f762c0c5808a6b160a2bf41a4874f247e258a3ddd43102060bbc2c1940b015e018403189c10f762ab4558899b145628c44d088cd153a33e49b88b0a91730ccc72f476b8dee0bb401d8bc5100e43620edc095113a035404a83510d3e2f1c05886a3008a00ec40383d3173a003474f86f5082a1ce432295d503de007c0ed88b90ed5076e0ed863a917303ec71c88b9216a2e6a5e3c09506a21a8c022803b073b201c00684691d3d0d4606a8095008a0e541ce835093eb5c1c0bf462f8db2524a1cec045012a0e54003858302062ec401d863d09b6133444e8bc6872b0f4c9814351808a18bc37b8095007620140a089a511364a5c0ca83512b4e0e521a8c0d50c5e00ec02286f7012a201439b8477252e51dc228889b077205040ce819503da22748ae82ed286227d4425855d06a20da41b68c3b066a0c74031839d0f762bf21ced431138232941ce8acf14d6591458291051c1e36ca1ced431138230644d189a1175a260c515839d10f233445794c3b994a50c46f1832318fa21e45158a3113422604466839d0692163c61d8ad7166e3286a2e83e486932bec1a48b02987730ecbf54c7d95be29ec8718af2987721644378dad14622ba45668a69289e292a1a8c0fb06a2567a4fac62f0076011437b8095100a1cdc23b80b1028207b494b801f033a22744d282ed01aa1dac4fa80fb1c7222e40bf8b9b90a603624fac6391d020da245cc0fb1c7205fc06d476b8c2e3672317c095008a401c314c00d042e32b4981803a842f2014239873681ab228404ac0450126085c37a86f70de6025408081590571025604a88ad01aa02544528045042e1bcc37b86f5108e211404990070206202c01c87f91d56338c1f786290e7a313431746298b9e171c030831310a90fbe7148e812d0d0a8e375884508de17fc20985d510aa032400d40d59156025604a8045042e1bcc37b86f5108e024c06a869d054600342e3939f0206341442a40d58c52025402282170de61bdc37a884701263aac006810326ea005c45483ef25720352314c8af01290f165298a4b1fd629621cfd1d11551025602282170dd61bcc37b86f5108e211436a80930cce18a445c84510a5e003401d86af020611bc2e785c719c6018442a836d062604a44588f3d064602548f9833b09722e6c3b5822d18d20ee46c3839f169a2b8454c8b4914fa2cec3c190d6873f2e6c75e8a39073e3f8c4fa8464873f0f1475e8a3913020e7451b89f31daa1d8c80f89f5073d2e6e41a8e7f160e2a6457a8a7d1a362cea3b5cca50ed63f8c743846513ea281451c8ebd169a2b845a48af51afa29f24fac9d91302578c1ce476ba1221dac5988b4d16922bd4a498b3a8ed70f1475e8a39146e26044f9876b073922e602282170de61bdc37a884701260a8c01c800d0206202e1ee80168c53011410b86f30dee1bd4049868f0d2218a423c82a3854631346d0873c85470a8c01d873d001a18be14f8c68854758741518c69001918a60228093042e1b1436086910de61bdc37a88470c222154453800d0076040c8f98ce31f12138425b91b51c510d5640b8ab0842f09044568216857300d4314424b997600ea10bc093049604040ac82b92bae2e7404982410496056408082b92bae2dbc0a681570d421a54022835518f20bbc00684dd2086284c10b840d0e361c5c7b190b31eee0cdc8c183fb0ede39a210bc8a90e764c9420f8337087621549b486650c2e0fec095821701b10d56049824b0d42090415c88a90d2a00dc333862f1016114423c841520864ae4bec87770f9a0d52405c09304961a54350862f28ee09046fe815902020ae4aeb80451152055c33387370f9a2a84405800d05de0184731806306da231c40b8b1716622d3445c8af4918f2d2c58a8af3165e22e667c899f1a3d202e26e841f089e410a317c09304961a841208dfd02b2040415c95d711522dbc34a81570cce18bc00682ef00c2398c405828b00c604a41b684d513ea025482187772b0e32bc27e87cd2672114445c8817160e2c5ca0c8d0e91732c1458a8ca11a1d205e42b881686ab51dc5508dfd11720d545a58b39162a2bcc5978d73118e347a1aac857111228e451b8c85184a3e541aa8d9a91732c5c5988b4d169e2bd459d86938f2a4322227c501089d18be15c84dd0126092c34a804504820564454904325725f643bb87cd02022dbc350866708d2107c2108dfd0f1a2a845578ab32816339451c8a37134230946839763161a0d563ca8db48573024c1258159020200d40228355002e212415c4355806a00dc40782ed21b10ae6049824b0d4237f4022803502b2))) (q (q (ReplayFast.packedGroup 6 0x2aaa5f7c9d919e52eee5548a63155a1f3cb598a031aa92e0e351880109b64e0c31e86f9299104fe44e806d1142227c09f8575135f412c5c18be30aea26bc01d86f90d4620049c14ba382fe048c09385aa970700dc819413f827e2aaa4d7cbe3135e003401d8103185111fe2a189c70d7d04fe5538a9f027e2a8a0fbcaa7153e29fc5548a630a861e5484f8a051b6501b644f889d114601b40fb860f0c62215419d8a7f15622e0c5f397c3018617e4221847e9707228c54e8a9b03ee01b4307885506762284451889f113a18c453f8ab1154e02cc23f8b83155e2e8c3768aab153e150c55185e32ef92e8e55694072ac111fe5dd8a9c83ef01b444f889d1142228c2ba81f70bee2f9cbe1932d1fb2285423f8ab0942b1bb4746447f8a4217dc42a832308fe2b6456e8ab515ae217436b87950e82421c21085ad096e018c8da8f3c88ff17dc42a832308fe3fd47a58a2b1e6a276403185ad084228545618ac7256e4ab45604a15955e2f2450a428387064eacb4b8c7302d20624020828288ff148442a801b067a3eb470f842110961b54557847f10ba2a6a23fc47f14ea2ccc5bac74f210d11fe5548741210d07de44e8ab1113e228c2ba81f70c1621541918b8308fe2dd456b8ff515b22b7455a86d70f2a1d04541912f202e49ca5bac1f716ea2e0e305806d113e2284451857520b2110c6be8e8d0c8e16b401b94910dda467ca2297ef11352dd644f8aaf03ee182c42a83230aea356c23f8ff5153628565558aa90dae35824f0c5752d164d5cb90447f8c1601b444f889d1142228c2ba801b1fb6568c29086350c8e155ca48913a83ef228c54e88a1154e0074036889f114615d45ba847f142a2e0c44d81f72f021bb44258bef0c7a5a2c3b68e6c83ef01b4451801d16ea28545c1889b08fe227c44e88a12a8a00742ba946b13c20e0cad88d85007214b431a92bb26ae001c6bb81cd03ee28b451882251aea23341568ba31da536162ba8d4524de20346c28853053a511411296750b552e0e2ba949117060544b4581cd1bc21bb43d887189bc30544a6c87f10dde0d725c1d4910aea0f5c62682430536214c11281cd2d164d5ca434a1588fe228444f806d114615d453f8b83067a1bb442a884b142a200c400803b17de18dcb4585a106b92fbe37680f501fe42cc95782f0942b1bb444f88a311360ee47e087811bc111fe450889f003a228c2ba891d1d4e2e0c3768a15227611fc7404a158dda3a142ba8ea7292211fc50a800c97072abc5558e99155a1b7c3e78a9b06e62e0a5bac8a1113e2abc00e806d114615d46ad8e131d26226c3e6901f1fd600d4bc0901b2a522fbc55d8ac3156e2b043a38b7497df54cc42e8373225e28ac4a48a7f2b6244045f78063035216b4429939b05a20684a1f501b8012002c1788ea29fd715d4451889f00da007480f889b20360c8c7f5889b1146394c937801d1b0e06a4112829d0075407e44d8333203600d4bc0939b1d5207da80dc89b1a8a3fae89d852d0c7a34bc95d4d45807649bc6a24e939ab60ee47498e531462233453f83831d062912749c5750666090c01a815127365a2cb8b81f6848752441eb8c4d253901b644f889d1142228c34f86a3112a01b45588a9d0c62183c553824304c629fc6be8bbb955e2a6c5558aa92212298a121ca9b06e6090a318c60f0f0d090e30791e50aea2aac5578a9f15461d1c2a184590bc604fc12186ed04c6212c51082d923ae16a42d58a7f0842018c80d4243953e199c3498aa8827f2abca83895d155901b64518a9d113a2ac44508aa71536228444f869f155e15d4451889d0cce1a8c352889500da3fac3768a2120b2212c7498181027e1e04a9e877709aa18c435286a300765a640068243075e014c5dd4feb9fd62a7280bca2b00c6276492a85ac9fd72ac46ad8a9b154e29140b58aa30bca404c90c413f948a05ac54f8aa30a86179c09f4e13955e44745548795153648645538db1945a2a7c6ba8543057b36cc531406d8d461a7c44f889d114201b46be82bd156135f62ba860b20b2110c7468647241222f62ab84ac857b228444f869f1146227435188bd2a0e35f2036c8a31142227444f869f0d4622f4a99946b0d4a15d4a188fdb03f235f43058855064636c456c8add156a292456d8ad515be2b5c541803b29c61f3c3a0910105023844709848500da150415e4db1a8622ac46e58aaf15562a6c6b0d21914563cd44ec80630b5a10846d88aa8917b22f46b08ff5003a24726b0c01b1ac215d4305905923a6191c2ab48bda8623f6c7fa8ab11fd622f27fac60b18113fae54d940724313f6e5588aaf15562aa43a094609f2b354435e4f4ba9be553c3ca8e529b0f54cc51589491b0e29fa7a3cab11e7b3cf455a927315053cf67298f35aa6628ac4a4920314fd2dd636b8b749dc3178c22c854320a13a0650a94e49cff3e64725877a9cd3486454d4e53a25e2ddc5404e4b9f321c3c3bf4e4786665bb245ecadd117a2b6a6f3cb75168a25745574cdf945629fc5b58cde9ac335846cdcaaf155a1f3c5554d8787060bf26b0d11d15622a6c6b08aaf155a1e1445e86df274229d26beca9b1562228ca03912e93c327845484d6195362ac45578aad0f0a22f41b98e99170522f656c8ad5117a2b425c1d11d155a1e146b08a5714ea2ca456c82bb02d62e0a6b0caad23ca447455397a1140a) (ReplayFast.packedGroup 6 0x1bac42581c503ee10f416a8c890fe251fc60c805d0e7600d45e6926a85ab1a8c3528c1883ef15d41ae871b26ae0c1c0cc85af00a60bc20e2c57500da1bac425844d113a5754177800d087a0d7438d87171ec64d5c10889af0b5e495c468808c83130b540c4820b00da15d40fb81c52a52002400586f510964c9419982f083ef082c0c482d51f3201b435186a528fe07dc42995bc85ab06247cc806d0aea0b541ca95290dea085cb2842d5831215d4036844d1f321a8c352947f03ee47cc9c88bfc83ef191c8f18bfc8313227c0c4820b00da228c2ba8ba71f9616a42d687c126ae07dc318833b00fa0ebc24894230346066413f82d5007200d41a841f78aea2e9c2d68189041601b445181f7191221649db903f00121fc242cc57506121c9e041884b28464e420fbc575174e3f2c0c497d5041601b445186670d461a940fb8333276e2254004803b08f218a60f7873c83ef2abca188ca50e4d062644f97d50416228c5d38fcb031218c419d8ab103ee2b745dd8ad683ef32940fb8aae831315d4bea8629174e16a49ab82590b5a228c7e5943104160c8c0368ddf06664edc81f82ef228618f442583b909722ac45578a9d153e2ab45548aa70e9a150c42c932f0faa1b5419f8db92d66421c6d18a2d12c610b44fb8769045a062411e920712760db4470816907cd377e19e95d51b0b020c8034c7d984a11fa5d3c853041518a62ba97d50416214c7e585a90b5a018c31486310676329431288a328621a94351866704160c8c03685751132598401d884705b219141b3836d174e426c43c8b4b162a2bcc5a38b39152e548468f86d91a62271a5d3ca2b145e25244e682ff151a2e9c54a46298aea16a431293570b5a228c3148333276e226417796608c530cf4184839719c62ea21f7c2e729a60e5c1368368841701b42ba820b07de1bac42a843d109616849f6805d001a067c0a0947f0e750fbe105806d1142228c2ba8f9910aa183c2d085a5208618d4351947f113e18a465283510cce22745578bfd07de211c50e81f715390a6674f800c841701b444f857504160a64375835d0e2e4d5c44e85af0f8e13e4a964299841601b444f88a1114615d49248299191221542ed8c7d113a50c45578d7d0f9a36145584d938e9a2a7a6c2cd35145a28bc6ba89cd1b0a2b5456b8acd0e9a33a26c2caa7153e150c40e86bf0e9a05ac52a4d7d913605443f8863d1acb105474f4d6188f21cda63ec8a300da31f4644c805275d31f601d880726060a9439e8cad120b1bd423c4299914601b492486a30d4a18a4333820b1142329414c8fcb28622abc393c3ef1a6a1c9c5178ad515a258a456647279a6a2a9c5168a2f1aea273439382bb19ce2a7a14cc06d24921a8c352862906a2199c10588a1053259e450f8eb91752003444e806d0502176c45186f50aea2e6c31d935704b22a74557890507df0fbc59c49059a6a2a9c51789cd0d721adc0b181691dd90a6603686a30d4a0d44333857503ae1244004803b08f201b440388a30aea22741d787c10e7a0a7c14c827f26ae16bc0318a9d155e50c474c8aa907de411c79a912f2ac22a02248c2f1001a0f3e37a884a841701b42ba844d04161bac42a884b2baa0d7430782ef1ec64d5c0778895279e597435281ef0075082e44f9249079e241403686a30d4a18a42ba844d1142082caea8a1f2721082e76886a50d46228c2ba820b05de040c01d806119c60f4c040828b222d082e2ba806d089a075c2ed86a50cce228c5d48807001a227437a8b9b1d3e1ce4322891b08a2077410590450b5d082e3e09431194a4d5c13f836d18fa21e45158a2d145e27644958d75139a3e741058add165a349452d420b98523acc1058ad5159a3df4524420b9d321c9c6d982bb11de082c2488a8498532c9c5758f7d14a924162ba85a91132598417782e7276d18a642a8895007607bc39c873d0dea43921e7c89f2492007442a86290aea01b44508c290aea01b422688a301de22746b0889d0f8200a40eb890527220f3a482c39511362014644803a8c5301b41ca88a1114615d444e889f273607b46b0800d0c521bd410b864b120935862ba800905de040cbb080af1762168c0304629801a1bd431483d5191304044dd4c29abaa287c8034bbb959a2b6c5418a670db221648814ba79512347c542472794e229b468f8a688beb2b7c53d8b3915922a5c15d81b706de0b6c9bd4221a14a459a09fc325148103be2ba8f7e80db2274558806d113e22744518575027e1a7c2fb80ef0e4e2e9c7ec85f5191218c4131803b04420f4c70e87cd1fb92e9e036813f0d3e227444f80ef0e4e3d5422885f71142228c2ba8b7b23c218c49e18bbb1fc2098c8cf800d223a212c21e8ba705b217e470e80630f9a30a456e8ad5159a4cc456d4c29a23a2aac53f8383257e0bfc3c7894b105e20dc6c94bbb9eaa2f9c2ba81c50bf2030c7c047278aea2f8c8258bba838b1034a94413f80da227c45085750e4e04fc30584431d1a35f4351919f020618f429081c497772e0c01d49af8c1e098a1acc85906b11c9e4518a9d027e01b444f889d114615d44d78726970715d45c147278c1650c45dd863104c608843938b3f1522377c53a907914550886a3182208e4f2abc55487271fb92eee2ba96f50c162eec55593b708422abc53f8aa9155a0e0c3a08d64977750c47fa8aaf1776)) (q (ReplayFast.packedGroup 6 0x28748b1943b2e8a28ac512898112a221646398a7e83d70184036804526060a9414d901b03d50a6e0368045100e211439c41eb807201b4022880700c24c0c152803501aa1a949e7889d113e50c414d83d107721fc40729445128e32b439e88470dee2a6c54e8aaf154e07ac5589745297228c45228a7f119a40ac45c8323143907ae0f58fa916e20c8c2fa94b914fd251e01a880726060f445c14921959a35cc56b48e3950a35cc547485995722afc5608d73156d1cfe5668cd115ad1c8e29093c88d4b002437a873f0d47160420a92ba8d3f0aecb61439d8dd62ff2030cba90d3e4144788806083b7177455140618d3e2a8caed866700c22f8c44f88a320a22a6c54e8aaf0abe01b402282d505022a9c6178a2b145e268464289cd1bca15ac68f86b70d72108454f85370a764ce40b5845103b616ec01e8dc085ab1bcc61d40619146018214bc4290e9e458490241db900e32e41ce4061913e018201fc03f05c5018655782d503b60184531874f15510186036866701aa0b540ed869f0d46011414b86a516e2502c55087231da2201c1998f47113a160c1759431076601840318a9d154e2a8c5588373128d1c8e55f8ab5148e05ac44e8920852f1a945508723052e2cd2391c6a511c62a82352c8591949076e16a81db155d0b560368045100e1a8c34f86eb1e620b5439c81ef03e222747b18b9d28fe128424f884b073a110442a805900ba014c19e956d01b6049c33241db83b62ab214bcac515b62a4c14b872314ed0a5e1928d11113a2d1a0edd05100da035402286a30d3e0a5c0ed86a528ed076e03680450d3e1a8c06a9051052e199c0ed8b71153a2a9c522816b113a2ac4809974483b721640ed5079a132339a0edca9d15521e0c54f8aa714c633442a181da852f3c4414b88e395361c8c4714fb18abe16ea471ca9d09232aa453f849114c51c8ea998f5b154e29fc92e95da852f216414b8a8915a22c3455d8fb10e450a5e54f8a9d052e1b645544297aa660a5c4338aa90abe1e0c668842f13ba238c60b93c4852f2afc5608a650a860a5a828c06d15411a965b8940a85ab01b4022880701aa1a94351869f0dd6414479882d528fe16045cd871706ba227442588d106be5672828c6eb279e07c45fe8b9d08d24f8a819c0970b75407eb228b028ecf1d9c57d501b806a00e49f286f31959405e5d180da9fb73f6c31e4fef82d630324fecb37164e2954539945d13fa2b5a7f5cf7726993f76029800c9fb714a420a87f09f831bac4254f7f85ce598265cd00719713d2eb6090ab269913b627686b69e8f07bc1ce86f70e713cf65a386d916713cd6234841e9da72a4c54a8e4d152d3ae65538a452f6e2a72749c6ed06b93a062ba8637207e43da70ec2cb039608aa709c01f01b10a0e1418a969bc31bc40e387189bbf309c017888104f21c62198c331268d34be69791752f123ae26adc9f110392eee07f87f0974f1bac4d28dc70e2e23444ef4b83913632245c186f519592e0e44d83d719120a9423c873c945300dc6be4a21aae22ac2482cc45184a34d4a338b3890b3201c318c1ef0e72241439e4625aa862afa141cac9292e2b7a10bc08307dd082e5468a9519ce2a120c4c6eb087a3f84afb40af8dea085a04fc5750c9216ba036c06d013e02bc34f8d5e815f027c305806d113a22842ba93bb14220c8c44f88a30c3202bc0c487590de61fec5d287370e7211a4236819f001a014c74280590b5a16ac2509357144209649f283b9189a052c06d8ab11ab62a740e2cf3d154e3d2c5128a311b0e25444668a7f07063a0c1418a46831302bc03688a3038a32240e2809f00da15d430593bb113a227ca1880af1142284419188a30312108421b94cb0fe207dc2d59357041603fc02e803b1746212c40393030daa0ee4626873d0942036c55786251fea51ac5588d35154e28c4466938115822dd453246258f8250c4a3583af1562545ca768cdf035225246c3973d1569082e305857514224eeca188189299616ac9ab84370fe207dc6e387c10646082c95d86f72846068c0cc819f028e0ba439d83af094209fc06d82ad153a2a9c55894ed1462233453f8383213a0fb20e2c09f00da15d430593bb113a227ca1880af1142284445186a30d4a22540c48437038a003437b9423033e1ce20e2c60b0aea28449dd94310312532c2d5862517460712248ca1b180e23ba0e2c60b2776284419181c5108e01847688b7104c62ac4a768a2b06a3252451441c58076212c5fe87391d0a016425081ef22f60cf20c4c3230c1615d42d485ad0c8e018c2ab84b7236a3d1a057c09f0c1601b4450889f142215d422681c503120e541a88037100a11b49ac92971d3e07cc42394cf001a098c10c8103015e12cc2d3806086a315d4051820ba9a215d42d48647001a155c23484ac831307142ba806d089a027c30586a30d4a226401d839d05de040cb3093ed0b51027e036857503121a7c5f38f5508ee11d404f81f70de64f941ed8cac83ef4cb427087f100564aca04fc06d0d3e3d5423a84770aea11340e2809e831301b445181890de61fec0e2820b0d461a940fb803b28fe58cc7988e4b0ef1082e3fd86f327ca32249aa8d6083ef06240e2806d0aea2e943fd86f30d461a9451083510b5e54b40299718838b01b42ba8ba520962f8c1778b83001a2ea47f7418980da228c2ba820b0312) (q (ReplayFast.packedGroup 6 0x6a418241fb836e1d3c3ca909483772fa440f925b04c207ec0dd5115a1da2ba42f68a52a2132a3c58d8b2721eb158495150e18d2e4e2a372d0e10dca1e8a878c45f05ba1e8c3738992a1c7105486cc9a509c13e86461897b0abe3e842dc8dc100061182706c02f184e383286bc8471092107a85acb1519222c8a355c6ab00c21aba858d13f15f142962c8909f8ac2157c584509d83de0b14114509b841e1cea84cca2b13424fa2828c3a127aa00ba3f9c7f3162d40ee0e48f478aee15e40064f3f865e3ba2788c9af003e3b3e04583350c1e42c40714ec1973a212a64cc2e7063646f40458c98826f04dc77c4e6987060aec88a83e49ca72a6c91b8a7e9bc7067c424884702821ce43ff876d208600ea6e6c895112e056a689c0610efe068c3749311007200d49b74cdf8ba2175435386a900b2003401d88031d2132e640087fb08f5194e3248653157a19b455f4c9baef24e8a644c0610d3a171c83e4c0180c230023b4c23d0ed1300634e846f20f92f2e58397cf16752e0e36c8783281e340a030c8a100c1251e5578905a4324e845158a7714e629a4313c9d919a117d60e88718892308b475a4375984a55c211cc1cd17c107ae0de8304838b538c540406d8dd64f8a030c06d00c207ac02280d5113a08e49f287fb0de60ee49aa88a3038a399495e83750af63e8c7e893e30ba6111c0d486030e2e1e0454e953309222a8427992191b0e15c6ad88a7e89e72afc2b88a8089232c1459794a115910dd6036804504721bcc3fd81c50e72228c44e80d503d612440f9819d032a1de4654878108420dd45678ad115aa2b7c55a8de518b65d921bac1c500da011411c87fb1e62035403093e526aa17d423c86f30e7207ac24881f3032a32a4210819d0ef21e049358ba50aba22741ba8b7115622a84a05858f134228ac7344375838a01b402282390ff6035403093e50de61ce40f5849103e606546548421033a1de4859878124d62e949bf86270aba228c1eb814b217222741d7812f00c62ac41ba859515411246036804504721fec0e28f3101aa01849f293550bea11e40f588a307ae1bcc39c83b9113a3d6c0f6800d29862e746b892b91f4a3f3c3bc87811542157c558978706eb26845158351a25e2a6a0e2c06100da011411c87fb11461bcc9f2889f113a03540f590b9038a15ec31b84910e71071603680d503d60184022823927ca1fec451889d113e0f5c85c935507721bcc1ba87390922512c31b973509aa21242c181ed033a06543bc87810f960964014827d2b3e03543ac8619153a2ac40e28fa906460d445158e5289234ae47608fcf0ef10dd60368061008a08e43fd80d527ca4d5437985f51ac1071674c81c4847301840368045113e227406a84910dd62e9c11c857b109618d431e89052fa508e644e889f13d6228c54e806d008a2274030889f092213cc0f585f51706241442486eb173a30045e587cd0aba228c09880d528d62a84558886f145628b451889491aea233454d837304722dc44a3940b155e3a6460984211b5508e6a998aaf06e62a8c5538aad14c629fc19282bb06ea08e46898eed1041300637581ed038635fc38c81a70a0609c43e34bcb80c201b4022889f03d612442798b83120a160c2c0889d174e1bac44d93cf28965efc95c835f0e312e0e375929717ba0e72279c061113e17d40368045092207ac01d89050b02160c279490580da011444e8491174e1bac03086350c7a4ae41af80f52e1600ba2fac06d01aa01144518c88892301b40228061180212442bd8c9b0fea2274a188fa31795124603680d5113a3004451889f28622a744828583109215742fa88970f9a32e40308aa109222dc4a058aaf154e28841d98853236a0ccc5589571145628b451789a11aea27342c78421096e14dc41086bf05763b3a248c06d01aa227444f88a3153a17d42488cb8944300dc05689bb02b600ac0938dcc920b227c030806d113a4a942fa8cb91802228c01b80d5008a24143f880ff001a508c54e82e909231f34a188a211eb62abcbfe849115592886a358ab119be26844db9786920b1f3444f84690dea107c25c8a9b144228b44fb8b828beb01b40228cb9113e30044518037113a0354030889b193617d41dc88450aba21242c085830e725efc550890516e2502c00d8de31562214cab88a2b1342163c2c8842100c612dc18f94650aad24164828963153656d453f4d7da9e2567a6adc41508f132e6036889f113a50c465c8bcb8f9a2f2a639cb0516062bf480f8c7315c532e6600803700da01140308c9b108a16046b04c9b806e01b46be80449803300403680d503d653ba639c74d265d3006036804503d6018464d889a90cf2c0455c8b0315fa407c57188670e9a356c8a84be382021fc2141cc2512a65d141414ba9814e43c2490cad512422b725c1caad1552219c8a88aae96cf06740f94a2995f62b3c543904d1499251e38b8ba719520d741af81c928e122e6579862f1671216637b8a1c8e7f07245ce43bb903e207487a918484730dbc16d8867077608e481d8f3e8d4b1e2415b881e8beb28a44228d7b17390f4639f8ada85371bdc0f6814084872bec5b38b2683d701840368045203601840f5857b00da01147d18035100e035498182a50d4a227444f83d1077200e40fb87f11802174c072944508a2180c4298cad003a211c37586f70486) (ReplayFast.packedGroup 6 0x23ec101861710a651dc44f8dfd114a002437588ad181e05e438b8bf5003e505c3e187b9104e1144042825f279e07cc01a8eab016203640ae86a31df6210c4e48a390d723be45984e17a13e385a47dc43908d2303c5fa42039156227c45284fb0dd623ec4568203087a15dc01781790e2e3a3c04596791566505c41385db0bee214c30785af1df63cc47bb8451193237f477c8a39147a32144e68e670b7239b62b38aa49ccf293c5858d2515a132d65518aa50cfa159c2dc89ab12da187a5fac6eb196913ee73386eb001a0bac13288fb1dea1f0c0178717088213ec5fa87f70ff239b277ac6eb001a0bac1328ef5196b32d47985107959e05ac526504594ba29ec56f96d715913bd645588a50dd6003474282eb1096160c32d8e67113e4c6c02f805b00aa157413288ad1dea441c0c0812f07324112883c33516e227d470950459df61baca058aa1156637f4558921d1df13bd6375800d05d6212c733805f04ca00dc01a847903e63bd2805cabb1572491c5644ef591562dc4452889f0dd623ec45687390fde209c7c88717093e215419183112abe38aa736c479251d399e375800d0afe35c2715caa7153a2acc5588a45205a2a6a1b0c39906c1362601a81f29b031a6c2fe85d2998b209c8504c6d91562a9a5fac739105a246c0f948f986664d2ca40831a8f5712f4636803726511bf698c8b4f2fbe22221a5d2732ace440217fc28b25420d9217dc8572b2a02e68f58a30814317dc2b980a10b5616b428084490012103477a80ab02ae1742050c0a9156202844a48a2b156617dc42a833714fe43a454e40a18bee215419b8a9d015217dc42a8323066e018c1a58ab314fe22c440981f90b660bec17f830515520b7c0dc8a9f148a2a9c0b585ef1d06498c1e183c1127e23e447280a1201640d405c434b94fe258c612834b107638aa1a5c06312ca25243d582fe85f70e0c55840a98bee15cc452889d1152229c42a8f41181202a48b082fb0696195c324887f0dfa211c37986f50dee478c2d694832a7e2f9c23b86670d5a398c5fa46fd8bee15cc42586fd03ca1ab40ab85d508ea11242d68053276d1bf62fb85731eaa2f9c23a805908924eda1a5c2fb1e8222742fb8855114e02a48b0801d181222a445285732352370c7cc904506961bf42068477089200ac016808d24da014c356803505a60894399884a97eb2acc504d1fd10172ab45578a9d15361f4466246fd8ae617542e8815722f10d2e10881d90892478c50441d9805600b4046800703b10bee7a0889d0bee215445380a922c2007460488a9114a15cc1a586eb088a10f437e8dc305f62f9c2ea852f101607340e19538901710f437585731b8a1c647c48c270f7e41140408fc10d5a003487d803505a51bf66f7887b1cd90beea41932903860a6c0f680351b8a203c9e740a98bee30247a088a71152227445282fb0696110c21e84bd0152370c329d17b265102a680c8def10fe21ec0e68de10e32371400688470152483c671880a869746a46f7887b1ccd0bee2fb8c091e8222a444e88a50ae60d2c8d485ad1f964edc32b8def00c640fc0038009009e014ca9f8be71096114498486670dfa0bec6c0434b9e8217dc6049183113a229c45488a5086e10fc3298bf517ce1144235834b0d5a0f6c0a98d892342483a6c4d18317ea11ac44e8be7114e11441a586ad006a20440a983db087e4c2421b88a90bee15cc6c48063220e46865ca95f2a20f2f9c333918317ea11446c04d898b56530443d87768697199c8c1843f115222742fb8573046241143508063207e3e241a58d81956651446cf8a3913ca441c4319649155636245478d811529441e5638ac113622b0a6c4d1b128a2367c51c89492a66592455591a115ae360456e434b86962e549ae8ce307b9194e2fb8c091e82194c118864920ae055c99446539e8217dc6049183086e22a445285731b123d542508653005219646e1926d2312520c994803505a643ec883520fa8a22acc901d51f23fa48067008a9aa20f1964440884b0df637e2329d183087e36247aa930908a24a9c80c843711522274017865324da02a402c803b240221fc67183d88ca7406444e88a90bee15cc006808d0b5621fc43d953b220e372ca368ab32a3e194a900cf5508a24a9c44e88a90ae6001c93680a900b200ec43d828b10962acc36a86fd1dfe3bdc3e68653a8a22abc5558aa9153a1d043294d89913a514445388a90bee15cc3338157265202ac35685ab007221fc1ee8d891566367c8feca3f23d723348efcaa714fe291454e904f1535460e2fb918322e946f66f4888087c351446e5951f155246f41f091d790be218458f43e19112222c1f08ad50cda2b4a8deca39147627946ba872b167e2ca45768b3d0a861e0c40e43e1955e2ab45528a9f069a2a9c33685431c620f849c3510785da441a329c653147227943958aaa8ca722246b68652a363297c52b8a5514b6291cb248d80a307460c25e51adaa9200ba8d0c3271ec9467e55f8ab71efa2b1a822c2310c92411225ec5f70ae612f45f351838bee15cc8bc917b806e055c6368f54a2f34ca405585ab0012195c22451758ae616b49db804f00122f9cac285d4a2c346745ff8d5f009e02a411886ad1de614cc10c93cca2bb34e468f513b8f2e48ea89ac97d19024a22894c1951e6d445e221860b20b216c442280630e36))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x206e45680931156215444f88a5058612342d188570bb62fac2ff881b0b2e23e40318a37184a21cc1b6831b05ce0ba41758d35275a365a40dc95905ce0354510842f15ae295440d8b1a94432b345258ae7103705ac89086b900c6271c40d831a92b325642178acd1496336cb99495995ae295466d94de91f3163c41985611df2035455245a38bb62cbc56f8b4f16722c545f585ff14ba2bcc27d816b0d7227244e289a1180a4f142c7905d0ac22b2406a8b22891b024c45282c310aa176c44f88ab115a16cc2d18b7111f22cbc56f8b05169e2ce4a7c8af309f6213c6f2899d1346302c6028c8112ae2eb44e3905d09ce1adc5648451091a03546cb931916463cf45a388890c3a1d6c38248f98b462dc42d98093114a0b0c44f88ab115a2a9c47c8b071796385c77a8de501aa26744d09319164a255c515861d10de12e43c090450f6d23e645588550bb60b0c2d18aa701661c8442b884f11f228ac5128a2f1342321460289cd1f7e36dc62a82951542256442784e71bca121c7d048f9909e22b404988ab10aa176c16188a50b462dc455388f91a6a365c2288a212e66537c9688acf09ce10bc93f89aa944316cc5608ab7157250d42178c831bc923e642b8093114a0b0c439836d113e21542ed85a305ce0c6c031808500f6401c50f88f920dd287e6cb87ef1dbe2e3476e48f9909e16cc67c8d0f133a11446028bd48b4722ac55388ad153a024c455889f114a0b0c55885b3136e2acc522885718710b0e4558aa710aa17dc44f82c3114a227c5588ab3115a227c42a85db249217dc6fe85a32c12215c04988ad138e27146128c051df22aa41738db910e62ab41b68ea311f1168e42a85f72492229444f88ab012622b450f85a3144133b61dc8d4294432acc55385db154a2a8c6fe8efb0ace2a745108c850b7211445ea8a3d139a43ca5eacdfd19ca1f3480387369443272487945a390aa17dc452889f1156024c45685a314421f343f7941717aa1bd4a4782e7116a37f4559888b146e30948204bd58aea287c9eb4a218aea287c9eb85750bee002c37a8e9f0e72103423996791b121aaca4782e729cd168e0498a1f10aa17dc50885a30c5735947fb89a51ac1168e0498a111f3212e450f88550bee4924452889f115622b43e687f70ff21fbc2d183d917aa018c87b862b0c46288401d45a394223e64173974f0b4644425eacab30bee176c5ea8f17109e2c2c5688a6d20122c545888abb06561e2c99e4bd599e228e451b8a3f120227cc466958b19da2f545938ad714aa29cc81e8ac099db297453d8b2f15be33b457951799b2e11d475b5161908a16042c1800d03da3cda888c57505ce212c80396af1f3247ca655c0832ba50b0e1618ab2919f2294101c20317d6006c04988ad18da32ac98c8ab1119e2b845838a5f164a17ac0b58561213e30bc4378acb0f021edc37987ef2baa1de41288b58a13f2c1c5158a2f134227342c786bf179614dc69548cf915a2a745f58a451156024c0b58aa11eba2a942f585610d72271c612896d10de18743c088cf0f71411637987ef0eed32ae45688ab04062fac06a8caaa08334d45584eb78de65402655ca9d1d3238aa47dcafb048644542c748cf8de61fbc820420391562a9c55188ad012623ec06a88ab1df622948228a9d26320d846fe88cf15422aa45588a45154a17745b88203153e31546db842f06fa0a541e185111bca23944d0902114565af2467c8ab012650645838a7d14be2dc46558bcb1bca3adc4ce88cf1b2d080e51e89cd146e309451c8c85134222ac0498361066a2dc4a3b801f0b7a16e435c809708a205746cb80d900c6080c8908b0520df2bf46dc8b00a08b23ec06a8093114a4c6445588ad06c23bec6368a9d18732a8c0b580b328161ae44e28c05138e30944e489a115522a845598ab118723c24837899918a923ee45288fa9a3b05ac5598d631df923ee45689b711f62dc46fe8c6d1a3a297c5238a49149e601c52e4d1d916a41145598fd318aa28dc6128d1d1535411658a8b1715a22aec74c902c91f722ac04988ad114a23ec77a8b4e91f7402ca3b8dfd154e3f4c45a867318aa28e464288fb0b71402ea3b8b0d15ee2b949e0973691f711446cb88fa9f9b19cc62a8bfb09cd3bd65e58ae11596505462d8c2e9d7f19f42734e179f9a01841b048fb91f6331654e91cf156132d61b4836302a244425fac3b906c622d2101c6a3040526ce0f9873c91f72a845548aad14c62a7c55887b90ea210bcad448b5ac922a6a3dccee715611ede75f8b4e8d472c6c591878b163d13ee579842f16710d8684f8aa084072c2470b8b1b15f229bc58f8ae70db210bc3a888b48127024c0e48f910406209c798420388a222ac04981c91f221ee43d387b70f0246e419a83230dd62f8417494f11976002c456889f10a6209ca0b93cf033a080c7e8808b1b85080ea7886eb04ca37f4101808b156616ac18f94d31d620db477c8a37147e30944668aa710ea4112101c6eb17be4efc5598aa7281637f4101824101e63bec1b083b913662232101d40b20162a74558933d1489024e27d8bf508ea13ec5fa840d181e1bac38b8827279e07cc01a87c31952229444f8179282e114447d8203115622b4351885506460cd418883151d56060465a80931c5532d6a3b8dfd0cb62acc09780e519692fd63758f31198a2fd2351c8ab09f6) (ReplayFast.packedGroup 6 0x11648ee89b09c2b14bc2358b7a9b7317442ea86a10d3a406401d8cbf19c536262fd846f0bad198e09686628b1311bc94f841308223a7c39d8b69054e41da27dc4fb0b122c8a6b0c0a7014a4bc269dc737108a4f448034d35959a2a145258cf100c222745738af3263a216c62d8d769a0b173c0ab8bfc99e32bd45428acd0b0e1ac452588fd012a2b9c2b08c618cda4a8a3c4c789204d310643091a31111281621787510bd6150c6208cd0910f150c3a7924b1f26261c4c088cd140a4ddc443911e86e30efc3a68c61078e41d48c288e511b20dc43cc916907d132ee2378d2b18a6149c83e49fb8dd63cc43f1d3230e751e8e42391bb29a62d441b48ce30ee24ed2380c1cf0e2a1b9600d84b68c43140418f94f10b4e1972278c4c30fc61d8a021c577087a16bc7bb871c80073094605885b0ac2448c437858f04ce045c27888d91182009c47a897513f61884001807505ee32ec37289928007000c02187010869188660585610b1e13c442d896d085e108c3d18cbb00ea010c02089930eba188265dcc0b0b1e13c47f690f11165145642d8003008218840c885150991320e42d8c82996319cc3348c83956601845524c3982d204441f64bd58bee15ec8d485ab097a1eac99486a11add2eae55988ff0cda2e367a98a3c944302a45504a1f953e291455385ef14c6256674c803291ff2aac55994510fae19b443088888e5344d4682403385761d1c2a1801102d61afc4e489cb125626046ba8d0d09321ca4019481b90ae1f5c3a385e30eb619cc41e8d688eb747fc63d448da12a5eba1cccf3108ea25843758fd1032a08445e343978c0e35aa101c203113e2aca101c86d05860ccc4558093115a220c101839918da0e5c2468aa8872f220c19a833306461c843338eb10cda19cc6af90691612293c8168abb05ce5754a1186f30dea00343ad839711fd123663682c3066621b4441820310ae0cd4456848d1bfa2a745228aa302d6179435c89c7138a30946028db90a391a8e01486608a3b22344448ef9155a0ee43e682e70de63bbc277cea329c9123663682c3066621b444182030732215c8da8335064622ac45685731a56357c2378bff233a153c414873d02ae4ecc62686ad1efe13ba1ccc8ab154e22b404982c3066621b44418203091a1a8c19a88ab0a3a206c65d86f700160b9c44195d50ae63ac46fe8f37033a0e6401b84790e6e1f3465a88f986da205a1ccc19d05ce0f7471a836b0732041a28ec5790a3a1bccaea451d948a215c54e8f5d153e3b9c0b585ef0a39206e161833310da220c101800d0aee123480395d48eb72eac69946a38aea575437a82e72846003488880831756598a246c2c3066621b4441820310ae0cd419188ab115a12342ba8aa709df1a8c2778a9a8d47024c456886f1a6a1e046cb86f30fde3adc20a877689df28c44668a45110622d48158a9c891b0b0c4568335064622ac5538a4509de17bc246866d15a640b455e44ef959a40b455b448d891a28bc4e695b70d71123642b886d198a21ca161c8ab012622b442a889f114a176c161848d09de2a9c3518efb0b462fac2ff801d1542206c3368a5115a61d6c55e481b95c22c9452f8acb0ac205ac84f8c2e8d47227c55988a5156213bc3518959115a0b0c049885517d617fc00e8aa10bb634d45158a2513b22684602881b14922b5c5668adb085e4f147d786d90f163acc031870b0ea248040d48a670f9a4f7c18e92d711f1206e277881b153525662bd917891f30bac9e5481b914a13bc7e9809311562154161848d154e19dc33c86a317d617fc55086190bb630bc1df8373145628944d08c0512a21d6c52a8a4b085e4f142c785971ada21042b28343868a3e2c1a1475b81260b0c6178a31119a28bc4e68a25180a28ac4d089d906e60efc44f88ab10aa2a9c5f585ff003a2a842ed816b0d7e0fa429b82ad119e2aa454f822b085e4f140d4858f1ada20f43e691d90e151a8e55188ab113e123470a8aa689df123416188a5113e2154455809305ce035477d85b317d617fc50f84ef165e1d6c57d44efa632176c27785a310de28ac4ec89a10d4619b46538bcb0b111a8e57c8ae71636294458f8faf085e1b64031870b03520c722d1cb4f0cda2c8a277c7b70cda1a8a246c093114a0b0c42a85db115622b424684ef15f62b3c5828af717d629340b586b9138e3094617906f143e2ae2277c48d0126229416188550bb6227c45588ad0b4613bc56a8b2716622c2c6598cb10eb65cbc55f8a2b25a226849e2475b97d622ac0498b270586215406a8a1f16322cac2b08db918b623ea277c8ad012622ac42a889f114a0b0c24685a30bb613bc5708b1717d617fc52f8bcb02d61ae44e489c7134230942c78c2f0ac22b2c06a8b2489df22b404988ab10aa227c45282c3091a168c2ed88571036302c4d089c714561ae435b8db510e613bc66288ad012622ac42a889f114a0b0c24685a310ae2684515887304ce0db42ed899d12ae301417380d5063623e45f58a1f0d4625642b0861d098636e43ad8ad71332223a50fcd970de61714aea4959af1a2b6a47cc9a11456302c4e38b0d1cce5d54042807b1622401c50f481b915a024c4558855113e2294161848d0b46215c2ed881b161a23e417380d527d24294217806315ca0c6c5b8836d1a76399a47ccad115765cdc9688a2f106627348058b711ccd)) (q (ReplayFast.packedGroup 6 0x2ca458e816b0bd6158433693a68b3b00b4138865d24cd161620c81bb000e229c173839b22d600b4014865d1e9509b61a381bb0afe106444e88a9114e0b9c1cd8d330bee02a41ed926907ba0da401c805723f5091620c81bb114a227445488a709a60b9c1cd824516262b4458b8b0f04da0d1c58683b909fe020c742831b0de60ccc5888a6d1bfa39ea27fcb171612218477d940b1cce27146028dfd111909b62698a4f11522b4420c88a51626229c585889d1df606ec173839b008e11843758a6d281635c402f8e671a8627441dc944e848b22a41368461048a2a72230c1bb05ce0e6c2bc80831a660c6c0e888531bde16aa122c4d3114e22740dd84191df609b4559803d0012229419f8aab048a0ee4036805f186909b6453889d083206ec45288a909a60e6c7b58347077209b4559441983760024003889d012a15d484f8bb123e65abc5c88f88868f06ec00382e7073630d402894d522d509b677d803d067e09b4122d40b154e0d841228aa484db213c004800705ce020c699831b22d60ccc016827b04da0fbc65a80e501fa0f7401c84df0ef6300c5568aaf10be213c8e58a37147e25b4466834714de159c30f43479cf64ddc52a4245909e21848a08a39146e28f4642896d139a16e455084bf259215ac30f861d0d721434076840702d6243452d897921de11820ddc8a5113a229c26982e7073609149338347083206ec18d8063011e0a446fc83691a861dc4128800d07720354425857d15460ad6a058ab315422a9415a9140837710641a380d5048a499c3c088a5113a22a445384d305ce0e6c1798333236a214c27f831f2b3e0a44015810b005237e41b48ce31a861e8c3b7825103e60ee44258739001a15742be8411215e2acc6528aab1df651440dd9503111e21843eb8b208377502c51c8a3b13b226846428d7515522abcab1924f1e121f5c0dd44ff85ce0e6c13d926903aa47341b48cb520de002c0cd8151005637e41ee877f0072137a20cc2e7073613fc18d8853083113fe12292670f7e1eb41cd82e7008e0d1c06a8781114a227445484d305220da46718d432abe08b41dc800b0de207240ce83dd17be2f0c0aa858517e6514455584ff164a2b845a68b4914fa2194a1e8eb513e23eba27fd1d72a3e222c51b8a3b13e635d475a8fc31fc91066269839b05ce011c00d824524ce1eb41a380d50f02229444e88a9114e44940e487150e220034425855d0afa105c77d8dfd13f612cc88e87e9235d0d1e122926707360d1c61387bd0116326489288530e2a16c21a3c347048a499c45282e7073610642ce87b513d213fc01787c501164c5227fc4d30a0613fc7e5906d0dc927a69338781114a227445384d313d21f1428191a91f9616a48368efb108a15742bb8ca51e6e46bc6e58aab2a3e2a8c54f8de7154d27a65b987b30116494a3dac2e707360a7c0ce8e5d22d618860458b728b3b2294454895f09a60b9c1cd88530c160c6464c801d032e49a43d98255053e08a220cc347048a499c452889d1152229c173839b239a0da40a88419063632648c884f90a0615d431a91a91d560f72257ca57167e2ca46388aec88330b9c1b48151236a214c65a83dd27ee00e40a183e1108a15dc2b985750e72474c8c891810b610f862d485ab0a062d421a3c24524ce229444e88a9114e134c173839b005a00a43da82710f7e391c64c91cd06d241bc00d8853020240642ba8fcb07ba212c8f18039200e08848b3945115522f9c228866713d10916452889d1152229c26982e7073621ec84f916f1de237bc32c8e470cae0924136824500360c6418f8621001a214c2ce91110e3e212c01b8e631ed6106437a85571eaa12bc5548efb1556411c5538347169a2c5c57a878312b90d1e65183e1068e2a8a778cd7d032e09b400690f11de21bbc9068716a1e30034047802f22d614048f3509f8c920252778c029025645aa269c2e707360cd418d807b0632469c06a808520de065c006826d005e229c454889d11223bc477d8dfd222200d412a8b7309a61be43bb87cd213e22244308aa4a13f229c5538a3913420b9c1cd8335063602148d380d500f641bc18c819704da22a444e9111006a09545b9800d0df200bc93385010e2e229c77883611df6224403190f110c2427a888c2e7020e338c1ee8d429de30b9c19a831b00f602148d380d50c060034173857d10963bc437c80a7020e557a837c2e7073641ba448c89d15650df62a1837c911f2244417888ea1e32be458485dd19f1428e6fd8d4f161d40f681e8d20a13f28f44e68a3712da28e44d082e707360cd418d808500c60c6445288a70c3e03941b48ce324d2065c13682552e2600bc28084fd21461adc8788615213d43c62c8901ea147176c84f8beb28ed427e00c84b6a0df4db48e6506d85ce0e6c199934b2a920c6c64c808301161ecc8518107006a054412a91cca0d317dc2378d5f208b3bcc8b350419efa40f64cf8dd8a0573cdc20b873aa04f2ab46688aa8a0171e547164761a4fa1d847c94f6782d617bc35f4e418cda417271dce3b15f91e4e3c983891c811cb641f82dd05be22ec7b388e90fd61cb27d7c7cf1aa93e2e432906c9eff09dc1694f538ace19f430e85b9080e13227a2c26b04493bd65b988809dbf213c8a5867d1e893b762b388610cfa35a275bc9c913424c725c4d35717113ace19982c29c6b) (ReplayFast.packedGroup 6 0xa43e58c0f0872108400e8617045616cc156817b0b2e268c4d08d751456084c15fc86f169d084e5578db52c7620820bdc5db16062be4653901f15f64a04503882082e3228c16a86f31152020c04a8b9d1ae2212c006817109ba410c282939d0749038e03d86f31152020c196878107460e847bb8391216613e4071959d1096160cbf68b9c81c70e441b6832d10aa176c45788a301c616cc2ff801d19da06a40bd821b154a0afc1098ca7058b19b457d42bf95d219b457a421b96762c9c3368b1a84272a9421785610b1e268c4d08bad14563eec070874d169505ee522817b01c228ac51789a1139a2a945548a9f1ef623ec35b8d09203d05ee5a58af316722c8c5829041165d038e77d8ab11bfa03845158c8501c6114439b87cd102e2aca071cdfd06b501ee37988a901060cb43c082bf1b5242cc03d836d07423ddc1c884f910aa3d0445788a30bb637f40718efb02f61f3439b8451156203844218a2a82f74c6477d8c7302f6084c5a58af316722c8c1be8b2e84273bec0708817145626845e5417b962e205c58a40e38de656748b0884a81c33724438407b81c601ec070934b0019038607080e3082e05ec1878ba48383407c35b417b81c2038c196817b0e6a089c0688c0882f71bcc39c80e1082a002c0f7942b05ce1ba2070c6f301c21ff439b40e18de61cdc0718083057e22a46d490b316fe1e043e6876d0ff61ffc01d86f3065a038418c884921ae5402070c17500f6018c15f86f3065a0704187800d109639cc2ae931b0afa426c1fd873b042603842ed88af1df631cc46383e30b21053e1e6836281c7038c0ba832d115236a4859933f2ed2053c01c87fd232a45aa0a7c2d50075038e19688a91b52414427c832121664cfcbec8083057e2dfc3798781179e0b14107821b0e721cec0a080d901c61f343fd84510076053c2e593191bfa05ec64b8efb111248e45584bcfaed23a6c19683fb2ed20afc8b5800d07721bcc173959d21ae4c4422893ad0efe1f345e787fb02aa37f406e85db115e4c6464b8efb1112323c6398a39134213ea6d4c02b00520e8c04293f10f95328e9d683a78e6e5a0c83e42cd8e720504407422382b237420b8c6f300762e6c85e4083915205c41d385030a0a020c607832d194607b40e086f7034e088c3e0876f0e71088e16682228107020c2bc85ae99db0cb490f4ca3801a05c437a85771095325e77d8b4d15ea2cc45a790c9162d2d96602914115490e9e1968ee9074246b20b8c32d05d20bac006817111520e9c21e85030f924144044830f192d0e9e454817105d60ba4423800d10920cb460787c1059a0e9c27c85051e6a16bc044830f16c90e9e4548171181e1f043e482eb05d2211c006832d20a200bc0448e1d003a11a4413873682e305c418782e91092022c04480830de60cb40068c97074e00bc164822b003a11a479a8c998eda1cda64bc503086e00bc00e8c96874f1bcc61d884909f2465420f8f350e6a007411341718de60e9c61d817126920e921d3c8490af2328a1d2c32d267e53a4a6e87cb0fde46520b8c32d267e1bcc3d68b73074e1ecc6f783a506425da464c884905d600348b885af086e1034725873b0ffa083c9378171025e05441fd4ca38aee556c0e0800c97972f2ca0a4c7181ea18ea61ace37044927fe4ff84db0d3a15ec31a81210ffa1bcc73b8a0f2eae2dccbec451b8de6146a5e1c06116111d5e58a8b09149e2a24536885b1aee44c43ab4b9196422c4c54a8a5b165a2d2c2f2866902d6216c8098d7693e31a9c354846f13d318a401d49c3aa5a500431d41158dca04524bcc009276d1fa60ca81f28f7b140409686608f6b3f3c3bf475d907a20dc612896d1b6a1d7430e47a390a245523b8c63520861b0c6d44711a6ae5ca2372c889052a223232ec543265d161654f8aa1008a2a942c2859d915e2a9a2c2c5430bd22eaa28ec69b0155134e5598aa31bfa45fa1cdc753185a260c6868e71092d0d1e5598a9d198a22d48e39200856b19f48ac851c84db284422191b5096e1b3482c85b1108a36ba122caaf15521d04555422199922a7210bc9c31605042608481bb830204ba023c39b05ce229c454889d114a06ec0038009048a1c840238347056a15e4041826d063645ac8da8853005a16b410b844901fa088401c83dc856b011c1a383b9048a1c8420c81bb113a22a445384d305ce0e6c2c28063052201540278ce310960ad41ee80371cc64f6c27fc5d30bfe482a230c42f14950ad615a84fe808f091439084190376001c452889d1152229c26982e70736011c230801b0dca19746718d430b3a40e43d686ed18f2002402a831b10a60f7438b8037044232da32ec41908c21b941b088a709a6502c44e82450e423bec1cd82e7008e006c0dd80f700a2017c613831b24ce214c32e84fd0a0212dc63c8ab319b228e464295d88dcb134c1cd82e7008e006c23084190376001c453857f109631e42ce80f700ae0144613831b224a499c42987130cba13f425b93ee8b3b0b9c1cd83692abe00a42ce4245883206ec452889d1152229c26982e7073609142bf884b0dca11843758c7915b2295c5a18aff16522c74a8f816b0bd619b443086b9138e27144b68c050322223c0728cec8dcb091417381bb0afe212c20c8007113a229c269839b1ed609b42c28063052201fc1b4859d2abe1bcc52b8b4315fe))) (q (q (ReplayFast.packedGroup 6 0x3fc2465c8cb1c9541761749178940f43bc503911e971b2e3482e52119cca456a783ca891e0e19cc0308a98a41f067c7a251e788a2479a906c66921a5437e3758333039e4284115827721bd1d8649589811aea1d82905c8550bfa22c28ffcb5918f1437e0e790dea08b41148b385d10bae00dc9a151fd8bfe34ac23789610a4e459a50fca1f155547ee00586f12f8d287e50f8a9c92b32afc55a8a4714ca256455b51eba23e2a7268ecd1d1489479e3e68f30a3b35e7c4d28352a3af1bac0e790a1184e21f4b4f51cf9ace3a9a8e6c67d1549471e37881d280ff0bac03f831ea36301fc00651ad8f7e17d28d3c49d2805468e6b38fe0a3431bac5ac857d2f8e17fc4b0846f100a459a8cec74d1039447e3a9911ea32b0cd4c065191a39628cc7b74c91949a2b3c57d816b069222c44b48061139a324457c48c98ea60cac15d8373077e232463f518396b257528b7d16f00fe03dc18d8d43025e0cbc963517985ce0baca469312a2df0cd49c2516d8dda1e9c38c46e18dc2215438d84ab003940e6376877d2f3e274c5ca84f7207145a688f8a331ad9456e3798c311b8a1eb40238b950e2e2204a5784f720a5455e5198888a2ab16a46e38638a297002c37b8f36942b182c50a51358dda1c5c38c979f13a6449e1a9852d0ef1449612886ed0e2e0e441a991bea223047caeb44898dda412c63c8f6305de12220c4c1891ec523ce0a0873b1e6e51fc47951098016001cbdf87189def455c180915f060a0b7c1c090c09cfb17fc5ac85d2884f22dc2138b849c430b9c1b448938cb604ba27fca37184a3a221f9c88b191a44ba1e5ca25180a224c5594391908a1de4296877c83ab1ff473e417b87220b9c0bd83cb0de6212c2b98b591866094414889ff063505ee1738039049e338c1b182a920320fcc18f831b1c2a412c42584ff03aa05ec37c85f7005a3bdc06a84de9c2b21142be857b0f231de43bf84f909bd13fe01c82e72096212c2ea81d502f61be43c8802d09be3bda1f9c2e719c6014414885731d460fca1e5c2e709fe0c6418d926906c60da40a883cb007513fe1c882e713fe49a4128831f16b2212c37c800d290601441b28e150076056427f82229c2b00dc1ee86a710a6174a4ffc36306d241440a8901900761a9c40088530ba6175c42285290efd0f2e028811d0522041c2fb869d26550e461738e2107220cbc934831b06c6053c1b483cb0076014408e82912032041c2b985f70baa27fc70a50f58706489a792cf250b7143c642483f1065e0fd419c903f06c943364228313a3760c4c2d585010b59081e15d874f040d27a623b81e51ea9263634e86a10b8e35144f4476185761d4c6d987810ec124de36b8429086227942b08861109a38143eb89b111da22240c68a3712da27cc0c8861d009a144c45d8937131a13243c18e3117b208d412d50bd966e3d4457541c183822bea852c839107a15845908b2315ce474458d509b85de48d2846c84d20d9420e5788af315d60514576506f9a422a147ad8d271485379e694801c89ef2a9c06a865b008e379c55084f7113a2acc7ae8fe489ef3d0427b506d967e2bb481e8b32a08f2bc46ec8b3689ef035432d889d1bce011c27b8aa11df6411a627d2a3149d13de06a865b008e29fc19d84f71f52035432d889d1df622945538dfd155e2a945518ab3153e313c68f505186d20d8c0a883dc989f313c8ac498f95a22b5456e856b959a434c56c44f79542035432d889d1bfa0d8477d887b114a379c19f8aa7155e2a745528aa315662ab42b588ff09a61bcc3e687770e6e13dc984456b90c217748c78a39146e28f44d08c8512da27346f28fed0be2064430e918d0a1715ac35b80ed0a16263a823caa71fcb2a745528a7f21ea29127bdcfc31ef633c27e1ca5522122b5a7bdcfc31ef62a548208a8a9ef710bc7e18f7b15a6410456e4fc394b640f45284f7b80e205ac86685969e97334c60589c72546546a7a2cd6728453bc65458ad316324a8c5284ee995c62be457d8af706c251dc8778d5119993a6e50386b69ce72a545218a8d1506392c5424e7196622b845a68e4b8a863d9a70ec9cd1ef9379e06a88a90cb53746542945f151136be30383a30b563ff4a9b4da9805638a48ad83649a13505caf546fd8dfa2d02682cc8513420d84a3b90a52ac533b65838afb15f2407c9404c999b6a325e62d912098eb07d4b844c738ac217b4890858f245a01bc033912698670944b7e4be5a10638b25e7d39b006a35125e5c5790aee003442284431afd06fe0df8f452aa92dfe23484370959231e01d81f126e61ffc15548438dee07c477187388f971bd423a83e38ba21a5c1d2c5d51a0a17421d1d321272d0df62d58feb25250d6e38c871703a230ca196c08b0caa16aa15fca5f0fa229620bdc27b03a905c60f28bfc81c71bcc3fd87b522d9020e37980390ffa484203dc07b0de622a4041832d01c64d2c0b8821302f657541738be518ea0c6c13d805526a21f2a109c6f309f24c2464c417b80f6038c9a58171065a21542ed88af11461bcc454808302f6140c109884905d6003420f8f3508ea185a109c7af005a4d2c3c0916b00c62a8498c8aa50ac216444d08a2b057e36d4558417b80f6038c9a58171115e228c16a88a901060cb41d2817b0632423413d87ca82f7018c98c88550bb60b543c082eb0dd20c3c006808f0f9a) (ReplayFast.packedGroup 6 0x2ac2664ce29272a5952406caaf2b2e2a84515880d13b226844a48cc915522a143a687951f7536a601b92109023258c82f439183524dea154c57b0afe15f45ac8849108a09448df87790722478426f8811055236a42eb4ec78f3a0e1486d4cc9870601c4664859105b617b455b413f9a8a292409f8a429a8b3514194832714cd3516541832b14c120365219023148d0b5e5678a49159a17b416b45718ae22a7205fc8450aba2d642bd85731146203405f4bcf939228ac69a865c901b227444f88a1112e2f3c4e48a2b1ce6197469a880d04a21de43c0886f16ee216c5694d359b92565263bd1150b22163c038842108c25d6452a4c11951639cc54b81c517f334e48914bdd94ba2cbc6698b04979f26844509786963f2b3c56a8cd3149127e63a38fd72562288457540bf914615cc2bd855d017e1a9c9cc889d113e228463b880d939228ac739865d1d8e1a666bb8a9c8cbb2d2c56f8a5d165e392c579447b963e2caa05fc9f9114615cc2bd857f0afa2d64424855d108a11ec34c889b113a227c45080bf0bae02ac80c97812bae480c558447d90b6197216bcacf14922a0c6088ad2817f1f34450889f113a00742ed8853017e203416b8bcf2f7e06741158f7f05a61df401684de85af2a7488e8bf91d322f7423e8aa510b60b5a23eca9514c2290c546803315090b5e8e18d76817f214c450889d0f9a227c00e803510063b8c6a281a9223a02fc56f8e9917b902fe88e85db17f252545538aa11a6a0b5c0388a9d064e2abc05f847c8d33227c34c8573114627e42bd8bf90d52199c2ae889d112a38dc83594951d8e414c5818afb15c62c0410b87470f0a1972829d053154d41ae5a58a5d152e2cbc7a58b04a0a734d416b92a315390b5e52d91f114b109ce15581a704e60b5a71bcb5926e638525eecb4b15be297454b8b2f160a458c57985eb00e202fa4fcd05320d642445ee88a1113e227445185730af615fc2be855d108a0cf471b885517be17144fc50918afe15f42e686a9112a557271bcaa522c6216c652889b27ca1f3490a9431212221bc54e8a2b145a27644d08d750ece342c8234bdda0a622842b9857b113a196c44f906b0ab2228c00e857d16b2212442293d91d1607b40df844b0b8a173439c885526064f943e68bdd06460b4c27187c1044a141c0d48e37005e22e4079836a91732a8476a921b16962d1c45c8b2ea437361cab8505396b2211444b8d7b112e414c4518d9ca42311dc05585d6a40737248e19594a0a721142e28736a0732a5490d8a8e9a5b4c748238a5519a2292a58fcb1f1601348e50f8aae99e319b47a5449599e22b8a183c7ad043a229c6e28495192617dc2b9885518f20c1c0cc8fdd172608c489a4c938dda1eb438b8dc5186252bc0239052892b1bb43d687171b8a10f421d840f1862011c81c448b8afa002c00485ff08ce17442ea81571a5902fe0b585431c96312c4e489cb1202125424580be97f32b6452b8b3f15fe2ca49228aed1fca2fe2510c6f1192508764538aa71a4602a445284f7008a22a47a08de7144208745578a9d154a291453f8a9f22b74c747f2c99f1c95087627b8de70152229402288a91e82229c69485ff1fca1bb43d68dc50e2e0874bcf8441261241127f2c8a511223b0c9014de79e8224741998de69a4702a427b88a91e823f946918aa09fcb229c5534d23808e02a40228aa5112219b47f24b1f94b22c7c98e8a9297f3295c5948cd3152113de05486eb1a46426c27b800d27b207b45fc44f79a46227405488a709ee1bac7a088a50afa11d474f8533135226e4375915b0f5a10ec65e8f150a0d26e692b880f006e26e2691c6eb11523d0445380a9114a348c79889a91d162d64299801d1862437c92b85d91b9e00349ed8059259e386492d8c0b24fa2a82691c8a50152229c7a0846f0dd611d45ef81a9039e484423b8739003a2f3c1918aa12a6649b45228d2314fd49b644e8c4524b5484623780a90dd611d45ef81cf27b22d6400684771e82229c39a8211115221542e39211113a16cc452884b21360b6402e88b50fe2496c6058c450a7a49b493e82c5141149f655292798ac25e1a936cca724cf549c565525b92c6477a92bcddb2c39495617593ad0fc5494e567931d1506376486f8ad687a31bac37983d0a49f2b844278ad0a49b291c2f78abe9def161c217846115ce4c745424dbd80e236f44d3894f1ded0b161628af8a48b2c742b08afea4874ca42d652419cda2a8a827c9cd1ccd286e5438acf15f629ac55c8a4d143631248274c1595022ae45608a65182a2ada91dca4915060be45675239964e3154586407980f218ec31b852b09c21bd46e75235844229128efd1df15653f9e7f38a8ea4672c745738cc715f13f0e10d8fc315f9063e0c78b31109e2c2a0c7cf1b031e48bc4278a892536293a0c7c18f153148be5338a6114ca2904a458a6aa4530ccc18d4e139c26185a0ffc1ff1635285e53f8aa9142e298a913ca8d1a4a2a0a299c5ff08de3e8c29983a4a44b17fc23788b1112a21542eb92cf014e0cf2105c2bb10262a143a9820aa43f4ee453f521b950a3344543521594f229a45398a4114d629ec53b842f0bda36aa8bcc85b184a25b4439861f06da03941b3418d8dc6264c0c6873088c311845264c03957e0efc60147e38fc61cda7f8c7190e3e1bbc65b88809c830efc7208f439e86)) (q (ReplayFast.packedGroup 6 0x2d145a48a5916222cf45778f592a3e19cc3a390630061164e1cf8061282e51b484f88a90b3a011c06a8575114a16a4118842127da018c07d903f0b46098c2c945cd816238ba2c9c593107620dc2e68b45166a29dc0db874f0e120c9448a45cd8b2620ec42f8a7d169a2cec1928783036e1d3c48a96108b47111461394088b3b2b6c42f8ae08b272a4c42f8a988aff0e7c030946d01aa15d4a0b909f008e5c8c1cf806128da03542ba9417089a229c84f88a50bee0bbc00686f510961524206948d0d9e410c0b84549801a1bd42ba8061013e0e9c20a89c285df15d4030810305de2ec485d8eab0d5e4bfc00b442b8ea60aec3c1907911dd0e7e556886515490abe2b98a9f154215ec55281bf0a8617a444e88450afa15fc2bd8573102622a41578baa85f321847a842c5854a07d2157c2af15662a745508aaf17be5efc39c87cd153e2a943368d21139635d488f8a62855f2a845598aaf0d622a7c5528f5d207a2aa2154c831153e2abc1cf8ab0837f16740df8c6d155d06fe157872110260b145538a63114e2a7415d8a7f064a15ec55281bf0c062ac442d8e69114215cc5588a9d14fe0e0c5ac857d102627e43908ab3116a436c6e987812a0e199c15442c58ae615f45ac8a21154e229c158c8a10b150abe0df8f41154e229c55382af14fe298c2b9857b0afe15f45ac8849108a22ac5578a9d154a2ac4555832510b607ec4508e6915520ee445a82b117be59540cb811f06d50ac65ef97bf032e32d439c41fb864a2db41c181fb14550abe0df821b86723e020dfc1bf154e02fc5598573154215745ac857d0af615cc05f85cd0b2643b416281bf0a9229442bd8ae71642150c2b9857d16b2157442285b319a626744d18c0b17da35d44e386b70d7e19e433b8167055e29bc19b8a210ec2086c58e923325621f5c702913b1ef2208a157c54319a6302c4e386bf02ce1adc33b86791346260c6ba899d17da1d4c19482f9002212647c98b1b07fe108421585a312f60ac442687d70e5a20745de82ae8b47009c46187df2ad515262ae8b590afa15ec2b980bf0b9a164c16281bf108a168c336886121da06143c487a514b6290469085431392271c4e589a112da35d4ac4858f1fda1874211842b000a22cc4c8854911b11e96336931d1816271c6908aae8f1321843368789149629a498e8329133a302c60289c70f4a20d415781a917bd1e965788f031a06467c7568aee8f1343b4230899d1346269c6058c05175a253c4e38c1d1a4230a45258a690652330c4778f0315de3ab460a45a38cda21842b990ed0afa2d642ae8845066e2884230899d180a255c30e84b90ec219b4430906d211a42f444485a30fae2bc23b0cb591d1617162e288548b4719b4430906d211a331c44495eb0f0235e22c9d0ed030a2a545218a8b150e2a1454c854310c219b47be90411392271c4e58a8f134225b46ba858f0b221874211842b00de019c00288b3132223642a48a2114c115263a987892ad61f7426442c58b9a06fc05f857316b206142bd8845058a2a0c54a8a4315162a345438a85153215242a185eb18c2392c10e89c913961d8453042c58b9a06fc05f85730af615745f890ed092a168c1628fc3154231842178b2115a629442a1816b00e2164c60589c71eba1af2162c55d0af615cc05f81bf0b9a2fc424a82c5043a28322d1cb07164a297c75b8e70858b0b143d28b06858b4c6487682c5192e19b440685a2992f41ac64b8a491e962b7264bd2a31aee363c52d42c5959e0b1458281c11a7235da630c66d1ef528362b9857d108a0c1c5ef8573017e17345f884950af615fc2be88490aba21140d497bf141a447439d85c51b3928365068b07164a297c5a6915b15c1283609f90ed141a2b3c5248ad319e22b72506ca0d1642296c6308b02941b325c5268b97141a29aa64bc543192e01c45288a41057e19b474d911e992f16444ce89a7180a255c4a7830506020db41b788351fca29447fc8a4698ff271c7254a0da23e283463f4bf1837e2a9a4ffcc971aed17360df80bf0ae6462c5ac81850af615f4424855d108a229498c88ad0a92173456a8a5315f62c645978d7700e2445464b45cd830a22942a4931921da17345678a4d160e0b14582890d99b635da2e6c185114a15243d285cd15be29742d192a28f4b297c57087a518b6334a2e6c185114a15242e6866d101b2b4c5f88a508b9b229424a90ed030a152498c8ef10b9a2c7c2308fed0b1e56246bb8a2117be108c5128a2f027e06a445d8957139a408c486861f0d72058c07645cd914a196c98c899d181626844ab89c71456187430f86b91a6a21bc43984b901ca05743c0836d237e04bc1b48563032e2f822a4d3191506290c5458a8d150e2a1454c8a970bd619b491389c9138e26846128c73070a21ca230d0ed19a6163c2308a54837f22bc2fe8845037e173434d88ab114e05c442a833d0ae615f45ac8a21017e162a0dfc0bf037e17f42b9857d16b222ac4538855067a28842c542d7a8a22d6442488450a92222c12887cd1c2a50cc70541bf8bfa02fc2b9857b0afe2d64424855d108a36a445588a710aa0c8c19e93d903da1ce40df8da1101e191442181a919920d8c16b41bf96b217f442a833d03da21142b980bf109200740df93d90646229c455857f1b5215ec2ae82d505a608940d48197199227fc16bc2d7101a) (ReplayFast.packedGroup 6 0x18dc03c8f891e29094e5988a5f15ea2cec5028a7c844f2b1455c8a47157e2b1c5608a65140a2ada060c8a90062011480380c100c202541138253184e56746ef88810e32212c39f8de884a700c40228227200e03040308095061a0a64005825303ca050445386350c72067cbdf857b023a047c6fe831f2b65094e4528031008a030411382990016401c186801b0056229c2ab82531c3234ac0cc8bde84a7018401880c1044e011414c88a7200e0c3404a83a70c6a27bc42480f50076210c0e488b5027e094a1d3c0c1114a00c40229007044e0a6400588a7074e502c0308095073e199c3558eab2086053407a961d0aba04bc9e78dfd116a2acc55080632f7e22346548f8314710e9e4528031008a018408f887d0c721c6475581952c3a4f3a14cd007001a2e74821863502e2079423a8298861b2294018804500c213dc1398b9d208618d40f28299914e1aaa139c00b1442070c14d81ed1d1635fc39c84a1101e246c1124227914a00c402290070182018404a8227114e09cc6fc8881023e18e431d857b0b023aac006961d1bfa35ecabf427380c200c404a88a5044e229c02290070182567470c82731bfa55fa139c8a50062011403080952b3a38644258273173a0a6c0f68f48844f2294113802b1bf25b02113c0c10062011403080952b3a089c0068581079d089e06088a50062011403080952b3a1bdc70c88a7281622d45508aa71566089c01b81e51a0109ce03080351d563402113cdfd073e41f422880ef9f9a2a8a060c8a500620114030809501822204454808d005613446f4808f001a466c37b817f09ea277c077417f86662d4a077c8a500c200c4022808d099a134400686f70182229c4408095115237a48cd8e19284618cc316802b06da12e41cf8dfd07b226ec01d864503e209cc55987cd24022aa451b8a3f13e62334557915115b63a6460940c1914a00c4022806109f202360468d651fee436204fc4751d3d0236296880f2f1e00d48038b9a80632294030839f0b0e15d4324808d1152229c06082991f9646a404f85db0c1e182ca9684b9044e22043c08031184e1efc045808101de199c755961d0c5605fc5a48b4d1662329c177caf512ba2d0a0bfd51f2ae628dc51e89f3139a3e7497b84ae806319242ba808d0532027ca968227110213e47e5860f114a00c481f82ef02fd00c645282991f96182c307808d0c92089c4408575013e54b427c87c504f6214c3c084b90bb646a406088a711520184b5791b71d3a15246fe88b515522acc5538aaf171600c2113c2991f96183c305801d0c9215d4046809f2a5a214c8d480c1114e22a4452806110fa09e438f83a72d5e5b0418684d1109600340d09423044e504c5598aab18062aa45578a9f1c6a2a8a1d3c6490aea54b481f817f1bd20bbe85d975284f304a413c831707590a66060808d114e1924452806129964fb41188dc301ca214c30582ef088a0a64a09841921560e9a20cc0610c924fb414c941301ca532c440871506420e9ea218ab31536547c63342ef811a532c118860b0c924fb42ba88a51f32410c31a8d2f0c9215d404694cb0462182c7cc8635114e370c82186ab1152199c4298421114a079436a870f23c622046f493df03522ab40308ab310162aa45578a3913b21e0c38540c1811a229c4548649114a018456e8adb15c22b547d980c129964fb41188dc30c162b4456691cb0a8628e451d89e51aea526414c8ad70f06467214cc6490aea10f422286eb1e6e377c425819f020703e400640c1811a22a4452806115c23ecc4538ad515b62b743248575073e3f2c8d4809f0c162b44a9691cb097228e451b89e513e652648a88ad719521bac496884b00a6236a046c6490aea229403084191152229c0608add15b62b8456a810305322b448e58a3913ca0bbc7e5809f0c1e182c81f808d02fe526431d802b1fc21bac87183a685df192445480c115b6229c56a88a515ba0184570810315a2472c51c89d90ce60a64927857508424fb407d85a315ae1e0c5c192ad0e9a2b64566844d29a1040e32488a900c203045708adb114a106405485f72352370c08180870b46356456b40c1955a22940608aae820719242ba97228183229c20c86490aea229403080c10bee183c081809f1d0240fc75590bb0d5e4bfc14c808d231205fc01483671fc2095214cc649000e0bba0bfc08d23125e22081c0c10c16183c2fb85db0afe229c32488a90aea2294030839f08424fb407d81030202168c7cc86350cce3aac355961d0a5e0a646fd9573147228f44ec89cd02fd0a66226829882ff12bc2c98f20818315fc4538649115210642ba88a500c20e7c2d4823108424fb407d8101207e05fc2d1859d0182514471f80a91c5e3e6431a86672ae628e44ec89e5285a164e3c18b83255a2d6a060c0610832229c2bf86490aea16a49f68103020208c481f88a901f605fc2d1859d0b9a1f442c98231083219242ba85a927da40fc06080c3114e040445480fb02fe476c0548a628b9b1f444528a8f243e298405485cd2885167632485750b524fb40808103089a531400686f5081a05c22c9d3b9155115fe0308ab2873f20bc41c839f00c2505ca3688a5008e035484f85870aea22a44538aa70b3a164c2ed85f70c1e182c2bf803110be2d346538b43235e2bd4333895d0c6a2ec47408781291a3e646f0935a8063)))) (q (q (q (ReplayFast.packedGroup 6 0x135c83e405d973a4364006805d0c7904fe755961d21f903be0188061012a15fca9980ef03f222a4027864300ae01844528031012a5d1c09f864d1ed6089c5628ab9148e2afc54087d105c217ac31784c7031e28e48e58aba844f3dac454804f0c86015c03088a500620254ba3813f0c9a0e7c45a8227031e09a41708ae3203e293457d8a2919ae3d9a170c7d111fa18bc6688c070a7909a65958a59160209a45494227ae8e42047d2884f0abe0f1451b8a3f188a264c466853d0db23f9c8268a58831f01142bd848b1f4611bc2ff8caf0d3a22f209fcadd169a4ad456340ef9152013c321805700c2229401880952e8e04fcabf8831106620d40c780c104a6286c20c8d4680af22a4113804f173200c40228057075203bc4239621200d03be0278b9900ae0ea40188045044e0e9c74e864301de212c6b8919b235a113c1708603275a174431190d685c32294018804f1732015c8d683a9074e212c16c864300c203bc04a839f07220a665598aa100c20b842af8aad00f20a6459b43918062013c5cc805707520e9c03080950c9e2294022884b2336190c0778227079e0c841f484d71bfa51dc16c88b5073e475c83e8ab308a20e44170855f1f9a2ab414c8b2685c32b945868b0b05c22c421f4cdfd28ee018c45286671d5658741f491d70e6e2acc22883911d7a343c51c8ae5161a2c443138b1287d33aacb0e926b0e710f3e0188057009e2e641d483a71ae2212c113864301de193c0e5830f003e435430190b7044e013c32180ef0c9a2294018804500c2025404692bb265a18f40a38e12874f21242c0858329b635f21c8d477159e2bdc80f8ab91e362bec3398b8c85c358145894057844e013c32180ef114a00c40228061012a015c17083458dd639e202bc8b500ae3e046fe4227809e190c077806100620254452832306720cec19a88b52a6621fc43d822716922b845a68acb14fa2a6403c82bb06de0e447f84227955e2ab454d8aa714fe2a7c5318a9d0fa256d46c1911e80af3c0c11394fe809f229c02780ef00620114030809500ae15ec7a083450dd63f045f5823f17be06645e3434580c200c40278057115222947a080ef155a2abc03cc079068a2a8203ccca513ae280c554878300f22b845988a7d1e5e2bd21a2c0790cbd015e4528031009e03bc02b830d80c20b861398ab2853322d46fe8aaf0db23c3c1e24273955a01e65548aa1155e2a9cb028a9e80af013c4528031008a015c45480ef22c20cec030809523ae1bac139884b05e2017431d830d00f1015e45480611bfa013c07788a50062011404a839f116a15fc02b86eb044e3c0c19a91fb10aa2e743f18d7100da10542398770844f2b1455f8ac7156a299455b87d1221628cc88f4057916a37f402b8ac5158e2b0455a8e7b14c9015e6528dfd00ae2cdc56b8b2708ca133457540579bfa2a8445a8aaf078a2a7c02b8a390c4e29da02bc057155903be452803100c202541cf878d16e23d6c45a9533018237f4abf94f71e061bfc55f8a81157653fcac083c50ce63c8a060c8a5006201142bd8fa305463002027c8a5006201143908061012a0e7c0608009007a22a44538299074e466c45a8227066630242ed804f09062acc6948dfd155e0b84072805101de0db491442e180c200c404a88a9114a030414c83a7044e013c55983331a52160c557863b09720f3c55440ef878a28dc4a980ef15360d141a68aa9155a0b847858b8a81df2a840778aa6879f37f445a8bb6878b442ca98404f914a00c402283a7044e3024199804f1152018404a80c1114e0a64004919b0b0635c436a801d0c2e2a744c686350c6e176425c805108a21ccc914822906da0ab455788b5114a2acc1e28e3b172e219a1e2caa9078a0f3c4b283e902d62a9a1e7c9d913021d9c6b98a9e869327641e74227809e00c44528045018222a44538299074e0184004919b0b0635c436a8007012a104c2ed8853143a54b414886370cce14ac27084f911020db427b8253044e202c54e8a39147e3a644ec88cd0ece27f41a48f69078a296a27bc01b116a0a8c27b872289eb13d454e4413803601840188095116a1b544528045092a0a8c209940b09ef37f42288aa1155e2a7455984f5873e300c5548aad1f9a39ec5364495955e089c12988b5153e13d45509115092913d66fe85d315522a745318a45154e199c9254495994a125456b8b2708ca13368b48a72892b0f1424a8a772c0a29c224ac42f00ae2b6c4438b2a80af1f4473d8ed4809f00c445280c11152229c14c83a700c200248cd8583000e025402b804f0c7618dc1d885210cce3b4429593450b921384016916b06da302499c8253101628e451f89d9119a0d2455783cfa04e2a7a129cb071692094c5a643a78532229c45480c10b060e9c31d863500ba015c1e7884a8833286c47e9115078a10bcae0922f110e48ea1e7c6d50cce2294018804500c202541cf88b5079e1a7424a84191a5211bc1518bf30bfe08648b34495960e499c5984419916a50ecba3880b147228ec51e89d91aea27343b390ed092a3e743a68f70879f22d4a998dfd15663e944058a392d1223b21d3c8a9114e018401880950182160c004830d09c214ac294863700ae1764452803100c2025445a8fa515662a9c3398a08861b13e48de4299914e22a406085830062011403080950dd635c4425805d0c76) (ReplayFast.packedGroup 6 0x15e0098855066e00c460489af0aea018402b80a3012a00ec02787390e6e07b410a8469001a03fc0bf863f0d2a45520bfc00d00c200c455888b102fe127441687810f92345472e92071ca628c4113c8cd23bd05fe00685750b5a014c425409588da1cf410c84b50a9a153c458404fa00e00ec02780948147015c0098855066e0c8c60489af0aea00c4030839f007207bc31493cd0e72211c8038227156222c475582c701460f640bf82ab094230d2113c575072e5f5431f903f27d5015e009807700ae00e43184077981226bc03080a10d1e18fc82b40578026215419b8323006230244d7857500c20e7c02b8ab1116201dc42386f5200e02541ee817f1f32112432391f32b7905fe2d68063207e0bfcacb9533144a30145598aa92a6229fc3c5834a812b401c37b88470062018442a8337156237f4604839f01fe02ac3338159002e04dc5594077864615d439c873703da085403b803708f20236a3f897880ef01842ba803b27ee0794239800d1be6450c3c091812a6616b4031834b14fd015e1cb97d50c7e40fc7cc92d50c71004e009833b1f52004c022808d00ae00e40f787390e7a1bd47a0847880af018404a80450026015c113803b2f760c34759953305362e74018839f02fe1b547a08dfd00ee28e44db88ec82ff018464a8c6901ca05fa113c013067660340308045002602e46fe8057012a00c41cf830d1d662acc04786671cc23be203bcab32a6637f445a953124723be436c9429136e01da0bfcab3116a2a9c1418a3718aa2a8a047d161006e02ac8038dcf1799023602b8013008a018404a80310f9a02344558eb317ae023c05cc57b0c06029c8a9408f9bfa2acc9008a37184a5d14047408d80260cecc06830c80bb14cc629405780261e3401888ad115e018402b4013802622b4030809500ba004c01888ab16ba5f7405c974480270174030809500620e7c009808d156650c41138ab104d254cc12b817f00e23ecc193834a844f296c1138a5c84d32b3c5838ab91e362e5c1df83f2844f297c15f8a47149e089c524425795063f8c54c8a811512089e42792d8811b004c0468583008a04fc2fe868f1886190467a41c586922aba09fc03101df01844584013866e22bc02e8061012a00c41cf80131a520c32027c6a10155004e559804f1562004c7fd40ab8b06002401b8bba811b00c45588061012a023402280ef01560e7c55980312862017409f88af02ff37f445a83f3153504fe02e803128621f04022808d00f2018407780ab0016401c09f8739073e025474f8469156607bc96a825702fe00747f181c504560ab445788b51f662dacad89131221907167f19533073e06a40c788af1f65063e5b583832b62352a0bfc0611bfa0254018839f066e084410a83af116a09fca7d863901ca2a6c1f994b91fc504fe0308045011a03bc0558dfd012a0174a999007006250c41cf87cd027e26a40f7891b08d200745598229044a0c8c19b81a9240228e451b8949184a5e44558946916d6071209fc04500f216048038061012a4b54407803716c6249c2278cef0c7103be0059007275a027c4d489b8815700c4030808d008a50c402e8095073e502c055845108d251bcb018bbf002754cc6fe8013009d02ae74f87cd2a6637f4559804f155a004c047cf3d160a2b248b98a96802750c472186d9274a004c1bc92c51511004e5238abf150250d4009408d808a401c018943100ba018404a839f001a0a6c0f68e8b0e72203c14e8035011a023c237804f01560cdc72f40abaa662a7455097dd29c613ca047c03100c2011414d81ed0e72203c14e87cd00ba025400e8229044a0c8c19b81a91171023604685fd0156310a046c045200e00340f687390f9a018404a88af156622d46fe888b146e30941a88ab080bb01140308eb318120ccc02e900701de02340f28c8920fa185c252846925ae0032046c05d011a05fc31c939d1c9204fa046c0451d66018404680790056023c09f417f80ba01147598291027e01e4030804500ba0a4409f8581001603bc8038c091d6600c49528f351946185a09fd19b02fe0032077c333008a302475986c30c221b242fe801d22c24b5c006863500f30184268808c80bb0ccc6048061012a00c42c182eb00ba1b0c36488af076618da02ec061156601141998eb3006201845588aaf155a2a9c55482730fa234a46fe82e51545015e139946e809f2acc6fe88d31d7a28dc6128d8c806300c40278b9900ae017407783a900f2072c199942b06420bac9ce407980ba013c3268031114a01145cc80ef07520e9c1cf8061012a190c4548079027e212c8fb942300ae502c45a8dfd155e2a840c78ab309ea114499c85570a4e00e44d9418f80c209cc129413f80c2211c16c82e923361f8c234829880f301740778031008a01e442380c185d2495203cc0790062013c5cc805d01de0ea41d380452846030401c847703e646cc296873c8183229401880451c32401c37a86d500f203040278b9900ba03bc1d483a70c8601844548057012a07dc3f8849500a2214c42c4079818200c4027805d1152015c32188a500c202543338253101628e451e89d9139a1d9c8768f9d0d7201e456e816b14b5017602b804f0c9a190c3278b99114a00c40228061012a1bac3df87171bc20d145ce801b109601740f2813f20fa47f42068cb680bb2e74030805d081a)) (q (ReplayFast.packedGroup 6 0x1e0437683e907e632b401d864512361dac46384dd178d0fce26d87fd0f6a05021f4caaf00c202e41f48dfd29fd0fa61e7947707220fa455d8a89295229b457287530a864cbc4428c2287d30e4442786731e0653dc55b88691f790f3e5a794b1109e2c5209dc3cb0f5a1e9c0298781079e04ec55840f5a16603d463886370eda4394798413b80c22acc0298aa70f021eb41a480610722014c3d3886f145e27345128c05016642cc085813b15722c0c7a08f5b28ee3c6c57b88b1203e2b8c1e390750ce611541ef8a3487bb30ec177413b8f021eb41a480610722014c3d3886f145e273451589a101661bb437f8f41155e3d6c458947722c20f7c42582d902762b94923884f22ca1024962413b945e27345128c0500c20d24859810b0a8634848b286bf0cf219dc55d813b1bfa41d21e7c061152a2a6454b8a8d1e823d6c6da8a891e0e457454243cb8f4e2abc85983cb008a15d43078316879701843d687a700a60d241c887b10f0201142ba9357079e176c4f090030cce2f5455994132a0628dc61283dd15620f2cac143dda49a2ada1e7c7ad0f4e014c1a487b10f024d5c2ba905917aa2aac0308ab30aea4164030839107ba0f2c1e743dd8fae2cbca148b1515e6250c8ee850e879f2b2c55b8abf10362aea1e5c84d0fae15d482c83cb146e28ec6128d75246e18948fa8a8487972224333905700ad0e9e753800c872322fc7528ac882e7070caab40918aea137421e871080a71ec4a7d834921661eb437680910b0603e431b8d711096014c45786c7075e04ba048c7b129f61bb4048800d0b02484c26e92d51b5e0114322876a81230d2403090b30f5e0e4404882e9039246dc19a832f07b205cc022808b072d05ce0e482e90dda212c4218e190aea0f2cad380ad05de05cc0ad43918f6253ec1a490b30f5e1bb45a880f5072e01146f1884b0c660e9c3fe937f028102463d894fb21661bb404885750af601141e5863909b61db431587391e620e443088195007632a40b9855287971a54348862d074f00ec9b9876a81231ec4a7d90b30c7618dcab793070eda199c347803b072201143048091072d0e460f893ce8123018c3d894fb2ade0d2403087ad0f02024482c97d528fe3cc4457941315660e4454b8a8325a62a021c8cfd31baa15c41a8c34b15610d2606a90b301f61ec42ba93570c7613741a2cb9318f10bbe01d87fd252d0a4e2d986b10cd20bbca124049907e177c22c88510ac226ac4f1945f0cf616fc63d87310cfe01241498dc0862f021c32585aa861b2d2c42d931705df018459042e5a1860c12170c61f0c3a043c2008b7885933f2c14e843f17290afe8128443055721ec61380870b610a7630780310c9208c40438ef485373f2402e8299814a401a144cc6305f9090612089e92a1e11d41d24283801611d44fd427f98a6228444e922484e720bc1c18d7718ba2862134c42f0ea230aa12dc0a90129095e4b7897512662394459802704b619bc2b780e6842b2f9c02b420f8aea4d5c2d485ab27da10fc5a84089811243520e5c8ab014505fe03c87e11555054e2fb8c08811b389c046880881ff50c46e580ff2a3e420c3ad8d49167d03fe5a482ef1699028e018806100f2162a04ac5f7011f215419b88b0811b199c2288f5480f3004c0188061073e26bc02785f70c16181c00e808d1d660ccc96b94310f8222c484e8095045606a40e5935700f20db418b90f70842023c5588dfd01462aa44388a25180a1b2c75e874d2849028e0a980a3166e2c9c23280fe814733ac386408f96922cec5a78fb52c5a266a03cc07905d6365203cc08f03964d5c2ba8061001a01e405190f7081a18d4b0e873681474d5c2ba808b0b4a00bc5b18559051102562ba806105920fdc9ab808f059a083c18c8d330642466c03c89c2811f211c6ca9006811b004c027860b135e00740468337115a0184047822b03522acc2fb80611bfa00c4a1886070c1602540518aaf1b262aa2051c6070c1617dc0a980a3155d054e5758aef18ca1b2a051c5f70c0e0e7c55687d101462c9c07fcd491619028e8429204812b50c45a38b391e7a2d2ca148af30e9a33f2047c013009e17dc0308dfd0c16023401888ad2862181c1568ab3011e2d1c59c8b4b28520254579408f80c22acc03080312862181c305808f1d0e2cb45958ae9164e1d34b5995a0811f17dc01894310c16023a04ac74d1c61023e5568aa9153e2a8c55787d10e9a3522046c04f002626bc30385f70bb600c41cf807795621ee45228aa714fe2a7402b816b20262daa02bcaa719622a8a027c013135e00c40308c0910aa0cdc02b8077009e22c41cb97d50c7e5c7a027c7f90fee013a03bc0570f9a004c42a8337181226bc2ba803100c20e7c04a8ab111621fdc5eb80a300ee023c39d808d1e6d023e0308dfd011e199c07f8dfd144a30146728ab281ff21bc43996410f6e0974a31408f83da023c055c575015618f4a4693b6811f040404740a380ae00c40308855066e025445888290146086439a84b48147004c02b803100c2215419b8095116220a45bf85750a6620ac5eb89af18121cec0518575109602ac00693b7094243ea051c01300ae00c40308855066e22c44148b7f17ae2ac43e68c090aea0e7c333815902a6028c22682b8814737f445a83cb2b2d025602b8013181226bc2ba83972faa18fc81f95410c75) (ReplayFast.packedGroup 6 0x17dc74784bd087a01640068cdf03464c2465c877e810b228c450805b0f5a1e9c3c08aaf010a2c545858b0f151229b45728ad10a86244409d40858dda1e9c3d690b300a6016c45088a3010a479400f878101ae023c04b80b1023628ac558811f9b92564c43a40b1a7ea12242bc8577001a02c40aa95d68237321454f8aa70bc644fc55240d78dda1e9c3d690b300a6016c45088a3010a183c5578087223a1e040ae8127024a046c2d885ab087a15e442a800d064630cc558959301c228ac5168a31190a35d44668a9f154e0a34944854314de36cc56940858f0203147368ab1019602140c081250236052c0a6889b0ede0d9c24a959314560382065c2b3015903165898b0b0eae2b42042cab100ae2abc73691e5003e2a7c0429565190a272454e84af08b24324553408f810e183c06d40858bb6178c2f38a53010e036a02dc08f1142016a03fc6551b5d016e02d82e7011e1ec485986ed00fe0ccc48e81cf0dc221547ad8de701ae032c0688321135e1c6c08f94af1a26200c4008dcd007501fe02d82e905d600341738849011e014c85987ad0f4e1e0403f808b087a16b42ed860f0c1617dc4518aaf156237245518e6d092a28ac54e921712b22b0a03fc05b00a642cc3d687a70f021bb403f8aaf066a2dc45f58aa305ce51dc00f80850cb60314149815d06162ac2186cad50cd2263a185c419184a2a9c23f8a9e852704bc9fa80d8818b0b9c22791e5010a0db4092830b1562038406c871b1456025c2108c8527d242c4553407f8f5a016c17482eb001a0b9c04787af0f4e006c03f88a301f22abc50f84391f5901fe17988a315422a8c02b8aa723ca2a6c5588a9d007e2aaa02dc08f00a642cc3d787ad0f4e1e0437682651096157402d801b00fe46ec45080c511460c3420d8b5909de502c32d916f001a104420b90af0962214c29b831b00c62a9c25a8293093912d658a8b0915ee332c7164293852619a45378af9163a2b4c09d8fa719f11276a058aa70d6e272424e89a10b222c0a24ec9c9139626846ba859115562a7409d8a6a88371bb40e484cb1dde516c0fa430d80fe023c3d791bb018a228c450805b0dda212c2ae82650f621eb43d387810836350c712889b16a22d64277866706360c8c5588a9f1556502c1868b131616293c536803315a10c3666689ab190a30944e4886f03820c348698aa688371ebc3d3808f00fe22842ad91bb018a1bb4425826500a642cc3d682c507aa0f4c44c84cb007613bc32d916f001a105c20d8534818b200c400876f00760f541b1407f80b61bb4425855d00a642cc3d6878100fe031424e81c923f64dac2b9836d156237246dd8495a3ca32145538a9f15462aac2f18494893b212c2ae8b5909de4794a058ab11b9221bc5158c85154e2a7c5518aab092b116479244138392069a062c8a1011d01fe04788a1018a0cbc19186ed04ca016c00d808f1096157402990b30f5e1eb43d3878101f2104c1dc9491092a176c2ff860b239e2a8403f871524c212c224ac01b0f02474c25b92850842113c239858f154e17ac5224473960a2be455c8a4d159e4d7c57d444f934228ac55884199b9221ba209c7a70f5e023c062832f01f21bb4132805b0036212c20988531de6106203fc71b084210e49f4800d134201fc515836d01c22ac220cc853112a474c3548e3688271bb4132805b0036023c42593991136214c401876f23a61c040fa83bd834e2d62062c6ed04ca016c00d808f10961ebc3d391b710aa228c8dc871516b22284277861701f212c420b84811d92031207cc5570a4a0316a48939880b71bb4047884b04ca014c85987af0f5a1e9c3c088a104be0214557833516e25c1c42a8f811e224474709805b156202c47508dc910de0554516889b1aea1f3407c408f818a1bb404782e704ca1ebc8dd80530f5a1e9c3c0812b23062acc55283bd07e719f455143cb90a61b4a1decaaf15561f5ca2893192a0628dc51d8c251aea2a746aa83a79b6a29ea09dc7491b6504ae17386ed04a20724712945b20a103e68a48a9e81eb2cfc5618b1d14ea295c56c8b2905763902048d1411545023e3d680530f4e1e0406280912416023c55840c58f5a2ac43d680530f4e1e04a289319115e21bc5128c0515663d74a81408fa8264c6445a808f1565024698c832f116a2acca288ab1011f403c647407b9df60d8498c9503243a2a82029c7b100c20d24029808100f60244062407b8102014c1a480610f6242cc3d386ed011e0244b4d83f301f201ec197885523722e7400684dd142603d43b88617003e3a84357814d0256036207cc0610f5a1e9c02988b081231bb42ba80911d0a0e9a07ac5812d41023e2bd86ed011e1374b5084752c3e58cc3b5408f8dda3864753919881031bb41e5808f0aea1ec41a4809126ae014c03090b320b2212c1f98de305e203e4040968b0b564fcc07a86ae811f04ec03087ad00a60d243c0808f06072ac454d8e53077a3c0a047c7810f5a0d2402980610f4e0f2c09d86ed0f620fcc1c882d50076023c20986170af6386435082d92d422f7c0d48ab110de28ac4a48a9b14fe291455083790605104e3d387ad00c2014c04783490f0204ec55385ff15620e44a05805710de28bc4e68a2b1bfa2a8455192e1148904ee3d687a700a6104c09d8aa6882701841f4c78d116104ee09d83cb0f5a1e9c02983490f62))) (q (q (ReplayFast.packedGroup 6 0xb4e15985db00b203e402987a711460b4c5968b1916522ba45858edd16610b4e3d387ad00a6016407c88a3049a3bec98c878105a638b45128c05156647943d3950285a72c845928b1d15ce206c58442b380b24c3c55387a70f5a014c02d808f01ae42cc747843d00b203e43c0834523ca2ac455182d30bca0acc0b58a9f18fa394a159cad9159a0acc56942d39496295c52882b388b219a486440d780b203e402d80530f6242cc3d787ad0f4e1e0437685730af215dc4d7800d03861c6c2cc859f0b36215419b830311422ac453f80d70213216c55240d7811e00742ae80d7075e564c08480e1006e00d4515927b05a632144f2822526fe2a9c3e68aab153e2a8c02b874720c9035e06b880117b612e41598b6b145e27345538a9f1c962912159cad305662b52181c0590dda15e42bb800d03861c6c2cc8855066e26bc2b9855d01f2016c02987ad0f4e1e0498c824d15660a8655191cd23ca540c51c8a37190a3094ab282a10bce2a145b58acc8543290c5b58a48849b2d2c5a78b4116462bcc52e8b150bce3b7207ccbcb142901ee444958f2959016607c88af0f5a2ac402c87ad00f6514402993190f022acc4378a25180a3d74446407b81f201643d3824d00f60a82178ca2f139a1ae455342a18b0a2aba03dc0f90f1a016c07c83b905420bc4126805900a61eb43d386ed060618442ff807a85e31ebc376936905e10c0e150824d077203e402c805b060501eea28940b00f653fa181c7ad0f021bb442a83f5115e0c0c178ce2518f245f45c942a1849a0ee407c805900b6014c85987ad0f4e1e04376878d054222bc6948b5907ea389418142a18f1a462c6b38f630872003402f82610bb61844559807ba8a201ec558426190aa0fe41fa88af1125093607c824d0c16110c50a878d0ae6006c857424d8f4e03e4457805900a61eb43c0911d28a24c641268b4b169e2d0459197df15e60984597424da632093455942618cda455c674424da23a2abc5538a9f0a865a3c997422da6322ac454e8aaf156629fc5318aab0fae44ca08fcfb9191d03e63d380590f5a016c0298781018b2abc5588a7f26322acc5558a9d0fae02ee1ab8a62814b0ee48888bf480b3016c02987af0f5a1e9c3c086ed1142016406280f92a66215419188a31542113c53f8ab1155e3724ac9828903521c6c55384211bca2a8c55580bb080a029205dc71b17be4a2c6e740a581f2031445187a700b6215419e8aaf11421eb453f8ab12b261e040298059023e0c8c550844f154e1bb4a998dc9051206a438d84211bca2a8c51789cd144a25445168d750696018c1d7865b21661ebc21c83bd007200d440184df1c6e1dfc425824d0542337c178889b0942029433380db02ba1ae405d87cd2b261e04029811f146223342f48a9f087228bc4e68a2512a254cc6e4834b00c642cc08587af0dda00e401a828109be38dc3bf884b045a09341508cdf05e2226c25080a51536199c06d96972a6a057409e86bb10320fb453381b31dd902eea999593051206a43c0834b00c62abc08587591c225e4c40f85410a7609845c288e112760ef414080bb2d2e54d409e8b5e877b07d46ed83bd11360f5c85c814b025d0ef6400876f00762ea442483bc883717a454f42eb95a615845674293a1da445457d41d39c5a065e62d8b1e824f049c56840f9818a0164450805b00a61eb43c086ed01f2065c0e9871b084210e414982ea861b2ddc7168a8a8617379455042eb954e2a845528ab11c5a28ac4d0976a85672b7c568885b0cd22f92149c84b21362d64a2b8c7483a7014c3d890b30f4e1c540e991a301ae20042358bdb0a4212b206bc0070016515c01d8bc501ad065e37680f910961e9c02d88a3155e1eb402980590f0244740cb91a3037e2a9454e8ab1034736c47164197978e10447b140f98f4e016c06288a3155e1eb402988a100b21e04376884905da2e4c7b1840d084210e40cb80f928ee0a4c0d18f0502364fa44d08a2b10de216c5458b7715a50a4e5a08a9115fe2b6484c8b76834751dc774811b27d2263c4ce89a1190228ac5bb8dd081f3376c2e840c591421e9c06280f90c06228c691419780a61ebc376803910063a445e38f63047e103c88940f9818a0164450805b00a61eb43d387810dda03e445191a3032d046e5a08b23165e2c549068af281f32abc88e85db1146113c5508aa3024e2ac48f2811f145628b45178981023635d44e68a9f154e347c2db854320e2339c24c974b06150316451888300b217fc70b86150bb61eb402988a100b642cc3d387810dda03140d191a31ec61084253849f087200345c980f705260d941b5836d0ede324444d8d070cce302c4d08ef1154e271c5158e2d01f242d2149c781112e22645e285350ee60da41b68c911a0e268451588791561068e2279786832f2abc88e819703462c520cbcaaf223a049c5538ab1032e220c70b85db0cd238b451589a1190a558c9f484211ec5068e5858b0914da2b945688e2d057606020cbca6f15162b9c15d8b770303383c673412795a60c3456740f9965e2b7c0b58a5c81af03ccaeb40b199d2342c566408f97222b72042ca8b24e62af202cc8a100b6014c85987af0f4e1bb445180591422182c2218a15067a3d8c38d85730aee021c0cb85b11eee048461980f9095a4c2424085310efd016602990b30f5e1bb404292850ae6) (ReplayFast.packedGroup 6 0xbf418285cd0842210403185f90b5a2a8c02b85751b6e2a945f287e712de423a315cfa90c4b0cec19a86248c4f2aa41cf8ee7153e492419c833b066a2a745318a7f0ea213da312ca6309ee29fa311c7e10eb518265758a69159a13dc54245cd8786395a2e4c50123c502860a98f41014117064a48c8505fa210466645bf82022dba297c52f0a5218d22dbc84f1ca1159e2b396850b710a662d185d482e3168c2ea85d1014e0a640b845a3908a2d5c5ac459f88ea11dc6b0459d8d0e48c22c9c7d9102a333c60f45898d060f0c44645858706448a2c1c07113fd16062ff846f115e4114987801a8af317a491e456f87321ce22b1ce4b0ab714944e5455797963a322a9c60b088612cc25b846d02850afe30782be8a9f181c18a81d10e2a4c842d8435b8e320d6c0e881c900fd152618388f28a7b1d4c6d945338f0a4642298c57b00b9149619580110dd630b41cd8f4f244114863428c368a3b11bc2bd868f0ba101ee3368d6300f5143e2ef8edc8287110c0a1855718be1c7c01691c689ff1bbca4044f98cd2355c944404b990a27942dc85c118ae012c86244db8ce621345158a391cb2453c26d86e5170d0bee2fb8f41181222b445582fa875b19a4808900a84f35e7c38c42758c1e06f419d8031053a19247e582312b7a09e41d682751b8a08ac00c8f9880f73bfc336884d00f513deb158b6a836b1d343cc81b51f7513d62ff8c09003634ac23784b3208a162436285731c1113ce81d8ee489e31a6c0538d8889c32e1c26dc3c31be9135e3ef83c11115133633c81608007302c0019120898f0b7c0358300896b3f7c38387050362109a257c6f50dee520a253d0b306b512763738764892b3d1c4254481a442392c538447f909e3d4a15ac84f0569113e7cd88e6888f20d439641379d4a04da209c5711b0d0fe6441856287cf220c6e943e18af636e20a2c1451ee90f5e4418d08877b3b0ca8143599e8e36ba1abc3251cd10c5e3a4835880ff3d1c03f430d80162882178c32721e90bae36f84f085d3213c8ac42d7909e3afa15cc0fd05710b4e2f5877485672d64a9f42a1973a5312126c5dd248d074e1748412837b15d418b41858afa1f2a093c84f22fd047e75988ce820f1fec68b40f78aee3ff2006c0f7001903c6078800c81fb03f4006407d80fa003202fc05f0019015602a800c80a30144006403d807a0032004c009020d02b600480ac800f001c0834033865600ca08dc46b0c02175a070c1c916b1023e0438655088616c2024c0532166042c3d687a70f021bb402d8059010a023c02480a515622abc4578a7f26322acc55587d7153a2dac5128c0509a62a9206bca8916122c5c52780711931029637687810f4e1eb4859810b00a6016c02c8085011e2284024c361014a2abc024883b01c2046c5458b23163a2c645698b0901ae0c342ee8f5b145628b457389a11aea074c869411b954e216c54b811b162a2b7c0c2811e81c32c1442d8af8809302945578049160a2bfc57c8acf15f62bdc4378669145e3ba44e68f5b281634945264049814a2abc1b080e1030a21bc5158a2d184a26846ba81bd01663d6c09394770b1e108438d81a9049a074c58c8a8d16522ba41c18f290e8e01220e9c6750cd219c458e81d315cd09365848b0f16162b94337866b03a71d1c916918519cd06f61b0940b0b222f047838cd3149e3c1c669866914a106165918b2f0cd22c52070c0a5155e03844378a9702362cbc58a8adf023f3d6cc0b40e1955e0d8451589a101c22a5c08d8f5b17b903860528aa7155e28bc4e68d21153e3d6c54e811f20dd029637f83df11464c6477d8ab110de289460280e1014a2a82070cb1321462c5a052d4131df62a9c51789cd145632144d083610bba341c2dc85bd014a0bc42f884ed090e04d421a816d123225d2052cefb28264c641b080b301c221bc5128c05154e02945818b071a9e2bfa070d4132ec62e8437e40a59df6504c51582f1134202d482a408f8f5a2ac43d68053010a023c02c8f4100b61e9c3c080a51146038453f811f954e047c56982eb03a5047e1868a2b13421a2a070c0851541035e569902914a102967a0931910de28ac5168a2f134235d44e688b1066e34a41498ced014a2a645928a5f263a2cc2052d27916422c7458c8ae70fae47d2047c0591e8207e402d805321661eb43d387810dfe2284457931924160c8c5599451011e21245ac8185156229fc06b8251014a047c27f82d681af4c6453f94512a6622d4ac9811f01c2063c5158a251462252460288cd22320f9c1f281bd123e465a047c7ad1562016c02c8f41011e122c1a2808511421eb43d388af1566014c3c0931914fe514445a811f15362a8449c8a44811f016404288a10f5a22bc02993191e82016c3d787810dda023c38d81a9156229fc63c82d9031e2a72047c5fd088e00242068e090a3a1752042c05900b6014c85987af0f4e1bb407c80d7010a3d042fb9175087a12f4047825b0caa17cc3d593290d363d52047d28521ba337a042c059135e035c02c80f900b6014c3d890b30f5a1e9c3c0808f115e1954303807f0b560f844508063025230cc2b89319049a54cc559834b010a0a842b38a88811f016407c805b00a61eb43d387810566176c169808f154e0ef41ab8aa4877b2c545448ae5149e2b442a18fee86af159c3349565190a2724181d0ef153d)) (q (ReplayFast.packedGroup 6 0x35745178a31139a233419e86cf15b22b344f88d5e8d9f1f341c1816b27560fb41dc88191136199c35d449785ce228424b46cb812e0394a7046c9803641a20afc3c302be4eaa05ac673109e459435c8815016a28ac6da42b78ea60adc3ce8ce6842f085c57f46c78c1e2e8c03e80da8d870dbc9bd46af9b6a19b4231ce1d145d09a600885431aba28ac5178981139a12647c990ef1efa0ffc35784628347060453d8a6f0346299a0c0c18115ae2b7c5668a830db2440a0c0c2bb03022ce4579842b152d060630481811ab9022600f839f04d229ec5378a6914e6299c36c91d1201629ac5178089139a392c5204269a862007c1cf869d16462ce479e8af315be09a42a1853d160a282c04489cd0cb91a7600f87210d3a2b5c5698acd0db209a48058543159e28ac51780891302273452490ef1efa3dcc357c66f17ed1aa62a18e0f0a791a766d8886e81130cd43078ecf0111152e2f780328a3f147c2a583b919165332348c5fd0afa38242ea869b2f551a2e37980c11c311a1e3f787788d0b1a146718637175e18ea342c10117651a0e42f87d122a103fe65280fe8cff40fc17f467b8e8e35746a68d3680870c7402183208287110c30584b70966148c0a14679a91e035229cc883228219f445a8ead1d79147e2ba94050a9613543d486470c7644f4a6442c198a6211414d42098dd62b7c56a82c10126082421084bb9ec61c6c38b8195104e1ce2160cad515be2b74458854300c22b4c42d82c10f9a1fec56d8785265d0b0656a806115a62b742a186eb0bde299c00880b30906007c79884510932260c4c089cb21de2b4404f82c10182125e7e0857323410b0603080bf179e0a165c98fc084131bac2f78a670022024c44f8a831a8a2b8433c8451092e25fc4c38981184a24c4142873903ba08240d487190f0236d2142c8571cb2204c37587cd17ae1fbc413813115b61c643c981a90412083414282c12cbe250429c86770a3e12ec5c246798dd63cc432cc73b0ff2209c88481f28087211c021919a875337bc1d4865889ff1bc427f46598cb237bc61381d10cf20c7c423919b087a1c7233ccdef03a2196461385a70e3a469427f467594c647ac54f46718536031430188550dd6174c3548ddb112a1ce47e0839903e23f7480b40c5915603121b3c1cd044907662b983570bfa190c0ec86c10ca219545f38f5502de41fc2d641d98c86229c457857306ae007445091a90be6018c81f8671081a1124015802d03b238a493b948317ce12f46c08667273e19d416a81ef0ae250c4112913712be0d9c54d95330cf2202c51c8a37129230948978a971eca2b7a33ccb4f24e62a6233ad1a90ce210342f983570c8611240159277290622bc5f3833d138119c61ab85f30ae617f470485d50d364ca232fcb4f15c22cec5a681fb14f918c63188aae8c9f49cc53f4643914e22842c585fd0ae606148cd8643195617ca321c5fd030a466c2b98651089232ac2d646318fa22ab21abcbeb018d08b654e8a6315562ab4a8391ef1f5d071e4508ab2818f229c55888a10bfa1ac40df80c5115e229c42a8f41018e071c5548ca51566215c3128a9c838f50c42c581850de6543a063c323155e2a6c55895ab179244ba062c6b1037e2abc2fe88a104c622bc4538855018a1bac1f1818508ee155411693190c62031c36093210ba6029cb98803b1bc2071c0f887812bce1ce454d87cd06a22a7453188b506ae2ac21a8ca851506298454b87532741031e45388a10bfa21543758185045a4c6435881bf07c611dc19188af1b86031c031808700fa1a6c1d1803b1bc2071c3c088432bce0b641a88a7e8c6317f413180c50dd6061435881bf178e2f7c0cc884a818f17f42e980c7079508b62fe868f1886031c06183cb1ad653ec65b835c818b17f445388af0d6206fc45094bf018a1a3c6f5863f0089031688e822d018a1e044f586ed2de108b624489eb04590c5e3c283168c471e5490c4555997a155227ccc25096b2ab4249cd5d155d12169de8a7e86ef23cc1618039006a07c460c8eaf07390b0e7a688f2850f29440388af8842b220c541924f0225080668580bd9466049a03bc8ad155a189c1cf8ee7017a01dc10a833d11562a9c1018aab113e2acc5138a3713c602341008aa2842b01dc19180bd153a189c5228aad1552204c1cf8ee703f20ccc53f8c6d07061b640b5848516d628ac5168a3113b2252484a89f7119a1c149a781b11d06498c1f6893f12820a1c49988b3096a10041bb876880ef02f45548aad0db2189c522807711562a9c42a85f70c16085455140778c4e0e7c4368076842b2a7c2f38aab153a2ab40b584f9154a188c2bf40bd817a284405e8aa90c4e0e7c4368a9f0e862aac03bc85511560b0c2ed85f700ed02f654e8aa90c4e291477383230c620ccc53f8643153e1d0c55588ab00f22a9c55285ef02d638b46068a2b145e124c48089cd017a1ae404b86670429190e3138aa90c62227c3058ab31dce0ccc53f8a9d1d1228c44668a25180a120c1c18a45155a204c4558aa71d06190c1008e271546199c7ec8f5c8c870f041e181f9155a2aa45558755009e27b455287e711ca130c5e94631867a298c3a282031555189e2c3839f1dce183c5548aad0db2189c241889f115a2acc54e88ab154e4924191833b066a298c53f83831d1206dc5158a2513b22524602870b1432) (ReplayFast.packedGroup 6 0x2a6c592849908a20f820aac1391b3601b405f83390b02022419b86311146094a09cc631038d02fe6948c2100da22a40448631114651ba044c06d04361f346cd806d11523cc422888af12c21bac04f8721155e18c40448c2111460cbc19b8b4915ea3a1c5a78a5f14fa1f543e985ef0a861d4c008826909322c944bf8c25296a2e4c33c40898f9a366c03688a9115e258437f85b30e422abc318829311462d2457a8e87169e297c58387d50fa6150c6ae8a2b145a28bc4d08d75139a348435f813902ce239446f89bf0d1a158498e8dab245a108446c82b7271101b66cd8aaf0c621f3403680bf12c221547c085db0bfa022444e821d15c22bd47438a5f0ac629f2044cd9b00da02fc42a85fd0bb63e043e68961003a0224610809f155e22c4030828502aa2c8c5978adf14ba2c1432e8af30ac227242b189a114f62f7486f8c1082ab366c3e6809f00da022405f88550bfa0a1454d8c210dd61ce47e8819503523e044b0801d155e55c45158a2f1342273409f81a10f0a068c5e3919b02a9068e86f8412834322c4030801d15a62b545668a4924a6068a0aaca2d1aea1bac209934703422a7c5298a410a8614f209fcadb15de2cac7258a58817f01b41cf8f8110aa17f42ff8181113a50c405f89dd175a27345168394817f0e7c6cd806d184202fc7c088550bfa17fc0c08061113a50c41cc8aaf027e05542ed86d50ece08245808b3515de47445a34209908e08245828a4d159e2bf4571874d247e31fa104c39907a213ec4378a2f139a2a7c2bc8e4b14a90556a18820b207211ea09fd43107320bcc105842a817f01b405f8854818b1cdc23b85d31136055465640bf9b361f3430185fd18a601b40448c21013e2abc1cf80bf027e060444e884b28620b645c9820b073215c45588c110ece11ec1a583271a5a0a1a05fcd9b00da1f3404f93e3011321142e2873680db366c55787cd073e2ab43ea87d3018a037c0c080611142082403688450aba2d6439c8c5303da065405f8fd128623294044839911f501b61048d9b0f9a01b410b82ff8dd615ba10bc06d0302228406f8061041203145568d9b155e1f341cf94310416085c17f9039073210ae3b38327214a11821cccc0b1342271c515839590de1972193c293160a293456796451fdd0bfe4f88fa2842f0314036833c841727745d68c17145a21bc5918b2f152e297498e8b0480db060445080df00c203145578aad0fa61f546cd87cd073e0ccc036943109ea082c6528bad011228b44378b2e80db027c036420b866608240c088a100c2037c0628aaf155a1f4c3ea8d9b09ea1d9c65280888413037c0c080c50646366c3e6809f0412211c37586f704161cf4237821700c60144a41948117ce226417f8a9b156250c432742178ae617dc6e185c90b59082e37b86eb0ae617dc45087330ba20acc6ed8dc30b5a07bc280801b20d21122104c181018a366c3e6809f0e7208245f38ddb250a07bc8cd833c841306046cd87cd013e1ce462980df114201840628aaf155a1f4c3ea839f0412520c0f6833d148a082c56f8ad5159a299c0d187850ea61a72105ca6305762ac4a838aa7153e1d4c46542098bee06042b98d9b0f9a027ca878a9b18a61ce406f88a100c203145568aaf1b8616b428086610892234438c81a9042229140d0c1a303422cbc5798a7b038317bc2b141a18f0a06820d1cacd14ce1d4c10441a1a43228ac517892b139a120454f41818c622aca06fc631112103165568d9b0f9a027c557863105820cec19a80c50062229c44e8e8715322b8457a8a7d055e10ac59d86eb1e621ce423b8399030200d406f41818d5a00ec5f381f12e61031619a833b0f9a366c1608631073e060454c865f018a22c20c0c7cd1b360b0419d801f066a2ab404f8aaf073e22840d08adf15aa2b3453387850ea6068c0c041a191421f346cd82c10676007c19a8aad013e2abc0d08b2f15e62a5c53d842b1672068e3758f310e7211dc1cc857325da19c20d0c8a1154e2ab45578785066a0cec3e68d9b0582068c5568aaf0f0a018419a833b0f9a366c160809f073e2ee45c981a1064e2b9c5378fc10ea606020d1ca631ca61aa454f41a1873e082c6bb8a2b1342276410b87cd1772027c19381a30e7a3cc439b81a10382376c69d8fa31eaa29646968a4c83832e4c51789cd144a255c45085b3072a0f4c14f866706d60394abe81910baa176c80485ff0381068e3e68bb9064e027c1cf820b114235dc51789cd145a35d410b8061155e11dc237803b072a199c2e385cf0d921b5437586f70e662154a1886cf1e82007c65286090d8e068c6908b008d9f2954525801d067a368c3a68ce7035245da364c7cd013e543a193c84516b21cdc39c847725d5082e4508217155e1f341cf918714862a0c9808f4105822984844820a842f2abc3e6839f0166085c3698327230e2a0c0b586c923da271a364c8a11ce61ae42ff846f18a6199c42285d0864f2abc1cf86d30f9e1f346ae8a2b145e28c44d089cd119a4c741938ad9159e17dc2b986c91efa199c44d85d108ee2f12193c3270d9d1b4e5498adb1aee0c9c3694217955e0e7c2ed85eb0bde085c61086c906462a4c56d8d770da728bc51889cd119a1b3a10bc7cd15c6085c629846f108a0a8c4f885d08d9302cc45087cd0da6461c5428d5f13e21b22369cc2106462abc3e780b30f9a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22d46da8b6514490d4e3768315236242cc38c421b80360d1c240821a824b37f43768ab306da0c44331871b0e32469c3c090b3024a0f2c3338e5b1561086e376831f03a25e7c01787010d9a1b44097412b82ee006c308834701ea08543768ab301aa57542ae91bb025627ec8c1846908da00f402a805f04350d1e2a88441096d086e6fe9319067e1204376949d05e646ec1f7820b19c60d9401781f300760ee408593cf02622abc3e6876f11163cb451c842113420d1c4628d4104361e6c1c64347960a2c5452e85e127d1086e4458a3f119a28dc4b68a391342231497a879b04360d1c9f48595118223d403a85e1016e366453643479cd62bda10dcaa127d21654460890f11ea03b403a81910bc22c2210ac6ed00b21c6438b81d10392086c220802f087250cc10a91bb001a350a10ac17701ea085210dc04506a6571210aca9b156652745588a9d155e514410a8a750fae566210ad45105765a3c1a3417796e203d408d86ed078a0fa40bb854d03ca269423687fd0a6905de1e280f5080a046c37681770e7202246fe8ab329761bb406a91a306a6444c0f94177878a03d408d840507d20e742348fa906461bb455786150f9a1ffc01d8177042a03542508344842b37f45598a9b15620854a71821a8943359c02a8f6325ca128406d439d8dda27ec39d8f31073a067c88495251e89101608d86ed11620b0423784f10ffa4ea21e2c0f502361bb402c804504131c6438b89d3088210e412940f581ea0f1445388a90ade101427b8a7f14c62abc2418aa104122ab227bc33d1a51101655980f5078a15bc318839f114e22a420288a701ea0f142b78aaf090613dc5508b2b14e20824546456f8dda37143d689d30e2e449c3be44f79bfa18541e288a71df62acc75e8a39147a268464289cd15422a8c258cde50bba108435b8d8b09cd005651e89cd147232144d08de50bba46342f88fed002a3c8a202cefb06c2006c2028b1915f6294c5858a8d024e2e8466a4405896222245d084048963213c9278f1b189e2a22202d40b111228e451e8c85139a399c35c86b70b7214dc22884b10842163c88343c581ea229c02280d50dd614c4ae143ab9bfa3c0a07ac04701ea375c01840f5808e2dc427b83ab0daa1bac45488a7156618c454d801b28a2480407a8a3913ca2a9c5578a9d078a17fc8228451080a1caa1e2d40b1df6347455143aba35a38341d583c5008e1c6c21c919b06320cbc18f91b10e321e0455984f70c622dc400d88a7239e47f4a288aab240228ec6ba8aaf155a2a74296cfaf14c50f1629688a9114e011c27b8b71003615bc55983c5153515be2ff8467208914b602391ad09ee072470683ab16e2466c8d8951903922acc0238a9b114e0f1427dcb5910950f1645a8863155e502c6fe83c5154e28f44e68a9d1df643ca27bc6ed1b8a1eb4277d79f0e2e0d4c2208439007245c4129442d8dda3ccc0e34325885a402a172c1b7064a0e0c6bb84f7051228ac3d082df05ba2524172909289bf15cc02e4481a196466a189c573062605ea232c36d02f510b65f78a2a88570354618803080cb1e540db832913ba28bc505894d229a1c1c7c682b71caa20fc36e842d11ba0c0403288ba8827000c4d543e18de615cca87904b08ea1f8a1e8c8311a350efe3d790b307420e568d89518864f388c7e2430b90aa024c456833c82a30544003426985ce1bec8669481063d095e17384ef04a22e3c61942538ef21df429684de84370efc6b68113147e29844668f60817b02f4411420b86c632d482882a50e71046e558821b0b0e082c55980df0c2a1e34a838aa5153a011406a86eb10aa046c54d8dfd25b1086e558821b04a62a845568a110676419c30a826d155e22bc06f8a63154a2a7453f83172ac22aac51286eb023630142694253838e2bea10dc6b1038e2a82105caaf155a2ac46ae8a25180a082c557861504c61e34116420b81be185437588550236134a104c031154a22a45538ab30dfe21b406f839f0416082454f420b8cda158466c8ec3146e28ec51f896d1aea233430f861d15563e2c54e84c1098a1d246aa82dd05760c943528c3910d5082630a8ab30cda0bcc0fc85870062037c1cf86eb10aa046c6fe811311122a6c51c91a313425dd47b1411b88de32ec83e80c903ca046a0e3c3e902a9068e12b908e82ab2844458832f066e006c0a1409b813602645b040df8c62071c06f806d1545037e3188ab3154e082c06f806d155e228c0aa833b03462a720aac15504162a9c06f806d155e085c5088f5b0411082e10586311566085e4518a9c8417298c55380df2a0e082c10b815516e2037c557821b01be0e7c4378a2b1342366c3e68aa90dd64f3c04484210615086e1cf874f0c55085e06f8aaf10da05546cd87cd073e28440c0943115521d3c312418183024f3a105caaf01be01b455381a3948a17940d14209a816068e5568057148a336c6ae40df81be2ac20d0c4e72f6226aa0c0c60b2776110c7a381951951059e5728b1515ee36b4586415580da2a8c0c0889d15622a9c54f8aaf0302018455290ef138e3094a838e2c8273273472540bf8dd64282044c71b032a3d8a036cd9b0e422abc318839f00da022405f832306720cbc19b8581194a04e40aa85f7114622a41fa8b4908ca2bd47438b4f14be2a6453e94310faa1f4c51385ef1a22150c008826912fe) (ReplayFast.packedGroup 6 0x272468f8ae720162baa0b3cb0910b6059a1d7c82f15420a1e94c8aa8821322745588061154a291445087fb11461bcc39c82d503da031444e80610212490402b8a9d154e2a8c0b585e50d72271c612896d0c3a12e47168781020d04260848ab082971bcc3fd87390e6e018442586e904264c243bc802d1f9d031637987fb0e6e2284030889d013e314c5ac8ddb273e4f9444f80c517720ee485c814b07b6180c54d80832a02196c2b88ab110ba0b647ee94e318222f3c1d7812f0f1e11cc4d08c770ac20a1a2a6cddb27a51526422902a8a532f2c9dd449f839e0c64423980888f313fc38d442d88ea1a420c0c181104e409220bc1810ff610b20ccc7ad1b8a1bcc45288a7113a11e42b789d3082e2e040cc80f1192511e637987ad0e2e37140238dd723b1105e3d68dc50de6274c3bc87ff0fd21bcc3d687170e76127c2a4408390962d6420b84790a52283c04145358dda17d20e1c6f321d501fe38b8719088a070c0e6807f005d147626e8b9289f317ec28e44f7884216c2274c45918dd128692c81f289273094874447b90aa16ac1918e3c88af1bcc34344379bfa044a202ce7f04dd0fbe9ab9661051640645f343e9886e49442d64369a9920da211cd3570c9608e21ecc0610f02014ca0b886e85432e741508f890c750f3e29d866b0d6d0f16424922316b10efe6058c251cb220e4ac443b1a0861aac31a43a78e2e0d743e3439d8cde115a1cac8c111ba243c45d840121f10e3e47088dd12b6235434f838e872313543d9864d2bdd04b65ce812d025231c426e94e086ab18fc0808695198109be03e85ac844f002c37d825282571bb438c8c9b025606662ba8061109606647ee8231116104ae2fb86ed0c1e1c64bcf84d50aea018445886492d5a3edc42588810cce3aac13787790f9a2acc45a888f044e28fa065c12b019622c21a9c61509610ca63188e4304ba2ab2174d76d191a3be2065caaf04c2035c5b884f5003604ac240861115660ba43e686310de61ce419480d51d820f6442580cb03e24dfc17783b10c6618b425b86d102b50ca655982e90c621f3413080d716e213d40958dfd04362ac41b08aa3065228dc6128347a12e2aa2194c6f30e722a945e486f30cfa14e477c8be503e612e4127876a85d3098406b8b7109ea04ac6fe821b15662ac4174821506522a7210ac21511110ca651b8a3b184a35d455487951c060e9a174cab3156252746fe80d5153622d49008a37147e30944668a9d0c460dcc65042d383c61fac1e091e884c3035c2c5412b915e04aa0bbc7951b6a28946028a2b1342222444686e50fba04f45af898b02ee13a421484c882ef2dd42ca80411fbd04ae06b88a90b160cbc42a86151a5205dc06b88a9090204ac51c89a1190a09843e68057147232146fe86f3065e21542ed82d31d82212c92f855d0e7611442dc8aa285a72acc6fe8aaf05a6018ca8c836d06a90b4e1b08a37184a28e44d08591160a2be48058afc84c31204379832f10aa18542ed8d290e6e1ce4228925f2ca63b046fe806306c23bec2dc859115ed04ae24086f3065e215430a85db1152086c694812b0f9a1cdc39c845124be594c7608dfd00c63bec5508d0f154504ae02b812a84374c6406a839082ef035c454878d00ae502c55994310c620e7c0958a39146e28ec51e8c851aea27340bb8a7b16722d2c5828b47162a53e45978a5d0e9e446c16986a51f5505de6129431073e21ba095cab31bfa222206bcab301ea03c4095839f01ae0cbc6948177043622bc77d8ab12ae613e451b421b81e2035c1978d2902ee0d848dc80f50256046c5598631073e1bac457885528163bec6fe89fb1112114424f8a39146e1eec6428c250b7236d458a417781ae03c419791b91a5203d40958ab3008a1bac457885513f6114424f87bb15622a8c553824d1541035e07a812b0236006c1cf80f11566035c02280d504362a6c83d83cf155e20d44278f1b151229b45278b1106f20ca403893b081af03d4095811b003603c455982e9043605dc4578efb04c20d1c06b8f1884c32c0c5808f1b1c89035e07a812b0236006c174821b01e222bca058ab302ee18c41308127155e2c443c280d6868f18c41cf8efb04c22222174c0f5156203d407888af0256046c55994510c620e7c1308f5d1111098651c8a3713423094249847a825703c413086ed0256011406a8531153637f483d412b81e204ac130c6ed065e46e413080590e321c5c0e88441087241741d08395005d098619791b9090221544fd8469093e0efc796412b841203c43c686ed01ea16046fe907b153604ac8d190b31ec627ec21c849f068a003442a90f104c1082602c812a82ef2c8c5a58b15168e0ba451c89a12ec503c6078817701ea0cf44de88b082571bb410440f182ee006c07a8ab3293a03c4318812b008a035410d8a9b116a37f47008a37147e30944668aaf153a2ac41b98e4d07ca0aec53b412b81e203d40bb801b0256086c558822d155d086e3758cba825703d45588ab3025608561f98aa4825703c4559839f1bfa3af451b8125984a541c43740f181ea22c407a86ed02ee5274559812b116a03c40e487190f022abc5588a9d14c633148e28db481e303d409588b502ee006c3088347042a26f424086ed15663b044fd846908de11b4984812506a60c7c10d81d1005e03c401d87ff0c8a1de43c08aa31562)) (q (ReplayFast.packedGroup 6 0x178c2e084da8a0b506cb5a44b78de638943f18f4708d2543a258ca03140230946029037078e2392238c5eb085e221a20ac9a1190a12c204ec7d7109e463c04e8eda86e346a42828dc2864315cc2fb91a91d1e1982037c16b085e1d342a18e4b189627244e389c500de26847278c05278a1e5c1b8427d8f2a40446da40b5938e02d2071c41508e103461ae8717096e034465e87c681a31c5c25b84b30f5e416a02dc30d0666073c60485cf003a0344071927127be0c848cd90a10e3609f421d805b0f8d0d5637684891e8e15dc8928251010a084c1aa87fb0f21173e0e7833321be0b422dfc857121911c623895c48b5f150c7ca931e8ab300e401a86aa8a47359c75441e791d224940f345198dd644a438c44af895e55942f18a4a8a0b194c25e44dd93d207b40f7907700764bcc5f344d1888612cc25b8523241242bc74644bba2f612f21a8d30106a112be2f295648923037c20b441da1ce1ab220bc675155d0fa635392a6851f15cc14743b7805a1a8a1c9c6ed04f3014c13c4367895e16aa1aac7fd0efd0b3601c803518310a860548c21051722a419e427790f655d45b941418072212c935814084e32a9c5548a9d155e2914531805724962a7a105c20b04a209c43e2426baa2e5bda0bac17514cd095612a874f1445095653c8745167d06960948f4682ff174c9c9816e82eb2b343a98adc82b3291454f8a9d1eda298a0a6c4430a0a13f46f69004825b09dc1b3412983da452a080c6eb097503fe3758c5f2642105c9494043839e30241998c0f0b4a010a069c6ed2f3e1c72061c27b2faa10f413e919b063e014ca6540ab8ab21f04283404f918a2aac556849117e9005e0558031015604b400585cf020200d403080cd009e199c0ac8017108e030c51b8c25282e055c55840c380c237f45598aad19b233940bf81f31835013e01a8101015603340308ab3282e028c1aa85cf025a002c01b8575198218f47ed864b1b8e10746fe80c315623b9c0ab8a25009e182c307818302b60ee446294790f9a3a7a027c061282e055c5128c0500ae01845598cd9009e1f8a061c0ad0c1e030c42a40cd8aea587c7ed8f54815704b42ba851909ba1be482193570492545413e90e6814704b400585cf06aa040401a8575079a16fc0d28017108e034c6608fdb0c9203340ba81490156176403088ad0c16028c3f180fe819b0f342df810101a6330432396392d1609ac0d280370aea18f46e38393025a002c0ad83fb0186214c05540c3819a030c2d640d3834a0f342df812d001604042ba814d04aa410c15084d10b5e16a409493692c7200a4135925101a60fea12ac12d001606940a683cd020200d400b88470b7e173c1aa864926ae192c32383932c7209ac1fd885304aa0cdc9354255829a0fec03086a1006a095445682cc84ab15d40308339115a0cdc1f480ffa5d21fcc07f8ab0834b0f3409681010aea137482191c126ae0924b1c41579dce21ba096c101025a3304324968b00c22e4c14583cd034a0924121836d06aa0ee455983db1bfa2ac442b8873144a301402b888c825b06945c9857502b2055cb30812d208506965c98101006e15d45f1815906d60ae40d2884a825b04041b2828b09aa575c096802e8253002c01a857526ae095482185af21ce13445ca812926d20eda2e7c101006a15d47f085cf26ae5a2c82181590bc216bc2f984d109ba00bc12a812921cd17ce7f08345057117862ba843d068a4fb22e7c1010aea173c21e8b93068a536414545cf8202173c145884706b9173e2ba8159006e0d7474986ef17c5100e3ed840287232e7443e887f172a0e4438b82a1087653222e4c5750d0912c64e684b08b8b1f5c6288f7c8a2725b46128d5d10de21cc30f861d0f3a1e6c08884070a263d5a0e3c1c701ad16c632496c10c4208c213aca9b115259244528a7f23be09d4ada41a190ae321c33e8127111a389c3728589118626442d88d0f09ce06844d58429885231022d8c6d70cfa215c392845b2d9213245f2861d0f4224f451789988aa34c842f9452b8efe14ac3c8452790c60ef21eec6f307b907560ea91388a073ce4b9880dc88e7215c64141778ac2215c3ca8be510de289460289571a0605dc30f433188de168c5b4417188de18040b840e3866a21548ca80930dd60cc486f8c0f017e073c8eb82e701a252bc281933f018a22c407187c688c31e342c043f786da127a1d7c85b1c5a21cc30e861f04ce13ac0889192869f1bc4377826e85ab1bac2378c530e7612b465481950a4e2d641d24243806a4142115d00b155108a637987372ede356c62c4167850e2ac20a5d0a508c223ea084c3f7045208ac0f69352820f36446da40af842a03549004083815e042419d86f30ff61ce40f6873705aa3ea40418849029502be44e8061156202bc55240c58e3610345ef40af8de6018445087fb11460b5439c81ed018a04244d7889d06763ea444f8aaf015e399439b9309020e1e04551885b10de28bc4e68303154d02bea3b88831c2e0184558816728ee220c70b86f30ff61cdc2288061075e02bc57d8af915c62bf43348692815f220c70b9477075e1bcc3fd873903da1cdc228806108e6199c79393e507aa00ec4d280af0efe2e4ca87834f00aa51ec1218d07134626844c18a2b154e248447183832209090e121842f0cd22b9a239c5b9034226ac6428243184a) (ReplayFast.packedGroup 6 0xc8c43685ff038e2a9c559858702120114552866d28a2005410d833d148a2a747158d2705ce27146028cd91d5a47fa0cbcaa902122aac00a8109032e097455380150212065c0a788ad293a2acc2c38045154a19b4436821b148a2a7471585eb02d6349c69e89c706da30940bd815684bb1b5c55380150212053c4098ab30b0e0114552866d0ac25144241886d0436298cbc38a450e8a5b344ce8c0b134217acb648c05138e37dc7df86e50a8d065e0a7858710da086c4568beb15562aa453f8a63153a1d14172414f8b0e21b4130410990da04240a788ad08c1053e0cb8109002a2acc43685870436015c6fe825d0652032c37983ab01aa053c236846904fa222475687cd0e721e4412781f284fb161c5598197002a097443680cb075603541fb8aa4829f1bcc3f187370e760bb40ce87cd0ffa49bc47c814e84bb22b408441a1a386055a0cbc109002a161c45680d6821300545538ab310da161c10d810901ae1bac08f819700ae37f455181370bba157c43480d5243a26ac55288891c660b5a0cbc6eb08de19644b04109802a2a9c559858710da0424151846f08c214c46298d97023e2a943e6866d14fe298c5548a9d155a09cc12e41098e4200542418aa7156621b42c3821b00ae37f40cb82e9019603545518aa9155e2a941b085dd20161e545158be514fe09340848c98832f37f43908ab310da161c10d811f15462aa409b85dd0abe0354552842905ae11446cb8ee702ae2f9453f8c991456042603590731e1500560d083530742065c6fe8aa71566161c13e80d5154a19b40d082f3002a21b410d8337115a0ca437983dd10aa0f341fb88891d5a1f3439b8469094a2e4c07e810906c90e8600a886d074222b42c543a183420d4e7ad80b4832f2a9c559858704fa035455281a1002a21b410d819706a628e451b89a1184a4c746bb83d71eb61a221a9c19728a22a9c559858704fa0354552866d034221b4b498ab3115a3d041de41978b0e09f406a8aa50ac206841798015154e2acc436817108c2070c1d088ad032e0fe213ec1a105e600545538ab310da161c10d8a9b1fe6258c51b827d06a619b4552804500f21bcc298435395660d4c4568ec502e2477a1a9ca9b15661184293427d954e06846a98a2b1342161c7f989c713560bcc02b8dfd136e5e1c1a98aa2834300542c38ab3154e3d6c0d0804500f21bcc2988057281637f413e811f14fd09f65518a45155e09f455441a19eb600545538587154a068445683371a52502c6fe8a45155e2aa41d68aa287ef28dc612822b84562aba0d0c86d14fe22c45538ab3154a00542c3811f1812176c2ff8a9d28a22aac2b08aa9154605140d04015954e2acc436858704363d6c00a88ad016a0f5c2208aa50cda291453f85eb02d60ccc1fb8d3c888301140498a7e87af22b454e43bd953a0e86179912c816b0bcc5599147154d005643688b11eb6120c5538ab310da161c10d81c7066e176c2ff80571bfa0e840228361002a02d490e83bc816b21b436a86ed228a0f5c46b9300802b161c6fe86ff156621b410d8aaf016a1bb48a283d70f0a005458843a189061bac1d08aaf016a29fa1d0c49f181e11041d040b58dfe2914551801510d202d46db44cf80c2082217ac6d70f2a26744d189a111d62eb45158cf305ea21da13cc083099d014e0298279295e3cb228ac9ff1549045e2b08c0b184a25b4916858f10e63574211811711ba236445d89890a29060e5468a9514862a145438a8f1fca3762091c1230305167e4538ab08b3b120c42785dd0852105409386e50b3a3fa47d0446188c222c2214c84f135632146058a391a0e10a42c844159472105451e457d8b121b945af451d988e2394b5f4503a0d2357c3628d2a89f32a940938a3d139a43ba27bc6f32faa18fc2ba80172ade543c2068bfc849727244e28c85180a16dc8f3812683e30a0c30188ad0dd63254049801f115615ec05c83a50496167c3638bc683a73e0419c88b082e7308400e86c10d2e1a6c1b8803b0c8a246c0f881d3067a43ec0b943e989f201120e3c8af115a4c3c0e343d385ce1bc40e48bc509aa577c44d405191420184245857307d22ee45c9904b00760f4c127910f06c601440068e290cc2370a267c0610de61fec39c873708da11a421dc791058b0a7c5b3427f89ea34a48da91fc835b0a8c13f41a788de227c4508f55278e41a444a86290035002e0308bb905ce27d421d800b0df609447778bdb0f221de416284cf035a511c0d3443b96b2140c37c95d4881f156444d42658dde15f4aea40bf8dde103c38b400180022e9c37580d5017e099460788d1233610ec332959c83131134375818887572a6c44183aa89b31bb43fd901b1e621ce473293090eee4de40f940d18886182c06844d58dda029438c44ab839e302486f8ca9008612ac02d434f8eae2c2a134c02b27fe1354680937f208504ae029812a816302c46748a6881f715d43248ef501f6429c28e85c884a70924a8a82532612136420e8d6e84af018c27b42478886317c422834e8487195c6f78649048e089a0d1cb15161a2c4c3f9900b1785054600b83dc823b21943e78ebb1d6a3e3c0d1881e81170b9c751858706da0e141c388dd12e6381c0d48319063e09a4045948104ae05447124009849245aa003c2e706360c649348e2104860a4408e800700123ce226dc3830ce6))) (q (q (ReplayFast.packedGroup 6 0x3482088c00100c22a94553889f2246363c557410d90b615848918d3d1456289451789a112ae27342c8858f0c3a187c1e784ed1a4201042008133086a25dc4b789091312239408484c90faa08dc5e841018bba139c20492c8816b2b7456b832515b101d656e8ad70af22b3202fc6ed014a5eb426a403d8f0a11f200ad0ad15b9001e2b08a2b144a28bc4d08957139a164430f8d27097e010403a4003980a255c44688890dca187430f813d0a2e0f22000caa710da161c10d8015000e000c552804500a600044198dfd153e2ab42f4803d155e037ca8385431aba36ac9978a2b08421d4c4d08ca914c6073c7a09786807b00046fe88330b0e000c55280d5153601140038015023e29fc6a98a2b13425e1c7a081f08003161c0018aa501aa2a6c0228ab310da086c000811f1e0622b409b95952b2637fc02b8a2b144a35047a0894912a215c42278a7e8003161c00a8007154e000c552805301aa01143758ab310da2e9c06f805f0cce015c0008ca91e5a0d743dd83a706be0f6446888c50c7228b4a5583b9116a35d43018a9f155e2ab40be85431ede208453182ad039e0cdc1da83fa8003017c02b8587002a001c5538003154a014c06a8a9b007a10840008f0329ea3d0451589a10b2e4f745224001954e2acc02f867700ae199c2c38015000e000c5528053008a21b45d380d5153600048fd828313f632dc23b86392a9a00ec1408aaf153e2ab4a838a6309623dba02fc587002a001c5538003154a014c06f804501aa2a6c01e86eb156621b410d805f1d7a205c51c8a3706da0de44d08c2529e636d4ab8800101821eec197831b08424a32029c0450dd60354029405f9d7a28dc90e8c25294a36d201ec5db28ee43b41318beb1e05000e0038015154e21b42c3821b0ac2017c51c89a1007a1bac05a921d000651dc0e990ec807b2a9c559805f146e30946da886d0b0e086c336856112da1874275887304ce187c0888a3d139a28e44f280070dfe5144001803d0802009c4ba84350bd234842439281167e0ebc2478808807b017c51c89a1154e158400a810c8007017c51e89cd1472268451b8561000e0054553810d10262acc6128db510da161c10d866d0ac225b430e84eb10e6099c30f81110f021bfc210840111b2009c1d7871f0e2e24244ba875d03361bbc21a88ed007a17a41a080ed02c2000a02fcaa7156619b42b08007002a21b402f81010836163c210811502f2336208acab328a25a4a080caa7002a001c02f8ab30cda1584436858704361bac05a88890f9a3cc439c8451018a065408087811e5a1084086c41b0b1d0406559866d10da161c10d86e5111222342b08e2d17ca09345158a25145e145c4ab89cd0c3e04f40808b5e8213010408780ec82031f343908ab30cda15842c38a9f154617a4690809f0b1e2abc3f6803d0846047c3af88b71f0e29fa05ac0070dd62a9c559866d0ac200542c38dfd153e17a42c784210e2e1e047168a2f139a3484557811f2f0e3d04080405f956619b42b0886d0b0e086c4ce8c0b1342255c4e38a2b1b6a21cc02f8ec3153e3484557811f115a098202fc2670c3e044430e84eb111a2224372813d0a2e2e1a02cc9a1009b2a7c6ec8aa88047037c69f8156800f001c2c38aa9002a2a9c436821b115a2a7c2bc8aae800f005454f8aa9154e2acc00a804d154a008c51789cd144a254451589a10b0e035445a8a9b000e21b410d85e9278a10bc7df9201078e163c2cb88410aca2a741b98342809b001c559886d0b0e086c2b0866d15522a7c2f48dd9133a302c4d08957138e28ac30f86b91b6a21cc026813304ce514408a404d90da161c10d900b009a2aba003cab310da161c10d8a37184a008c552800705523b0c026c11f04c1008e4368587043621cc02280d52b26047cbb6400790da161c10d8ab3146e30940ab875910e636d41338a3d139a25b451c89a10ac219b430e861f09d604440118dd920162b34578838325a22a1454d811f000d008e5758d212325001e436858704362acc51b8c250cda1864439836d147a273451c89a11bb22b3457683831a4e05145428a4b15ca3d040034015954e2acc2c38109008a5144552866d032e016402f801520c24b445688ad9028a2b5a00ac059154e0054084814f10262acc2c38045154a19b42b09451090621b410d8a9b016a28ac5128a2f180a255c4e68889111a1b94554861d0c3e2aac28b813d0dae2d7c476890b009a03b4011810d0a3a1aea05ac05f0212161c0228aa52246077c05a4007866a001a0efc1df04132dc453f40b58b0e04240228aa5154e2acc891836d10da086c02c815700be065c00a814f102619b4a28940b016a097453f888d1d5a0b9c1dc8bf506ca0924148916a80bf042400a88ad029d016600a8109029e22b40cb8aa7002a04240a788131566161c0228aa50cda5144436821b0412502c05a8a7f00be09746cf8889111a336417387cd077205e402c86ed0a6a382c775824f059d097651b8a3d139a2a7435c816b0005017e2c3940b15660114552866d28a2215402f8a3d082a413a02fcd9f111a336475682e7077205e48b68c7908720c4402f836484132acc2c38045154a19b4a28861516e22a8c20a8208832f2a9c00a81091566161c0228aa50cda21b410d85ff032e071c12e8beb04fa08261048cd884fb28dc61282618d3229fa12ec1971a52) (ReplayFast.packedGroup 6 0x12fc557804109da2ab455482971481036603087fb0de603640a78738816302ac01e800100c2161c37580b10ff6136444c80d88163000405888a30126029c2c3803d2816015c0308aa510b61584553811f0842163c4d08a2b0969047e43686eb0f7621bc51789cd153a349c52240b181620446451800081631bfc05580a70b0e00f4a05805700020184552885b154e21b453f8a9d1aee0e0c44f8a2b145e2abc1a789a1190a27340868831020102ae0538587007a502c0008061154a216c43680ab114602c454e8a7f0b062912058c093095502ae0008083014e161c01e940b00ae0184552885b0ac22a9c77380ab05e63acc45180df02ae2f945158a2d144a28bc4d089f712ae27342c8858f153a187c25f8aaf09da10040038041155a2aa447888f517b222cc11988c08157000404180a70b0e0184552885b0ac2068204fd1c310dd00f6053800100c22a9442d856110da161c32d8aa7007a020c0588ee701b643b400e809f08ee11d422584e31146227c1cc8111015616441998c0925ae466c03187610b9648a4a7091bb076504462c390ed10da0e642c78ef71551027e000809f007a1fd406d808301623b9c0538061154a216c553886d11460e64026409f807a168c0538aa70b0e000406d90ed010602c47738061154a216c2b0886d0cb6228c04f87370e7a227c22586d5108e07bc06f87c10732376c03a8157208e16440a5889b0bb228b451780630306088c62692bd1aea27dc4e692290a1204fc1ce91bb0ec6139425c85070a6e1afc41081692309036e2ff846f0b46174444a89f0816300f437580b108de168c02e40b1807a000445186eb0106029c0308aa50ac22a9c2c3886d21da007444f830d21be2e9c5ac80b1050a027c23a841f100e10849c6858f012e269c4d0890714565e2c6ae95fe816300040308aa710da3044a99925c807b00044518001014e006c06d8061154a2a9c44f811101be00f4058411180021fec053801b01b6227c08f85870222027c39b90e502664f9201ec1110002029c00d80db113e047c0308137007a1fec26c85c70e6d04de6d38000807b0004053801b01b6227c06f8061154a2a9c01e8a9f0b0e43b42a181371aba1e14517847d139a1d4c7b38a40826f04fc52c855b14ed00f65668175007a2b6a088c11108ea11dc00080a70036036c44f811f00c2215419e80c1026e1fec3c88ba50e7206745ac41378002029c00d80db113e215419e8061154a2a9c06f80b1092e55c45168d75082d02c6436885b0161044600080a70036036c44f8111023f21b4053800100c22a9442d8aa70de61bac06f80b19dce32940ab8399145a411c6ba80b08223029c42a833d0002006c06d889f00c22a9442d8aa70b0e1cdc39d87e301821f343fd8805112a49bc0ce91fb0bae4fe47738ca500ea251c54d40db8bfe11bc44f9044814f00042c380a716e2227c45180db02e206b206dc001014e228c7ad8057154e00040538615113e2abc13c80df16e20184552885b0ac2036c42288470dee1bd437597f702ae17745158a25145e26844ab89cd19f2379430f92c900c610840728537043e538206dc0a700ae2a9c000827916e2047c0308aa510b615842c380d9100a201c01d81110fc611a415c92e52b2656545518a250bba255c69e861f02ba036a088c0010b0e047c05380d9100a201c01d8057154e2dc40308aa510b615846b3844d1096564caca926b154628ac512873b0bba32144ab84511a7a16ec30f815d012e036e0728dcc81b30184207873903e649ac93a40a78002369c000811f00c2029c04187fb0de64f9439b873903ca036404f8ddb0c8a14aa06cc40f0941029e00088a3154e204c0308aa510b621b40538f4100ae04f40a284ab022221a44e38ed6814f204c06f800111462a9c08f8061154a216c2c380a701b22fac7c082ff026d03660008587081e065c3758f310e721fa406240a78002228c5538813023e0184552885b0b0e201440388950076029c0ae8149028e036402b9477032e34f435c86eb06da271c1618d4306e9036640980df154e047c0008061154a216c2c3860317d615347c085d7108a212419180d9018a04da06cc81301be21b40d489d306d62a6c8118350814f000440388050076007c2c380d90c062fac05380db1c72373206cc001100e201400f881300c22a942b0858710da015ca3b81970dd60b0c19a91b90fc607cc228947f018a15243dd884b2baa10641878a2b01b22a8c6429032832f00040308145154905f6557814590b615840a24161828a2aba08fc00100c22a9442d8561154e161c44f88a3112e2abc08f8b7105823d6c13c805701be053c9e7873d0e72055cbfb845108d2211442386f7145628942ee89a1190a255c2c88fb10c3e018c365414fa41e377208fc001113e2abc4518061154a216c2b08aa710da047c7a0813d028a12ac0888869138e0c0a088c0570002228c5688ae515120e0c08841458b0e51dc143413d8b0e51dc42d856110da1bac0b3411f8002227c5578899112e228c0308aa510b62a9c2c3813301be04f439c86eb194a01d40ab8e0f023d04f6000889f0b0e225c44c813301be2abc4518061154a216c5538ddd054a1fa40cf94231ace3f445f58137994a3b9c23e860882670184379901b0e6e1ce46ee926b2846359c0ce84771c29047e058879515d6447c539411597f2)) (q (ReplayFast.packedGroup 6 0x28944ab861f01d6187451589a10b1e10041bd80051322132411a9366800b1bfc42d8561144a255c30e8a2b1342163c20088f7000a001c0d780b4805f100421a897712de25d44c488e5004e13243ea822f0f3a1272016d7031535003642d85611392271c4d08c2512da163c43795712eda187421087810972034a004c05700122a6c2c38111005e502c0068ad11cce34e4617400d8b0e00bca05802d02222a9c0008061154a00f400c80b100ae00245578a9b23ca0bcc0068059014a1bb427784d4805f00b45b88018805b0444553800100c22a9401e80190162015c0048aaf153647941798aa3005a2bb456c8373022900b6869803f1599003655483ad148900260588aaf001200044518057007a2a9c006856b15a1003601e8aab0162002401e800d223a161ca3b800123ca015c0308aa510b61584553802d022a34841c289c9138e27946828513031a045a016c009153d00362c38009016221b400c800111460184552885b0ac2016c0b040098162006400088a305ce015c01e8061154a216c2b08aa70b0e00240068b71281601ac2c8858f00c61084016802f024a26aa017c5872816479442d856115562abc05389c70a261e8c551402d803646d4999400d8162037c01e91e500ae00640008061154a216c2b08aa702ae28ac51789a1190a2734557800d0c2a0cd455185dd227e164435c809700c6057406e400d90b6055c51789cd0b0e502c5558a9d15520e743a081191559002600480b10032000445182e7007a479402b8061154a158455385870eb2148c00680ab281602ec017859100c60c6c8b5831f236a00b4124827b0ef64c24391402f816200040308aa5134228ac115400d8b0e000403080190a461d64004886d11460b9c01e91e500ae196c5528aa716e202943768c791cca02ec29a8777005e02fc93d8055001a00dc0dd40098032000445182e7007a479402b8061154a2a9c2c3809f0eb2148c401880100760f540048b71014a1bb463c80bb0e2e350c20880fc8013000404f8803100200ec1ea858700c20064291875911460b9c01e91e500ae2a9455380ab0176398c1b180ad001102ee2c3940b067e216c2b0836d237621cc2728a2b144a28bc4d08c8512ae27342c8858f153a187430f8e67097e4034200850a815b048c148815b015a520a055c5870002018400c85230eb20b9c0588aa70c2a2abc19a8263143a018c79c83fd03b602c4436801900020cfc01e91e500ae0bcc0308aa510b615845538591133a302c4d08c8112ae271c5158df70c3a187c0d1886f224640c47ff850b0719027e00c8b710f9a02c400c800111460b9c02b803d00c22a9442d8561154e161ca05806b0b22018c04f833324520c741b681a9039e34f405a816b02c65e345578a5714aa1d0408c409f8002018455285610b0e502c5538019114601ac2c880630b1e10843e6803d23ca015c00d889729aa027c8d18df122f226ac4e380a78b0e502c35b8e670a6e33fc273409f80d6161ca0580b100ae00f40008061154a216c55381571dce28b45178d75139a2a745548aaf073a0f3c25f8e6704aa0eea035c587281602c402b8aa7181626844e38a2b153a2abc35c8d5d2f1901668f28aad15562a8c54e86df05c5006653f80011146000444f80ab00d600040308aa510b615845538019013e180c557826300b2098454e8a63153e0b7c16e82db145628b451285e9134235d44ab95890a2a163c91682b70729027e0008061154a216c2b08587014d00660558019007a00040308aa510b615842c3809f014f470c130409f80c22a9442d8aaf1eb6133c06f8a9d2a0e02ea02cc01900d600f40008061154a216c2b08aa724ba098454e8603145628b45178383113e098c4d089491aea273455792bf14c60bf43a48317057606cc55684cf153e19d42f4922d0b26339a00cc06b00020184552885b154e29fc05888a31552006441a8aaf24ba2a7430181fb04c6298a00cc03d15562a9c0008061154a00f40358a7f0162228c554885b0ac2161c36b809f00b217fc05382df048a2abc19282f5210e06a4bc389cf0676006408582d124ca4352053c00100c22a9442d85611c364b0a02cc0591456402c557409f800201845528aaf2a5e0c92035c03d000201845528aa700ae479404f80b3014e04dc5518a7f0bba216c2b0806b1456289451789a1190a255c4e685911bca3fb489f861d0c3e347c35c85f101b204d44768f851e3a042206cc5dd09ce3fb4205810080d7216c6bb900b1666483403540b1913e0002053caa3014e02ae01e8aaa814f29fc553809f016600f48f280570002018455280a70002369c37f80b3000201845528aa7015601ae2ee885b0ac201ac6058c2512da0efc2c7901500e740c430e8401225501ae2ee885b0ac226ac4e3806b0b2226845158df7202a3c32035c5dd138e1ae44d5913f026a139c22d807300d63c340b683891226043437188b28157177442d85610ace35dc1c18513145604344d589c713420402053c5dd25124834209409f94fe29140008061154a216c553931d134228ac6bb8216807b00f4058800104f23b9c05580a70b0e0184552885b0ac2027a01ec0b1007a00040308aa5113e05f2055c0011146080c05880ab014e161c01e940b00ae00040308aa510b6158455380d902ae28ac5128a2f13b226844ab89cd0b22163c54e861f1a4e) (ReplayFast.packedGroup 6 0xc341ab86b1037e001c552821b15661bac0c283e3004e1f3439a802d03aa4bcc6c0402d8ae200fc515894914fe2914016802a807f3574b20403d800a007c00085fd11560d5c4578d9c805f22ac45086ed0092543c0718690803f00044558007154a007c0178aa2803f000445797bb003d00be01f8007000a161c017803c807f001455185df153d00f65578005154a00044508ab315563b7454f402b8ac201c401583830b0a1e3c6a08817145628b441f82df05ba0f041e18681134227dc5af91210b2a22dc2f6840115e24f84577402b959a2b7456d87850bda3262003c0010b0e00ac00380d51536228455988ab2af100be37583768057001c0028001114221b46fe88af11560d5c19e920a800f161c0028053000222bc00388ab000222842c380d5153637f453f95071e8200b462e912e800f00044558006804f1bac9e78f3104220312003c58701aa000445795931536001402988a11566037c0038a372401001e4368c251fe63b4a002c86d0b0e0004450821b1566184400288551156035c0e38007004e2a9402280d507d22a6c6fe802b015e28dc7f98a7e80571bac3e68631279e02041088718804f21b40008611114200140e388ab0b0e001c06b8aaf15663d6c30c801f091600acacb8db51aba1e04b208027068900ae00088a10c220014455858701ae3d6c559886d0436071c003801f09162abc53f8a2b129200b401588b5172628b44fb89a10ac22a74522807105e216540d484210e360b5438f86ed0f02037c5cf804e805b20d454e8a4507060882015ca25180a223444586670fae0cc4555401f94fe291454e858514563e7c5514005800222ac00088af0002161c00f83e9154a21b44508611000e001454d8ab32b26448c51888cd005600b46ff95b4805b001401580010b0e007c1f48aa510da228430880072b26448c51589490b162a6c16d8171246900ae000858710da2284308800714fd007e436858700022284308800714fe21b42c380011142184400380050032564c54d801504c6291455782db00022284559807112720004450886d0b0e086c56b87950ae2440200cc8af0001005654d8437156500160008587067e035400288ab002a0f7c00088a11bfa2a94436858704362acc5578aa907e61e546da8a250ac2000a00ac86d0b0e00044508611000a22ac003821b1566005455781071456268453f82631db22a8a00ac00111422acc2c38005115603545528aaf001b2a8c6fe8aa90cfa05dc53140079812032a002c001115621b42c380011142001c2c588af000a1844237817105320cc40c285a320321b1434b869b1726212c73a803b23ee38a4671400990da0ac2003c86d0b0e000400288a1000e162c30888a108de22bc1518d29030a41f419e929f01924382003c86d0b0e0004002800708de22bc3798d2918a61cec19e87fd09e249ba003c86d05620002002c6111142302445580ca800302c45578009003200f40008061154a216c2b08aa710da00140038de7153e17a40b34007801200040038005003200f40308aa510b615842c3886d001a2fac1498166801b029402f800b8dda460c12884cb0ef20a9c0fa4007955a02c4002803d280e3572002c00111462a7400c8001001217fc45180050cce387c6048aa700c22a94058803d10b6002c4398a2d146235d4466800716e252740068c13002a295c0b5828c802b1e14296400d8dda1354070884a800f2a9c0008061154a158442d800b10e628ac4d08019001217fc45180050cce387c60480b1007a00542c880631552216c4398a2b145a35d44ec879504aa003435a801f06460c740d48006803f216c4398a2d1aea00343ca8a31119a21b41f688190475005642d8873145a35d43598aa9001b1e5412a82bc801700640028667001217fc70f8c09154e00040308aa50cde19ac058803d0ac221b41b68373070e0e1454d9327001a0054805879504aa28ac5168a31134235d4466801f0bd61acc4d6800b1d95007e3ca85911e12018c46c918506362394412881f06461ad414a83ea802b000401e801901620024002866706e62a6c2ff8e1f06da4c9c554800d8bfe30245b8826500364114235803b07a64bcc73e4005954e00040308aa510b6158400f85eb000a120c0068d2702d627244e38d3d134230944b68387070a163c8058072800b007c0598019000a0b9c00088a3154e0024058803d00c22a9442d858700562b645668075002a045463c836d16b20f141488c3280572a9c00f85eb003200141738001007a0184552885b0ac2349c0b589c91a7a26841b6859100c648a45558a630a962a7a00fc01f1489009e8928b58803f00640028009016200f40008061154a21b4301800d003e009c8058795145a35d4131800b1c06298a005c3350c06228c3e6800b00d9009e554801f8032002419a8603000a0b9c00088a3154e00f40308aa51bce2dc412f8265003e00ac86a8f3903920c641b68115153d003610b8000800b001455385eb148a00245f58018800f2fa455540058002228c54d8aa7001202c400c82f3007a00040308aa510b615840068d210d6e0f3c2a0802d145628b451289a113ee255c2c7861d0c3e039c20080eb01d200bc3ca800700da1d642648991000a009a003c85b0ac228944ab861f01d6187451589a10b1e100407380072182236436e89891e3e1322003c85b0ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x2a741c18ab310ae2a9c54f8a4502d617bc69e402f803e2acc54e802f00ae43a451789cd154e29146d28aa2805f21b400f88b128a22acc54e838305e60bec01e8ab310da22c417d848b172600bc1dc943307b600fc1078fd90cce396c3c08ee7039a401201fc03b0d5a174c99490190b5616b43de8ce2807b122c5c988b101f2412c01797e128660f6c01d9361058e093c01e93532152089441684a309520acc2d6403d86d2338c20e957d0ba500be2b9867f0b5616b41f785010cc204845da402d9566215c19f8ff3146e3be2015c9e3146e0232013c43d0aea26bc00e8ab305f60dc425e8b93068a08e49ab901907de1c4c16580cd054a089200fc0071539002e5aa83448013018c1a54007800e22ac0044007800e002c013801f1555009e04286ed00fd007e4558aaf11422acc42b8383000e22ac00589af28a22ab436f863105e615c43c2956125b228ac5168a251462291454d894913ee3014466934f02be004c75d8cd909ae2a9426284c30c362d7c96182dd116d00667f988108017001c45588a1156651440898a9b0026002c55540138c0e18fcbea85750bc203dc7f094c8801722845598007115651440898a9b0706181c552800b0ca2195499083e70cce19f45518d6f26122abc61e822c80172acc0898a9b10ae0bcc43680f717262abc53187d70e920c5c8998aad0f021bb424a8251044e1de47148cb4800f00045504005934a356a000c001000a184c3c38006800b002c5548001005a17f40028027005e00ac552858701aa2a6c379800b0396004c4508ab3003e18c477386d510da086c00c803e805b00040028027005e00ac552858701aa2a6c379800b0396004c4508ab3003e18c477386d510da086c457803d005a00fe01f89d90e0a10bc5788905159900fe5159219159a2b749738ad0805b1bd43798845001a310c34781f68057002c013802f0de63b9c002800111422acc2c38db5145628b451889a11aea233401685db0056582a016c00b1552158400088a11566002c013802f0de63b9c6da8a2b1342163c00f8631144a30140938a31119a28b46ba86b1085e32cc015c8af0059004e00088a11566007c013802f0de618c40058ee7000e00142c38ca51812004c2ed85fd154a36d40158a25166e2cd40ff8f171cdd00be00088a1003e064c005c0270dd60004457800a804f000445780268057161c1b0802b1b6a1e545788b13085e3464093402b945628944d08c0527d2049c61f4027803e001c43685870002228410d8027005617f40178aa5008a0354604868b007e28ac6629468807f007c00281c4807b3b9c6528ad7120a2cda017c007000a007c000802b06ae17f4013858711422acc2b0803d145628b451889a1125635d4466802d15d6582c52a858f2242108c0338c09166e2b5c5758ca514e651741958011244234340c38c73116e3b1c91589230fbe07a2016c561003e001443685870002228410d802f159a2b740168dac805f001400f8007000222845598c09194a21b42c3821b0d6200bc5258af114d21e5415d832b1c0636cc0b287df0fba00fc2188545132a265c4728b8507864bd201fc32b057615842c78595210e019c05b88311fbe0fac7cb8176805f158400f842f005e163c2f68a5a807b001c002801f000200ac1ab802710da161c450821b2246055cbb6836d2baa05ec9a58b58805f10bc2b0801f000e21b42c380011142086c5598dad0f2a1d3496e85ed1b6a421c5158a2d144a30244ec89a11aea301452085951d96135c2c481b51c0614fc28888e516be23640348fde8057001c0009195005600044508027000a21b42c3821b2c1e00bc1b08166805f00044508dfd004e007c2c38ab301aa2a6c0178ee70c624b6454e402f800222842c380d5116a2a6c0228005005637f4013801f10da2acc5548a9d198a1e5472d92d90cce1f3439c8269045100ae00f8aae804f007c5578007000a002c2c3886d003e016c8fd8027018213ea013caa3000222840028007001646542c3886d003e016c8fd89fb018a06a45598027154a03540158a9a804f157c00088a11bfa0014003800b232a583c436858704362acc30c80270cfa48741738f00801700142c3801f000222845598045154a002c5578357153e2aac2878aa2805b29242f68acc80172a74436800111422acc002801f0b0e0114552802d155e000445094510b0e21b40038005003e016c559822d00162a6cb47959880170124005402d8ac2583c55194510cfa55945fd969280572a7c5228a6311922a72013c001114237f42c38007000a47ec436801f00b6086c5598561243a02bc3e680df0e7207cc152829f1c1622d4048400d8d2e1902003c001115e00044558a7f000e00142c3800111422acc55780270c260d5c01580d5154a098c006402b800a00040038a7f004e0d5c30988a104c60052013c86d000222842c38aaf043615c401380d52a662aa4522879500e20d2a013c00510da161c00088a104362a942b08a9f148a17b40b3401f91560002003c00510da161c00088a104362acc3588007154a007c0df88ab06ae22bc5578571004e51440168631007e28946028cd90cce2aac5568a7f1c1200ac228867b149500b60138005003e00044558357115e15c435881bf0dda01240178719153606a48118a7e804f21b4000801f0bfa22ac4508587007a22bc5578855000a) (ReplayFast.packedGroup 6 0x3dc06388f3154637f416681f30a72146451b87812d19002e30788a108e64c84439835d144a110c2d3859b180a031c00580df09a5003e19d8a63066a29fc19c8a9d00822ac4239802d155e07ec55482bb07060c8c55388b110e628ac516892b129235d402d8143222e003c06783b7193a03fc0d48aab0e92083202dca9d14c62abc15d8a9f0cea1d4c67380df0f020d5489a4041914e016c039804080b719240364041866a29fc19c8a9d0676298c452889d15662aa403e8aaf114e3d7403a80410f9a1f5c55586f30e720b143bc4041914e183c452833514fe0ce454e833b14c622745598aa900fa3d7403a8aa5155e1d3c0db832300b60db443f804109a628e44a4909304ae0c12020c87f06da2294557833b14c61d3c19a8a7f036e227455988a706722a74191828f2352018c21083052126252c4b28a39175a30b482f80411535016e307889d1566229c7ae8aa5066a29fc19c8a9d0676298c4528aa900fa2abc3a781b7154e0c8c4408def0486075c7a3806700ba2aac47f805b0dae28dc54d8d3104920b64135905080bb22041218f470cae37bc307889d114e1bcc02e884b04a608fc224826e80cf183c44e8ab3114e3d74552833514fe0ce454e833b14c62294554807d155e1d3c15d8aa71546019c6fe80bd140e1bcc7818537153e212c54d8b7f172501f65578aad01be4ee203ac87d066a183c44e8339067609dc3d98845109215cc7a380671bfa082cad940738c1e2274559802d155e2a9c19d8a6300e61e043d687bf184e4a4c1558aad010e110c6e18a9f23222a8a039c60f113a2acc7ae802d155e0cec19a805f00e60abc7a385770a32019a039c89d15663d740168aaf06722a9c19d83350ade037c33a8a01180a33640c4880a80db183c2ba85ab00c20cec19c833506462294018829d04ee0db489e807d209654cc13a812b1892285a034cab300d229fa035caa906de5ffa034c58714c62a7424188a5155e21b42cf8aa71a4227244e589d1134235d4466841720be037c54d80d519260134552402180c203545598dfd00422a6a033d1e515462aac4528aaf10da167c5538855113a22a419a833b15662a7453f8a630fae245c15d87491dc22a6c54f8067154a0b24022406795462aac5578a630e920aec55987d71dc22a7c8f288ff040228e43c0805f155206dc04e843280bf091c06b405b914a2abc5f5889d14fe2acca28891680b32a945538883114a2abc47f894b1aea30b44a689cd153a31144b1905f15362eb439081f910c202cc02c8aa10ac2348454f80f50c2a2aa447782070b3a2ab40ee8fc7154501665528aa71106229455788ff03f2010455482bf03321242020ca9d114a2abc5528aa7110623fc0fc886111de081c55681dd0de60f8439c8dfd0f9a0852016c8a51562000455089af14c62a9423988ad2492227c54e8323066a22ac5598a7f1eba09845158a25129230144ab8059005a06dc554402d835606a44528ab1153a0e0c239916d155a33643758f9117c21e04085802d106620d40209100805b0e0c96988170fca00b2020c61f0c3a010426284c1200101661c1828920460c14420883505ba187c30e8817021e145c0164055953e22945588001154222b454e9249066a29fc1c188ab113e2acc19189af14c611cc0db8751091a1e843cf8055154a3d7413082891456289442082dd05be2524849895705c20c1202ac8a515620004550860f113e2acc9248323115a2a7419a8a7f07062a7c4d78a630ea206dc246879f0f421e0437f807711562a9c239857500aa2aaca2884db1e062a8c54d80b920964d8402c8b81080901662ba824f0492587c5c440558a360b1422b404f953e204c358886d009e03bc55240518a8604e45058db2809f150c3ca8a9d00022a848058a2d145e35d44e6853d1c9643bc5318a452012098a004ca9d148a2284553816b00c22a940008aa11552227c557900b145e273400481a700ae3a54551400980c22a944508aa715520004550889f155e402c51888cd145e27345128957145a27dc6ba8a2b13ca27643ca860b09062a74522816b08e62aac1228403064a1b5c95684210092298c7fa8a7f0ae20e0c0dc93ab03620ee40278aad00121f3440188011c2200ec29b853b026212b40f384510e5d013e75d82eb098a0472004c00115423fd42b88a7f0c162a7452288a1154e05ac239886d1136199c35c85e5154615cc02885ad2a660022024c061154a228455380011542227c557900b146223345168d75145627643ca860b09062a74239886d03f6380c7af813b14fe1f3406f8cc50a82022a01fc0011542182c554847304c6298c3c68a9d007e227c55781fb041100fe0008aa10f1a2a74305826314c62aa42398ab310aa0c8c19a8a7f04c20e0c1398021036e07ec5158a2515360a2455789d9129232144f28c0505b2189c18280631d4600fc55587ef0de6146c33c8c9f087500fe5598aa70b9a0b7c42081b701660b4c3a2901d18d6370421084470b5a17e41ff8eb10b862a8a017c60d048d001e003859e805b43a4512895710ae22341e186e5070615f4474890b0ada187c084878f05be03b2013cab310ae007c54e8001004e5144422884915421254758802d153600bc2498a36805f3ab466c40279566007c43682f300022a84017803d0cce015c6b7917506e2103428084491eba009c04a403d803e)) (q (ReplayFast.packedGroup 6 0x22845598a25180a37f426b8aa3145a27dc0dc81b1116e15a447682d92a660b6c11e90ff155a46ac27b8aa50a721252013c59f0706001c5228aaf08e62aa45b68a2b12924d3c5128c0513b21e540008aa111422acc54f81d90e9a2a8c6fe8f130bce135c0d8845516be22dc7ef84250e09008600c859f00022a843038c09115e22ac00385290dd6007403f8021085a15cc00684dd025a4c842a8835902e605fa010c0190b3e000455088af0c0e302453f88a11566001c5228a9d10aa0c8c23986eb00fe1e045b58a31119a057c5128c05145625242948a9f070622ac55781f9154604a46fe81a50bce135c22a8b5f123e008431f9321042a1ec406f40218dfe181c23d83590b560b7412c806303d5006600c8021154e167c303930f1812007c53f40218d6200640038021156200bc01585f700822a7c0268a7f007e009a026c02b02a60062020c0190ae617dc558800714223fd453f802700c200248018443029a0c82015c007148a00bc54e816b0056008455884730d62006402b8aa30bca1ae44e489c7190a3094ab28ff504c100be01586b10032001c5228337115a00bc5088aaf00ae2a8c54f84af1aa23df2015c021156211cc35880191556001c522883300560cdc4568a11155e2a7c0178057248217142bf402f866e308400c402b80422ac43588019000e00ac02b85f7005e009c016402f80422ac400c86b10056015c2fb802f153e054c01fca9d00422ac42398007148a0984517889f139a392c557402f953a21042ae84730032001c01f402b953a21042ae8021156211cc00c8007148a00ac55185f7005e17bc54f803f94223fd41918a7f004e0e0c004878f00c62552017c0190bee001c5228a9d02d6008455884731a7a0e0c016cc0914fd00ae0038a45153a05ac4198021156211cc00c8aab0b6617949208d3d0d7201846628383138a2acc53f8c0513ce391cb4993570a3d00863588019000e291445280a900ae2a8c8f285e5004220e4920806111522acc54e91f92a0500860038a45003202a455185e50d62015c4528aaf155622a454e802102d63fd42d78a9e804329fc0038a45003202a455185e523ca1ac402b88a5155e2aac54e857102d61ae44e489c51292321460295650b7a16e4305845d08b6227455988ff19b2081455280f9013608c4554806322bd00660038a45154201140008aa51562167c2b08aa700162a7400c8a7f254619b444840199542011455280010b3e002c54e8aa7000e29140b585eb15622294555800f808e227403d8ab280172a840008104800f002c307800710a9002e00c8aa91542000455888a5155e167c55388a9113a2a74559800b15560114122800f0fae1b5c5528f5d153e158443088ff1eb628e451b8a3b147e298c4ec89e5126e25b46ba88cd05763cec95687091c0a26c430f861d1f1e208c3cc81fd0a1a101c61c8f5680172a840008ab1113a2acc00c800b114a2abc2cf8aa71f522a7c2a185e900422a947ae86b7133e0132010c00b154200047d48a9f156222a454e889d00322aa44528aaf0b3e03540188a9b00423d043458a6314fe3c0ca9992bf06de0f42010cab3154e2a842f4854300ae37f45c6401980162a840008ab11f522a7c44e8ab3001e3e04551842b0002167c55385e9156222945578aa5049643ba007cab31542000455888a5155e167c5538aab008a51445528f5d05f1002e550800115622274550800b154a1584000859f06722a7455888a5155e0cec53182bb066a29fc1918aa701662acc7ae886100d22a7c30a80f5155206dc3a7800f00320cfc263802106fe0e040158301005a163421888d9071e2424494892f12da27340c8839d01d900b655080011562229419d859f06720c8c19a800b15663d740348a9f01ea2aa401786dd01662a745528615155e298c15d8a7f036e003c00c802106da01f43a7802d0e1100be191833514fe2acc19d8a631542000455888a50b3e0ce40058f5d00d22a7c07a8aa9036e00645528561155e1d3c0598a9d0c2a0aec007802106fe0e04015830106da131c03e90c1005a36fc38486db16f900b65528ab310c22a84000859f1eba2ac44528aaf154e27544ee8c0512ae305c47f81911bca03945518c3316b20a6a015c4c705ba0bdc860859513b64752010ca7f14c62a840008ab1114a03d455481b7098e2acc03e88610ac22abc2cf8aa7142e286418282dd004223fc75687210de61f8c2ce846f154500863a781b70ac228e451b89d9212642544b68dbf0f320b8200ccaa10002167c0058f5d0676298c19c833514fe0c8c5588945180a0162007ca9d14fe2a6c45a95330d85002e19c8a9d1542000455888a5155e0cec53182bb0b3e0cd453f832300c2011406a802100622a6c45a95330af60a6c029806a800f0cec5318339153a0cd453f80411562001c030800b1162003c554803f00a9003e19c8a9d066a29fc1c1847310e628946028c2500c22acc30781bd0aea0cec53183230f8600bc54f800f153612240c48aad155633643a5802b00ad003e8118f0303523e44761400b80c22acc23988ab155e07ec554801900262a6a003c041156211cc307833b14c60ce454e833514fe00b455781fb1552003c450800700be046c04790b2800f0cec531833514fe0ce454e8041156211cc0168aaf03f62aa43078383154a003c00386eb11422acc00c8a9b0016) (ReplayFast.packedGroup 6 0x14941a3402b800e00642cf80011542181c42a833d14c62914008886d11422a7415d949d2faa0e5c2108d85061219e41cd8cc5116a259c1f240298b3e0004550860711422acc2398aaf000e006400d850314222a8c19e826d09022aa484582b5154a15d43938396804f0074557801914c62a7415d8007003629145538009156200a455080270a06284444e8aa3067a2acc0238a9b116a3d0c77e402780522a8400e8aaf0032298c0138aa90e9e2a9c54e8007148a2a7c138924b0bee15cc33380510ba60d3465f8ba48053009c554801d00122ac45538a9d155e00645318007148a00a454f8471112100a600e802b0de60bbc01c87ff123619146568bfd18a6231c99b877f0ef211a42ac802904262e645ce81030c6d00ae557801914c62aa43a78aa7000e291406f807d069a342c53f8a0b09ea273402b8d26804f00740048ab1154e2a7455780070032298c5228025154217ac2b18a9f113a03c2012c01900122ac40cc80df155e001c00d80250aa6182c27993ba804b2a740038a45154e006454f86750272282a004caa70032001c54e8aaf0036298c522886d00022a8400486eb01a2070454f400990da2a9c557800715520024027401d8032001c4528ab100022a844558203115a0cf4610885500ae176c00e4021914a2ac40008aa10032001c049830b0dd6060479893cf0bee02242cc814128fd000e0018a24803b22940038a7f156222ac5538a45153a227c2df8ab28033001c522801900422a9c01280571546179400e8aaf114a3acc4568ab114fe2a74239890c803b001c5228021154e009455185e500ae0064409801d156222a40138a9f005628447fa860b113a29fc5598dfd005a00bc5528861007e1bcc1ee80370082114423485b71726321424a8a391d5901068b382190e7500fe00e8ab1004e2a7c015889d156600640038a4500422a9c0128aa311523fd453f802d005e2a9443092410c1614a45548dfd1026179402b8721155a037c75e8edf147228dc04c8c8520e627cc2db8f0b22a100be0a88030805b2acc54e8a9b116a218c7ea402b80422a9c0038a45003a2ac44548a9d004a2a8c02b8aa1005629fc023889d15362acc77e8a3d139a349a015caa1003a2ac44548a9d004a2a8c0108057154e001c0f0402780422a9c0038a45003a2ac44548a9d02d6009455185e500ae120c2a186bd1392268401389b70c2e3024bc340278042009402b8007148a2a9c55185e50a86006400e8ab111522a740b586bd13a223344e28c05090604a401380430dd6227455991df0496472c5528aad072203ea013caa90032009424181a50042015c0038a45154e2a8c2f28543003a2ac44548a9d02d61af44e28c05139232144e3889d156637f422a91cb1dfa114c5568a9b0de6011ca878a7f004e2a94920914110c244fc22f83c10135009e32480fb10fa44f200ec813004a2a8c0108aa70032001c522886d00022a8400e8aa90f2a009c54f81a5009e1d344518ab30d5e352455287cd01be46ac39b8229000a4ffc017402780022a844368021000e284419b8009801222c200ec00115420064375801d153e182c2ab401d80022a8400c804314fe204c0038a4500422a9c0128aa30bca015c2418543003a009c559802b066e42747be824b005a2a92017c52f076100b64e389c51fe6301454d8db70146037c01d83491ced00ae53f8473148a17944868a9c804f001c5228021154e009455185e50032020c45195071fde2a72012c021154e00640038a45004a2acc04180db11462a7c44f8a9d0bde2abc0b58543004e2ac40009507154230342fb802c804f00640128ab30106036c44f80df155e2a7c5568021154e02a410e8aa10c5e2aa2012c027004a215c74b4027910600845538019000e29140128aaf114a3acc4568ab114fe2a74000838302d62a842fb857305f6009c29486eb153e09042f78f5d1a79009e4528ab100022a8401080190142070c03b402591060084409825b154200045588f6b1106008400c881304b62a840008ab1043a2aa45538007148a17ac0128a7f008e13d454d806f153d00960108aa7000e29140b5881304b62a840008ab1043a2aa42f58071004a2a7c2a18cdc804b2a840008ab1043a2aa40108aa7003207e40038a45090617fc237818b0b4617444e486671a4d008600c8007148a167c450847300022acc5508607115622bc42a8c09155e2a741918a7f00422aa45b68a31119a057c01380250ae6137c6af8bff0d820d9a012c59f00022a844578607181229fc4508ab3000e291454e8855064622ac557847300422aa45b68a31119a057c5128c05154637f426b852116be167c00c8001154222ac5578607181229fc4578a9d08e600845548b6d144a30144508ab31bfa00ac06f91ab000e291442a8323146223340af80270f9a1cdc234873903da3d1ca878ef92a662a8c2908383145625249a78fdf004a16d4476402b914237f44578215240213dc03c40258b3e000455088af153a181c6048a7f0706001c52288ab155e11cc0108aa916da28ac4a4934f1fbe262c4b888a1156628945518855064628c4466815f004e120c4ab8a2d13ee32144ec87950056063c1c5870b05ba1084213908f0c0a0094341847f154900ae2cf801900022a844578a9d0c0e302453f8383000e29144558aaf08e600845548b6d145625249a78fdf126a))) (q (q (ReplayFast.packedGroup 6 0x4004800b001a2a7c5598a4526424d5c5538f5d02d617bc0ac90350d71003e61085730bee45d42d6831508f1003600d8a110c16110c0e384d109660cf42b9846727c613fc4aa400b8002000c0038019003622840058a9f0c16110c44f84d11f5a434427e91a88017227c00c8a6300062aac4508aa7000e2914557854b042d002600080031556001c00c801b14c6291443688a50b3e2abc553800b153e00240308aa50e522a8c1b883a90541002e436859f114a050c3058443075213cc2d44009914a2abc0018aab15661f5ca28801914c61d24436859f154e00040038a45153e00442f78543001a00240058371107a13a4551400d90da167c55388a5155e2a7c2a18007148a17bc00c8a630022000c5558ab30fae51443a48837073e31bc18384591545002e436859f154e001c5228a9f0bde22945578ab30002000c555800906e22a8c02b8d68801321b42cf8aa7114a2abc559800328a200045558007148a1924002cf5d0b890006550800115623dac0028aa1000e2914000859f154e17ac55888a5155e000c555801914c600cc54f889d01e90016554800315562a840008ab1114a001c522859f154e17ac0228aa5000a0f7c0b5800f0032001c74c800315561b5c5318aa100022ac44528aaf0e9229142cf8aa70bd60114552856114fe5e1c0db8dbc800b2a840008f6b1561000e00e800d000a000c01b8007002e008c0138aa10bee15cc0048aa7085a1a6c3218d81065a466c375835b0aaa052425383a306fa0f2c2d3835c801300140138aa10bee008c00b800d153e0064531801d155e1d4c0058a9d000e2914358813900a200240128969069a2ac49bb8313113a22d2013c01d155e001c522800d153e002c54e80010b3e2a9c01389cb1c95009e0068a9f003a2abc000859f154e150c0038a450bda002c54e801914c60aec3a980111aea30b44c1852519ce488424d87031551008e00b801d155e003454f800b153a001400c8a63000e291461088551542176c2fe8001154e2ac444e8047156622d42389377155214944b34017803a2abc00c8a63000e29140068a9f0022002ca4e8a9d000a29fc19e8c2110aa2a842ed85fd00e22a9c75c832712061494554400d8016001400c80071a520cf400688a504062ac2006c007001600640028d29067a00a413f400b800a001c00588ad0b01002e0018005115e2a9c00c8a63000e291454f80110bde22a445188ad15622acc55780010ea6150c55085f70ae6009c53f800b0936126421084510b5a3a3c0b785d4801725fc4c18ff313962a6c94080171549001600288ab115e00aa002c00b1026001400680092bb5003645180058016204c0028ab1004600340828024804737f402b8aa311522a845538007148a2a740108047219e29fa010ca9d156600645318007148a2a6c45a942120c100360028ab11bfa2acc0058057154e00645318007148a00340238a9b10c622a454e88b528423be200ac8130032001c4548270801b2ac400588130032001c006810504e100361458a10800b37f4559800b1026015c5538aa300060064531847300020024550800515521d3c3ca800d153e284419783f507e20eac25b8022801b00045508131000e29146a486af0fba1f7c552846311ca005c81b8a9a800b0004550800b102600244368ab3154e2a8c00180350032298c00386eb02aa2a7c2998aad001a0cbc25391b91e7e27ec0f982e7000a1ce41c987cd09f1003600c8a631546002c5538ab3102621b40008aa1000e055454f8533155a1bac0048dfd000600d478188f3153602240f983cd088a4da4712400b800e29145518aa70bca015c001803500322abc4528ab104060004550889f156637f47818a9b002e2a94920800b06161bac0c08021049623cc3e686b9011207cc0ca881702ba16842d28be106da03cc097400b955e22945588203113e2acc0008aa108e6000c098872100ee1d6445687ed144a0982001c00d0016003400e8aaf000e006400d8a63000622bc2c08a11154e2a8c19783f507e222a44518a7f02862ac45598015155212dc3a785051559000e00683df003a2abc00c8a63000e2a7c0168a7f090a04140178aa90f2a344401c8aa703b200ec21080028077006453187530f2a2a9c4508ab32d8e3e32001caa3114237f455984732faa2a94920867d000636d201cc01d001a2a7c01681050032298c0038a7f155e00bc5548753148a004435885ef0a8601944c289cd1f26126421084510072015c7be40398bee15cc92185d4805f00740068a9f005a041453f8aaf0032298c3a98007148a004437588af154e17bc2a1802f0bee15cc14189e9074a228c2288ab3093225fc4c18ff313962a6c9408b930cf22a92017c01d155e2a7c016800d115e2a9c2a18007148a17bc375801914c61d4c008805711e60224210802f093500b60068105003a2abc0068027115e015c5538543000e29142f7832f0032298c3a98011005a1bac8dc87e308a21264017c98313963df2016c473003a2abc0068027115e015c5538007148a2aa43ca846310dd009e1978c20801b007400c8007004e167c0008aa10c0e00a4015842d0ae6076400686eb10aa00ec19e80c1065a0d6c253854f06fa210ca40402b80522a7c5578007148a2a8c2f388a10b3e00045508607156611cc00c8a63153a215419e802b154a0ad451b8a3b184a) (ReplayFast.packedGroup 4 0xc4c55180570bca1b5c35c8d3d1392271c4e2838713ca30946028cf71e561382004caa7000a00040018aab10da584c03b8aa908e63b0c441801914c6001c52284830bde002455185f7115a2a74a4e902d1536002c3338b7b1eb9002e0038a45153a05ac00c8003000a11cc01e8d3d08ca29fa004c5ef00221d1436b845919621d6c86389b50fd627544e2897d205e33840259021099a2392002c00100062aac00c8a63000e29140048ab100162acc0068a9f0e96001455184590bce003c553805710362abc863897d209210840bc8aad0fc21b7c3ad400f801e29fc0018009156222bc00f400f800e006400180010012002c0068a9f148a001455185e715561164531874b1566003c55788ab115a2a9c02b8a9d02d6431c4e286b8801f001c00c800300020024005800d153e29140028aa30bce2acc5588aab1dba206c5528aa70aea181c1cb8013065a13fc1ad80c3074500160018001000e0064004800b001a0dc454f945115662ac42398aab148a308400784bd097632fc00b833d20f622bc45683f115362a9c55783ef0009005e0008003000e0064004800b001a003c25d84bd197e025c1b890bf088a30841918ab31556298c522832f153a005c0e88feb063e534c29a836d153622d455691c912d62abc0b58c6c802f2a7400380190006)) (q (ReplayFast.packedGroup 3 0x2a9447f8a3913ca078c51f88cd147a27347ae8ec30002001c522800d1bde09640078a9d00424ddc7af8ecd008e0f0c776838114fd003e0048104801b002455888a90006002455888a5155e167c553888300162a9447f8a3f119a28ec6ba8aab0fae0064531800515521d140038a45153a342c67d8f5e8017002455880010032001c45486490062002c3058fcb087e16c46ce400b80122ac44528aaf0b3e00140008003000e0dc400a400980062aac002800910da22acb094009800a00040018aab10da584c03b8aa908e63b0c00c8a630e8a001c5228aa700122a7c30588ad10aa2a74a4e833d2d8a0b4c0b5902d1536) (q (ReplayFast.packedGroup 1 0x2a9c0048ab1000a000c555801914c62aa43a28007148a01240278da680132244000c0031556006453180051552002455888a5155e167c55388830016) (ReplayFast.packedGroup 0 0x11566228c0008ab31142))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1672642 : (runProg 6 (evenMask 217) (s1672642,get4 s1672642 0) p1672642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h46 h58 h60 h64 h91 h116 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have good : Claims4 f s1672642 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2846,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z963,Z3826,Z963,Z963⟩,(R u1 Z1647 1),Z2258⟩,⟨⟨Z454,(R (R Z3209 u122 122) u125 125),Z454,Z454⟩,⟨Z1110,Z4049,Z1110,Z1110⟩,(R Z1798 u67 67),Z2396⟩,⟨⟨Z622,Z3434,Z622,Z622⟩,⟨(R Z1293 u58 58),Z4118,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),Z2547⟩,⟨⟨(R Z790 u72 72),Z3654,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1493,(R u121 Z2107 121),Z2753⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2883 u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z3867,Z998,Z998⟩,Z1693,(R Z2301 u46 46)⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u128 (R u124 Z3296 124) 128),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1150 71),(R (R Z4066 u27 27) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1829,Z2421⟩,⟨⟨(R u70 Z668 70),Z3491,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1321 u122 122),Z4136,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2594⟩,⟨⟨(R u65 Z834 65),Z3710,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1518,Z2154,Z2771⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z2928 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z4015,Z1032,Z1032⟩,Z1731,Z2357⟩,⟨⟨Z555,Z3327,Z555,Z555⟩,⟨(R Z1187 u8 8),Z4083,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1860,(R u128 Z2464 128)⟩,⟨⟨(R u7 Z703 7),Z3546,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1434,Z4156,Z1434,Z1434⟩,Z2025,Z2648⟩,⟨⟨Z873,Z3756,Z873,Z873⟩,Z1543,Z2195,Z2800⟩⟩,⟨⟨⟨Z417,(R u57 Z3117 57),Z417,Z417⟩,⟨(R u6 Z1069 6),Z4032,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1769 u3 3),Z2379⟩,⟨⟨Z578,Z3378,Z578,Z578⟩,⟨(R u57 Z1234 57),Z4101,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1901 u69 69),(R u57 Z2502 57)⟩,⟨⟨Z746,Z3614,Z746,Z746⟩,Z1475,(R u57 Z2070 57),Z2713⟩,⟨⟨Z902,Z3784,Z902,Z902⟩,Z1595,Z2227,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2853,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,Z3830,Z975,Z975⟩,(R u1 Z1656 1),Z2262⟩,⟨⟨Z463,(R Z3232 u64 64),Z463,Z463⟩,⟨(R u7 Z1120 7),Z4053,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1802,Z2404⟩,⟨⟨(R Z632 u69 69),Z3441,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1298,Z4123,Z1298,Z1298⟩,Z1958,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3661,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2121,Z2757⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z2893 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1002 u116 116),Z3875,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1701,Z2309⟩,⟨⟨Z513,(R u128 (R u124 Z3303 124) 128),Z513,Z513⟩,⟨(R u71 Z1156 71),(R (R Z4070 u27 27) u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1838,Z2427⟩,⟨⟨(R u70 Z676 70),Z3509,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1389,Z4141,Z1389,Z1389⟩,(R u71 Z1997 71),Z2613⟩,⟨⟨Z845,Z3716,Z845,Z845⟩,Z1525,(R Z2164 u122 122),Z2782⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u121 Z2944 121),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1039,Z4019,Z1039,Z1039⟩,(R Z1742 u66 66),Z2361⟩,⟨⟨Z561,Z3335,Z561,Z561⟩,⟨Z1200,Z4088,Z1200,Z1200⟩,(R Z1875 u5 5),(R u128 Z2473 128)⟩,⟨⟨(R u71 Z717 71),Z3566,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1453,Z4161,Z1453,Z1453⟩,Z2039,Z2654⟩,⟨⟨Z880,Z3760,Z880,Z880⟩,(R Z1555 u27 27),Z2203,Z2804⟩⟩,⟨⟨⟨Z428,(R u57 Z3124 57),Z428,Z428⟩,⟨Z1079,Z4036,Z1079,Z1079⟩,Z1775,Z2383⟩,⟨⟨Z596,Z3385,Z596,Z596⟩,⟨(R u121 Z1251 121),Z4105,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1912 6),Z2511⟩,⟨⟨Z755,Z3618,Z755,Z755⟩,(R Z1479 u125 125),(R u57 Z2078 57),Z2725⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3791,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1611 u64 64),Z2234,Z2823⟩⟩⟩,⟨⟨⟨⟨Z161,Z2857,Z161,Z161⟩,⟨Z979,Z3835,Z979,Z979⟩,(R u65 Z1675 65),(R u124 Z2266 124)⟩,⟨⟨(R Z471 u66 66),(R Z3236 u64 64),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1127 7),Z4057,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1812,Z2410⟩,⟨⟨(R u6 Z641 6),Z3456,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1306,Z4127,Z1306,Z1306⟩,(R u7 Z1968 7),Z2574⟩,⟨⟨(R u1 Z811 1),Z3670,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1508,(R (R Z2140 u46 46) u58 58),Z2761⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z2920 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z3879,Z1009,Z1009⟩,Z1710,Z2317⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u128 Z3314 128),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1168,(R (R Z4075 u27 27) u91 91),Z1168,Z1168⟩,(R Z1848 u116 116),Z2435⟩,⟨⟨Z686,Z3515,Z686,Z686⟩,⟨Z1415,Z4146,Z1415,Z1415⟩,(R u71 Z2003 71),Z2618⟩,⟨⟨Z854,Z3722,Z854,Z854⟩,Z1530,(R Z2169 u122 122),Z2786⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u57 Z3013 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z4023,Z1048,Z1048⟩,Z1746,Z2366⟩,⟨⟨Z568,Z3351,Z568,Z568⟩,⟨(R Z1212 u72 72),Z4092,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1883,(R u128 Z2481 128)⟩,⟨⟨(R u71 Z726 71),Z3589,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,Z2048,Z2663⟩,⟨⟨Z889,Z3764,Z889,Z889⟩,Z1569,(R Z2217 u123 123),Z2808⟩⟩,⟨⟨⟨Z437,(R (R Z3180 u58 58) u64 64),Z437,Z437⟩,⟨(R u70 Z1093 70),Z4040,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1783,Z2387⟩,⟨⟨Z607,Z3412,Z607,Z607⟩,⟨(R Z1263 u91 91),Z4109,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1924 6),(R u121 Z2523 121)⟩,⟨⟨Z768,Z3633,Z768,Z768⟩,Z1483,Z2086,Z2733⟩,⟨⟨Z937,Z3801,Z937,Z937⟩,(R u128 Z1620 128),(R Z2247 u60 60),Z2835⟩⟩⟩,⟨⟨⟨⟨Z187,Z2869,Z187,Z187⟩,⟨Z985,Z3854,Z985,Z985⟩,(R u65 Z1682 65),Z2276⟩,⟨⟨Z478,(R u128 Z3247 128),Z478,Z478⟩,⟨(R u71 Z1142 71),Z4062,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1824,Z2414⟩,⟨⟨(R Z656 u46 46),Z3475,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R Z1317 u122 122),Z4132,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1976 7),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z826 65),Z3696,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2145,Z2766⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z2924 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3883,Z1019,Z1019⟩,Z1722,(R Z2326 u125 125)⟩,⟨⟨Z550,Z3320,Z550,Z550⟩,⟨Z1178,Z4079,Z1178,Z1178⟩,Z1852,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3522,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u124 Z1420 124),Z4151,(R u124 Z1420 124),(R u124 Z1420 124)⟩,Z2016,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z863,Z3735,Z863,Z863⟩,Z1534,Z2191,Z2791⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u57 Z3110 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z4027,Z1057,Z1057⟩,Z1754,Z2374⟩,⟨⟨Z574,Z3372,Z574,Z574⟩,⟨Z1216,Z4096,Z1216,Z1216⟩,Z1890,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z732 71),Z3602,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1465,(R Z2062 u72 72),Z2700⟩,⟨⟨(R Z896 u66 66),Z3778,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1582 u91 91),(R Z2222 u123 123),Z2812⟩⟩,⟨⟨⟨Z448,(R (R (R Z3184 u46 46) u58 58) u64 64),Z448,Z448⟩,⟨(R u70 Z1100 70),Z4044,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1794 u67 67),Z2392⟩,⟨⟨Z613,Z3422,Z613,Z613⟩,⟨Z1277,Z4114,Z1277,Z1277⟩,(R u70 Z1941 70),(R u121 Z2531 121)⟩,⟨⟨Z777,Z3645,Z777,Z777⟩,Z1488,(R u121 Z2100 121),(R Z2748 u125 125)⟩,⟨⟨Z951,Z3816,Z951,Z951⟩,(R u128 Z1632 128),Z2253,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2847,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z965,Z3827,Z965,Z965⟩,(R u1 Z1649 1),(R u124 Z2259 124)⟩,⟨⟨Z457,Z3211,Z457,Z457⟩,⟨(R u7 Z1113 7),Z4050,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,Z2398⟩,⟨⟨Z625,Z3436,Z625,Z625⟩,⟨(R Z1294 u58 58),Z4119,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),Z2560⟩,⟨⟨(R Z791 u72 72),Z3656,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1494,(R u121 Z2109 121),Z2754⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2884 u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z999 u116 116),Z3868,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1695,Z2304⟩,⟨⟨Z501,(R u128 (R u124 Z3297 124) 128),Z501,Z501⟩,⟨(R u71 Z1152 71),(R (R Z4067 u27 27) u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1832,Z2422⟩,⟨⟨(R u70 Z670 70),Z3500,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,Z4138,Z1375,Z1375⟩,(R u71 Z1991 71),Z2597⟩,⟨⟨(R u65 Z835 65),Z3712,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1519,Z2156,Z2776⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R u57 Z2929 57) u58 58),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z4016,Z1034,Z1034⟩,Z1733,Z2358⟩,⟨⟨Z556,Z3328,Z556,Z556⟩,⟨Z1190,Z4084,Z1190,Z1190⟩,Z1866,(R u128 Z2467 128)⟩,⟨⟨(R u7 Z704 7),Z3557,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1450,Z4157,Z1450,Z1450⟩,Z2028,Z2650⟩,⟨⟨Z875,Z3757,Z875,Z875⟩,Z1544,Z2196,Z2801⟩⟩,⟨⟨⟨Z421,(R u57 Z3118 57),Z421,Z421⟩,⟨(R u6 Z1073 6),(R (R Z4033 u27 27) u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1772 u3 3),Z2380⟩,⟨⟨Z579,Z3380,Z579,Z579⟩,⟨(R u57 Z1235 57),Z4102,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1904 u69 69),(R u57 Z2503 57)⟩,⟨⟨Z749,Z3615,Z749,Z749⟩,(R Z1476 u125 125),(R u57 Z2072 57),Z2721⟩,⟨⟨Z905,Z3786,Z905,Z905⟩,Z1604,Z2228,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z3831,Z976,Z976⟩,(R u1 Z1659 1),(R u124 Z2263 124)⟩,⟨⟨Z466,(R Z3233 u64 64),Z466,Z466⟩,⟨(R u7 Z1122 7),Z4054,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1803,Z2406⟩,⟨⟨Z633,Z3443,Z633,Z633⟩,⟨Z1300,Z4124,Z1300,Z1300⟩,(R u7 Z1962 7),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3663,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,Z2126,Z2758⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z2894 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1003 u116 116),Z3876,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1704,Z2311⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u128 (R u124 Z3307 124) 128),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1158,(R (R Z4071 u27 27) u91 91),Z1158,Z1158⟩,Z1840,Z2430⟩,⟨⟨(R u70 Z677 70),Z3510,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1392,Z4142,Z1392,Z1392⟩,(R u71 Z1999 71),Z2615⟩,⟨⟨Z847,Z3718,Z847,Z847⟩,Z1526,(R Z2166 u122 122),Z2783⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z4020,Z1041,Z1041⟩,(R Z1743 u66 66),Z2362⟩,⟨⟨Z562,Z3337,Z562,Z562⟩,⟨Z1202,Z4089,Z1202,Z1202⟩,Z1879,Z2474⟩,⟨⟨(R u71 Z720 71),Z3568,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1454,Z4163,Z1454,Z1454⟩,Z2040,Z2657⟩,⟨⟨Z882,Z3761,Z882,Z882⟩,Z1562,Z2205,Z2805⟩⟩,⟨⟨⟨Z431,Z3129,Z431,Z431⟩,⟨(R u70 Z1086 70),Z4037,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1777,Z2384⟩,⟨⟨Z599,Z3386,Z599,Z599⟩,⟨(R u121 Z1252 121),Z4106,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1915 6),(R u121 Z2516 121)⟩,⟨⟨Z758,Z3619,Z758,Z758⟩,(R Z1480 u125 125),(R u57 Z2080 57),Z2726⟩,⟨⟨Z925,Z3792,Z925,Z925⟩,(R Z1612 u64 64),Z2236,Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2859,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z980,Z3837,Z980,Z980⟩,(R u65 Z1676 65),(R u124 Z2268 124)⟩,⟨⟨(R Z472 u66 66),Z3237,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1129 7),Z4058,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1818,Z2411⟩,⟨⟨(R u6 Z644 6),Z3469,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1307,Z4128,Z1307,Z1307⟩,(R u7 Z1971 7),Z2577⟩,⟨⟨Z814,Z3683,Z814,Z814⟩,Z1509,(R Z2141 u58 58),Z2762⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z2921 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1011,Z3880,Z1011,Z1011⟩,(R Z1715 u2 2),Z2320⟩,⟨⟨Z527,Z3317,Z527,Z527⟩,⟨Z1170,(R (R Z4076 u27 27) u91 91),Z1170,Z1170⟩,(R Z1849 u116 116),Z2440⟩,⟨⟨(R u7 Z688 7),Z3517,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u124 Z1416 124),Z4147,(R u124 Z1416 124),(R u124 Z1416 124)⟩,(R u71 Z2004 71),Z2636⟩,⟨⟨Z856,Z3725,Z856,Z856⟩,Z1531,Z2170,Z2787⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u128 (R u124 Z3097 124) 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1051 u69 69),Z4024,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1748,Z2367⟩,⟨⟨Z569,Z3352,Z569,Z569⟩,⟨(R Z1213 u72 72),Z4093,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1884,Z2483⟩,⟨⟨(R u71 Z727 71),Z3591,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,Z2049,Z2666⟩,⟨⟨(R Z892 u66 66),Z3767,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1575,(R Z2219 u123 123),Z2809⟩⟩,⟨⟨⟨Z440,(R (R (R Z3181 u46 46) u58 58) u64 64),Z440,Z440⟩,⟨(R u70 Z1095 70),Z4041,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,Z2388⟩,⟨⟨Z609,Z3415,Z609,Z609⟩,⟨Z1269,Z4111,Z1269,Z1269⟩,(R u70 Z1935 70),(R u121 Z2525 121)⟩,⟨⟨Z769,Z3635,Z769,Z769⟩,Z1485,(R u121 Z2093 121),Z2736⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3803,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u128 Z1622 128),Z2250,Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2878,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z989,Z3861,Z989,Z989⟩,(R u65 Z1684 65),Z2287⟩,⟨⟨Z481,(R (R Z3263 u123 123) u125 125),Z481,Z481⟩,⟨(R u71 Z1144 71),(R (R Z4063 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1825,Z2415⟩,⟨⟨(R u70 Z661 70),Z3479,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1318 u122 122),Z4133,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1977 7),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z828 65),Z3706,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,Z2148,Z2767⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z2925 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1022,Z3884,Z1022,Z1022⟩,Z1725,(R Z2327 u125 125)⟩,⟨⟨Z551,Z3321,Z551,Z551⟩,⟨Z1181,Z4080,Z1181,Z1181⟩,Z1855,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3524,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u124 Z1421 124),Z4152,(R u124 Z1421 124),(R u124 Z1421 124)⟩,Z2019,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z866 u2 2),Z3739,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1536,Z2192,Z2792⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u57 Z3111 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1060 6),Z4028,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1760,Z2376⟩,⟨⟨Z575,Z3373,Z575,Z575⟩,⟨(R u57 Z1223 57),Z4097,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1892,(R u57 Z2496 57)⟩,⟨⟨Z735,Z3603,Z735,Z735⟩,Z1466,(R Z2063 u72 72),Z2703⟩,⟨⟨(R Z897 u66 66),Z3780,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1583 u91 91),Z2223,Z2813⟩⟩,⟨⟨⟨Z450,(R u128 Z3198 128),Z450,Z450⟩,⟨(R u70 Z1102 70),Z4046,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1795 u67 67),Z2393⟩,⟨⟨Z616,Z3424,Z616,Z616⟩,⟨Z1286,Z4115,Z1286,Z1286⟩,(R u70 Z1944 70),(R u121 Z2532 121)⟩,⟨⟨Z784,Z3651,Z784,Z784⟩,Z1490,(R u121 Z2102 121),(R Z2750 u125 125)⟩,⟨⟨Z952,Z3817,Z952,Z952⟩,Z1634,Z2254,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2849,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z966,Z3828,Z966,Z966⟩,(R u1 Z1650 1),Z2260⟩,⟨⟨Z459,Z3228,Z459,Z459⟩,⟨(R u7 Z1116 7),Z4051,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,Z2399⟩,⟨⟨(R Z627 u69 69),Z3437,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),Z4121,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),(R Z2562 u58 58)⟩,⟨⟨Z792,Z3658,Z792,Z792⟩,Z1496,Z2112,Z2755⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2885 u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1000 u116 116),Z3873,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1696,Z2306⟩,⟨⟨Z504,(R u128 (R u124 Z3301 124) 128),Z504,Z504⟩,⟨(R u71 Z1153 71),(R (R Z4068 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1834,Z2424⟩,⟨⟨(R u70 Z673 70),Z3501,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1386,Z4139,Z1386,Z1386⟩,(R u71 Z1993 71),Z2600⟩,⟨⟨(R u65 Z837 65),Z3713,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1520,Z2158,Z2778⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u121 Z2942 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,(R (R Z4017 u27 27) u91 91),Z1035,Z1035⟩,Z1736,Z2359⟩,⟨⟨Z558,Z3331,Z558,Z558⟩,⟨Z1194,Z4085,Z1194,Z1194⟩,Z1869,(R u128 Z2469 128)⟩,⟨⟨(R u7 Z706 7),Z3563,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1451,Z4158,Z1451,Z1451⟩,(R Z2033 u8 8),Z2651⟩,⟨⟨Z876,Z3758,Z876,Z876⟩,Z1549,Z2198,Z2802⟩⟩,⟨⟨⟨Z424,(R u57 Z3122 57),Z424,Z424⟩,⟨(R u6 Z1076 6),Z4034,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1773,Z2381⟩,⟨⟨Z580,Z3382,Z580,Z580⟩,⟨(R Z1237 u27 27),Z4103,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1905,(R u57 Z2505 57)⟩,⟨⟨Z751,Z3616,Z751,Z751⟩,(R Z1477 u125 125),(R u57 Z2074 57),Z2722⟩,⟨⟨Z911,Z3787,Z911,Z911⟩,(R Z1609 u64 64),Z2230,Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2855,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z977,Z3832,Z977,Z977⟩,(R u65 Z1670 65),Z2264⟩,⟨⟨(R Z468 u66 66),(R Z3234 u64 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1124 7),Z4055,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1805,Z2408⟩,⟨⟨(R u6 Z635 6),Z3445,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1301,Z4125,Z1301,Z1301⟩,(R u7 Z1965 7),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z806 1),Z3665,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1502,Z2132,Z2759⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2908 u116 116),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3877,Z1004,Z1004⟩,Z1705,Z2313⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R u128 (R u124 Z3308 124) 128),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1163,(R (R Z4072 u27 27) u91 91),Z1163,Z1163⟩,(R Z1846 u116 116),Z2432⟩,⟨⟨(R u70 Z679 70),Z3512,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1412,Z4143,Z1412,Z1412⟩,(R u71 Z2000 71),Z2616⟩,⟨⟨Z849,Z3719,Z849,Z849⟩,Z1528,(R Z2167 u122 122),Z2784⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u57 Z3010 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z4021,Z1043,Z1043⟩,(R Z1744 u66 66),Z2363⟩,⟨⟨Z563,Z3339,Z563,Z563⟩,⟨Z1207,Z4090,Z1207,Z1207⟩,Z1880,(R u128 Z2475 128)⟩,⟨⟨(R u71 Z721 71),Z3569,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1455,Z4164,Z1455,Z1455⟩,Z2042,Z2659⟩,⟨⟨Z884,Z3762,Z884,Z884⟩,Z1563,Z2207,Z2806⟩⟩,⟨⟨⟨Z433,Z3158,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4038,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,Z2385⟩,⟨⟨(R Z601 u5 5),Z3388,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z4107,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1918 6),(R u121 Z2519 121)⟩,⟨⟨(R Z760 u8 8),Z3620,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1481,(R u57 Z2081 57),Z2729⟩,⟨⟨Z928,Z3793,Z928,Z928⟩,(R Z1613 u64 64),Z2238,Z2829⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2862,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z982,Z3839,Z982,Z982⟩,(R u65 Z1679 65),(R u124 Z2269 124)⟩,⟨⟨(R Z473 u66 66),(R u128 Z3245 128),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1130 7),Z4059,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1820,Z2412⟩,⟨⟨(R u6 Z647 6),Z3470,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1309,Z4130,Z1309,Z1309⟩,(R u7 Z1973 7),Z2586⟩,⟨⟨(R u65 Z821 65),Z3689,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,(R (R Z2142 u46 46) u58 58),Z2764⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2922 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3881,Z1013,Z1013⟩,(R Z1716 u2 2),(R Z2323 u125 125)⟩,⟨⟨Z528,Z3318,Z528,Z528⟩,⟨Z1172,Z4077,Z1172,Z1172⟩,(R Z1850 u116 116),Z2444⟩,⟨⟨(R u7 Z691 7),Z3519,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u124 Z1417 124),Z4148,(R u124 Z1417 124),(R u124 Z1417 124)⟩,Z2005,Z2639⟩,⟨⟨Z858,Z3729,Z858,Z858⟩,Z1532,Z2171,Z2788⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1053 u69 69),Z4025,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,Z2368⟩,⟨⟨Z570,Z3353,Z570,Z570⟩,⟨(R Z1214 u72 72),Z4094,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1886,Z2488⟩,⟨⟨(R u71 Z729 71),Z3595,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,(R Z2060 u72 72),(R Z2672 u60 60)⟩,⟨⟨(R Z894 u66 66),Z3775,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1576,(R Z2220 u123 123),Z2810⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3182 u46 46) u64 64),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1097 70),Z4042,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,Z2389⟩,⟨⟨Z610,Z3417,Z610,Z610⟩,⟨Z1274,Z4112,Z1274,Z1274⟩,(R u70 Z1938 70),(R u121 Z2528 121)⟩,⟨⟨Z771,Z3641,Z771,Z771⟩,Z1486,(R u121 Z2096 121),Z2745⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3805,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u128 Z1626 128),Z2251,Z2837⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z2880 u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z991,Z3865,Z991,Z991⟩,(R u65 Z1685 65),(R Z2297 u46 46)⟩,⟨⟨Z487,(R u128 (R u124 Z3291 124) 128),Z487,Z487⟩,⟨(R u71 Z1146 71),(R (R Z4064 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1826,Z2419⟩,⟨⟨(R u70 Z664 70),Z3488,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1319 u122 122),Z4134,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1978 7),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3707,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2150,Z2768⟩⟩,⟨⟨⟨Z368,(R u57 Z2926 57),Z368,Z368⟩,⟨(R Z1025 u5 5),Z3885,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,(R Z2328 u125 125)⟩,⟨⟨Z552,Z3323,Z552,Z552⟩,⟨(R Z1184 u8 8),Z4081,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1857,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3534,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1422 u91 91),Z4153,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2022,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z868 u2 2),Z3752,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1537,Z2193,Z2796⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u57 Z3112 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z4030,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,Z2377⟩,⟨⟨Z576,Z3375,Z576,Z576⟩,⟨(R u57 Z1225 57),Z4098,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1895,(R u57 Z2497 57)⟩,⟨⟨Z739,Z3610,Z739,Z739⟩,Z1468,Z2064,Z2706⟩,⟨⟨Z898,Z3782,Z898,Z898⟩,(R Z1585 u91 91),Z2224,Z2814⟩⟩,⟨⟨⟨Z451,(R u128 Z3199 128),Z451,Z451⟩,⟨(R u70 Z1103 70),Z4047,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1796 u67 67),Z2394⟩,⟨⟨Z618,Z3425,Z618,Z618⟩,⟨(R Z1291 u58 58),Z4116,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),Z2537⟩,⟨⟨(R Z787 u72 72),Z3652,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1491,(R u121 Z2104 121),(R Z2751 u125 125)⟩,⟨⟨Z953,Z3823,Z953,Z953⟩,Z1640,(R u124 Z2255 124),Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z3829,Z973,Z973⟩,(R u1 Z1653 1),(R u124 Z2261 124)⟩,⟨⟨Z460,Z3231,Z460,Z460⟩,⟨(R u7 Z1118 7),Z4052,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1801,Z2401⟩,⟨⟨(R Z628 u69 69),Z3439,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1297,Z4122,Z1297,Z1297⟩,Z1952,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3660,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1497,Z2117,Z2756⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u128 Z2887 128),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1001 u116 116),Z3874,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1699,Z2307⟩,⟨⟨Z507,(R u128 (R u124 Z3302 124) 128),Z507,Z507⟩,⟨(R u71 Z1155 71),(R (R Z4069 u27 27) u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1836,Z2425⟩,⟨⟨(R u70 Z674 70),Z3508,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1387,Z4140,Z1387,Z1387⟩,(R u71 Z1994 71),Z2606⟩,⟨⟨Z840,Z3715,Z840,Z840⟩,Z1523,Z2161,Z2780⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u121 Z2943 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z4018,Z1037,Z1037⟩,(R Z1741 u66 66),Z2360⟩,⟨⟨Z559,Z3333,Z559,Z559⟩,⟨Z1196,Z4086,Z1196,Z1196⟩,(R Z1874 u5 5),(R u128 Z2471 128)⟩,⟨⟨(R u71 Z714 71),Z3564,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1452,Z4160,Z1452,Z1452⟩,(R Z2034 u8 8),Z2653⟩,⟨⟨Z878,Z3759,Z878,Z878⟩,Z1550,Z2201,Z2803⟩⟩,⟨⟨⟨Z425,(R u57 Z3123 57),Z425,Z425⟩,⟨(R u6 Z1077 6),Z4035,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1774,Z2382⟩,⟨⟨Z590,Z3384,Z590,Z590⟩,⟨(R u121 Z1249 121),Z4104,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1909 6),(R u57 Z2506 57)⟩,⟨⟨Z752,Z3617,Z752,Z752⟩,(R Z1478 u125 125),(R u57 Z2076 57),Z2723⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3789,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1610 u64 64),Z2232,Z2821⟩⟩⟩,⟨⟨⟨⟨Z141,Z2856,Z141,Z141⟩,⟨Z978,Z3833,Z978,Z978⟩,(R u65 Z1673 65),(R u124 Z2265 124)⟩,⟨⟨(R Z469 u66 66),(R Z3235 u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1126 7),Z4056,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1811,Z2409⟩,⟨⟨(R u6 Z638 6),Z3446,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1303,Z4126,Z1303,Z1303⟩,(R u7 Z1967 7),Z2573⟩,⟨⟨(R u1 Z809 1),Z3666,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1505,(R (R Z2138 u46 46) u58 58),Z2760⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z2919 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1008,Z3878,Z1008,Z1008⟩,Z1707,Z2315⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u128 (R u124 Z3309 124) 128),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1164,(R (R Z4073 u27 27) u91 91),Z1164,Z1164⟩,Z1847,Z2433⟩,⟨⟨Z682,Z3514,Z682,Z682⟩,⟨(R u124 Z1414 124),Z4145,(R u124 Z1414 124),(R u124 Z1414 124)⟩,(R u71 Z2002 71),Z2617⟩,⟨⟨Z852,Z3721,Z852,Z852⟩,Z1529,(R Z2168 u122 122),Z2785⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z3011 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z4022,Z1045,Z1045⟩,(R Z1745 u66 66),Z2365⟩,⟨⟨Z567,Z3341,Z567,Z567⟩,⟨(R Z1210 u72 72),Z4091,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1881,(R u128 Z2477 128)⟩,⟨⟨(R u71 Z723 71),Z3570,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1456,Z4167,Z1456,Z1456⟩,Z2043,Z2660⟩,⟨⟨Z886,Z3763,Z886,Z886⟩,Z1564,Z2214,Z2807⟩⟩,⟨⟨⟨Z434,(R (R (R Z3179 u46 46) u58 58) u64 64),Z434,Z434⟩,⟨(R u70 Z1091 70),Z4039,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1780,Z2386⟩,⟨⟨(R Z602 u5 5),Z3390,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z4108,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1921 6),(R u121 Z2522 121)⟩,⟨⟨(R Z763 u8 8),Z3632,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1482,(R u57 Z2083 57),Z2730⟩,⟨⟨Z931,Z3799,Z931,Z931⟩,(R u128 Z1617 128),Z2241,Z2833⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2863,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z983,Z3840,Z983,Z983⟩,(R u65 Z1681 65),Z2271⟩,⟨⟨Z474,(R u128 Z3246 128),Z474,Z474⟩,⟨(R u71 Z1139 71),Z4061,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1823,Z2413⟩,⟨⟨(R u6 Z650 6),Z3472,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1312,Z4131,Z1312,Z1312⟩,(R u7 Z1974 7),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3690,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,(R (R Z2143 u46 46) u58 58),Z2765⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z2923 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1015,Z3882,Z1015,Z1015⟩,Z1721,(R Z2325 u125 125)⟩,⟨⟨Z540,Z3319,Z540,Z540⟩,⟨Z1176,Z4078,Z1176,Z1176⟩,(R Z1851 u116 116),(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3521,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u124 Z1419 124),Z4149,(R u124 Z1419 124),(R u124 Z1419 124)⟩,Z2011,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z860,Z3733,Z860,Z860⟩,Z1533,Z2188,Z2790⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z3106 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z4026,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1752,Z2372⟩,⟨⟨Z571,Z3357,Z571,Z571⟩,⟨(R Z1215 u72 72),Z4095,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1889,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z730 71),Z3596,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,(R Z2061 u72 72),(R Z2673 u60 60)⟩,⟨⟨(R Z895 u66 66),Z3776,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1581 u91 91),(R Z2221 u123 123),Z2811⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z3183 u46 46) u58 58),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1099 70),Z4043,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,Z2390⟩,⟨⟨Z612,Z3420,Z612,Z612⟩,⟨Z1275,Z4113,Z1275,Z1275⟩,(R u70 Z1940 70),(R u121 Z2529 121)⟩,⟨⟨Z772,Z3642,Z772,Z772⟩,Z1487,(R u121 Z2098 121),(R Z2747 u125 125)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3806,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u128 Z1628 128),(R u124 Z2252 124),Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z2881 u64 64),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z994,Z3866,Z994,Z994⟩,Z1687,(R Z2299 u46 46)⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u128 (R u124 Z3295 124) 128),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1148 71),(R (R Z4065 u27 27) u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1827,Z2420⟩,⟨⟨(R u70 Z667 70),Z3489,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1320 u122 122),Z4135,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1979,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z832 65),Z3708,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2152,Z2770⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z2927 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3886,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1730,Z2356⟩,⟨⟨Z553,Z3325,Z553,Z553⟩,⟨(R Z1186 u8 8),Z4082,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1858,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3545,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1428,Z4154,Z1428,Z1428⟩,Z2023,(R Z2646 u123 123)⟩,⟨⟨Z872,Z3754,Z872,Z872⟩,Z1538,Z2194,Z2797⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u57 Z3116 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1067 6),Z4031,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1768 u3 3),Z2378⟩,⟨⟨Z577,Z3376,Z577,Z577⟩,⟨(R u57 Z1226 57),Z4100,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),(R u57 Z2499 57)⟩,⟨⟨Z745,Z3613,Z745,Z745⟩,Z1471,(R u57 Z2067 57),Z2712⟩,⟨⟨Z899,Z3783,Z899,Z899⟩,Z1587,Z2225,Z2815⟩⟩,⟨⟨⟨Z453,(R u128 Z3200 128),Z453,Z453⟩,⟨Z1105,(R (R Z4048 u27 27) u91 91),Z1105,Z1105⟩,(R Z1797 u67 67),Z2395⟩,⟨⟨Z619,Z3427,Z619,Z619⟩,⟨(R Z1292 u58 58),Z4117,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2541⟩,⟨⟨(R Z789 u72 72),Z3653,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1492,(R u121 Z2106 121),(R Z2752 u125 125)⟩,⟨⟨Z962,Z3824,Z962,Z962⟩,(R u1 Z1644 1),(R u124 Z2257 124),Z2845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1672642 ok1672642)
