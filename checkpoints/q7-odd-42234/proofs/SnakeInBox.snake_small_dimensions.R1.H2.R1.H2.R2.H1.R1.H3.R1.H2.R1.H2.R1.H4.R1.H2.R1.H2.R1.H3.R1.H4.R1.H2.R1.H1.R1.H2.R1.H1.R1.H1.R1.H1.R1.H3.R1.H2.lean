import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2300978 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (node (lf 65424767508503) (lf 15033171985) (lf 65424767508503) (lf 65424767508503)) (lf 8855446076609906966672) (lf 59930565173291)) (node (node (lf 3422773267) (lf 3457325) (lf 3422773267) (lf 3422773267)) (node (lf 11658900734477227884572) (lf 109963645616186) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 136904298930389) (lf 132507192058031)) (node (node (lf 119857371906203) (lf 3539285) (lf 119857371906203) (lf 119857371906203)) (lf 42336097181763) (lf 139103053766813) (lf 2007253)) (node (node (lf 10847144912193109417990) (lf 3391869) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5167996997) (lf 9445746397716005126304) (lf 141304224719069))) (node (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135252279746710) (lf 100065759117336) (lf 135252279746710) (lf 135252279746710)) (lf 1531274456545771588) (lf 137454793089226)) (node (node (lf 14228357269) (lf 3522871) (lf 14228357269) (lf 14228357269)) (node (lf 11732696719070564040734) (lf 136352864600136) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 51133398212635) (lf 1974385)) (node (node (lf 14832345243) (lf 3440993) (lf 14832345243) (lf 14832345243)) (lf 12027736546106338197510) (lf 69825498701903) (lf 16577781943)) (node (node (lf 4094009387) (lf 10200743941) (lf 4094009387) (lf 4094009387)) (lf 14832738501) (lf 134156258181316) (lf 1720444884563640382))) (node (node (node (lf 13691486352) (lf 3326231) (lf 13691486352) (lf 13691486352)) (node (lf 16711622839) (lf 14227767336) (lf 16711622839) (lf 16711622839)) (lf 9003002018649834406036) (lf 16980484331)) (node (node (lf 18143619768329) (lf 3424579) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551833759) (lf 138553095848026) (lf 140200551833759) (lf 140200551833759)) (lf 8191345281055680184474) (lf 132507192074449)) (node (node (lf 4228112407) (lf 3391851) (lf 4228112407) (lf 4228112407)) (lf 12101532530700077006856) (lf 17114587355) (lf 141303956185273)) (node (node (lf 7449600047) (lf 1187847) (lf 7449600047) (lf 7449600047)) (lf 14027448523) (lf 135255904026855) (lf 9445881521099197104318))) (node (node (node (lf 113261375897744) (lf 3277089) (lf 113261375897744) (lf 113261375897744)) (node (lf 11584834533905444192282) (lf 15704342580) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 999917878626533526) (lf 69826572574799)) (node (node (lf 7969822186296669536392) (lf 3162443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1153025970829459632) (lf 139653681234026) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 68725987057749) (lf 811091)) (node (node (lf 53328528777241) (lf 3391859) (lf 53328528777241) (lf 53328528777241)) (lf 1663051) (lf 1585320401457250336) (lf 16846250203)) (node (node (lf 3959857203) (lf 10200743953) (lf 3959857203) (lf 3959857203)) (lf 62128917192783) (lf 16175145191) (lf 141304224686305)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 34638307581975) (lf 15704342545) (lf 34638307581975) (lf 34638307581975)) (lf 5704933395) (lf 58830516477995)) (node (node (lf 29138736029715) (lf 3309873) (lf 29138736029715) (lf 29138736029715)) (node (lf 16980091037) (lf 126456320278586) (lf 16980091037) (lf 16980091037)) (lf 136903762026649) (lf 131407411994831)) (node (node (lf 4093878299) (lf 3490139) (lf 4093878299) (lf 4093878299)) (lf 11953832472922519257092) (lf 139103322218701) (lf 8121147447)) (node (node (lf 31338833174537) (lf 3506557) (lf 31338833174537) (lf 31338833174537)) (lf 6241787981) (lf 6913024067) (lf 139104127525053))) (node (node (node (lf 237585) (lf 3293455) (lf 237585) (lf 237585)) (node (lf 31339772813353) (lf 119856968712216) (lf 31339772813353) (lf 31339772813353)) (lf 1531274456545656852) (lf 62129722712141)) (node (node (lf 30238650343447) (lf 3391803) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 123159530176596) (lf 17114325179) (lf 17114325179)) (lf 12765570287955625000986) (lf 62129856913457)) (node (node (lf 12684861589) (lf 3162467) (lf 12684861589) (lf 12684861589)) (lf 15503843527) (lf 12913153249393756454942) (lf 1693419988264484920)) (node (node (lf 7315365933) (lf 12482723845) (lf 7315365933) (lf 7315365933)) (lf 1695823) (lf 65427989127207) (lf 14093884494345342271550))) (node (node (node (lf 253959) (lf 3473689) (lf 253959) (lf 253959)) (node (lf 1531963) (lf 15704342568) (lf 1531963) (lf 1531963)) (lf 14967054547) (lf 16175177933)) (node (node (lf 10330320810210796666888) (lf 3342661) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12819308705) (lf 131956428636256) (lf 12819308705) (lf 12819308705)) (lf 9224371956382669815962) (lf 141303419314385)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (lf 128107132035271) (lf 17114587343) (lf 9445854497302812360888)) (node (node (lf 130854635831471) (lf 12214255623) (lf 130854635831471) (lf 130854635831471)) (lf 13893198023) (lf 135255904018630) (lf 141304359002353))) (node (node (node (lf 401425) (lf 3375401) (lf 401425) (lf 401425)) (node (lf 1126004373065261210) (lf 17046683700) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1108007568218308758) (lf 61030076833839)) (node (node (lf 50029859676187) (lf 3342667) (lf 50029859676187) (lf 50029859676187)) (node (lf 1153024871049330848) (lf 138555109113976) (lf 1153024871049330848) (lf 1153024871049330848)) (lf 68725718556749) (lf 2023669)) (node (node (lf 15100813471) (lf 3539315) (lf 15100813471) (lf 15100813471)) (lf 58829979607107) (lf 141302345490653) (lf 2072701)) (node (node (lf 3959840787) (lf 426001) (lf 3959840787) (lf 3959840787)) (lf 62128917192777) (lf 132506789404873) (lf 17249018097)))) (node (node (node (node (lf 565253) (lf 3178761) (lf 565253) (lf 565253)) (node (lf 93696104730989123407855638) (lf 16643981329) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1745107) (lf 13355929156955920744490)) (node (node (lf 29139004497941) (lf 3473717) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576148511) (lf 138550948364346) (lf 34638576148511) (lf 34638576148511)) (lf 136903761928345) (lf 140203773452495)) (node (node (lf 6241394717) (lf 3162463) (lf 6241394717) (lf 6241394717)) (lf 14295834821) (lf 8265136760400524181660) (lf 17114800375)) (node (node (lf 89464347826477860678582280) (lf 3408255) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7315628109) (lf 15906709701) (lf 9445872513899808129212))) (node (node (node (lf 368645) (lf 3522835) (lf 368645) (lf 368645)) (node (lf 66524279136297) (lf 131951596797976) (lf 66524279136297) (lf 66524279136297)) (lf 117112149942421) (lf 68727060930637)) (node (node (lf 100615985504407) (lf 3277117) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325167) (lf 136353669906516) (lf 17114325167) (lf 17114325167)) (lf 122610379350219) (lf 111225344864161882050265136)) (node (node (lf 1302559) (lf 3342691) (lf 1302559) (lf 1302559)) (lf 44535120453641) (lf 140202833862875) (lf 141303956300009)) (node (node (lf 3288719399) (lf 15033171973) (lf 3288719399) (lf 3288719399)) (lf 7449747535) (lf 108203214782563847118798886) (lf 141304358887647))) (node (node (node (lf 647215) (lf 3195163) (lf 647215) (lf 647215)) (node (lf 33539064422427) (lf 17046683688) (lf 33539064422427) (lf 33539064422427)) (lf 14967054487) (lf 1957999)) (node (node (lf 10330428900450345582600) (lf 3260743) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 17248542881) (lf 128658296356966) (lf 17248542881) (lf 17248542881)) (lf 68725987057755) (lf 9445818464107210014896)) (node (node (lf 12819095707) (lf 3342703) (lf 12819095707) (lf 12819095707)) (lf 128106595131529) (lf 53332690051153) (lf 9445854496202495295672)) (node (node (lf 62125695688745) (lf 14630469639) (lf 62125695688745) (lf 62125695688745)) (lf 16040714439) (lf 62129454243881) (lf 141304358969569))) (node (node (node (lf 1450129) (lf 3506473) (lf 1450129) (lf 1450129)) (node (lf 33539064504365) (lf 119858981978166) (lf 33539064504365) (lf 33539064504365)) (lf 14564368537) (lf 69826438291503)) (node (node (lf 50031738707987) (lf 3211601) (lf 50031738707987) (lf 50031738707987)) (lf 6644342851) (lf 123709890978005) (lf 2023635)) (node (node (lf 15100813465) (lf 3424633) (lf 15100813465) (lf 15100813465)) (lf 129206509478091) (lf 123710025113761) (lf 208915598639164)) (node (node (lf 11363464596172608782356) (lf 12482723857) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 123709085573321) (lf 16712016073) (lf 3162371)))) (node (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 105015777091735) (lf 17046683665) (lf 105015777091735) (lf 105015777091735)) (lf 51132995625029) (lf 1126030764565946570)) (node (node (lf 83417800140907063963435012) (lf 3408183) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216672815) (lf 123158724870216) (lf 69823216672815) (lf 69823216672815)) (lf 52233044189259) (lf 8855513644349823500462)) (node (node (lf 85837127663781805736280084) (lf 3318163) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 43435608825923) (lf 1826911) (lf 17114783975)) (node (node (lf 58827831894059) (lf 3539327) (lf 58827831894059) (lf 58827831894059)) (lf 15906480331) (lf 1908933) (lf 69826975227999))) (node (node (node (lf 9887797121271134814212) (lf 3162391) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 66524279119897) (lf 426024) (lf 66524279119897) (lf 66524279119897)) (lf 121510330671253) (lf 13429788193594314162220)) (node (node (lf 100066162573463) (lf 3277119) (lf 100066162573463) (lf 100066162573463)) (node (lf 140200551866551) (lf 126458467762266) (lf 140200551866551) (lf 140200551866551)) (lf 122610245066955) (lf 141303419363565)) (node (node (lf 6375612447) (lf 3457383) (lf 6375612447) (lf 6375612447)) (lf 12101424440460528091144) (lf 15101321375) (lf 141303956283609)) (node (node (lf 4228243499) (lf 16643981317) (lf 4228243499) (lf 4228243499)) (lf 6375989319) (lf 108203214782563297027211302) (lf 140204578693311))) (node (node (node (lf 1695889) (lf 3440927) (lf 1695889) (lf 1695889)) (node (lf 11584834534455804051498) (lf 14227767348) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14161600663) (lf 62129856929839)) (node (node (lf 119309428007061) (lf 3424585) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685025441) (lf 139653412798566) (lf 12685025441) (lf 12685025441)) (lf 51133398294557) (lf 9445818463007429755056)) (node (node (lf 14966841503) (lf 3457393) (lf 14966841503) (lf 14966841503)) (lf 8560226109437932765320) (lf 1585320401457348688) (lf 16980598971)) (node (node (lf 11216124826914660876304) (lf 16107044871) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 53331750412365) (lf 66528037642313) (lf 17249067233))) (node (node (node (lf 3422724115) (lf 3244331) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860061) (lf 131953610063926) (lf 68723570860061) (lf 68723570860061)) (lf 16711885001) (lf 132507192090831)) (node (node (lf 120407194837147) (lf 3391829) (lf 120407194837147) (lf 120407194837147)) (lf 5570650179) (lf 121510733455565) (lf 2040053)) (node (node (lf 56628540153895) (lf 3539321) (lf 56628540153895) (lf 56628540153895)) (lf 128656686547147) (lf 123709890896033) (lf 141304224768221)) (node (node (lf 1499191) (lf 14227767313) (lf 1499191) (lf 1499191)) (lf 132506252353741) (lf 61030211084387) (lf 3227907))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 34638307680295) (lf 15033573472) (lf 34638307680295) (lf 34638307680295)) (lf 1728595) (lf 59930564976683)) (node (node (lf 5570256915) (lf 3522861) (lf 5570256915) (lf 5570256915)) (node (lf 12685107357) (lf 116560715481146) (lf 12685107357) (lf 12685107357)) (lf 123709622493337) (lf 140203907735759)) (node (node (lf 1286173) (lf 3359067) (lf 1286173) (lf 1286173)) (lf 46734143692867) (lf 123709890928845) (lf 2023543)) (node (node (lf 31339370061863) (lf 3416479) (lf 31339370061863) (lf 31339370061863)) (lf 6241755211) (lf 9445746397715736690848) (lf 141304224653533))) (node (node (node (lf 79791760605864921497911300) (lf 3211535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1107989974287310998) (lf 102264782405656) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 1531274456545771540) (lf 137454927306954)) (node (node (lf 1237015) (lf 3178809) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 138551887888456) (lf 12819325111) (lf 12819325111)) (lf 52232909905995) (lf 62129856946281)) (node (node (lf 10805813397) (lf 3473761) (lf 10805813397) (lf 10805813397)) (lf 13893181639) (lf 69825498701855) (lf 2023607)) (node (node (lf 7315234859) (lf 327685) (lf 7315234859) (lf 7315234859)) (lf 15906480325) (lf 1892455) (lf 1720444884563509310))) (node (node (node (lf 253969) (lf 3375385) (lf 253969) (lf 253969)) (node (lf 136901614297241) (lf 14630469672) (lf 136901614297241) (lf 136901614297241)) (lf 9002984002601856041108) (lf 15906726093)) (node (node (lf 31338296188951) (lf 3178821) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819341489) (lf 139652607492186) (lf 12819341489) (lf 12819341489)) (lf 9224371956933029675162) (lf 141303419363505)) (node (node (lf 6375596055) (lf 3441003) (lf 6375596055) (lf 6375596055)) (lf 114912455614661) (lf 14967070879) (lf 141303956054201)) (node (node (lf 12819243183) (lf 10200743943) (lf 12819243183) (lf 12819243183)) (lf 14027448519) (lf 130857454854342) (lf 9445881518900173848766))) (node (node (node (lf 1187857) (lf 3227943) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 16107044916) (lf 104466222637210) (lf 104466222637210)) (lf 1108007568621060246) (lf 69826572574767)) (node (node (lf 7969822190145161576584) (lf 3195211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1153025970829459616) (lf 136355548954736) (lf 1153025970829459616) (lf 1153025970829459616)) (lf 53332555767837) (lf 811059)) (node (node (lf 10625473221738958618640) (lf 3424627) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 58829174317131) (lf 1585320401323032608) (lf 16846250171)) (node (node (lf 3557187603) (lf 10201735192) (lf 3557187603) (lf 3557187603)) (lf 53331750395977) (lf 16712016103) (lf 17249050865)))) (node (node (node (node (lf 1161964988953313284) (lf 3514795) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 65425170161687) (lf 15704662122) (lf 65425170161687) (lf 65425170161687)) (lf 6107586627) (lf 13355938164705535475786)) (node (node (lf 46730922074131) (lf 3375413) (lf 46730922074131) (lf 46730922074131)) (node (lf 138551150198940) (lf 128655343566906) (lf 138551150198940) (lf 138551150198940)) (lf 136904298930377) (lf 131407411994799)) (node (node (lf 6241361947) (lf 3178845) (lf 6241361947) (lf 6241361947)) (lf 11953868503918561476612) (lf 139103322218653) (lf 8523800679)) (node (node (lf 10920724719606218145800) (lf 3539325) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 7315529805) (lf 7181459523) (lf 9445872513900345131228))) (node (node (node (lf 368657) (lf 3326223) (lf 368657) (lf 368657)) (node (lf 31339772813337) (lf 123155503644696) (lf 31339772813337) (lf 31339772813337)) (lf 121510599237843) (lf 62129722712109)) (node (node (lf 30238650327059) (lf 3440955) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819292335) (lf 126458065109076) (lf 12819292335) (lf 12819292335)) (lf 12765570287955624935450) (lf 62129722695761)) (node (node (lf 14832345237) (lf 3195235) (lf 14832345237) (lf 14832345237)) (lf 126457663258823) (lf 12913288357382577569822) (lf 206716307161144)) (node (node (lf 11068532865974057410602) (lf 13422362629) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 5436465227) (lf 61029808365607) (lf 141304358985967))) (node (node (node (lf 647175) (lf 3490073) (lf 647175) (lf 647175)) (node (lf 34638710399019) (lf 16107044904) (lf 34638710399019) (lf 34638710399019)) (lf 14564352199) (lf 139104396091597)) (node (node (lf 10330428900450345598996) (lf 3162439) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17248542905) (lf 136354475212896) (lf 17248542905) (lf 17248542905)) (lf 1810525) (lf 141303419314353)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (lf 114912455614601) (lf 17114587295) (lf 9445854497302812229816)) (node (node (lf 1450033) (lf 12482723847) (lf 1450033) (lf 1450033)) (lf 14966972619) (lf 1908841) (lf 141304359002337))) (node (node (node (lf 663569) (lf 3408169) (lf 663569) (lf 663569)) (node (lf 137451571470490) (lf 102266795671606) (lf 137451571470490) (lf 137451571470490)) (lf 15101272277) (lf 69826438324303)) (node (node (lf 50029725442067) (lf 3359055) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 139654620758136) (lf 4765294659) (lf 4765294659)) (lf 68725718556701) (lf 2056437)) (node (node (lf 10805813401) (lf 3252619) (lf 10805813401) (lf 10805813401)) (lf 12175256455500821782594) (lf 123710025212065) (lf 68726792364093)) (node (node (lf 33538661834773) (lf 1187892) (lf 33538661834773) (lf 33538661834773)) (lf 101553310987325458780586000) (lf 136904835915977) (lf 17249018081)))) (node (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 93696104703966975552176150) (lf 16644186232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14698586323) (lf 13355938164155175485482)) (node (node (lf 46731190542357) (lf 3506485) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216705591) (lf 139650460008506) (lf 69823216705591) (lf 69823216705591)) (lf 9150593986187708924056) (lf 140203773452463)) (node (node (lf 4093878293) (lf 3211615) (lf 4093878293) (lf 4093878293)) (lf 14295867589) (lf 9298167940976811278492) (lf 16712130791)) (node (node (lf 10920940896786848227336) (lf 3441023) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 14027432139) (lf 1941737) (lf 9335178535360133824700))) (node (node (node (lf 368669) (lf 3195157) (lf 368669) (lf 368669)) (node (lf 66524279136281) (lf 136349643374616) (lf 66524279136281) (lf 66524279136281)) (lf 121510599237829) (lf 68727060930605)) (node (node (lf 10671562903) (lf 3162431) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 138552693194836) (lf 17114325151) (lf 17114325151)) (lf 138003676373211) (lf 13577312605488510795824)) (node (node (lf 2214846491) (lf 3359079) (lf 2214846491) (lf 2214846491)) (lf 57729796874309) (lf 123710025195679) (lf 141303956299993)) (node (node (lf 4228259887) (lf 15435874309) (lf 4228259887) (lf 4228259887)) (lf 5302214727) (lf 108202919607636519910162470) (lf 141304358887615))) (node (node (node (lf 9961593105864873607174) (lf 3244315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 34638576115739) (lf 12214255668) (lf 34638576115739) (lf 34638576115739)) (lf 14564253847) (lf 62129856929895)) (node (node (lf 101715094462613) (lf 3342663) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685090993) (lf 131956831289446) (lf 12685090993) (lf 12685090993)) (lf 53332555816989) (lf 8892402629997261095088)) (node (node (lf 14966579355) (lf 3375473) (lf 14966579355) (lf 14966579355)) (lf 128107668971721) (lf 53332690051105) (lf 17114833147)) (node (node (lf 62125695672361) (lf 15033171975) (lf 62125695672361) (lf 62125695672361)) (lf 16040845519) (lf 66527500755017) (lf 17249067257))) (node (node (node (lf 1712273) (lf 3522857) (lf 1712273) (lf 1712273)) (node (lf 33539064504349) (lf 123157516910646) (lf 33539064504349) (lf 33539064504349)) (lf 15101272265) (lf 110620845065368920025317422)) (node (node (lf 10404224882845128286226) (lf 3342673) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 5033746499) (lf 123709890977997) (lf 2056403)) (node (node (lf 8264866511433774596240) (lf 3449251) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 129207314784459) (lf 141302345490593) (lf 1711436585126035516)) (node (node (lf 1387139475112869908) (lf 12483436602) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 132506252353743) (lf 136905372803273) (lf 3187075)))) (node (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 104465954168982) (lf 17046839422) (lf 104465954168982) (lf 104465954168982)) (lf 51132995624981) (lf 137454927315179)) (node (node (lf 83418980732527781374738436) (lf 3424567) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216672799) (lf 126457259802696) (lf 69823216672799) (lf 69823216672799)) (lf 52233044189211) (lf 9372026984762365821102)) (node (node (lf 10805813403) (lf 3342687) (lf 10805813403) (lf 10805813403)) (lf 56629748359235) (lf 53332690034767) (lf 2089207)) (node (node (lf 1342104577880981547) (lf 57349) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14027432133) (lf 2007277) (lf 69826975096895))) (node (node (node (lf 1286289) (lf 3211543) (lf 1286289) (lf 1286289)) (node (lf 66524279021593) (lf 12214255656) (lf 66524279021593) (lf 66524279021593)) (lf 134704470204565) (lf 16175177963)) (node (node (lf 1253401) (lf 3309887) (lf 1253401) (lf 1253401)) (node (lf 140200551866543) (lf 128657491050586) (lf 140200551866543) (lf 140200551866543)) (lf 122610245001371) (lf 132507192107217)) (node (node (lf 2080595991) (lf 3506535) (lf 2080595991) (lf 2080595991)) (lf 99135754491495030974873608) (lf 140202833862863) (lf 136905641238745)) (node (node (lf 7449468971) (lf 16912449541) (lf 7449468971) (lf 7449468971)) (lf 7449731143) (lf 135805726957799) (lf 9445881521099734106334))) (node (node (node (lf 1433759) (lf 3178785) (lf 1433759) (lf 1433759)) (node (lf 11584834534455804051482) (lf 14630469684) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14966907031) (lf 69826572574823)) (node (node (lf 6789122479188201341064) (lf 3457353) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17248526513) (lf 131957099724906) (lf 17248526513) (lf 17248526513)) (lf 68725718605901) (lf 974947)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8560262138234951729288) (lf 12986944728738600452128) (lf 17114816747)) (node (node (lf 16174686383) (lf 16643981319) (lf 16174686383) (lf 16174686383)) (lf 62127843434573) (lf 66528037642281) (lf 141304224751857))) (node (node (node (lf 5570207763) (lf 3260715) (lf 5570207763) (lf 5570207763)) (node (lf 68723570810925) (lf 136351656640566) (lf 68723570810925) (lf 68723570810925)) (lf 14564270233) (lf 132507192090799)) (node (node (lf 120409073885339) (lf 3424597) (lf 120409073885339) (lf 120409073885339)) (lf 6644392003) (lf 139103053766869) (lf 16712114389)) (node (node (lf 56628540203047) (lf 3187075) (lf 56628540203047) (lf 56628540203047)) (lf 128657491869899) (lf 9445746397716005191888) (lf 139105067180253)) (node (node (lf 34638441930791) (lf 14228267092) (lf 34638441930791) (lf 34638441930791)) (lf 132506252353737) (lf 61030211084363) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 34638307680279) (lf 15435874321) (lf 34638307680279) (lf 34638307680279)) (lf 6107603027) (lf 61030076801099)) (node (node (lf 82814444134824463330082835) (lf 3178801) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16980091067) (lf 119859250413626) (lf 16980091067) (lf 16980091067)) (lf 136903762026697) (lf 140203907735727)) (node (node (lf 2214830107) (lf 3391835) (lf 2214830107) (lf 2214830107)) (lf 46734412128323) (lf 139103322218709) (lf 8523817079)) (node (node (lf 26940786663433) (lf 3441021) (lf 26940786663433) (lf 26940786663433)) (lf 7315497035) (lf 9445746396616225063072) (lf 141304224653501))) (node (node (node (lf 10201727113) (lf 3244303) (lf 10201727113) (lf 10201727113)) (node (lf 135252682399894) (lf 109961363914776) (lf 135252682399894) (lf 135252682399894)) (lf 1531270608053633044) (lf 1941613)) (node (node (lf 17044108140563) (lf 3211577) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819325103) (lf 139651399532616) (lf 12819325103) (lf 12819325103)) (lf 52232909840411) (lf 62129856946257)) (node (node (lf 12684894365) (lf 3490145) (lf 12684894365) (lf 12684894365)) (lf 127007486189767) (lf 69825364451407) (lf 2039929)) (node (node (lf 4094042157) (lf 425989) (lf 4094042157) (lf 4094042157)) (lf 15906611405) (lf 61029942616163) (lf 1720444884026638398))) (node (node (node (lf 385041) (lf 3408153) (lf 385041) (lf 385041)) (node (lf 16711622809) (lf 15033172008) (lf 16711622809) (lf 16711622809)) (lf 9003002017000365523092) (lf 139104127639757)) (node (node (lf 18143619751945) (lf 3195205) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819341473) (lf 126458870415456) (lf 12819341473) (lf 12819341473)) (lf 9224371956933029609626) (lf 132507191877809)) (node (node (lf 6375858207) (lf 3457387) (lf 6375858207) (lf 6375858207)) (lf 128106595147973) (lf 140202699612367) (lf 136904835801273)) (node (node (lf 16040468655) (lf 327687) (lf 16040468655) (lf 16040468655)) (lf 14966989007) (lf 135255501365446) (lf 9408965512754617893054))) (node (node (node (lf 139273) (lf 3260711) (lf 139273) (lf 139273)) (node (lf 137451705696443) (lf 16643981364) (lf 137451705696443) (lf 137451705696443)) (lf 1108004269683425430) (lf 69826438324327)) (node (node (lf 7969822190145161560200) (lf 3244363) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1153025970829394080) (lf 138554572243056) (lf 1153025970829394080) (lf 1153025970829394080)) (lf 68725987057741) (lf 679987)) (node (node (lf 10625756950164884652048) (lf 3473779) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 58829979623499) (lf 123710025212121) (lf 16846119099)) (node (node (lf 3959873587) (lf 327697) (lf 3959873587) (lf 3959873587)) (lf 62127843418185) (lf 15638257865) (lf 17249050849)))) (node (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 65424633159703) (lf 16107044881) (lf 65424633159703) (lf 65424633159703)) (lf 6107586579) (lf 13355938164705535475754)) (node (node (lf 29139004465171) (lf 3391797) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564735) (lf 131953878499386) (lf 1564735) (lf 1564735)) (lf 123709622395033) (lf 140203773485263)) (node (node (lf 2214830101) (lf 3277149) (lf 2214830101) (lf 2214830101)) (lf 117111747322053) (lf 139103053717709) (lf 8523800631)) (node (node (lf 10920940896786848227366) (lf 3359103) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 6241755205) (lf 1594332549051342914) (lf 9445872513900345131196))) (node (node (node (lf 630801) (lf 3358995) (lf 630801) (lf 630801)) (node (lf 66524279136309) (lf 126454038577176) (lf 66524279136309) (lf 66524279136309)) (lf 119311307530437) (lf 68726792478797)) (node (node (lf 10256524826167014998022) (lf 3506491) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819292319) (lf 128657088397396) (lf 12819292319) (lf 12819292319)) (lf 12765561280206010400794) (lf 13577312605488510992464)) (node (node (lf 14832607389) (lf 3260771) (lf 14832607389) (lf 14832607389)) (lf 1646665) (lf 15101321435) (lf 1693419988264484920)) (node (node (lf 1433647) (lf 14227767301) (lf 1433647) (lf 1433647)) (lf 5436465223) (lf 56631493189671) (lf 141304358985951))) (node (node (node (lf 385055) (lf 3522841) (lf 385055) (lf 385055)) (node (lf 34638710399003) (lf 16643981352) (lf 34638710399003) (lf 34638710399003)) (lf 14564352151) (lf 16980484301)) (node (node (lf 10330428896601853558792) (lf 3211591) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819243169) (lf 138553498501216) (lf 12819243169) (lf 12819243169)) (lf 53332555817045) (lf 132506789224625)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (lf 128107668906183) (lf 9371954918371161129118) (lf 9187586568371679461560)) (node (node (lf 26941189365801) (lf 13422362631) (lf 26941189365801) (lf 26941189365801)) (lf 16040714443) (lf 66528037642343) (lf 17249067261))) (node (node (node (lf 1187977) (lf 3424553) (lf 1187977) (lf 1187977)) (node (lf 137451705688218) (lf 109963377180726) (lf 137451705688218) (lf 137451705688218)) (lf 14564368585) (lf 69826438324271)) (node (node (lf 50031738724379) (lf 3457359) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 139654889193596) (lf 5033730115) (lf 5033730115)) (lf 105180088500219139439820828) (lf 2007251)) (node (node (lf 123705863938201) (lf 3375481) (lf 123705863938201) (lf 123705863938201)) (lf 12175328513094859710530) (lf 141302345490649) (lf 208915598770268)) (node (node (lf 11363464596172608782356) (lf 12214255633) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 101553901350691461298487312) (lf 16712081641) (lf 17248952545)))) (node (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 93696104730989123407757334) (lf 16912449553) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1794259) (lf 138004750246123)) (node (node (lf 46732801155093) (lf 3522869) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705583) (lf 116561655005256) (lf 69823216705583) (lf 69823216705583)) (lf 1794139) (lf 9372026984762366017742)) (node (node (lf 6241361941) (lf 3277151) (lf 6241361941) (lf 6241361941)) (lf 116561924391109) (lf 9298154428528259072156) (lf 2040055)) (node (node (lf 58827026571307) (lf 3473791) (lf 58827026571307) (lf 58827026571307)) (lf 13758980293) (lf 16443580613) (lf 9445872510601273245884))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (node (lf 31339638497305) (lf 138548666662936) (lf 31339638497305) (lf 31339638497305)) (lf 134705007239381) (lf 13429734148749316948012)) (node (node (lf 12282175639) (lf 3211583) (lf 12282175639) (lf 12282175639)) (node (lf 105015911309487) (lf 139652204838996) (lf 105015911309487) (lf 105015911309487)) (lf 122610379350171) (lf 13577312605488242360368)) (node (node (lf 2214846487) (lf 3408231) (lf 2214846487) (lf 2214846487)) (lf 44535120437257) (lf 15101321423) (lf 141303956299961)) (node (node (lf 7449485359) (lf 15704342533) (lf 7449485359) (lf 7449485359)) (lf 6375989323) (lf 108203214755541699262988326) (lf 141304358756543))) (node (node (node (lf 1302673) (lf 3277083) (lf 1302673) (lf 1302673)) (node (lf 34638576050203) (lf 12482723892) (lf 34638576050203) (lf 34638576050203)) (lf 16577667223) (lf 69826572574827)) (node (node (lf 101715631349909) (lf 3375433) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685090977) (lf 136354877866086) (lf 12685090977) (lf 12685090977)) (lf 51133398294605) (lf 9445818464107209818288)) (node (node (lf 12819095703) (lf 3408241) (lf 12819095703) (lf 12819095703)) (lf 8560262142083443769540) (lf 53332689952801) (lf 16980599019)) (node (node (lf 11215841098488869093392) (lf 15435874311) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8781650092566125297862) (lf 66527500754985) (lf 141304358904033))) (node (node (node (lf 1543675923) (lf 3162411) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860085) (lf 126456051843126) (lf 68723570860085) (lf 68723570860085)) (lf 16711950553) (lf 132507192090855)) (node (node (lf 10404368998033204142098) (lf 3227987) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 5570617411) (lf 139103322218715) (lf 137455464251602)) (node (node (lf 30239724216359) (lf 3473785) (lf 30239724216359) (lf 30239724216359)) (lf 129207314800843) (lf 141302345474265) (lf 1711436585126035516)) (node (node (lf 1387141674136125460) (lf 13422362641) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 123709085556937) (lf 1117024664621465800) (lf 3195139)))) (node (node (node (node (lf 40134926082057) (lf 3293453) (lf 40134926082057) (lf 40134926082057)) (node (lf 135252682408119) (lf 10200875032) (lf 135252682408119) (lf 135252682408119)) (lf 46734814781461) (lf 130857723322570)) (node (node (lf 117108525703317) (lf 3473719) (lf 117108525703317) (lf 117108525703317)) (node (lf 11732412989545260630046) (lf 128656283091016) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 51133398278219) (lf 9372026984762097385646)) (node (node (lf 10537361557) (lf 3375457) (lf 10537361557) (lf 10537361557)) (lf 56630151028807) (lf 69825498701915) (lf 17114783927)) (node (node (lf 1342130966160048171) (lf 139269) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 14832771277) (lf 1941701) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3227927) (lf 1679505) (lf 1679505)) (node (lf 11511308765289750265880) (lf 12482723880) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 9003002018649834406084) (lf 139104396091627)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866527) (lf 131956025983066) (lf 140200551866527) (lf 140200551866527)) (lf 120410684874907) (lf 132507192107185)) (node (node (lf 4228112411) (lf 3539303) (lf 4228112411) (lf 4228112411)) (lf 12101532526851584983048) (lf 140202833862815) (lf 136905641107641)) (node (node (lf 4228243495) (lf 17046683653) (lf 4228243495) (lf 4228243495)) (lf 7449862223) (lf 131407277777095) (lf 9445881521099734106302))) (node (node (node (lf 1695903) (lf 3211553) (lf 1695903) (lf 1695903)) (node (lf 11584834534455803985946) (lf 15033172020) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 16577519767) (lf 62129856897103)) (node (node (lf 7969714099905612644488) (lf 3490121) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17248526497) (lf 136355146301546) (lf 17248526497) (lf 17248526497)) (lf 68725718605853) (lf 974931)) (node (node (lf 1318945) (lf 3506545) (lf 1318945) (lf 1318945)) (lf 8560262142083443769480) (lf 1585320401457348640) (lf 17114816731)) (node (node (lf 131953275027600) (lf 16912449543) (lf 131953275027600) (lf 131953275027600)) (lf 53331750412361) (lf 62129453998121) (lf 141304224751841))) (node (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (node (lf 68723570810909) (lf 138550679928886) (lf 68723570810909) (lf 68723570810909)) (lf 16711884953) (lf 140203907735783)) (node (node (lf 120409073901723) (lf 3473749) (lf 120409073901723) (lf 120409073901723)) (lf 97322144410151951708749891) (lf 121510733455517) (lf 2072821)) (node (node (lf 10846928735012546469894) (lf 3219847) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1679437) (lf 8302034753247350751392) (lf 139105067180221)) (node (node (lf 34638441930775) (lf 14630469649) (lf 34638441930775) (lf 34638441930775)) (lf 8265082710607389065360) (lf 61030211084331) (lf 3260675))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (node (lf 30239992635415) (lf 15436226662) (lf 30239992635415) (lf 30239992635415)) (lf 5704933443) (lf 61030076801067)) (node (node (lf 1220629) (lf 3211569) (lf 1220629) (lf 1220629)) (node (lf 139100906021021) (lf 123157785346106) (lf 139100906021021) (lf 139100906021021)) (lf 119311307448473) (lf 140203773485287)) (node (node (lf 1946378261) (lf 3440987) (lf 1946378261) (lf 1946378261)) (lf 46734412161093) (lf 123709890928797) (lf 8121147495)) (node (node (lf 57727649128487) (lf 3473789) (lf 57727649128487) (lf 57727649128487)) (lf 5436448837) (lf 7181492323) (lf 141304224522429))) (node (node (node (lf 13422952585) (lf 3260687) (lf 13422952585) (lf 13422952585)) (node (lf 1515577) (lf 116558433779736) (lf 1515577) (lf 1515577)) (lf 12544200348022960848916) (lf 68727060930667)) (node (node (lf 30238247673875) (lf 3359035) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819325087) (lf 119860995244116) (lf 12819325087) (lf 12819325087)) (lf 12765570287955625001034) (lf 62129856946225)) (node (node (lf 14832378013) (lf 3514795) (lf 14832378013) (lf 14832378013)) (lf 15503794375) (lf 69825364451359) (lf 206716307161192)) (node (node (lf 7315267629) (lf 12214255621) (lf 7315267629) (lf 7315267629)) (lf 8707854109071898132676) (lf 61029942616103) (lf 14093884494345342271550))) (node (node (node (lf 647185) (lf 3424537) (lf 647185) (lf 647185)) (node (lf 136351858475160) (lf 15435874344) (lf 136351858475160) (lf 136351858475160)) (lf 9003002018649834291348) (lf 16980517101)) (node (node (lf 31338296188937) (lf 3227973) (lf 31338296188937) (lf 31338296188937)) (node (lf 17248542909) (lf 128657893703776) (lf 17248542909) (lf 17248542909)) (lf 9224362949183415074970) (lf 132507057660081)) (node (node (lf 86441664369572614550798358) (lf 3178861) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 119311039013063) (lf 140202699612319) (lf 9445854497302812360920)) (node (node (lf 16040583343) (lf 425991) (lf 16040583343) (lf 16040583343)) (lf 16040730831) (lf 1108016365787996358) (lf 141304359002361))) (node (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (node (lf 1126004373065261210) (lf 16912449588) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1108007568620961942) (lf 61030076833871)) (node (node (lf 1269787) (lf 3260747) (lf 1269787) (lf 1269787)) (node (lf 1153025970560958624) (lf 139654083887216) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 68725987057693) (lf 1666396739890462770)) (node (node (lf 10805829785) (lf 3506547) (lf 10805829785) (lf 10805829785)) (lf 58829979639883) (lf 123710025212113) (lf 9372081034554964132026)) (node (node (lf 3691405331) (lf 1187880) (lf 3691405331) (lf 3691405331)) (lf 62128917192781) (lf 136905372803303) (lf 141303956250849)))) (node (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 93696104730989123407855654) (lf 16107315312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 12470404363979179180050) (lf 13355938164705535279146)) (node (node (lf 46732801122323) (lf 3424565) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576148527) (lf 136351925076026) (lf 34638576148527) (lf 34638576148527)) (lf 136904298930329) (lf 140203773485231)) (node (node (lf 4093911069) (lf 3342685) (lf 4093911069) (lf 4093911069)) (lf 13758963909) (lf 139103053717661) (lf 7986798647)) (node (node (lf 10920940896786378440712) (lf 3383707) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 7315497029) (lf 16443613417) (lf 9445872513900345000124))) (node (node (node (lf 237573) (lf 3490067) (lf 237573) (lf 237573)) (node (lf 31339772715033) (lf 128653061865496) (lf 31339772715033) (lf 31339772715033)) (lf 121510330785989) (lf 68726792478765)) (node (node (lf 10256632915856606773254) (lf 3522875) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114325175) (lf 131955623329876) (lf 17114325175) (lf 17114325175)) (lf 12765570287405265141786) (lf 13577312605488510992432)) (node (node (lf 8117414157133615939732) (lf 3309923) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 44535120453701) (lf 123710025195727) (lf 206716307046456)) (node (node (lf 3288719403) (lf 14630469637) (lf 3288719403) (lf 3288719403)) (lf 6376005711) (lf 108203214782563847118798918) (lf 141304358985919))) (node (node (node (lf 647199) (lf 3162395) (lf 647199) (lf 647199)) (node (lf 33539064487963) (lf 16912449576) (lf 33539064487963) (lf 33539064487963)) (lf 14967054535) (lf 1135039063399416012)) (node (node (lf 10330428900450345598984) (lf 3227975) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 17248542897) (lf 139653010145376) (lf 17248542897) (lf 17248542897)) (lf 53332555817037) (lf 9445818464107210014928)) (node (node (lf 10671579287) (lf 3309935) (lf 10671579287) (lf 10671579287)) (lf 119311039013061) (lf 1843297) (lf 9445854497302006923448)) (node (node (lf 62125695688749) (lf 14227767303) (lf 62125695688749) (lf 62125695688749)) (lf 14966972615) (lf 62129454243913) (lf 141304358969585))) (node (node (node (lf 1319057) (lf 3457321) (lf 1319057) (lf 1319057)) (node (lf 1548349) (lf 116560447045686) (lf 1548349) (lf 1548349)) (lf 16711885013) (lf 69826438291535)) (node (node (lf 50031738740763) (lf 3178833) (lf 50031738740763) (lf 50031738740763)) (lf 5570601027) (lf 105181121517887267174711324) (lf 2056439)) (node (node (lf 15100813469) (lf 3408249) (lf 15100813469) (lf 15100813469)) (lf 120410416455883) (lf 141302345490641) (lf 208915598770236)) (node (node (lf 1387141674337476658) (lf 12215001142) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 114912858317001) (lf 16175145161) (lf 9482770506747171700960)))) (node (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 93696104730988573316399126) (lf 16912621692) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1744981) (lf 131407546245323)) (node (node (lf 46732801187861) (lf 3359031) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705567) (lf 119860189937736) (lf 69823216705567) (lf 69823216705567)) (lf 52233044189267) (lf 9372026984762366017710)) (node (node (lf 6241624093) (lf 3293535) (lf 6241624093) (lf 6241624093)) (lf 1630279) (lf 9298167940976408625308) (lf 16712130743)) (node (node (lf 58827831877675) (lf 3506559) (lf 58827831877675) (lf 58827831877675)) (lf 14832738507) (lf 2007273) (lf 2089087))) (node (node (node (lf 630829) (lf 3277077) (lf 630829) (lf 630829)) (node (lf 66524279119913) (lf 139648178307096) (lf 66524279119913) (lf 66524279119913)) (lf 119311307415701) (lf 13429788191944845393964)) (node (node (lf 12282224791) (lf 3244351) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 123159932829786) (lf 105015911309471) (lf 105015911309471)) (lf 121510733373595) (lf 13577312604388730732592)) (node (node (lf 4228128799) (lf 3424615) (lf 4228128799) (lf 4228128799)) (lf 12101532530700077023300) (lf 17114603743) (lf 136905775456441)) (node (node (lf 3154468903) (lf 16107044869) (lf 3154468903) (lf 3154468903)) (lf 7449731147) (lf 108203214782563847118569510) (lf 140204578824415))) (node (node (node (lf 1433745) (lf 3522845) (lf 1433745) (lf 1433745)) (node (lf 32439015923739) (lf 13422362676) (lf 32439015923739) (lf 32439015923739)) (lf 14967005335) (lf 62129856929871)) (node (node (lf 119307817394325) (lf 3408201) (lf 119307817394325) (lf 119307817394325)) (node (lf 17248526521) (lf 138553901154406) (lf 17248526521) (lf 17248526521)) (lf 68725718605909) (lf 9445818464106941382832)) (node (node (lf 14966579351) (lf 3441009) (lf 14966579351) (lf 14966579351)) (lf 7969930299079227113608) (lf 53332555735073) (lf 16980599003)) (node (node (lf 11216124826914795126800) (lf 15704342535) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1712209) (lf 57731273269289) (lf 17249067249))) (node (node (node (lf 1812111379) (lf 3195179) (lf 1812111379) (lf 1812111379)) (node (lf 68723570860077) (lf 128655075131446) (lf 68723570860077) (lf 68723570860077)) (lf 15101272217) (lf 140203907735787)) (node (node (lf 102815008792731) (lf 3375445) (lf 102815008792731) (lf 102815008792731)) (lf 6644359235) (lf 123709890977949) (lf 16980582645)) (node (node (lf 56628003282983) (lf 3506553) (lf 56628003282983) (lf 56628003282983)) (lf 119860593524939) (lf 123709890961569) (lf 141304224768237)) (node (node (lf 1387141674337476628) (lf 13422960712) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 132505178579145) (lf 1925227) (lf 3219847)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3326221) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1107989974287310998) (lf 10200973336) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 51132995510293) (lf 1126030764565946570)) (node (node (lf 10470228117) (lf 3506487) (lf 10470228117) (lf 10470228117)) (node (lf 11732696719070832476190) (lf 131954818023496) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 51133398278171) (lf 9372022478413690945710)) (node (node (lf 12684861595) (lf 3408225) (lf 12684861595) (lf 12684861595)) (lf 12027628456416746422278) (lf 53332690034719) (lf 2023655)) (node (node (lf 3288703019) (lf 1187845) (lf 3288703019) (lf 3288703019)) (lf 15906513101) (lf 2007237) (lf 1720444884563640414))) (node (node (node (lf 1679517) (lf 3277079) (lf 1679517) (lf 1679517)) (node (lf 12416639129) (lf 13422362664) (lf 12416639129) (lf 12416639129)) (lf 8117540287063797563540) (lf 132507057873101)) (node (node (lf 13745439023113) (lf 3547567) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 136354072559706) (lf 140200551833775) (lf 140200551833775)) (lf 9224371956933029675210) (lf 141303419363561)) (node (node (lf 6375596059) (lf 3359083) (lf 6375596059) (lf 6375596059)) (lf 12101532530700077023240) (lf 14967070927) (lf 141303956185305)) (node (node (lf 7449468967) (lf 139271) (lf 7449468967) (lf 7449468967)) (lf 100949364644900102929465414) (lf 1108016365787996358) (lf 9445881521099733975230))) (node (node (node (lf 1695919) (lf 3244321) (lf 1695919) (lf 1695919)) (node (lf 11584825526706189451290) (lf 15435874356) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1108007568621060294) (lf 62129856897071)) (node (node (lf 7969822190145161576596) (lf 3539273) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855787295642878112) (lf 138554169589866) (lf 855787295642878112) (lf 855787295642878112)) (lf 53332555767885) (lf 974899)) (node (node (lf 53328528793625) (lf 3359091) (lf 53328528793625) (lf 53328528793625)) (lf 8560262142083443753096) (lf 12986944728738600452128) (lf 17114816699)) (node (node (lf 3691421747) (lf 17046683655) (lf 3691421747) (lf 3691421747)) (lf 62127843434569) (lf 66527500509225) (lf 17249050873))) (node (node (node (lf 5570224147) (lf 3440941) (lf 5570224147) (lf 5570224147)) (node (lf 11658617006051033448476) (lf 139650191573046) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 123709622493385) (lf 132507192058063)) (node (node (lf 102265185861787) (lf 3490133) (lf 102265185861787) (lf 102265185861787)) (lf 1613893) (lf 139103053766861) (lf 16980549845)) (node (node (lf 10847144907794660253702) (lf 3375485) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 5436448843) (lf 9445746397716005191840) (lf 139105067049149)) (node (node (lf 31339772698647) (lf 14630920282) (lf 31339772698647) (lf 31339772698647)) (lf 8855378520966094717072) (lf 59930565173323) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2300978 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ef64b68bbb931e26325dcc5af176f2da44b64bb592e225cc4ab4bb38a8211a25d8c4d10ee12ebe4ba872e91a30c742d748a791b6256c4ba4863851a08923fdc98d075b203c4b6872a841b25ac4314187875a172c0c380c30276028c017899d0002266c5c889b90e2a08344d380af107620f44d287f70ff6214441280f303c22e94445880f114e234402981bd04b209d44dd8bad8dee1f7c5d5c2410e9123464d38b9111a226e2106cb9113721c542e580c3001e081c106820902f226cc5b889ab0bba26dc2e086510cfa26f43d0898d101e222c5c94b918baa2e444d94ba9848208825d3c25911bb203c45348d18752088e38b899f0482088c15688b785560182438c99f056e0ad403048658e3a21922e3c67d0b8d219615782248b531f343c543ad830e030c09d80a3005e0034000899b0b52269c0578723107220ec41e883f0fe61fdc3fd87ff10a2209445b886511a203cc07a83ad137226940f08ba5111622344078805114e21ac0c981b111ba21c40c082590e160a825d2c1e11747003c0f94b8b84821d2a438c9a503c226744cd81b100a623745c5880f10e20a345b7c241044523760e5815d04de09d44dd82410fbe0ba2438c1cb02ba229c4c6825904de09045b782e8875b269c3918011001e0034001899b075a1b7438389b3030201440d88321032621ac4388805101623e446e8425067a2e864d68b99935623ae1938b86875b269c391899d001a266c5cc817700a60eb40c985a78b4e21ba1d6c88510b61cbc4b6897112ea203c403880911d6248446d83ad135600c4017899d02ca075c28d865d07c2156425084cd077e26b418b8b86973f17bc5cec31106bd2e66008800d0006266c4d9818104a201440d889ab0642064c19e88cf96da21c22d4c0c30276081c0bc8175136616a44dc8b7113562674008800f001a000c4cd8b9900a620943fd88cf06420cf446b8b9b900a22345c94b99875a235c402888d172f003c5c9c1f313492dd62f1874696df1f4c3f489bd136e19843d045a98276030c0ba8179136609444d585a9133a004400680031336014c41287fb119e1cbc1908977067a2db640588dc8b53083406183ad11b6169e40489750e59095e32087550f19094638f81ed864e2e0a0c3c0c30276003c0db8b6d04aa095c128818716de05e44d38b750b9617442eb85a70baa16a44db89ab13721be438b89a503da222c407898d17252e562428746972711e43d087470f9e26f25bac13b16da094412b80c316e92dbe0c3813b036e2db4128825704aa00044cd8b6f030221943ff883f015d2dde4b9899296eb003c006819316ee21aa5b7c9b30186003c106871f16de172c5c889b916e226ac2ee89b70b82194433e89bd0f4226344078b749723172c38f85df13562e3e19385c496df26cc4ce8011001a000c4cd819310de21c4404880b12ea23745b789ab075a0cf45c6c05306422df64128b7992d6233a5b7cb710e5a26e20c3c13b036e2db41288257018600bc000818716de03d45bc8b7c9717003c5bac88b16e92e1618b85c496fb269c0db80a300622674007800113361c8c057883b107a20fc3fb87fb0ffe21dc4128865033a014c0c083670b0e199c5be89b9134a07b4445888d1126203c402880b120624cc46b88ff170a0eb44d54b858022003c23c8b8b062e16bc36e8425135a1be41888411170a10f426584a6971700440078b8708ca26b4201842496fb1c1c5be4b79827606dc5b6825704a2061c061820d02f22de44dc8b7d96fa26925c4c40508492e1e208846d08c92e1620885190a36118c23589b0970717942e24b818cfa1b5a5bfc7d908e614dc2c14b7d801e2dee0f6872d168f2d1c4464b7993662db41288257133a0044007800d0006266c5b889ab16f6014c41287fb119e0c845bc833c96f7003c1d68b7991ae2dde402888d16eb07b44d243ad802200341d64b73880a26b25b7c187036e26744cd88510fee208c41d8053134a030c008800f001a07b4446880511ae25bc5b7820d02f226cc39689b916e226ac1d6c33d075a0d025b8c71f064e17ac2e24af9864e17ac23c8af896df00044cd80ae96db00c4017800101e6066c42a887b929a21ea5b5c1e104ea07ba5b4c98f12652d3e1cb8b4e96cf1044237846296cb06bc0cd4b6385da0e041b5830916c323844bd88c296ab0f445aa4b5f8d260f440304b5d8e261bd25adc7050f412d664bf8b57931e24fa5aac1c700c12d4e3298ac496a319343c54b4f87321e2a5a6cb2915e92d2e27f850100812d2637e86f4968f260c4b74b459456025452e4b43841e16c45a0c89d167f256c49c4b3d82f62c06580800a9677021c0f94b3982f2083a59bc5470a8a018259ac805111a07c2599c80f11ed2cc614386449617186c5858622965f190430d4b2d88f61192595c729165325bc593c805111a07ba592c68f0d1a0182591c823164300e458fc7f7102d2c7632985b08fe31fc40054b1b811e025c58cc00b00721fc44bd8814962f25ec3f84b15841e2c4e4b68b11931e225a587c64d00812c3615d826496170e6402046458c8a0102584c6ff0f252c1e2e68726960b1c3414987a096070c9c22f4b0180a61fd44be882295ff208c0294afd8eda2bee403898495f30d741ad839b08012bde05a846495eb1734383872895e7297c2e68a6295e32aac2e68aae95df047407f80550081) (ReplayFast.packedGroup 6 0x440078c37135a138421488ff1016224c37c85f10e9a09044d389a51917077c0f94c378e2a2d9c5c38519079e0c9c4d9870b0cb61e8c4c98807113624dc1118c37134d32264d58c8787d20d02629c011001e314a5c9c80f100a263444687a30dbe2e4a642c4150de9320e3248040990325e4439c18f101b20344394c7f8c761b4a63ec24118b930be385865b0f3e264c40389370446269c61785b70ba2268a61bc715170e0c5c6178c3690db25cc4364c7b83ee2bec3b84c798a421e9a63bc415135d31d63238c7386221682636c64b02460102634c6490db130963258040981719f42e04afb95f6223a5d4cafb11f5214637d84850fef17c43a642078546087a0fec2b9184900c61378c6c805f1c5c1034001806204ec0178001133607f40fc80af10761fdc42880f3175231a46054c718a9231be34887ba98db318c4d24c6b864e16fa634c23b1345319e113821e98cb1e7c5dd891c98c7003c00680d103ee3186100884498bf1c8c1124c5d8e46088262dc80712412cce599898c9817003c00680d1181621125d4c9b903fa1c8c0518ba898b317b43a34b9b8bce1d1a0ffc5250cd61ea20fec031001e00344d381ff03fa08145cd4c578a42158462ac3b10f3d308e38a8c030df21d1a601c00d1805081e2f887468403260c44641ff8062003c0068201184607fc1038b9a98a710945c48403135e31462968462989f1c5437d8747134605e4626c5e313650806007800d0dbe08045cdc0d117362112611c0311886003c00680d11086203c44b8c228a07140c283804098972c444344c49985626e2617cb87064e30ba623c977188b249c4254c43845e268a620c71516cd30fe57a865b16ef25c45bb8b5a987b104437d86f4987717cc3a34c398cca16e261bc20f0dc616e261ac30d087930ce4038970909f25ec4274bbf88222efa618cb71185f26cc0bc89a2977f1bfc5df4c2d862210f2615c7090e5530a63768462984f1e8c1de87a0984b1d7c1334c23841e30860ef89a4983f014c07a8823183b25f44284b25850a2c9260dc72b177a1e8a60cc6610f3d300e2e5818f13452f964ba8b3f0b612f7e21e86f30f152dbe1898040964b1d641334af99122063c4cec80910dd1aa6373888b131e257a2d3c71d0449082e29f83750991061e286850f0081030e38d8be480631aa414680a30b4e1c540188b6f134d00c61468187018604ec07380bb0146267c018802f133a003c00680011336082c1028bdf13662c944de8293053203cc4278851134a1fcc3fb81f310b62214411888d02ca014c402854f075221ac4d180250316063c0eb86a10bba2be44d54bf98022003c37d86f7135a26ec5fac4e108512c9638a815d001e00343e98b25135e268c4d281f3111a224c402880b10d623fc0c78b8917f12f7e14680e7005e2674007800113362f7c4de8293053203cc42788510fe61fdc42d882302ca014c3378521134a07cc5f1c88b101e26343cf4bdf8e2a0574007800d164a26bc4d189a503e622344498805101621ac47f818f1712300c5fa4ba190a225f441d45a78d52061c061813b014600bc0078001133626e45f189b30e3e169c057883b134a1fdc42880f304a607cc446880512de1cac36e8ba11345169e38f89b9051a057407380a3133e1c244d18bdf0b4e203c2e585db0bbe26344db89ab064e16fc32886810cfe19f403089bd02b6305e28c879e982b19f43de4be39372061c0618be2982714343c54b25933e10542a0875d09861324234815b0f8a0e5c1e48b2506f130463b88c0f92de30364c1898098172694402888d1749302638a8475180f1fac3a34bfb9776222a5c8cba513491aa65c889b90e2a061c061813b014600bc007800d0002266c5fd89a7015e20e441d87f30fee216c442885101e603d435486df134609044d281f3111a224c402880b10d623fc0c78b890b9626b4602c6fb08de1d32354c031005e2674007800d134605945ff89bd0a3a26940f081f3111622344078805131a21ac3d4818b031e1aa40da81d697ff090438a8bfe98071bec4d64c0188de1d2a5ffc2af043d2e26008800f17112ff60f081f297f71c54008800f001a2fc436e86df0e1a26f44d187d3134a07cc4468893100a202c43588ff031e10945fcc5cb135a1bec237874697e32fc44d24bf7882211925fac7150b9617442eb89b713561f3c5f9c4790e8d2fc600781df03e6083c5f7cb1111152fb62a987a297d71d5c2614be1900a24d25c8c1870186028c5f089a717c62e444d94be98a3a1e8a5f3c51908c52e46391800f13462e4436e89a517421b7c0f94ba18022003c006888d11262014405886b11fe063c21285df17412e465c885a697cb1044235853708c52f8e00689a30baa2ebe0c7886f10122eba5f0c70913462f8438f89b30baa169a5f0c9a30e122f7c407898d0b4e172c2ed85d50bbe26dc4d989ab064e16fc328867d0f4226f22d3c00d0b4e063a5efc99f0022003c006886911ee063c2e585db0baa177c4db89b313560c9c5c385bf135a1a0433f8425080a018420189af17bb150c2344bdb8ca217020c3c18713452f5e2098bd697b320144b7872a97af13c42614895901a22525eac6470db12f4e4b78bd1930622340f94bcf901623fa5e6c7df0e952f2e18b8464979307cc5e3c8ff178b249c4494bc3930623e25e0cbbb11a92efe18885050879)) (q (ReplayFast.packedGroup 6 0x161c328869f046e1efc396896d101e24cc2d88179055e27ba66bc09503e1082e3b08415041533560298673105224644a74cd3832e12a425380ed01e20da41b28b18965b1bcc37780b5165923864bd88e099a3104c2614c138dfe1f8c6688c9b0c96304a668c6ff0f1e1e342878c24999f1dc44bf8ccd901e26345824c6987f231a2665c39f07361682664c6810b81331e0208b518a122d42662c16f0a1615fa661c50b008133062ee85d115420c9c56a4c878652321a65fc3a1062932f623c8475153132ee34086d6997301bc0398a0308ea160a65ac67d140d32c6658864d196932de658864b196b2d2c0208cb385121e3a658cb4b0f1532be11a8cad803a0342655c46f156932a60ef81e114d61d7c53f4ca78ea61d5c575893f8a3a2afa251c77312fe203c49f895f0c16128c3734ca585621a143e14ca3855e1d4c3df4ca1891a160a64fc3250b7d3276281858499370a240204c99847e0882405c80b11192fde2388bf6992f14d42bd4c958e0a1e7a649c993192330cc3934c8992b6236a643c67f0b7d31f6007870903be2f4c3954c7b8c4a168262ac0e301c2048c0504c498622111a5c9cbc312dd00c64dc803117263122629cbc3085131266248717134e31544d24c498002268423e822718912e4e01889b9134a2e4c38b8c55134d2e4e11380a30022003c0068c530b961fac3ef87e9136226ec4db8c55134e081c4d481e104ea07d4446880511ae2e4a62ac2291345314e1138001134211f4628c6f90e99313e3b68c37977625fa018c9b9006200044d0847d0e2a30dc624c6f90e95310e402888d16d52d9e051822090e31d7437a480b930621aa018c9b9134a00044d080a308fa30dc0188871135a1c540078b6713762fd427088ff1886202c13a8893135207cc1038c4896cf21c44d68b67100a235c38a8011001a1bdc3ed874d136e172c5c9c5f119112d9e008800f172521c638a8011001e00342088b670df611943a68317079e172c2f889ab067a235c402888d03e621c4624c1df134d21c638a8ba5135221c410f4c43801e31ea61bc001048a2682618c1790bae063a599cb330f3d30be1f488fb18b61562611c053053a3086413894d1171300e323878a9733104c37a4001800226e405189a50472300c4d387230022003c61086dd0dbe07cc4468893100a202c4b788ff0e5e10944d68b99134530865ec8723111a2e944d482a30449300e00089b90472003c0ef81f3111a20144b7800118912e662ea85df17312ffe1d78c54922325ec4884b99973226ca5fcc011001a17646434bf58022003c5fa482b9236200e029880310552fc613a825a97db0fa42b04b919266263c46a486f874a010239ec901112a07da102cba5135100c63f589b0805f10546284001814600041138c5d1886269a000c7150002028c102802f08ea11bc4d889ad00620a34437800f0e7a2fe44d2821f11fe269c40581df112607ca437c71517da23fc405889310de269c1208207172226a25f6c99f0022003c21484cb09c213344dd89af0eae1e3c3c58289161d2e4e44688f9101307cc2aac6e5084900c623789ad08ea26c4007800d006226f440486f70e7a2fe44d289bb11f223fc402880b108a224c0688b970aaa07da404c011001e202421488ff1016224c4378bff134d21be6108b96806311d44d8846f135a11e44d5800f001a00c437b873d17f226944dd88f911f623fc2708805100e202c4228985112603443b88b970aab2dac0ae826f03be26a417182a3134d00c638a8011001e00340188809085223dc47c88ff101e2014405898d11ae224c43785190aaa147419c89af062e1054234486f8f461b7c5cb4809801e132c27084cd137626bc3ab878f04de0a144d289a903ee0784111c88f04b6201c45540318022003c00680d1108a201447c84290996138426689bb135e1d5c018878e805f0814051800f18fa26944d381df005e26f4111820903e62234402886b184500be38a89a518fa269c0ef8011001e00bc4d681f31126202c47f8b89084a26bc201854108c500be4d28c7d134e077c017880911222e5a111c715134a31f44d381df0022003c006870d17e2313c5cb89ad11162234449880f100a202c4c6884511fe0344629842917da26c2017c7150df61d1c2e5841108ca0c5c008800d10de236c19e89ab005e300c61889a6840b1c540518011001e0034102847508de11e44d889ad13561f7c3e987e9137626f461b89b6840b2e4c146871501460044007800d0fd61f7c4d889bb044626b4270842911f223ec47f8805100e202c422886b130a224c068877102ba09bc37c82050e9a0b7c2e581cb0326268a102c00f0482269c4d2820503e5088e3f489b70fa626f43ef89bb0fd626c438a8011001a10445b386fb08ca146418b83cf185e26ac1f4833911b2201c490855909a226bc6488223134d324614989a9191f1d9437a4c2f8e2a2d9c2088465079e0c5c28c8327185e26ca63bc70b0cde1e7a5c9c71501460044007800d0fd61f7c3e987e9136226ec4de89b7172611bc23c89ad135630de27083e9085223e440288d7123e0ce42ac83170a32147463b846897271c54008800f001a30dc4d583e9172626b4270842911f2201446b891f0672156418b851908cd2e4e1f487150022003c006841116ce119428c8317067223545c988d6991b1d8437a4c378e2a) (q (ReplayFast.packedGroup 6 0x34445078d791b0235442e5863d00e601c430f86d50ca21e7c4c6880f0d7d360e39186f48d7f25b439385ed1425187e6c08d510c7a1afc30f4d518c7a01cc0388d7f0ca219d436c8a070fb6284c3cf898d101e25b46a887269af3286c6c084151af2282a6c0c07300e21c143858a13140e1f6c2f38bd49af3286c6bc879f0ca2199450385e11aff01cc03886d70f061b4a6bec07300e21f6c2f386d69af317dc0398071131a203c4b68d7914261f6c2f68bd49af31c9c2e5807300e2016402b86fd0c8e1b4c34f8d778e3e1bd2688c03d00760eb428884b3096210545018a1b1a861464265805900ae1a8468889ef0e4635dc4fb8d7914261c146ba8a0b0d36349c4c6880f12da2c1c3938a070b9631aa6bdc26713e535e650d851908f235945038d7b0cb61c2c2c3879f1326201c49b85f100e601b41ae83170b5e17444f34d779af235dc5094d7b9aea282a6bcc7051ad135de37b86f49aeb19043104d11943614646884d738c32178c34e4d718e2a1bd26b5c327140d2df618f8b7d00a534463868d61140e34445098d6913ee0c9c6b5896d1adf203c4c68d6d8f3e194432a8623141535ae039806d0e4e1cac2e5823306ba11ec4f14d698bb224cc6b3cc5b0e4d34466b08a070e1a01c40378d6513ee24cc48e880f131a1e8c14682930fbe34426b2c07300da358e19385eb08f20d726b0c70d0cb61e7c4c6880f123a25b449989f71ac22c1c50986f70e2a17c423c874c9ac31c3432d879f131a203c48e893313ee089c386865b0f3e2634407896d15ea284c6aac6f70e2a17c423c87df0e8d352e04a81f297c305e42d8493387d215621d6ca1b1a8627ec28c84cb0aca15a429689ff075a284c37b87150e961d1c6a58a07126627aa599c1790dce16c45f0896092671c2c2e584050bda279c507865b126627bc12189e3012a2ccc21149338cb61c2c2028179048a278c04a842311ee203c4818933131a129c2d883611aa9357e1078d5d9326356e4b9889a9ab3264c6a7c973126d352e37b87898e2a2dd21d6ca1b0a5a27fc4fd84050aca1464265870513d6352c4f7822d03be353c4b6880f1206257c4c684a70dce0eb450586050f3d0eb6382852d13fe15a46a189fb0a32132c038806f0eaa0eb43c48d379a6e0b926abc7550c8218626aac58714161bf43aa86410f1a1864142865113e60a4c3d44d4f93f6286c29689ff080a27ac2b28d4b13de08b46a74d538c7a1a7a6a8c5d513cd353e382872a9a971c142658d471a96278c6a6c09517b3108c5ec88f89a9701bc0368d49816a08fc0714cdd812a337439643ad8e0a101428c83ad1a91351e037806d044e08e46a34d499206257c4c684a70dce1e7c1b086050ca218645054d4793c6351605a80e29a8700f401d85170a5a14526a0c17913cd34fe07189e29a7b1cac69dc23913d534e63c482e498b7316c4b84d37851a1e8a69ac0a101b934ce05080e49a6302544f54d2f8eb6186a696c07300e219dc31e86d49a57132c2c04d2997de0842693c6550f3d349627d84be9a4709044f74bb38e362eca690c7530f15347e33285ae9a3b2ea43b94d1b8ebe1ef268cc1e50421345e1f486ac9a2b0fa435b4d13851a0a4c688c2e5050a27ca687c6650b6134363128b089a17101c2048b189a13225c4c788429a0f1d6413247f592fa1fd2591cb2300a534160ef82109a07184c306838506d53366038806f045a336267dc09103e12e0603980710f922e02675c26513e515b637e856c902b146426147f3902a00e22b6cceb0ada280c5058a17082e138437c8a1313d61fcc4fb8cfb14361c146818ce70e55340e37c8a1313d6282c375807300e225b44b7880f100a26344c0876d0ee21894313826f04ea283c4f985ef0da619445ad8d01851a099267dca0b142e15b420b8a0309c21fcc4fb86f9142627ac375847b13c608e404a8cfb04de09d44f98cfd8552099267dc77113022614402880712de223c39586df03e12bf657e89708fe7280c37c8a1313d6267c038806f00c60cb42498cfb12da25bc4078805131a26043b687710c4a189c316862f04de09f413a8a0f007227cc40a87f3104233f450d87d719ff0aa41724cfd80e601c467e86510cca1b4c2f08a0699fb1c144e0807100de018c5ad879f051a051429082df00a608fc14c89ee99f727ac37c8a1319b633ce3978ce7846e279a672c095084515b66738a1719ca15b439c8a1308e611dc4fb8cf313c533e63ec8a1a99e727ac11c8cf30e561cbc38285d914361f545074cf399e6282a67bc2390e5533ce679862719eb1fb4507441f883e07da679c70113f625bc40289810dda1bac02c803d0eda135c4ff8cf186f212fa672cce50df2284a672cce519df11cc676ccdb13ed33966728ceb8e0227ea3f8c7f30fe133a6146826f05c93396673807300de160450b8ce509ae14b44ff4ce58a6e14b423b8a1b13fe278c382840519c9339e50b803d0076132c21a89fb0a2e15942ba86f91426163c23989f699cb33844f54cd999b227ba671c26f05d13386393809519bb33744bb4cdf8c4a189c36c8a0e99bb2f3c211458f8b1e336e2ef89e68b1f163c37c8a1313d61db44c08985100a201c4b788fb0e4e1b74211809508ee278a66cc2af05cd163e505807300e218943138a0f0db21bac3748a0b00e601c402c80570e76284c2f0858f140e27ac36a89e70e0e) (ReplayFast.packedGroup 6 0x34ec6ea8b8113d6025421188f913062f164b7872e91ff23fc5e281f09bab34ec2028a1b0e0a375c50785d91ba9375e3828d3b1bad377e2f086d89bbb1c6c3dd4ddb962223da6ecc5ef0db1203e40782108c3f01cc038861e904b20940294dd791b6375666e89ea996b172c65a4bb997721c9a6e9c5d91b621f0e60787268f831f0437787c29ba317842d04cb58dae174c65a4dcf941e37362ed89e688ab089c66c89ea885727fc01d803d0a22144c2388a0308aa10ac2378a129b7f1d5437a4dbd803a279a69cc5e30e912f5638187091b79236e03980710b962f52215cd391436278c2158a03075a132c6e78a0f11b611b46e648db8ea625d44b8896d12b625cc4c788db1242225c236871b13ee11a46df8b8107d20c5c3e68563067e1efc060828d19460aa44f789f30e1234626e7cd3914361d4c21583ad0f92373c4ba895b127211b438d89f708d21eec5c083170ca219f44028a070e0e16ba6e7c7c9075a01cc0388dcd0bde2f526e6c9f717021c6c69ecdbf0e5d34e64f18a030a3a1c1423689f71a7225cc4b88d3c9b97177c3974d398e0a01cc038806f099624844c989330f3e1e8c5078651051a1f8c69c4dc99a761cba22ac47108a937160298827129a21840b1445588aa286c28e8a1b099611b423789f7142637143c38dc78e0a01c403787e3141e17644998921124a25cc4938971132e1cbc3d18227051a0b7a6e2ca1b1426278c4f5870500e601c403784cb19ee35a44b88a0f12e6264c3cf87a30ca20a3469ccd390da936366ae821088ab10ac21a84551b19370e49085629b83316c3974dbf917236f665189ee9703172c2e985d9140e2e045074ca38f9a328a6ddc71b0f7d36e623880b89b6f249c4924db58e522bd42ec8a0713ee36ce2088b029b63189c3b64b5996b218325a6cb4d0ebe09926d7cc0f0ee936b64b78af4969b1e1c3af803d007627ac3eb87d30fb2283c50985170a26104c37a826f0e3a1c644f78a0703be08b45a64d9f8e36118a6cbc4b30ee1363e6b789ea900f201c44781ee9af31f4c038806f055e09041734d6f84ea1dc26b6c8b90e51338e68c89f2962f05e4109480f83be27aa402c67d0cee281c2c38a0a8fff20144c0876c8ad3002c58b885a8acb1c54258c6fb18010eb61d684b11b2e35e46c78a17143614642658ce2875b12c43ff89ef1b2e35e46c78a1714360eb428c84cb044e15a45098d9f141e203c2b2846d140635a44fb480f9b3e283c2088d6d1ade203c38f898d140e36a632d879e9b3f01cc0388d9f0b961ca44b6896f101e20144c689810f3e1db432886250da9367e03980711b5935be039807100de1c046b6880f131a1e7c3d18651051a0a4c4f982e504de1dc44c0880512de1ca42e586d71b3e283a6b6c07300e201b44b6897f0e521db42e586250db2283c2ec8b9d13ed15a64f784110e2a1bec23787470b9615a423283170bda178c5078a0713ce196c0bc879f1ab216da2b4c46f0df61c543a3822713de028c2b4489b96d225fa2b4c5cb0bda178c5078a0713ce196c0bc879f1326201c44d893704261b8c2d844b3931622540f744b19af2363c6cb83ad0a32132c02c80550ad2153425884b5096635b450987150df611bc6b74d7b931a263c4a94d6f9436285c3f48a0f1ade1d0416582d713d635ec4c6880f12fe36a43b84d7b8f3e35ce328865b0b82281a6b7ca0f1436285c3a68d730eda35bc4bf4d73941e016402b86250c4e35cc5054d6d9af2016402a85690a9a12cc25a87ff13de365c50d8519117235b416582d70e5625b4407898d0f460a4c6bd4d6d8ffe27bc45c8d791b1e285c6cb8a1b0a32132c395807100de25b44b7880f100a26344c087a30ee20a3413782de917308b44f547ff9af2286c6c78a171b2e1464265807100de35b41138ce30ad2280c3ff877104de0b7c15189f304ea27aa3ffc1f9138201c40378063007625fc4c0880f100a263448f879f0f4615642ae81c1051a2ffc09b82df00a6209c3ff88b9053a09241454da3986e1dc26b6cda31ada284c6cb872a9b5b1b6436b86250ca21db46d5cc370f3d368e6d18a0f1af2363c50b8a1b1b2e1464265807300e2016402a896d12de203c402898d13021e7c3d187710eda1944146826f0c4a1b542b4854d096a12cc4f58da984ea35ea6d1c3ad0e0235e46c78a171ada284c50d87231b2e0eb420885190996368c2b48ce3044e27ac4f385db0e5225b44b7880f100a26344c087711b3e09d44f94ce380e201bc6d4898d101e25fc67187709b5301c403787a31b4f0a341734da58e46350a6d1cd790e460eb402c80550a9a12cc6a14d6d8e4635e450d8d8f1b2e0eb428c84cb00b2015437d846f04821d343a585690a9a12c425985ed141e285c038806f13d635b44c6880f12fe1dc4137827505be368615189f29b3f349c5058d9d8ec61bd26cbcd7914360eb438187050e1a1c2c50989ef140e1bec2378d969b371fa43a34d99981a247a6cbc5e31b2b09043a64d9380de01b405a8d918486038a6c7c3ad00b2015427d85050a9936363a986f49b17194c6c4c5870b5d2f2e0518bca9b0f0c5c6c2c0cd014611926c0c0b517ed35e601d803d0a6e15042898753075a1bfc6a8c71b1a87104437a4d1185fe110a35fc0590655187e32386d4875b00f401d83ad0a6e150428843ad9a86146401e803b14360eb428884b10966)))) (q (q (ReplayFast.packedGroup 6 0x9bc15182e48f03031c1d684cb0f022f544258a0713d610543918463016a278c22f8317142e37e46a38af512de25d44c1895b130224e46d88a0b0ec21bd43838a170e0227ec66e86e10eda16bc3128ce38ca2186a425cbd5075a031c20a872308c602d44f180a308be1e0450b8df909960c9c4fb8ce30e5e25bc4bb8983124e26044258db114161d8437a870113d627ec04a8dbd0199338e6a389ea97ab1e0450b8df9018e132c4f7870917aa35b44f7896f12da260c4c78981112e36c450587611172028c4f787090ee209bc4f58d6f03be27cc680821097ab1c243c08a171bf21a840638415075a01bc036805700b2118c377871f0e36281c34e8a1b0cb62f543948227046634fa5eac0c7099625bc4b8898312e626044c98db10eda1dc45ad8b0514161894137828d13e612de30c84b704cd1e066fc80c7082a0eb44e0806f00da018c4cf84cb09ea13ec50189fb1bf625bc4ba89711306256c4b988f91272264c5ea8ce314361e042308463062e1c7c3918a0713de196c2d785b70dc216243d08d6108460a6c2908087167a037404589e28f03031c20a87570f02203e3918b488f03028c1d68df91bf62f544b6898f112e27bc3c0871f140e22e44f581df1a82084a3c0c9ef19c6286c1d68df91bf62f544b6898f112e22e44f780a3101e27bc0638757082a344c3c086f499c70eb406384151bf237ec5ea896d131e225c3ab871b08c6028c70080b513de1f343df8455051a0aa46714e0180aa328c05c4dff8dc616ba651c71b194537f63298a0a9bf71c9c5eac70517aa286a6fcc5d9126e27da6d9c71f1b6537de3e4867d0e3237b26f2c7271b4f2ef43cf4d7f80e601c432886650daa18f45054d5380e601c402b80591afe354c36c4d2380e201bc1468d131a460b9a5cdc713173535f603980710ca21b546be863d140e19945054d1380e201bc689442b9ab21e7a063c42b075a01cc037803b007a031c28985831b4e33e26dacc0f0e51369e21580c7007600f42898515142e369c1d6807300de160c02b805909961e5c6f28a131b6a281c49289eb1bee1ca44b7898313021db46b7862513e61fb4507869d1b62282c3b18df186ee1862492c5cb0ba624926daca13142e27ac208871f00e601bc2c187011be226144b989711bee36d467a4df79172351c4f74df19ade27cc3f68a0f1b3a36c45054de580e601bc6ebc7eb0b05371e2f185c09b4f0eb4039806f0b06371c50d87051b4d371e1d6807300de1f642c14da78fd6284a6b5c23713d52e762f88b9c924b2e744fb40c7924a031c3f18a0e818f24943f280c6931b2ef4394493780e601b42e585cd1ad60d72063c98d13ee369c50d842f1426031c21589ff007600f42658a030a222e742e585e5126e281a6d3c7cd1249355e2088b48931b24943e6842f124a1e1c4ff84cb131a1f945014d3d8c36282a4c6ca1b142614746e34925885e284c063842b13fe0eb4039806f007600f426585830a22263430f8a0f1a7a2e744fb85d912492e76039806d173934f62e5898d1a7a281c2f2892513ed263638187051bda286a492c07300de160c5018071131a286c28e8933124224944b9892712e2265c39787a3044e369a69ec07300de160c501898d143624de32d8936931b1d4c6ee49378e0e01cc036851d0f3e264c4c8898d12e6260c4c78937120a247449989f706220d5c18b85af0dc2161c2538a0b06c2355a217c0c70dfa10ac4ff83ad00e601bc6f28a0f16ea282c38a842f0bc6281c2c386531bae280c3ef874b1bda286c3858d3c9bdb1d4c3dd4d3d8bc6281c50d851d0f3e264c4b989371a7a348a6f3c9950d6a25664ad89589baf1f742c1442f8e2a031c37e842b075a00ec01e87470f061f742888dd7085e170418880590656117a6ebc6fd0b4134f62e58d410b612dd63aa8b2e818f10ac6eb80c7142634f45ba87551bc52dd637e805700b21a6c34c87190f8e2dd269ec6fd00ae01643c186410d361a6438c8b74818f375c507865108560eb4039806f00da015c01d8059007a379c31287830c82160c34d86991406144438c80c71a7a27dc2f2835e9a7b2e041f486ad12ae25cc4b88d3c818f01bc03684cb05fe0c4421c89f717020fa4356895712b225cc4ad88d912e2248c1a0872f0ac6031c11380e513c5379e6eb8a0f0ca210ac4ff83ad00e601bc01d803d1bce281c6f68a1b1be214443f285829beb17646f9c727172610826f8c7050dfa132c2828a030a3a1e7c4c6898f123a24cc4fb8def8bca31ca6f6cde7140e375c50786fd08560eb4039806f007600f43a987191bda14443e68bd50f1a09bc142845513d627cc0f08b291b6937b63e585829bcf01646eb80570b461a746f386989bd71c6c22f4de78ea6378e02c803d06ee18826ebc6510dfa10ac4ff83ad00e601bc01d803d0c8e375c33b86751436281c6f28a131bce280c6f185109bd317bc6394de78fc2160a6f2c64700e601c43ed85ed0db1378e28e870b0f3e264c4b989710e4e172c2e985a1062227da6ebc64700e601c46eb85e11bc31f8c36c4dd79416191c328842b075a01cc038806f00ae00ec02c803d140e1a7c2c387c90b061b6428885cb0bda284c4f3870713d608dc396897512b624e42d783170e363756208845e885727fc1d6803b007a10ac2a78575197211ac50985150aea132c23589fb08e627dc23b89e3080a) (ReplayFast.packedGroup 6 0x208c4be88171cb618bc3168038930326044b74e6d82a6099a735c3f90b0139a604480ca8c7f18fc0204e67822a1dc2410c82100a50dc61b886189ccb1c6c29b87be9cc705742b14e61867e0d04175830a9cbf139c72ec27d0ee1396e3b7876d04fa09ec27280389cb307040df820e9caf0a6c72ac5230f45394e048827d03e1394614c8b229c9f04540f8481d8072246440e4e4d8c4e1dba725c4d1154d387670e86ac9c93349c61b8db09c8f028c1094e458dfa32c23fac7f50015390e2688db0963f075401c8b1f110d231e4b588c69c8306cc0d8820e998f1bf46634e3f810e07c2462c97d118938f6142878c9c7704740504e3982ba0b7a71bcd7b0d5d38d6268876c9303260c4c0876e9c671a1c3e24e318ca21f12717c6f308bd38b637986ef08c5308632e865f00a6308414f4e2b8cca1e7a6f2c51d1bc9118637884609c5309bc0f74c518e2a11e46284e278e2a3142712c5410f89388e0a4811b02e5388637085b09c3f1abc70ec76f1c3730344aa4e198082385e18785a09c2b028c10d4b0b84da099408f8b0a9c27189430d48cb92f6232a708c7610c35383e0f2829304b5383620984fb0f1e3344705c4bf023e2d3c0204325864a1712704c9851242139c3b8810f0ab9381e39085c49987142466142c785ae0b1c10e4e058e2a090c701c0b50441380638887cf0e8d37ee1f486530b9e189c3564df9855a02c410f4df78eba1d945494ddf95861d7c5424dd7873e0ff24b0c9610dcd2d0e38781790b0e2d0a6e4c70f02f233a42d74dbd8d0a0aec3de4db38e2a11e461d4d8f8a9601826bfc2bf00c135b663081f09ac307840ef8a6a9aa7104423784409a830b042a587be904325ec4104d2d85521f12677c1e103dd11563e6845499d32d041074cdd8f8e1c446f64cb98ec22e6263fc7170de92e7603980710cea31fa5bbc48517392d363b68ba9084123ee4b988fa92e31a1c3dd49398d0e37b2423c64f0b4115d64b98846886b031c21a8a130aea236620a87150dee236a2b6c56d1329223638a8c848aeb15d421a8a13007600f423784750a2d1afe3e9874a8aeb132c06384351426285c2ba89ef0e2a105435f86fb13d61bd43b08765141627cc446875d1435223613a8ccf0caa19945078a070f031fa45cd46bf875a10d4509807300de00ec01e8dd70a2d15d621a8a13075a15d42a787eb197115d621a8a130e2a031c20a83ad007600f428b846f08be1bec38a846f04821d342f18b9d0d7d12de4b988d8886b0eb401d803d096e286c382888d0aea1c9c21a85170f02281c4f385df13ee24962368db2886b0eb4039806f086a33bc2c14575942e132c4b7898313021dc41378575018e27ac6b789f30eca22e61518264886b10d467a4575896e286c50b8705086a283c265857511721cac039807100de25bc4b8898312e626044c9876d0ee2189413786d50ca22d6c14682e4917322e44f7489780e601c43128dde8aeb27bc50b8435141e00ec01e88b90aea249425b8a1b0e0a10d439580c7099625bc4b8898312e626044c9876d127227cc3b2889692731894507807300e22c1432885e10da5225e38f80c7082a23e22bac9ef117212dc50d8a170e0a10d4507803b007a132c5038575051a0a4c4f987ed0a2e1e04394896f130626043b8826f112d23e638086f4912f031c3b282648aeb225c0518a17086a283c01d803d0aea23e4492c7ed0a2d23e63778a07096e286c38284cb0f021ca44b78971130625cc4c089930eda2d6c31286510cca34f22bac0c7082a0eb401d8059007a11a423185750a2e11b41954897940e27bc25b8a1b0e0a10d4507803b007a1fb428b88b90f021ca44b6898f112e350410a488d896e10d4507888d0e3e1c8c4f78a1b0fc6344c5038a1b0e0a354c6bf85cb16ee1c9a450c8bf1141223606384151119236e3ab86f490971d5c642456d967e16ba25bc435141e031c20a83ad0eba1c6c25b87c91a5a236c6fb8ddd140e194440287070e4e25d44ad89390b5e0c5c2b6845e8b1f0c5c0518468896f285c25b871b018e1d7421a8a0f082a0eb4039806f099613c43ea89fb0b063774239867713ee163c37a44b7807600f425b85168f03174c4fb846d124912de38080c70eba1c6c6424435818e132c3c084b709f611c42368a1713c627dc2ec8435141636c44c2897312e2372221ac0c7096e1e0421a84150ec2212c6bb8a069097031c25b84f10f0211b44fb85d909f6285c21a84cb0e0e1c9c4b78971130625cc4c0899310961c6c5a682a911f12d36063876109962d3447ccd8f13e5212e50b86a10e4a01c40378a1b0fde196c3b88ce916b512de35080c700ae01644fd884b09ea280c66e89ef0e1223e438f871b140e1a7450d8b070cb625c44b989931ac2282c3d080c70eae0a3414989f31a260a143c184b69ac31c24583897112e6264c4ba895b127225bc4c189610cb617344e08063133e161c69385b116b6051429082030dce101c2048b3c969b0eb45a687be9a7f10545a4488d911a031a680c7231909337639188f9818e1054425888d8eae2d222b6c56d0de9212e4fd8781007600f42658a170a2e15d4239847713ee278c44689eb0bb208e404a872f12de260c47c84230dba212a446c9f70bb2278c4fd89ef0e1208cc393896f130622344f58bd583be352a425c72712de260c4c0807100de27ac6b789f30ee2)) (q (ReplayFast.packedGroup 6 0x1e345a78f249e5f21840b14f2d8cb631944994f2b92f62eac5294f2992f62eac5394f278dfa1d54320878b0f1a16841d08f25825a1442791c095099a108a790c97b052608a40bc8d5c9e3f1c0475f4d5d9aba3a4a78ecf0d0f453c6e2f185f115353c661228750877f02a41df4f1784522ce25d5c71717553c561498211041e02a405383bf82ea1fe42e085c5104a194418b836707ba0efa789c29304213c462c3866512063c3e4c8879e9e1b264c785c88f19dd3c2654e89f71d7d3c1e781865b1e0b2b6c5078ebe9e07281c75f8ad09e03178c38985be9def27ac3808ebf14c23bdc5318eff8bb63bf632a8de49def1c044f58ebf14c23bdc77dc6470b420c4c64d8ef9830e1e5277bc5cb1bca19543328a630bc2297a77ac31115493bce04e84469de308dc3954eef98ea2b22776c79f0ca21c046638ee11a4e19945718ad50c8e178439085a10d9e16fc188831307860ff2775c7170e953ba61f48ee783a21ad2772c2971dc70a545914ee18dfe284c75f8adc9dbf25ec3cf8d2714e2199455e871704822ae476ec5e70e913b0e3898ec29db71c5c5c54ed98e2e122476bc2430e953b563cf8d270cca298c2f38a5e9da703c458c4ed18df6122475b4ecf945e278c75f4ecd83c2134c26787f304e207d46778075046a026a765c1cb02ba0b9a764ca1b1d7e2b82763c3e9067d3b161498a7713de3afa761c5eb0e8d3b0603580670ac13afe3aa8eb10a1e14343228ebd99361e3275dc9ff00c10bde17b84230842023c19783871d593ae60f089029d6f09143a54eb5917e2d5c669860c9d6704d403e810501e53ac63aa878b0f1e3abe14486449d5b0c243f888c29d5720f44124ea982c63a9e400886091cf058c1b688e710c13a964e189e114563a845144ea390b6058a750c405099a15642ae8bff103621840b18105021a12a42118e9f91f6241a74ecbfb0f453a6e60e8afe9d33238c1b64e978aba315c26f8b229d2b3a54118823714a53a5651c822d1475329e6538aca9d2707941074e919596134455f4e8f878a0f3c1ae4e8d93722b2c4ed8a1115c628cc2ae855902c2057c745c3e707c22c8a744ce89147608ec5104e89846608c450e4e8782a604026f8c23b003a064a687cacf09a22b0a663ca7b151e25ec575463f8c7e186a65bca31145a37ec5124c3987960dea5a9c5870e16343a592cac709a22aea583c97b14f2349c53b498f95c22b9c56c89838ca6182a4bec15301fd25ee38682930f4525ce51b8acf14a22a944b5c3e9003a0cfa4b4c3d30a9a016c0ab869d0b7a11924b3cb53158d2596036802686a3110c22083a10a26049c0728351004d257e5098040925724ac4af876c92c72584289843c92c3110c095843c929b13e44a6495f8ede09d452e84d114b5256e01f80fe929b13f4020492b92561db2498c6fb090a24be2f5874c925b0c4c6f8492b950e134454249298fca331a493c757196d24663838b06922f1c2c61c49098e42089245ec2a3164900860328020803f019400f402380ca008a010c0130041007e009801e8047004c0114039917a00e2005c8bd0015210645e884080a7246402949059232245a418c94d1061206e4a6881a9003253440047fd929a1ff2473c94d11cd103e4b5840e8ff325ac3fc483d92d620f241ac96b1069204e4b588128b1b25f42c648e392fa238a43bc97d10ed20ce4be883290b325ec42c48b392f622ca43ac97b10e920e64bd8838910725cc44142fd92e60bf2481c98312c123d64c189049153260c4544881931e220240fc98f103d22fe4c78902835722fc0d54119917e0462042c8bf010922be45f88ae909b22fc4264827924e209a476c92712110efe4ad83be905b256c41646e792d21b9a460c9670dcd220e4b186e69103257c373487f92ca1b9a2c6c92b0b192166494858c90af24c42c64831925a1632417c92f0b19103e47a840e877f23b41df42fd91820bf20d5c883035520b644081aa905321fc0d5414790b2051a08cc857023102164188084904f20bc042481f905a0212029c82900a5206e41380528073207c01c4819903200e2400c81b0071002e400800a8ffb1ff400547f98ff2002a742c7630c45308632d8c2096171d8c5854c578e0a315a59ec01716793a0e3958aca9bcb1c146f24cb78fc632da740c76304c9395e3868e569873161c61c4e3d8e0a1ca2192c5e5064937e611f8df8994b1f5c6524cc18bb63302662c7e5198933661138cd898fb08b463e40ad802a02b20ebc06903ad076603481d882c7019c0b1416580ce059204dc00f0135075603481d4815f0054057417f802e05fa0bec01702f9060600b8180863f006418f432180320c82184c01106112d8e0088b628617004418543eb80d60faa010c00d0041007e006801e87db01ac1f64023801a008a04cc00f013131462f88c509baf1f7c71e4d9380e6375a6a9c47d1b252e762f08b9c96cb1bec6a948eb8e3e23aa1fec07307f91006039840087ff01cc1ff41dd80e207720cfc19f16c905ce03781729c4701bc7114e7f872a0de26efcdf71bbd39f619485c89cf735ec3d04e7986ea186273bc6d1078e1b6273ac1cb0d5d38f63ac86f71c7925164ad8944930326043954e7388e6117a738cc330e55321e38f8c8698d71c7c6354e6f92da396e5dd8d26911f25cc447494193062502411c7191a35205e72f866b00a6) (q (ReplayFast.packedGroup 6 0x9bc77c4b8582be2084461482d94363c7c5708a51046e2b0c567882d1ed22a945c285df0e512e164ba8c89159e2944570882d0e3e1c0455285df18ea2b9c6b484cb170a25ce5678aa507d2104419b897305fe39be238843c98eb286c77d482d83c208dc50c89bd0822105c2e585e10bca1ca45738aa512de25d44bb8d6907d208046448db70996134c2678ecd08e228dc00e8f57119200e413881d3032e18ac416461f885e187c5668a03148a2b2c52e8f1f046e2b1c63a8ac50baa19946f4cda70e5131d63808c751bd2264c61987290bbe176c7778a989bd3280c6938efb159131d62e585e10e5239bc564461f885e1c0430f8a6713ba28545278ae9046e31d456b8f210baa29f4394897512da25dc4ce8c89177636dc3d1879f18ee0a3414b82950ca2196c332882115ca2b7c31d8de90c761c8c56b85d513762b0420b8aa31d9e3d7c51a4ecf918600747ab83d70daa072c6f84c759582105c63a8ecf132630cc39485df0bb62a8c572892511d6321c7b34ecf8e3e351e5ed879e98eb26ec50a89dd0b9617842f2872915ca2a8c4ba896d12ee35a41f48c89177636dc26985611bca1e8c3318661052e208442d88c302c600747ab461f8c3e299452d8ef71471187e6a38ecf0c3e264c4c889971a9e30cc4548db718ea293455f8a1113b6284c4dc81e11dc23c447628f0515413b163808411062211b47624f05881610342c3866503c2175c5a985af02ee0c743fc8f4d0fe2209414b825b04e609c43f98efd899e3bb263ac7010e4e17542e685d3149631d451f461f8b461c043cf8f070ca2191c30f8efc9d9f351c76789971b6e264445489931866353c2e581e10e0210443938a4d157e3c847708a7b0cca161c7888b530e4616bc0bb83171e0a0c442368b8712c2110c05a809e9e0b102c4dc89db081a1fe43f88ec10b4607842fa8aa10c8e0c744128f4d052e096c137827304e21e543f984cb1ddb0f8c2ac4ecf8b96168c38082490f461e7c63b8f07052e0a5432886650c3e17bc7768f090e4e25bc4ba8977040226746448db71d9e3c7c5244ecf846e2e9430f85cb03c2104476781871d993b3e76086470e02105c2388f531d9e2aec4eb801d1eb13b160c3843c9a8f351c7828993132a265c61989591b6e3d6c7628f69924a23ac63583d31ecf055c2a64ec58e023b145098a4d15423b8477d8ae30caa17741f486ad0ab218942658f690b413bee3808efa9d8b259438f84110e4e1cac67b82271d2a08dc51f8a1d0bb211c405a8a4b08c6038c6438ec49eb72b547788a469e0b351c3cf86511e0a1c7c2e04f3f8c8e1b3a79ecccb07f93c163cf86510e02281c78386471dfb1b3c0c38ccb1e7d3b160a6854c9cb72cec06e4d479dfa172c3808e5b1e0617842f28f051a8e264c61987271dc1351e20887010b96078412487a31dda3b14393896f04023cf421e8ecd062616446a38f3e9e7b132c0638d691e3e2a72766c7011e7a110272dc5cb1d9a2afc55c87270bc225b472d8abc9d9b10443808efd0b963d6c2f085e51d9a3d9c4c98995132e30cc4ac8db70e4e284c5508ae307d219542ac86ad099618947b5c43d1ed31e541898c9a9ecf17dc3d18b071ecb0a347b1c0b5047e086a7adc5cb082e2b5450387271bca25b432a8bbb15a61e8c4bd85ef18260a3453a8f5b1ec31bbc7afc23f1eab02d410f4efd88e211b42e584171eaa3d6c2f08ecd157e2af473787269d9b3b345268efd14953b3620b8ecd132626544cb84b7186625646db87271d8226e45198aa115c600741f486550ab23d5c35684d3099e232431580389d9b078420b82490f461e7c7768d27052e0a5433582370e4e26dc50689d9153e28c457f882112de25d44bb801d118a08046448c451b6e3d5c1f18ecd0aba05845908f5d84e207ba766c8330aae3b340674f5b8b962b5455c8a47140a27544d98a2d0bea2a6c11b87271bca0074323897512da25dc328866d0cd626746448bbb1b6e1e8c14b8f5995fe23147ab83d70daa072c0c94f578ab2133c7304f558b961c0420b8f030bc23c147a98add136a2aec5248a9d1e8a28bc3938de51ad200744ba8661099e322419f83411cc20bac19088cb11853d4e38087550c821e2c0638186885f1c0423787150e8e1d2c2f1842f15822b345338a4f15da2b5c28e8f519e423afe1208a7c885f1c0423787150e8e17c42f185ed0b961d2c21785191baa0c5c75f8a1b15ce2b6478f8ae10b0e194c2d7893b16da09144b94ebf9d7e14745018ac9158a3c7c32d8ac70b0e16bc59f8995160a09045394ebf93fe2af455c865b1e3e2aec2c385af167e2654582824114e110be380846f0e2a1d1c2f185ed0b961d2c2178a69147227ac52f8f071326353c75f824114c2294c7a7c17916a53d36206840b01de2c027a5c01703c22e8c3fc8cef04e62062217c42f1436061c380846f0e2a1d1c50d8411087a0c4c2c88f3f99361e52217c1e10e0211bc38a87470bc617b47838993111e3cfc21781869e933d1c1f4824114f13d1e1208a6c9e8b2b6c1f48a9c9e87220c25384a91e2216241bf83ab01da0db447087f29e83178c2f68f1b07d22b4a79fc46f0e021c543a582270e8e10445b28f3d887a021c2c881f11e7709bc3ca4f078f3e3c1c693866515a53ce65378f378e42170279aca611e6719447924f31955a349c5574f258dfa1d5432086190f16) (ReplayFast.packedGroup 6 0x240c253842108461574003804b0c0a0e0404b88e69e733ccc11b8ab31f0225b45dd897b1e721e7a7c2c4cf164131d630c8c750f213ce63288f25155a3cc43328aab0bc23ce27c0c7290b9617542ef8aab152a3a9638f8b8e877f0efc5598ac115d2147438a8ea50f4625ec1468f7d14fa28d41208f549d4b1c5428e84cd080a264c47d8ce5146a11f437c8f72877f07841df8ea50a3a148c2908aa7135e27444fe8abf0dee3dfc57f8821118a3e0c5148f811ef6025411a81e10aa6138c26f87f304e207dc445889311022f3c6228425195e0bc41844f818a3a101c2048f809f071c5423e8eb69f0327444d787f49eff0a543d086510cda3dfa76fcc8910913a963cf86511d4a2afc37b8edf1eff3c9455d4f71978e10a2752c7a3051a09247528ab1198e3df43918f5f14653a963cf86510f460a5414b81e10e2a1bdc7b88405099a3df47b9847d1d4a3c94490891f145e220c47a8605094d3df6266840503c208d404a8ce511ee240445f8895095209340f84f7b846a2f2604a8bc919c93dc637b879f0ca225ec5378bab1ee23c945564f718bee19947b88f30877f1bf44c888f5132607841df8ab11372276c5088abf080a133428e88830952129c0768f7981e203bc1b081cd15ba3c563aa8d74839b0bec4c888f51332334c1b283670bfe1fd43f887f315fe09c40e681aa877f26544ac899303c20efc28e85230a422a9c4e889fd13fe3de42e585e30bda17c478a8ab9157a2a5c55d865b07d21ab435a87550c82069c0e8878d1042326c4a3837d0c6d3de638a888f03c21d1c3a4847d044e352c5144f1593fa27444d789931a9e26442e585e30be22ae454b85871a3e2d4c481831b081220b21dfc9971b6e0efc5538f1515761d5479386410bda17c43c58abd152e132c4994f158e2a264c44781e11e2a11f451482351a953dde20384090fe13dd626f8eec9e2b265c6db8993096e07843a3874b0b96178c2f685f1048a2ae455e8a9714523c441f48933003a10641a043bf8e2a265c6db899311f60efc78a8405099a33947b9847d08f215645178a2507d23c9c2f68a309ee71d1c3a58edb048a28842f18f2114593c564fd8aad1e4e3ac42f685f109962abc4998a94877f1c544cb8db7132623ec7b9847d08f20efc11382350e92289c51285ed099a3c164998a30877f264c47d899103c23bbc4cb8db711ea223c5d183bf080a13342548ce50aba03b407880ef138615a62b48162877f264c44781e11746265c6db8ec113223bbc6ad8995139e289c54a83bf1e222aac2f18bab1e2a29ba1dfc9cf132e36dc76089911152264c6a78d5b132a07842068f051556178c5d58a6f052608441df8e929ee707843a3874b1ee610142668f1119ca09142f18a2c9ee7178c1208aab1e4229ba7b8c5e715553cce0f08a4f1482290c20284cd0a3a3ccc5268f6f0f3e19447928a491e22349c5238a4b0bc231ac6438f3f0dfa3cf27b7c993132e23ec6198db708461084393872b19ee15642ae80870666089c74a8a1d02ba28fc23d8f6d816a037a799ca430a3a290426684050dee3db45248f6f11ee2eec799879e9edf1c547b8874b048a3dba7b8c47d1edf108c04a8a1c9edb27144d189e503c23c445238f6d132222a447a8eef19a612a425380ed01e203bc1b283670ff220644128271052a09627b6cd2712f6292c51d85e717553d9e28c80a318813d6e77789031eb310343fc4f57876e2c8a63ac36118e93d4e175832095ef1c8c57b4f4b8df63bea784c3e90caa1ab277dc46f1def1c543a34ecf940a27545914c75899612aa30fc32f0ab110be217861f0a3231d456789d3159a26c45008a03148a2adc5658a5d1e3e08dc2928527158e3b3c4928ef715893b3e0f08acb046e280c50089b113a62a642ef872912de25d44b682011dde25646448ec517762b147678efb15913b3e562871f15962a642ef8a011362274c20b86550f422c1414a8a731042200c46188d306423c1c515801d1d9e0cf41f2830a9e0f10442388ef9816a118a63ac61f0a3210bc63a851d0a46148452189ff14b62b0455f82371e3e2aec77c892508da2ae42ea86650b0e1ca44ba896d167e2eec2d78b05062e29c43918dd49df327fc78f8abb046e27f44e889af152e177c395896f12ea08044ac8b3f1df22ae47838abd1df7178477d4f0787d219547674ef9840207844fe89d1135e19942c38b530b5e240c0bb831b104a1fe403d81f298eb187c28c842f15d626f44ef8a19143629445768ac314d23c7c11b851b0a3e2b8463a892515b23bde2ea872912de3b144ba4c7583c2294411b8a1913be26f455285df0e5625bc4ba8977040225646448db71d8a2b64777803515ce178463a403594a22a942ef8a1913be26f41f48ecf0cb22084401885b1186234c01a4eef8b1625ce2058902806b2a941f48a510e02105c190833f066e25cc00e830b099600d4770c1630ac53b3e2ef81e1046e1ad435681d303a218a441087f304e607ba762cb3f03c2161c481840d081620b42d88669160120b60bb8b008c3f10bc30f8aeb159e286c5288aed158629a478f823703c22b844168ad90baa161c394896f120610342058ecf1d8a2a92767ca69046e1754394896f040228647708ecf15cd3b8611b85d50e5225d459f895912de08042c38d6907d2194c26786b50b62074c7a54ecf83c2286c380864703de))))) (q (q (q (ReplayFast.packedGroup 6 0x20844128aff0fe63e2418287f91f6f10240478bd8860b101c18284209f5b07844ed8a111f5a222c58888dd04223aac03e825a9f5b078443381f1011e276c5088eab1f5a2262755c2111cb23aac0564fb18e463be27d6c8a904b63cd412c4fa990b621744108f8919632ffc2ac497d92fa32c41148235102a354e4f78d5313c535f67c18a2e92fb3ea47d886f712fa35f43208a0f0caa282a7d4cfad1f521e827dac245048228827d9c71517e53ec637b87571f561e2a7d4cd231f513eb64c9888f1f5a3ebe1378cee9f5b1bdc3ab878f1f5710d45a54fa98dee25f27d3c47906bd3e9635786ad03a23a2a7d1c5ed0e913e5e203858b11053e564ac88fc99631bdc4f3897d8eae32c2433c1e104e6025c0f84253839a094c4be8ab315da1c045748a4f15663e5c28c8e0d017f293c57485210a46146411b872b12de08047c3896d162225d4644899d115207847ca879d017e09cc419c1f1020e096a05fc6510402293c5748237137628544ee8ab303e6219c53e8211041e396403a817915fe2b5c4198b210e3e24942e4809b15460c5c05f8fa290cf2acc20987231f3e219c5594fa387c60cfa433c7231e0e28d40fc8a1513ba199432a866d15ae20840298925110a219c55181d703023e8600e81909f2b293c57482370e5625bc100896d177607840f78b0514fa1c8c5598f07146a28544ee87a1052a2bfc5278ae904023e1c4a08237082626ec0f0827304962c840f980891f2a3e7e6468ade9f2b3e642c58f949f3318341c286129f2f2ba45598a4f046e1cac4b68bbb1e5725ec53e879f12de08040f086510826285c0f980871e562b7c3b086230c360dcc2ce804109fa1112795c6511a4e19945728ad71db3178479b4ebf803a0d02706c5d50bbe2b5c4928aa292fb1d5c4be8a1b1c8925f679587570dfe25f47068237142632c2706c6ff0eae13ec3c5841304923afc7cb85191c1a334425f803d00b22bbc76c84449f2f1bfc3ab84fb0f1639147a8c6410c8e282c6938a0e9db3190473f4ebf8dfe1d5c27d878f04de3c324bec6ff0eae13ec3c784130492279c705828919362d3c4be84c684a707341298ab3149e2bb437d8ed91ea2146438a846f1df631043a580a31f2e17b42f18ae515ae196c5828ebe9f2f07844c98d5b04823c4c53e4f519ea2293a76cc6fb04523b627c6c5e315ca196c56b4f5195661bec38a846f1df61d2c2f18f5115ad3b6611a8a7d1db228d27c5c039121e13ba129c25314363a7455a425384a63caa79ac1bb183d382e3ab878f1c16130a795c9fb102b1d5c72242538dee1d5c0f08249082613ec3c7878b1d3a00f45b2825315de205274ec6f70eae13ec3c7878b08263834320864d0082047c09484c7088a10be1e58e7e877f3e3412d425384de1bdc38a846f16ca10f43a5808702520e8c113804103e2348c74e41cd885e07345348a3914ce0efc53282530e4e1cac2e585d50bbe3a54792ca5f14ae3b561938e0684a7296452e8a5b099a101428e896f12da23d45dd84a9094e1e8c3cf82530ca2240c792860514c10efe52c8a5d14b61334202851d077e1bdc52e8a5b0a3a3cac76a8f350f3d0efe37b87151326265c47d8db708420bfc79f87470b4211e432383be9e7f17c42f683bf94ae24cc53141cd885e0efc5668a451e7e2b2c11b81cd112a25e439485df1f322a620e6caa9148a2adc11b8acf03c23e2c0e681f3156e149c2928aa9148a08dc202808f1f2d3e762c48b009f37149c2928eef1f293e6652285cb0baa3a945624f97940226c44e981e10e5625bc4b68bc312062eec21082f11f2a2b1c71482569f2b1fd47ca8afe839b291411b81e103e62aa455b8a451f162b3c04a8a2b039a1e8c4bd828d1f273d8c5394f27816a086a0e6caa9011e025c11b8ab7080a28044d889d303c2264c4c88c33110623d439484a9094e172c07781cd1e4e2b1a771c4050e5625bc4b68bc311ea2eec21084a9094e1e8c3cf80ef07020edc7714f8b948a3e1c37e8a011362274c56784cb09aa13645908ef112da3e4c5dd85250a4e3e2c57f8ac71f2b0a543368b5a9e77191c79d4f939402274c567896d17761e8c3cf8f8b052e0a54563866b15fd3e4633a85be9e7f10bc1df8aa9156e10145228acd159e078438a86f71e7e3e0c515809517fa222c4498bbb11022f3c622842508460bfc2658f8b158e161c56285e30e8e168465e8647003a2b24066865501461e84582828d044a29ca7c7c65516093e3645789989f17280c7584f7f88fa1d2a79fc715044e08d43a5847d14553ca6794879f1e73178c2f68f33958a196c56443bf83c210bc1df89bd13be28645288aed156a2b0c20284cd1e662bac11b872b12de25dc5e1820111ea240c6db8ce5084610847c38097011e0bc479c851f0ffa1fc443087f302c60e1c2b142578dfa095a79cc2f1094e0e0458c4f33956a13342028a5103c21bdc7c18f7b146d0efe0f0842f1e660efc11b8f390a3a148c2908aa7135e27444fe8ac10e5625bc4b68bc304022eec7bf8aff104a3cfc4818f871f12108421182f1011e1fe27c4c4e309be2c827c3c2371ebb07847ae4f3f954e27444d7840708121fe279ccf33046e3ce4395896f12da25dc5dd8db70f3e3e1c56086510dfa3c9455d8d270cca2af455c85e118d6321c79e8f3e9f0f1e8c14a82971d821e7c47a8bc303c210142668f7d1d42) (ReplayFast.packedGroup 6 0x9d428c852115fe2c840d1862f04be2b74073876119a1410e6b784e51cbe410c51989c31342412614a8297209130b63808c2ca0931cac4b782011eba2c8457f85212055410e149828d2092410c825cf63139141267b189a6a08b07847ae81f1100201dc42a80f4a08710546b784cb0526078413a9045052e0a5472f899304ea1dbc3128d6f09ca410c3cf902b0ca2205c5908f5d112a25e439590479c222b72822ca7b14de1cac238896f0e02080471fce3f088140ae4c9892110ba40ac57f50438e460a5414b85190a423c1c57f8ab1164241067c3903d968e1caa817c99312422154427881b10b61484815cbff02c61582765c1cd1d962b3c5288ffd045208dc11a8a7f15d63f5451b5025826e1572811c30715493b2e0e68ecb204a2914817902b2046078413a903d0f46407c4c9503d83c209d409f825b1156407e44781f1012a407a815d02f148a125481e9023140226c40f08275207e40ac3d0503f83c209d40dd82591e1622aa81ed02f148a28044d889d3092a408c81a503b903a21f40ce503983c226144bf888f1106237412d82590c0e0674019903781ea023c0fa503583c209d48188c272057264c4c8888f181a22a44338f5d1ade096c274902b109e1fca818c1e104ea206c4108855206235bc3b784e909d61fcc819cf5d03462e9c445503183c226144bf888f11ba40ac12d502f948a078413a8acb046e3a0c4b7896d181a22a45dd876f04b21e8431285fd0ca23844563502583c209d42708d6f12fe23745dd825b04b21e843d181bb204a409a816c607033940962708d6f12fe2eec3d185210a461e8413a81e111ba09640dd825b130a223c47d8495200e40b44f289c5204940b647d90070f46148429187a10376223c24a81e11e1608d47ec89e11386409640d885520493be638b841508fa3be2813c5210a4613846b78985111e23ec24a81e104ea40a44f289c5204d40a624a9028a057078443381f1011e03d2814c4e11ade261444788fb03c209d47fe823713b62844813caff183a401c812c0f5203b025c0fa50078812023c2114ecb839a0a5c14990071d962914539901d204708d480f5021967e21fa80fcfd91455407652281e104ea3f64515809503e222544c58d6f0ede13a4275827503c207c44498c45048228044d886f918a22eac54c85ed195e2b240b286331d4d3f567ea8f829d970a54149829704ea13846b7898512fe26244478bbb1b6e3b2c67788a3938a279439281e1060a2084451823d203702540fa4ecb9ffa08d411384e11ade26246db898712b20a4c1468fd914421be45d585cb0be217b42f18a25146228b41f4865b0d6a3b2c2b150199442405e37c8edaa00f0a4c1469007148a293451d84e11ade2614619872b19ee089c80acf271439401e8038acb202708dc808c72b201f08dc806c275201725bc1008ceea013067412f500785263ff41139005846e08d453d90039ffe28ca800c55d0f3e15640ae83b105c6208442d828b0206058a7ffc28d1e4d3ff62708ffb9ade39164c28cb1911e2daa182c5211961094e410830515fd07360e682531c893fe674585589fef298c7fac65b14bd3fce530865514c53fc62f48c6a9a3311ec23180a3016a34645294e4594ce1d5c4f58e449fdf208457f8f891fde3f8c5ec4fef8126022c182c7f3060a1fd27f6c1a304bd3fae19385c89fbf1ba47af4253839a094c7ef8acc9fd319945634fdf8eae280c7224fa9828608424becac90caa2b1a129c1cd04a625f45278aed1f523f7c51a4fe79f1233947f1c40708121fd27efc09503c208d424a8fdb15d23f7c0f88893188a222c5dd88dd1122267450a89dd1fc6096c12c87a30f4204fc0dd85190a42105438a8aff183a3f9c65780cb1546028c23c84629fcf04fc0b0855301ea10247bd4fe580fa02ba7f1c28d052629f437c82410e2e08d45d5874b0b9611e4551801d195e3b2c0c94fe18bda178c5728ad71abb196c0bc8d5d0f413f7e37c8235012a07840f98893188a2f3c4458bbb162222444ce827104e609bc4dd8a1513ba3f7c3d187a10a4614847f08a7d04223964053882115fe20943fc87f31f120c127f0c715046a09045d5874b0b9611e4551801d195e064c0ae81cb05d13f7e146829314fa0904171815d1c2a032a7edc095046a07845e98cf69f53293c7d482371fb53f76445820117761e8c28c84150e2a11f42318fd7016a29f27d4c495149e3ea47edcae91fb31be47c14fd79132264410887a317cf028c5f34fd5848a3f4e3748e029f5326ec50a872b12de08047ae89dd01763f4414a829712da2eec4bb8db710ce3ea24bec25312fa07327dec08f163125f64be8fbc9f831c4c56c4ed78e2a11f476b4fbd943620524bec75712fa3ef27dfc721016a3f1a4becfbf12fa08dc7e04fc788f60c9c2324fbf92fa078424a8fbf1f821cac4b7896d12ee08045dd8db71746219c7ae81f3012a3f147e38fd1052e0a547d4ce970a423ee274bcfa902c63a5a7e8c1e10e5625bc10081f3012a023c7ae8867174625b45dd8975133a22a45ad87a30a4614847dc81b5037606fc0c58261031a03d42ef8853102600827e7c06500d2064a7e6c21114f53f2e07384c29f9306d40df818c9f731cac4b78bc31f713f1e3ab89c11c893f163ab80631c893f0e17889029f831d5c5098e449f7f1d5c7dec9e71c893eee0dd82609f73)) (q (ReplayFast.packedGroup 6 0x243627688011219202e7ae81a71016064a041c083121f39c44c2408384ea28044d881e11ade1dbc73888ab01060454418d03d03e1020e1c881e104ea13b4485890f121a213c01c8f5d034618bc445889504be25e407a8e3d0012020c2ea883111010d1e765849503c2073413a83471ada29044f289a308263c7411390990f46264c4c8888f181a22a46b78e5f0ede096c12c84cb09ca068c40c8835213e293437d9083143a08ac6008a3aa1071bec20984892105427e11c9096a13b01dc0fa5099844e417c2b28a4ca0bf3a5411c907314393c7613a8f1d106627144f281e104ea148c290905f130a25fc44788dd177607c412d82590f4201dc79a505f8a32078413a8d6f09961544805872b149a1bec38a846f16ca3bec21e8dd5010e172c17f8317068a07c451f889119120cda6b6d05f1ada089c1148237046a42543d189931322223c606841303c209d46b784cb21321bec84dc46f2105426653d88b71465425e0fa8077013522de50990591e4e150c29f88b6a12b159484450938e2a1d2a844ca7b20e628ca6b6d05f0826125413a8833209a416c13a8f1d166b35bc265872503c209d46b68d29210e27b438a846f16ca3f5c0438b349a5300c45d18d29134d421e29182750ede40cc6b784e5106607848458801000a00544e48855042203d444c90619152096a6b6cd6f0aa6146426581e104ea421c830806520b22d9462089e1010e028c6b680cea0c335bc2a985230a3209d43b7903309ca20cc0f0908b1002001400a801310aa416407a89c304b6033c2ba88aa9067078413a8832a09b09d4844905b092a09d46b784cb209a3c7483089b918fb31f44d3508984ea416c24a82751ade132c8268f1d1ade09d428c855320c2421e631905913414186843908b0e56276a82fd08920be08a411a9060a0bf078413a905f14de4244419ce5f130a25fc44788dd106542464fc89ad092a078413a90910f46264c4c8888f1ab6303445482111ade096c09d84e5208942464e789f9135a12540f0908b211a303451384150e2a11f47eb505f8e2e273c4fc89ad092a078413a905f211e42343d18993132215d44478c0d115235bc12d824109ca1be48228749027604cc06785f1003a2a52847ce5f15f6394a846c5210a46078413a908b130a25fc44788dd177607c412d82590f42022479a508b8a42148c0f082751ade1dbc27290331642207457f894921161e844c98991111e22a4822825aa11719b43318634a0670784819508993f226b424a8ab1046e1cac843c1e104ea25bc4b68c0d040222a45dd8d6f1cbe096c3d184e50a4641121a3cecb039a0a4c1a38a411476421c8328a4c9ddb13947765087a08e421611382390526418e14690151475411e13a900b0e550d1e76581cd068e411c83186fb052608d48328f831441420e83a8440a1031e7c83fc993111e07d283ec46f1db5418e1a3823520c541ee590906b15fd41de37c85ed1755414e3328ad4a08f07341248ecb068e08dc558829314f608d451990731422276c1138295052e0a340f082750ed2411c447907712fe26245dd8db72002132c8295077846e08d45589047111e078413a8d6f099608d411b9053a0a641da83cc85d15fe058c1ee8560a0ef08dc82b9075810e07d2823c29314f628cc8398a1113b626e414a829704ea26144c9876f0f3e18943288817208d41ce28c9058868f0d1c8214eeb84821bec775507193922734120906f8e2e21421a3c293068e27e483289eca0db1bec600c71718010d1e6588346a0d714841828bff09ca3aa42b045ab8c0206721a3c8ab130a264c6b784cb16d622444458893133a31142d58347002a004c4e780cd20d3021c5b24347800235bc27282750ede397c24a8e69068d0006007800d000203321a3c79f0ca209d43b78625052a0a4c14b8495102e16341d48c770cc20d1c37d906514ee29e453a87610bce2e6c30c86cf090a419e1b983fca0cb1c5c37d846f171540be40e902b929218d21a3ca6f155a1c5c1208761068d163614a829710362bfc42a858c868f19441d48c770cc22aac55785e70b7e1b3c30c874f07260d1c1fe4e69852a0a4c14b81e10a42154c40d8aff18c6215441f8b210346097c07a8fe51cd116ae14985ab1afb273c4e485a5138516ae24a8b6b1122267444589851ade139426582750ede397c4c988ab052a0a4c14b902f1afa40ac3cf90630b1a26844d385a58e2e3b422c6cd6f09ca09d43b78e5f052a0a5c0f08b21102e068c0d3825f01ea020c00488810b1a16942d5818ca0c70a4c830ca6f20bf3f545134d7d852a0a4c14b81e104ea14642908aff20ba1bec82f8b21034618bc12f80e719a21d846be505f93423f544d3505d94de3be4513504384ea410c82dcf0b130941663918f06a08709d46b784cb209a3c2c82150579562104c82ac7010881414e5588471146541360f08275142227e4209870100ca01ac395896f12ea080464481f1010e111417f831113ea177c1a0504383c2410c826800f001a00045d1905191263114066504da086264c4558d6f09ca09d43b78e5f052a0a5c24a81e1209a005400989db0e5625bc4bb8201188a3d7482280cf103a097c2a9887d0f3e17f40ce504d96d622544bc8993115609d43b78d6f09ca132c72f8295052e1cac558904d0f3e205c56e89930f3e1944827c6251c21413614a829703c2) (q (ReplayFast.packedGroup 6 0x26943b8876d04de09dc13c862505c605ac08c8921132630a208cc9eb18663f7c39385cb0bbe386452b40bd94ba13844f489c7134a12c45328119017a26144bf8c0d11f6356c5dd87a10f46309c28c8523082a1c547ea8a1f1fca294c0f282111fae3964053847915fe20947f187f914ae0c0c2104fe58df22eac2f685e31fed3f5638a84151df211f452981e51fad02f652e84b114ca046427089e9138e26943b8876d04ee09e47ea8fe50f46264c4cb88fb1ab636dc2ae855907161fcc8508a5303ca084405e8f77084542862708f3ea00b27ac0304fe594ba28e42588a651faa13843b8827904ee1db408c89e9138e269429185211db2294c0f28ee90f42264c47d8d5b04223a4c053817504a53ba652e8715082a1484291862513d2271c4d28fe515fe2c843168a610df2323276cca5d0a42148c270876d0c4a1dc413c827713d2271c4d282411db22c8457f8fe50f4226544ac86f918a22eac52b85cb0bda3ba45314fe58ca219c4336866314be298453187610bce40127eacfd9143d04662708a390526294c8368985130e25fc4c4898b0aea25645dd8db71faa0c1408c8f3f8df23cfc5d54119938e0a5414b89e9104a20f41498a5309c21e7484a908b04f2024c0b081191fca032a84ac2410df231445d58a570b9617b453183e903a61ad2845c9c713d22bfc4d28b211db21be45d585cb0bda3e945314fd59faa287a836c29314a6090414a8297051a13844f489c7134a1dc43b6826f04ee09e431282e302ba3b645908aff0a42157448e8bbb0f3e194433590679c22298276cc63120ee298a258ca5d09c227a44e389a50e5625bc4b68977178630345dd8db70ee21db4182827704f2189425887a10f4619442918ed91e5219c4336866314be298453185e10ec2401630c86cf190e31ac8334f298e5625bc5e18fee9db31cac4b68bbb12de2f0c4bb8db709c230343b683050ee209dc13c84b10f46148c3d08651162227a44e389a5185219c40df866314be298c76c8ecb9d26294a6bec5e10b8130a6182882120f6216c1c58ee0896313844f489c7134a0a5c14a8aff16420e3c7f184208107073404184b114a230a455a90a104ea343c7654c299a1e35bc4c48db712fe22fc4c28ac313be26f456781e11ffa10141148237046a220c53f8aeb146e30a425384a901da03c407788e785f615a42ae44b1810609240e687690962089c4738a4513ca271452184d1214a35bc146829705260a544c2897f131228ec47d8bbb1b6e35f45208f2920da2932794ca45148614744e289e5044e08e48004d7d8a3a089c2028ce52001239e2588083039a08a411b823511ce3ca455b8a73159628ac2d28c2915521e8c26b8d7c9e5342945388abf1452422c6148e4b214535f661b8d6e91cf12c411a82370452020c0e688e7156e29cc5658a2b0b4a30a455484d71ade25fc5dd86f91e51239e2588235046e08a41138083039a239c20b9095200a35f484584d11ade26246db897f17760a5414b828d0ed209247609000a11729c42d28a28a00b12c41138229200941f653d905b9e4e28ca473c295052e0a341248769203e392c6b7898512fe262445f8bbb1b6e416c28e879f11ce27e44e7900091cf147447d829703c2101444184a709520edc30282fb01da10842ae8559070e239a82dc9d113fa29c4514900118531c5c28c8ed708fa02d46144e4b89c2392a80fc295052e07845588abf1d22276c50884050a3a35bc4c2897f1312220c45f8bbb1b6e129c254879f076e181417d80ed1006206c474886106da058c1bf855e8963020c0e68275096229148548a428963020c0f081cd04ea416c55b84b116d6222c44a88dd1776262c12d87a3093635ba258cab7052629cc83e87170482407c2588aa8a03f078413a84d71ade407c4c2507d956e0924565907d0e022dac44a898b12f224ac71e86250b96177c6398a98a0fb2aa426b8d6f130a30cc741505b8106073482d8833214a26bc4e889fd16d6222c44a8bbb1316422c3d1505ba0b60a4c85386fb16d622544c58d6f09a241f45384ea39d820c142ae8821021a3a8a853c275214e42a62688ecaa14f411c55f505b83c209d482d90a5135e27444fe8aa709c235bc4bf88dd177609643d087a3184e06ec2919030a14b134428e90a39ade30dc3d1493f89c235bc4c2897f18662eec395893f0f45416e1498f1d1ffa2a9c53784d10a3a35bc4bf8bbb0f3e1be45d585e30bda2aac32d8aae937f0db44748039137e002a78ecffd154e2ac4268903e9d97416c6b740839d96020c5288ab51e3a42861148237046a29fc57585a5146d426609d807d01e940fe4878d6e9e3b3b2c0418acf039a09d482d8ab514a2104c8238aeb04ea35bc6778891112632246228ab5068e28dc6558f1c9f83050409b80ce9e3b132c37d8441087a30b404382ff154a007465785570682172c2eb8fc10e8d0d1e37d8f8281073b2c24a81cd068e29145548083183e08a411b82351e3a29ca60fca011362274c0f08275210626144bf888f11ba2eec0f8825b0f421e8c613810700ee40fc09f8c1ea107078413a8d6f0ede0e44819890d0216045412d906583e2223c455503d8216096a041caa9052629cc0418237046a3c7656585a51455020e1498a73052e2aa40419065159535b61f2833e9803078413a8d6f0ede0e44405890d022204547298c6101a1) (ReplayFast.packedGroup 6 0xa340e68ae9146608fc3f18ae30cb62b54857c7211ea942b6490855d02c6040c3228e10839b1e8c14a8297046e315c8008ef112de25dc1008db7174a3a5c2ae855913ba058c3f1885d13b20f9c59040d383c2020c28c80d315662ac45138237082a1c8c05a8f8108c625bc4bb847b040236dc4b28a95047e1f8c55783e90ac6057459d80da81a7020c06987a1039a42ae035806714223b662b18dc398b63bc2069c0d31db201ac0338dc2a0db10547d841cd83c241b444781cd04e640720e6d06d18663bc451985190e46105405a846308f62a84234831713b626e457488fb200e12dc2908523092a07840e6891f0fc622a4571866319820fa457f8337183a0c1c07a8b2104e2096a836c6510a320784455906d04e6400412d8ae91466039c3ab84150e4602d426184c908d21e0c27f83c91c220de2836c49520da28cc4e18fd0a0db24840e6c5210a46146424a84150e4602d4231846908f60c5c8208ae913b62a843f18ae30cc60fa441081cca0833bc44ba8c891fa2004c4ee89cd0fc6177c76389d89fa308dc7e840d39db241040694ed998663bc476c50419db2400611b872b168e219a069c92101a6315c76ccf651465315e11b904097173a2c77040d381a6004400789b9085208dc5e38ba481a70a54290852301a608fc4e180bd04bb208474581cd90b63b82069c723051a034c7aa89c281a70a5414685210a46208442d81630ac63a2c79380bd946a1f8c5184083839a020c5348a39017a2964069825d17163b6212ec0bd14b228e41248a6504ba264c4c88c33181a315c495425d94ca297452d851d09a21da4124897b0f46294c14b829504ba26144c48c331b6e41b43d1828d13d2271c52e8a1f047e400212eca5d14b614743d18295052e299426889e9138e2694124892b0ee218940d48279049e097411d8e3d18b6419a12eca6513d2271c4d28c2914b9034e04181cd14d202f452c8a3904ba034c5c5c9931ab62e2a854c2770ede068c12c4f3f8cc63b9a774c297052a2bfa5c5c6fb0e2a11bc77d874b044e090452982931d2605e42f18a5e91cf15742ac816307163a9a069c083039a29a405e8a5904ba104c52e8b8b01a6239a1a2cbff07760cfa069c4cb0df614642a985510e2a11bc6208efb16ca37543a5843d0146172c0438317044e034c17f8345143e295c0658edf066d2e2e05e8a59171626146ad88e70df6146438a846f18821d2c05182270482294c771c1e51e252e2e05e8a5911ce1bec7748b050e2a11bc5c58a5284bb020c0e68a69017a296451c8a6504ba264c4c88c33181a3b8c2658f3f143e41b611d872a9e7f29942098a391e7e1c9a827c2ab20093cfe2ef906c9dc7299451c876d18af1894127872684bb020c53281cd14d202f452c89e9138e269452e8a391e7e08ec395896f12ee30cc6068db704ba25ec3d1879f1c12294c14b82950ca2419c2728c571dc62bfa62bca690f3e19443d1828d14ba0ea462b8c770cd619840ae8a5f14c2298c854826f209e1dba854c2e503b6425480250a18146242284ac0b71211419e3d18295052e1dc43b68559060a09dc1c58b2284bb28e411d872b12ea26744b788a9181a12544f489c7134a1464291852120ce1394273908b0f42425457f8c1d164209dc3b781a304b209740f480f4a12b08ec33890a114be177c4928a56a117104c4f489c7134a0a4c14a8a5315fe1c8c59082770ede18bc84550678a42148c28c8a3904761cac4ba899d12de30344f489c7134a1dc43b6827704f2189412790950f4219448508aff164218b483350a1836a19c40df8a5f0322249400e8a56a12b1484291841313d2271c4d28293052a294c57f8723164218b4845ca610e023232836ca571fcb121c6164f3f943e299405e8a59082631cc4bd87a31eca294a771cb211acf09dc3b786250c5e419a639ca390a3211c482c8a531d2a0794149872b12da2c441088e93014605e4231871f14bd30a66b38c28849f172c2ef8a5702331c0463940bd93d2269452e8a390492138405e8a5b0a3a101408c8a651db2264c4c88997181a23d46db892b0ee212a425381a9070a09e41278039110623a417d85ff06da0eac2ac4ed994b6297428e88e792f61e7c7f28a528233101428e84e113d2271c4d28ed90232264c4c88997181a23d46db87710952129c13c80f101de093c47388829db3101428e84e104761cac5ec896f012630347718e1984ee1dc208cc51d0f460a5414b897b14a627a44e38a1f1d4208fc48f8c0d023102f652e8a39017a386453290a9045e294c79f8991132e30346db906d1db2428279fce1914ca28e405e90a9045e294c52e90ab130a261c4c48db71e7e3f943d04f3f89c20c144ac822f14a63cfc4e3829713d20a5457f88fb045e294c27089a50f3a425484580931fc6108a855ca39017a42a41178a5314ba3864532906d1db21e8a854ce19143e3f645324ee98ee21db413b82791dd1429e3d18fdf8a323be270cc0bd044e297451c8e950476287c7ef90a71c32264a853ca1f14ba13844f489c7134a1e843d186510a32148c20a8723016a118c234847b14ae177c393896f12ee30346db87710eda09dc13c8625185219c4336866314be298453183290bc21d84367861921470e4c1fe4fdf943e04644c28e1998661c9c2ea85df14be295c258c4151f7d046614a8297051a287c27089e9138e)))) (q (q (ReplayFast.packedGroup 6 0x8d47c28ab3135a27e44e78ab1154e33dc3f18c5712de25dc55782011b6e198467d8ee916423a2c26785589f0b1e8c7be8fdb157d07363d1879f039a2acc4d689f9139e2ac455382370fc62abc2ed86611c7a3ba44b78977040236dc7c3904909a63e12824c9cf13f226b47e8c7a3052a0a5c3cf8661103621840f090b71d4609cc0f841cd8f46073426684e309be26bc4e889fd157e08dc7788c33209107363d18295052e1e7c0f081cd15d22afc4ed8a110fc62b8c69386611dd23a864718e97880a3a84490891f11f6220c47a8421094e0bc41c0836c839b3bc40e689771b6e3b02111c51d0a4614844d789d113fa290c5608aa7157e3f6c62b8ef120023f444bb82951dd236dc40d8f8910c21f8c0b18abd1d16158a069c08301a6088c3d1879f052e0a5474b8a4f13ca268c4e28a4d14821f8c525866115fe3e2485a823919ee2d1c7ae50b58f3e196c523897b14761e8c1468a1d1e6308fc8574e978f460a5414b879f09963a5c11a90b5156627ec4d689f9139e2ac43ab8cf718ae1f8c4b78aaf1e6208043308cfb15fe2c841be90c79936431637e86410f2542d63cf8fdb15d21f8c5718d2715ba194485a4e978f460a5414b879f03c23a5c55989ad13f2273c55882370fc62abc2ed86611c7a206c4b7897710c208046db8f87216e42f61398e4ea16f058c74585609d2f1e7c32884e31d2e2ba43f18ae31a4e42da74bc7a3052a0a5c146879f12f608dc62b8ef112de25dc1008db7174a3b0474b89dd1392270c3f1823f13b242e6857865b13a9088e26581e10a32148c2908223149e27944d189c5149a29043ab8415097e130c0738e3b2172287411c8cf7012a25bc10088a903e209c47c48ee920821e8285cc9c51346279429085230a323b843d09041115630cc3958f7b1d294106130825b034206ec7c48afe9dc30a4c7b28a3a8447154429085230a32132c0f08ee1046a088c55989ad13f2273c558875718ae3bc420a896f12ea130c10088a912b2039c67d87e3155e176c73487a104c219543318fac9cd31e7477486ad07222c82111c2350aa602541118065142203446238ef0844708d429085230a32132c24a81e11fb62ba44dc89db0eae105426180e71cd21e843f18ae30cc62bfc7c4827104463d72734cfdb13b626e426f84e3046a1544290879d1dd23e243f182711eba2b8c448888b1126074c4ac88dd188a39a43594ee18a42148c28c84cb03c23b8455989f9139e2ac45138757046e315c778841512de25b425f84c311522c440738e3b0fc62abc7bd8a6f05262c1472c82610caa3eb657f887703393dee20a8723016a118c7bd84689dc3154428c849503c23b847d68065142228544f689e1046e3bc4149841512ea25b46448b1104223a4c0518179140a1f8c38f8fc7141a11a44fa85db1ff30c5c19f4fad8a42148c7fc8ae91372276c53d829304522c147d682711f121f8c57f866315c53fe629081e1046e315c778896f12da08045888ba51f123fe414989c91dd13b862a88519099641047788ee112ea01944f08c89082a1c8c05a846308d211ec18b89f50bbe0cfa820cae914661d5c7c0c4150e4602d425f84c308c611a471d8f7b88f60f244b2832b016a08fc06d82d1215d3b862908519092a08dc62b8ef112de08045d28f891dc23f4400c89c3082a1c8c05a846308f64102770c28d1dd23d8c4e140d3810609240698ee112f6331c51d8a6f13da3dec0e64ee183c2148c2908ee113ca27145268a4114763a543958293160a3edc4b7896d04022c446a58eaa9dc31484291849503c23b8411a8f81156627e44e78ab114de33dc62b8293160a25bc4b6820111522c4467d82111cb21f8c0538aff155e307443b865521793e067ed8ae914f642e45824ee18a42148c0f08ee113f2273c5588a6f046e0a4c5828f8112de25b4861c20116223aac10890ab80ea07ca770d0ab0a42148c24a81e11dc22ba44dc89db14f60a4c1148b051f5a09cc13887e315c6198c4108e8b10b6058c858c563124223ec6ad90071d553b860f090011de225b45888ee11ff33f4400a8017042e2722770c2371de225bc1008ba512ee36dc61985210a460a4c14a8a7d13921f8c410904914f2216c1f38ee081a7078404180d321621e8c14b82951ef6293c4f289a3138a2934520823919ee02543f1896f12ee292c1008db710ce07c42ac82711d153dee3d18295052e08d47bd8ab3135a27e44e78ab119ee315c3f1896f12ee2abc1008db719f63fe27bdc2350f461e7c0f0809521663f6c57489b913b61f8c57186611ef63ba2858c1e121622934520823919ee430604a8bd2a16342c455990bf8eae105440750bd81ea42ee0ce826099f707841398cfaa16308d404a90b321621e847ed8ae921731f8c5718fdb0ca2195485bcadd216b190470850b380d6019c032856301a215d449050b18a423f6c4dc89db1dd207847bdcfe31ef520460f08bd081a7020c0698a4f149a287440887a30f3e0a3411f87e31496196c8578a46902328744e289e50a32148c29084150e4602d4231846908f60c5c51f8f650f422044856c7e3149520461f485d90cc61c9c41089751022322400f833e9b8725d459f85b681a7020c06987a30f3e0a5c14a86511b862acc4fd89f9139e2ac411b87e3155e3cc42ed86611c7a2084619885b2159370e8588a111b863b02858c79f0f46) (ReplayFast.packedGroup 6 0x8046db8ba51f0e2bbc2388ec113863f467e8881b216a218485b40bf81a6020c28c851d017e29345748abf1426329c20984fb097e13bc3d087e315c6195456e8373218d20e628e8abf082614648448a33045211c4577888b04022c447eb820f0e3e05e456a44ef8a32147455f84fb19a2039c50889db0a42148c14982950f3a3ba48448a7b046a1c8c3f18ae3107213bc686c1e104e2074c7ae88911116256446e8fed0d5d13be3918839046a13ec2098a1113b6284c4dc84ef1122224c4ac8c451a1a02440b080cb195e028c550846d08c534365908fa506fa343241cc5dd19822a842368dd489df08d405d84fb19a2104c37f8a1113b6284c4dc81e1049233ec5778b211d1611b41be8aa1193600742ee8b090c4a3e944ab84b7218502fe28e851901a6105c2778a4f158220e456b89251546177c05f48398a3a2b0452784171071253e2ef8df09073175405fc701017d13be4a782390e5625bc1008cfb174a25d44ac88a90a42148c28e851901a60784041824909de27944e28a430eae13ec5778cd108da039c51f88390f42098412d81a1037609bc57f805316122c8444486250fc60f8c0ea8a4b0bb21ada41cc9c513ca148429182950f3a014c44487e314960fa42ec86ad0d6a069c0ea44ef929e08e4395896f040233ec5d289751912267429085230a3a1464069808318ae13bc3d0883913a227f43f18abd0bb6196c3318e8b157220944928b79152e434600e8fad867e3d4c1a048398472080467d8ba5115214640f082490eae13ec5778cd101ce098441c846d13ea177c7e748398a3213ec209875719a206ec290852308da20e42ed86551d8e3eb241cd0cb10723b663f189d890731bfc290852315fe432459044ef98ae1bfc11c872b12de080467d8ba512ea32244ce89590a42148c28e841701060a4c3ce84ef1072274453884111dd21c8c3f18b21157a176c7d286291b7e2aea41cc23919f62e9428c81e10492434457744ef84721cac4bb8c4500ce00b40328ed901a2033c2778089121620e405750d188da43442ed90d31d8f00640098ec71399434e2ed851909f61d5c66886ff08261e7429085231dd23e94590862506fa432458489f71935434628c84fb0eae334420982950dfe148486585df003a4324867cb21110e3ba40eb8017032143363f18a78a1971f8c54f50c98176177c00e83e321870d0417f8fdb888a3eee08e809e971717540bc872916263a4a577c6ff08261d5c27d843d0882334425f8087023a03fc1ca81f100ba015413783790c8a2c224a7c5210a46146406981e101062bbc4ee8a15149e1fbc51a82371de21a8482c896f12da29f44548b1105262c1472c8eab0422083c029807f00fa05e44a7890304c2181c3394aef9716132c28e81e101061bfc5778a431452104423882371de211047afc96f1cd3021c5e84aef8dfe132c28c824908261d5c66884bf1ebe39a44f08471087a11041ca8aee9ebf14643ab8cd101ce104c25f86ff0492279c82f8a1d0e564164238896f147610f422088a91c1e0e5404e826f01fe2c2402e864506f139a628c81e1046e3bc44b68b111fb608dc778896f040242d45d2896d162225d464489591152315c28c84cb0eae334407385510a42148c0f08e690f42096c130826f03762c2457f882510ee2c845bc838d0c8e3d7c32a819c9ebf3d7c7dd8e931d56177c19b817900120c82734c519217a176c73450bd85261f8c7af50b583c242f25c5c5210a46147428c81e101063b645c589d1148628a482c82371de229c44b7896d0526430c5824b8b8a3207842098b8b149e28d411b8ef120b211c44b68a7d16220a4c749821102f2028c56b90498e3e118a5c5c4131db2146427d875719a212fc0738b8a9db301ac0338ed913c92e2e37f8b8b13ce28742388441087a02741ca8040971714640f082371de225b45888b8b1fb7005400b89c304263e4e82c89c8971708dc778896f04022e944bb8db712da2c444548c570a42148c28c81e11f261e8412d826104de09cc0dd8b0915fe206c590886102c62e2c2b183e30c8e3eee7af8a9f1d2624940bc8ad29f271484291851905260a5440d88610fc63d7c5c5827319dd343664d8d0c9ebf02f40e6d05914f1034e0f0808301a62b345228acb155208dc0e6897b0f461e7c14687e31592176c71e865b12de08046a58a73158a1c847af8a2a839b291411b8aa903c207347c0c09517a63bc20e6caa9148a28044d889d303c2020c0e68ab70a4a149c8008c571de23e044b784d5093622a45908ee915fe3eec3d04f858bca31aa7c0c405148a08dc50089b113a607847788fb712de080447a8f9b158e1d543208cef0c42186c1b08651095a09343d041cd9456291411b8aa91402274c24a875720023bc40e6896f099608044548f810f42309c79a826f0fc62b2432a90c5158d3cd60f081f104b60964047813f1e693e0626587570a320a4c7c08a729c773ba47348389164107363ab8a2b0a32291411b8aa9140226c44e981e12002315c7788fb712de25b458887e315923a5c3d08c270ca219543318ac7039a050c108841514e6188c7088f7b0f0638ec2614e979456353614682931f2507365e1825281a7078404180d304461e8c3cf8297052a073452789e5138a290c5268a41080a13343f18a4b1a4e198477488e31d2e08e46a641cd8f460a5414b879f039a)) (q (ReplayFast.packedGroup 6 0x3c47d2829704b5396e37085af062e36063918d808ad3265c6db899111ea264c4818ea709523d0c2c480f101de15a42af414d9c4228cc4c98d5b111e0784041841108e21c7c7b48f1312ca3cac53d82930422028c2318465079e15340a68e5a9e5711c411f80b51e563c9a7b4c47108222934113822914f602d47df8f2712ca3cae16880e29e271c7c7e38fbf1e253a9e2698f2a9d1b15742ac813502c60f9c7534e21957e293404187e31ed22b540f08993111e08d467d8f5d15c6196c20885d1017628444dc89971b6e264447a8d4f21ae2a842368c2d09963a342ac81771c423d0a7b4cae3149a264c44782351eba284c05d802519f62afc50889b91ed242b486b8aa09e27028c7898a7aa1af105c4cb8db7132612dc866c01d07d23bf440c88c71cc142b6475892508da055c2a685e51d1d3da62e585dd1ed22a825c5c0bd132630cc5c58ef39de2293a5c5c0bd132630cc67b8b8b0106432c856872713ce1bfc2e585d9147e121c18885a10f0619347798040a1970c0405e4b8b9de228721bfc0bd132630cc1bf8a4f1de22ba21bfc413017a264c44781e101061bfc27d837f149a2e2c5198b1314f608a485ec471218535b61f48933022215826a6c3911f152e2e04180bd06fe28444ed89b9149a125420b89971b6e264c25b8d5b111e078411a8cfb1eba1f8c5718b1314f60a4c7908211041e2b5405180a902ea23ac7458aa10ab2177475f838d1f150dfe27d8413132630cc180837e9627104c86c437f99ee287439387e3149617647f28a3e8603264c069cc331de102f60f0808301a602f45668a45159608dc1bf8519060228ac82c847114e635345c584110e3e24942318a990146177c1088b130e51203e1f286290d590c0628c8acb046e203c55b85250a4e35b45398293160a0c045c5cb8b15890c062088acb046e28044d889d303c21c7c4928a990bbe007467b8c5712de25d44b6820119122c4467d8e5904222bfc05180a7164211a43fa831706020cf26b6c4110a32203c55b85270a4a2b2c11b86ff140226c44e987231ada2b142ea872912de25d47628dbf158d3d4e00e8caf019e02240574d6d88222b2c11b86ff03c2168c4928a990bbe007467b8c5712de25d41008c8919f63d4c5638eef1ada1e8432a8fff8fc62b226b6ca011362274c14a8ee9104a2c845bc87e3064235b45644f538e4636fa407c0bb159608dc37f81e108261d5c27d84c31f76111417f8cf712ea25b46448b1106222a642ef801d067a0c5c4078a730526084410780a302f211a438f8ac486ff020c4bd879f14e61f8c5648d270cb60dfc5634f2b81da12a25d2c4a9070612ba1bfcba5158902fe19f8f531d7d02f606980bf017a0dfc5744cc783c2080447a81f501360024078836d095d0dfe1248cc70f3e020c3f18ae30cb62b543908d2706fe2b724b1c5dd1d7d02f605f897b017a29f44b18a35047e28d44bd8a7d1ffe1e8a4b1c0bd149e020c3f780bf01a6258c3808a4f046e3cac67b49638e021044560823719ee25bc1008cfb12ee36dc62b89bb142a27743d190bd15ae31dc7748b2106fa3bf4551846d0622258a85ec23719ee25bc1008cfb12ee36dc62b89bb142a27743cf86510f4642f456f866b1dd22c847c28efd154542f64bd8a7d0e4633dc4ba8c890f3e194431d85e11f0a16842df8aa305fe0c5c2ef8fd1803a0cf205ec0bf0f3e194404180bd0fc6292c6938b751491355e39086f4974b1c841bfc7551aad02f606980bf010642f41bf80bd046e176c394896f04023e1c5d289771b6e1e8c146897b20963f42861cb3b0881412e82589c2817b020c06980bf217a0dfc3d1828d12f602f47b190cc9db315841c4855c86ff08dc3d1829519ee315c4b7897512ee080447a8c891b6e2e9467d8ec121863b6486d90d721963ba459084cf0ab20dfc2538f4d0955432e3cf83a918ee15340ab90dd219623ac3f18ad2a1bb177c00e8344a1b7104c4bd90cd21b31bfc3ab8d82a1a70bfc75f50cf96761112861c23719ee25bc1008cfb174a25dc6db89751912267462b879f0f46176c69386612186433c86950c3a186433e0098017031d431e05180cca187080467d81e117a2021c7608ee916420df420986ff09f61d5c8638444a17b02fc3d180d30106430c86790bd12f608dc7c985db0e5225bc4bb82011b6e2e947c38fd19d823f4286ac4ab06c218627c9cf931385433e11b87a3052a1e7c0418cf718ae25bc4ba8977040226746448db7174a33ec76090d521ae436486585df003a0d1477e90cea1b325ec8668cf712ee36dc760896f12ea104439189250fc608dc1008ba50f460a5c4ec8ad30baa31dc7628adb0eaa2d2286bc7e31579435611b8cf712de080467d8ba512ee36dc4ba8c8918ae1e7c3d185db1a4e198432d90d31d8e24944ea50d39d820a5414b8e8b1dd2156459084cb099e0df44ff8abb193643263aa90c4a18708dc37f87a303c20924209875709f612fc66890c3017633dc62b896f12ea25dc1008c891b6e2e9467d8aef1f7611141ca90c90bb6349c863846d1d8d431e17f8ec1052a0a5c7458ebf062227dc8638a9ca1933b643d18cf712ee36dc760823712de080467d8ba512ea322462b879f0dfe11b486585df003a43241a28ee49fa31e7c33087a3052a0a5c7e850c3846e1e8c14a82970f3e078412490bd0bb61984394896f12ee) (q (ReplayFast.packedGroup 6 0x2c147ee86631eba219c57f8e8b1f12371485842238a42148c3f48ae5142a277411187a10ca2198c32d880315ae234c4088aa307d2177463588d7040240fa635c01d208520462f58c6a844714843f48ae5137628544ee82930f3a3ba41118c5115460fa42ee88109efb1fa457289bb142a27743d1897b0f3e0a3453e82230ca2196c56b8f6915463ff48578a349ed31c5c7b44ea183c21e8c3cf8d27052e0a547be86611d422bfa831c2290421417e466831ea09b0574823c0b508fa038a497c491125d364605a847d1b2135b61f485611ada058a821cebf067e0c0c190503f812a08d45fe50278eae18643c184be902340fc2ee83e9012a08d449089570d6a074c7c4856302c2204459088d7204d3ff62ee83e9003a08d43cf86611dd23ff481fc88f096e40a4813c3071d7d3ff62ee83e91242255c4998f8903a6202c35b4f698bd61702710ce211ffa2b0405e86fb01063da451a8489048a409c4b287151e561d3453e829304523f82813c0bd1c423ff40418ac11ed228d4122851d12622b5c790902692631c4c4985027a0de29f27ffc8bf12393da63f48ae50a3a26ec50a82351ed2264c4478cfb1eba409c7ff8aa2a04f356c11a81e1204e0a4c1088f21014623ac56b502794fa088c8374f698fd22b9428e89bb142a277420b897b0f461e7c53e8223052e0a5432886610cb61c5c7b488031dd22b5c4648931154600741f490272052224481ecc891cc140a611a8cfb1eba2c82813c01d1dfa248425b900f867e0c5c7804fff8bba435a7c6c6fb090a17c47c64f9f82be2c8a7c6c3111edf0d7c2d0835b073e3d0e1e184009c4302f437d81e1010638847fe8f9f132626444ca8997111e356c25b89591b6e1fa47b78a35091209147a18a7d0452083c0bc8ad70e263ffa7a1cae5115226ec50a8495082e078438b8f691fbe3e347a1885115460fa449986ad1a9a09cc81e4f8d8df6122438b8f8d0e993dbe5728a1513ba104c24a841703c208d4807902714fa084410780a3015205e456b8c4111d6146455189330bba3dba813cae50e2e09047b4846f204e132c4288aa3003a0fa4499833f0a320c5c6ea5027846a1bec861501f87d23afa807cae50caa196c56f8ad70ec2104c801c6fb16b93ffe7f0874c9f3f1c543d086fb1f3e1fa45724f9f882619547cf4ffd817a1f7c0414f4383a61ad41f48f429f8f25940724f7983c209c40fa4e218106388405e4f6f9eba07845d190b51a9a3e927b4cae50bba3d0e4288aa29e3b12146164e2185260a347104f138e2e11bc49f8dd49c431f7c1118a7d0e2e087249fc41316ca3eec04f8cd1098200fc3b084ef87920de2111c2410fbe29f205ec0bd1c4229345658223044e08d41148a7b09de2ac449f8abf203e429249fcacb09c235bc4bf8bbb11ba09d40f090030f461e8412d8259184e148c0dd902889df388452680bd044608a411a8acb04ea42242778e911ade26144bf8989111e2eec49f4ee18e020c442f78e838c76168249fcdb70f460a5414b89db1e3922de2098c2c89df388405e8a4d044608a453d82351466089c45b42239596293413a81e1044613bc558893f09c235bc4bf88dd1776096c12c87a11ed21e8a111cacb149a088c7488ffa9c4302f47108a45046e403c7414e21817a09d40f08e21046e08e44e28a1d1e2629042708d6f130a25fc4c4888f11ba2eec6db8f430a3a290c77087a104b609647b4c1bb204d3c4e71080bd082e08dc4d189e5045a08e4113827503c23c4c4c98991111e30344548d6f1cbe139483190a904b6206441a909e9e2708dc82f82391d2a089c7894f438f460a5414b8f1d83c23a8c0fa4f138f460a3480a4ef39962264a710d047017920e6270903e8ad3303c6b744ef9e3a3ff48214223882e410c4198417208641320a6c4d11ff502f604180bd132630cc0a68acd148a2b2c11b87290bb63ffa0a6c0bd010605342778a4d044608a411a8e2114f5088e0a68083017a13bc5588a1113b626e45748a4d132223d44c9888f03c2219c2b48223157e10142668903094e3de42544569810602f40a684ef03c229345748ab1132620e42b48a331422276c4dc8e5b18ba29ea72dc5210a46223c4338f5d1ab623ec0f08293041e05d457f8f89200e094a41cca4d1562078441c8ad51e4229ec2b48e219466317611f8c49816a317241ccab10fc62b8c0f0856914662ac44c9888f10ce3d7450889b9132e36dc6ad81e110722a8449983e91f12158442e8163052e04d41088a7b047e1c8470148399466264c6ad81e1082a3c4a2b4c993111e352a277c99318663bcc4c98c3319ee3bc45208a1d0e4e1cac74a87e3149624642ec8a47147e12c41118a43080a13347b7414d817a264c25b888f03c2020c124814d0a3214742b48a4d15d2329c55f86ff09de104c27d883909861f8c05d82351f762b8c577844508da0bfc5508b8b87d2258a2b4c0bd132630cc77980bd132630cc67b814d0a3a146444781e10492432c82f8a1d14860dfe2388aee829b02f44ca89591326223c0f0808306fe2e2c5268ae914262afc37f8e211466053456a8f2114f61f8c57185690ba2196c13881d3030e07d435a808707d22a842438c488ad328cc50889db13722ba44ca8959132223d445489931a9e2b8c2e8865b1cb63c444818ea70ad22b742c484cb099e1d543f9881d218a1fc44a4863704de) (ReplayFast.packedGroup 6 0xa4c14684e114de2abc513865b215e2aaa5d0cb35131236dc626897f17761e7c0f08275130a223c8318ba11de640740f08275111e418c14a829720d637142ae4ef3852629bc5578a270e2e24cc54a8e2189221fda5d0c4e71741318e4e789c313b22724270865b12661c5c37c89d5125e2732626c9f909c240ea5d0c4e509c23b943308aae966b0a5414b82751ade397c3b784e509c226b44fc89cf155e18cc77288010cc221843cf89971b6e42da49fc2351c8a078411a908f04ea35bc3b784e509c226b44fc89cf155e18cc2b6cee50cc23bcc3cf435189963fea105c66f063a15b463b41cd8622110a0a6cf69132500ce05e86fb044609d43b481e101061fa40a685190a3a00cc4ff8abd08221c5423781cd1e1a28a43a6905906a229c40438293045207c41008fd6839b14744fe89d1135e148429181e1046a423c84682930f3a41c47748a71130a261c120888f12b23c4c8148f5d0c623e92019c5230a3a1fa413a81e1082624fc10581cd006608a459a8833130a25fc4478d5b11ba07c4108825b00ee02b45d0909880671484291851d0a3209d40f08fb518c63e4c6268d6f130a25fc44788dd1776096c12c87a10cc61954029881b10fa21546b680f5006606726b6c0771ef20672626c6fb08de14647c98c630a42148c13a81e1099613942738441010e313483f87a0989b09d40f086630cb62bfc84f874d189a1dbc4c2897f1312223c5dd8db720c63de483d4c4d8c66313459041cd88de147428c81e1136e283451881cd20b21c541149087181a3f5a105c46f0826148429185190df609d40f0824905261e747da81cd18c63e4c6b68d6f130a261c4c4888f12b236dc78990632136388408190b10c4e1c546ea8c410e9a42b45108a77016621442f180ff041542b637d846f0e2a1d346208dd5016a02dc8568a2f01fe0cb42f1820b84160caa85cc717191942c637d846f1e26146435683e9215a41646288a6ca15b3144512509b83a618cc3575063801e07d2789c5cb0ba2427c3a64e21852a09726b6c293051a42b42a884e709ca1464631879d0a423ba47728e212161318e4f0905913d907360e68a30927f104c28e87e9046a24fc6318e451669318e11a8ffb0f3a0a4c0f08235211e02ec290851904ea132c27285530aa2318c6b6904b1e262722825cee91dca40a4710c1d30c6622444ac86b29adb3c4c4f6493f817614645078715068b11bc6ea894d127d05361118275017a07840418249068a05347108f0d1ada264c4c889971ab630344548db71ade397c49584e509a218cc4d789fd14521fcc427904b04b6426484d906314e1426e38b885112ca3caa825c4e509a227f44d78b2110ba274414b8295216d35b604180bd04460d140a687a312f60a348258e210f3e196c33087a3052a0a5c4bd80bd04460d14041814d1e1a09d483889851312223c6db8d6d207615748658dc4a07701ac033855e9adb41c44c48db7052a0a5c26889fd2076206c54b88611ad941c61248d6f1cbe24ac27284d10c6626bc4fe8ee49e1b3ed41228293214a28a2710c083017a088c1a2814d0fd228c455e8245214a0a341498f2714f105363f48275046a053478687a312f61e7c3308e2113a241c42688d99926636646b750439ade36642ac414d846a053455e4345817a020c11183452086264c4c8888f181a09d420986fb1ade132c0f0909aa0df01ac74550438fd21e8c4bd879f051a3ed482189c313b242e44e4504392f63ed43d18295052e0a343cf84130fd21bec82186610cb611bc83789851312223c6db90c313c227b48578a04a1870a5414b828d04ea3ba486184e70aba432e0f0810d03e9430e6e2855d2163132c2728441215a021c7bc8b20a0df1bec84f846f0e9a09d46b78e5f0ede1394319906f215b269c79389a0a13f1c4c38b8a74a1133b046e28560a0df178c767503b890a24c481d8a74a0871e8c146897b14f23c9c5184345844608d477980bd01061fa44bd879f068a27644e4865b048211bc7ee89d4868b02f411180830fd212541a2503f8ec235c21a2c79f068a198471087a29fbf11bc7eec5e31c4d0d163cf897b0f4608d437d89b7141a29e438b824108de21443a68a9f0b96007465883449c4338847b4c88f1d4308d45b54e21852a0a5c0f08235211e09d449089851d8235bc3b7882116d6139431988930fe63114000458d8bc62b4a1a2c8ab130a2dac448888b133a32241a2858c844702f404182230fbe293a111c0bd010638843ef82231565396e23e8e2684471fa45728223158214742668e5b132e3f746db8a35126609146288aa29cb7133428e87e915ca28544ee8ea084471fa457289bb142a27741118993111e3da481f8a351fbe29f41148e5a9ed3265c6db899512b2264445489931ab626ec50a89dd03c23f7451a82451ed2410c4b28aa307d217744998f750d6a158427181d103a605745909079052e04d423e80e3016a418c53e5043848a12447fe8ad71e4229f481dc7170fef1be43fb4ffd848a1c4c37c892e9ed326ec50a89dd03c2194433086630caa196c56b8f6910222a8c1f489331eea15842718dc50266096c130827120753da632d8ad70cc619843288a1513ba0a5c149882114fa216c7b48d6d15453f764c9888f207d3df61f4865b0d59088e3f48ae5137628544ee81e11efa148c2908223146a3f7c53e82930452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc20b8a19137a2b0c7c58413071a0e242228ebf1de9053605e8a51046e176c394896f040223d457686ff159e0784126814d146e06046b48aa5090e0c4440f8ac30952100c59d844290671bfc20984fb0881207e20984fb1859060605e814d04de294411b85db0e5225bc1008f8712ea26744ac896d082e2bb450c89df137a2b3c265881f03024324570418184960934139894103c2228c267883310321274409820d1102161c2ff8fa50d5a013414883e9030200840c748a39a9a3e2c1c1860e903f02f40a6827304de294411b85db0e5225bc1008f8712ee36dc4ba89590382132c51b828d14a2176c5768a1913be26f456790c915c2195c40f84cf16422bfc1488f6314fd207e51b828d082e286c50c89df137a35347c5837d07121adc0e5804102d60b7c11f9089052229fa0a6c27314a208dc2ed872912de08047c389771b6e25d44ce89df137a2b3c0a6855d0ab2057c8378223837a06cc0c6414d959e092c126827304de294411b85db0e5225bc1008f8712ee31144b6897512b22bb450c89bd03c205342679029143226f426788190996277c8648ae11dde088c419849d110217fc3fc8fa50112050440f4833928223d425786e10c25088e50c89df0ca20704329865715b22bfc7e0801d1f0a2a920a6c4cb04e608dc2ed872912de08047c3897519122bb437f8417143226f40f08ac31f16104c1c683891d7e2a941888e69088902f604180bd0fd200cc04180bd0fbe2b345228a011362274c564814d04462aa441987a3184e1e8433188a31456091423e8f391c4d228e13a81e1046a2cd4445889511ba262c12d8d6f027e135c8184833955209d450089b103c2264c4c8888f181a22a46b7876f04b60964854881189ae13a42758801103a215443e81f5011e106c07a8883009a16aa111c2230a32204411a8229145629cc38b8f069023088c208841704ea078460f871508de0f6c6b7897f181a2eec7eb87a114e63ce41208e2687b70784265849b16ca096c04390648447105c13a8a01136207843d189931322223c60688a91ade1dbc854825b04b218c4313810b121a206440e8039093e20d443e88e9033a01445b58235198d053604180bd00661f7c5648acd148a0a4c5398241029a2aa474b8293052e09d450089b103c208d459a8893112a31144c58d6f0ede13a427586331032200441e886102ca31447a98a98837709d444588951776262c3cf8d6f0ede198427484eb0c663b920a6c083017a00cc3ef829314e609045648acd148a053420881bb1ade26144c3888f096e25641118e96868b162441642238f3a0a4c539871704ea28044d889d303c208d472981f11eba021c4288a990bba00741118ee507ca0cee31886ac84471bec1dc83af067611bc68841bb9d2e1e741498a730e2e28044d889d3046a214454c85dd0376149424d84dd09b63ba46868b20837700742ee82350f3a105c50089b113a607846008985130e223c4ac8e531eba243471d83db07221ab20a6c0bd010600cc3ef829314e6090438b8ac9159a29140a68993111e21444b28ea11e5628aa0a6c29314e61c5c3cf865b158a194479c85c0806702f40f0808304461da413a803313ca27140a68a4109c235bc4c2897f131223ec44788dd177636dc1a290a504b609643d18c270f4204fc0dd851915fe30744198a43082a039c520865514921d8426184c9072e145c081900701e90d160f0829705260a5451d87e914960d1428c851d14863be450e8095114607c21a2c79f1266194432d8a3f1022291a0a6c033044602f40418345029a20ce3f48a4a829b429452184130df620cc3d086550e2a053249fcc0d113120ce4d189e504ea07844c98991111e30344548d6f1cbe1dbc12d8259215213943138801103a215443e8833213a03d2419c04d03390d1605e86fb0066088c13a8083052628ec38b82410fd2292c1a28a1d091241cc3a688331ade25fc5dd879f0cb624c62f18a46868b00cc05e80830fd20a4c51d871713ce088c05d89310a3214741a28a429263292c1498a3b04821c5c37d8275106635bc4bf8989177636dc3cf89330cb628fc4988a469067292c2688a43082620cc4c88c0d0ede189c0a648338826292c693814d991a2922019c223017a020c019893f214a09d40f0814d174214642918521106613846b7898512fe30346ad8bbb0f42335c62689fd13c23c4c38a841508fa08a47eb4cd7802a005c4e889c3042e3da2626c1e112fe237412c81bb130a223c831805310362bfc43e88551fc640e2419c14d174214648528aa71de608a44199090974309d40f087a3132626444cb888f181a22a46db90631ade397c12d90a9189a13942708819106a425a0a6c27503c205343d18ba109c22cd457d8d6e974308d45d081e1211e42944d689cf21192cd611a8cd6927f0a4c3f4893f0a32147459a8ea31de63c4c78689d113863da677c89c89e2727f44f08ef913d93c360f082751ade2614447906311f6148414a82971dd220940fa808f1fc61fe444182f108413bce82e8aa69d47138482e8e4a966b09d40f0823517422cd44e784e1012a35bc631cafb03e12e864fc84e1012a42ca59ac2351ff6078411a908f0f3a148427284e10aa226b48258aae927f0a4c49f8fb5166a25fc5dd879f131236dc1498c63166a26246db897f17761e7c4c2888f052a0a5c5d08f791d46) (ReplayFast.packedGroup 6 0xfa458990731ad12c4e01a8a390bb61c9c4bb8db712da2eec50f89c714ba29a45b78b1a903f1bfc5328a5d090e053440f878314b637bc7fa8de48eef00d45328a6913d2271c52e8a3901061ddc6398a570e5625bc4b6897711522c445dd8db7060a335c3f18a6307d235a42b185190a3a148c2088a5b162613ec5f58a5301ce07945828e591c1e043c6e24cd794ba1cac4ba8c890bbe1bfc53480bb0fc6298c1f48d691d7e146428e841105fe296c27d8fdb17d531ce37f8a6514ba053427d878314b6093c28e872912da2eec3f1879f14c6196c6f78a5e8eef00d45328a69138e297451c808309961ddc50f814d14ae1cac4b68977177636dc5b787e314c60fa458d4b6f806a29a42088c7296371e8c3cf8561052e0a54330811121111dde26586ff082e29a44f489c714ba1cac4ba896d12ee32245dd8c45029a295c2ef801d0fc6298c1f4833f1d7e0bac17f838d061623142088445010e03442a987a30f3e4374774414d8dfe344201ac083017a00d4528901315d605343f48ae7045229fc38b8235146e089c56786f91c4225945528b1b156a12243bb874d112222542f1895913162b646b78dfb1a1e32e45704b1b959e0fa453f8a3720262bac2708d6f131236dc82685628eef1fa43bb8ae685a3411c1688f268eef08a453f8717044e08d451b84891c422a942ee8acf07d209d40f0841120ea2c6a0a6ca5120262bac5b58891112a32244c58d6f09962b3c2708ab51a1e104c37c8a1b029a28dc2448777087a02745b7414d959e13845288cab09962b3c2708ab51a1e104c37c814d0fd22b9a0a6c43d185a05342ee8aa496371be45678777088635bc4c28989096e36dc0a68563146e05743bcc24501c91dde2658d0f0826110201ac0bd01062bb43ef8034883b053c07f425d9026206206fc5590272158a01ac0bd15da020c3f180bd15da00d406f8acf14a22bac77889771b6e25b44ba8b3f191225644b7894104022f0c55a900118ae0784041825d09961e0c3bc900714a22b9c2ed8aed0dfa08dc50c89df137a1ddc58d841d1a992c6e11b81f28eef28644de8ae103e61074440842105e2186c328852b103220744638949061218dc68b452b87ce0e3c356441d812a28644ef89bd08061b842028407083a14ac1f38b1a8a5728dc28c85630272058c42d89110a560ee41de85af066e2b64552871f08f62c0a12ecaed14a21bf48008c57046e28644ef89bd03c209743bb8ae103e6023c6868cd71a9b2204210858b0b0e0bfc3fc8ad90b4220642f2902299af101456187571f5e1e4a3bbc23719ad09765738b111432277c4de81e10c4a1ddc3208ae103e6021c04a808f146e343412e88810b161fd43fc885d10320f9c2b1813902c5097628c8a1913be26f420186e1080a2b0c25f83611ef618443058a7f03320ef412981451f51037e05e80830fc62b3c5288aeb156a3bc44b6896f040225dc6db825d1622400462b823703c22b9c06f84cb1c52353206fca37143226f44998e8d0aba1564552815d07ce11ec400886102c604dc1088a7f047e02d459d80de9a9b432457082012002315c50c89df137a07845d0808f1a1a15641f387f31eee1fc42c588809a1b137c20d881911022ff62c587f8974308dc5fe425d846e07846a54035817a2bb404187e3017a2bb401a825d0822146405e8aeb14a208dc57385db0e5225b458881e1174228dc238905914fe084410780a302f2118c38f8ad8974302f45758ae71436061c05e8acf14a2176c11b872912ea32240a680bb082214644b782010dfe078422280871f7607c413790c915c22fac561851b0a3e2e8212ec0bd15d62bb412e80bd1a1a286c0c34d0d817a294457382370bb61ca44b782011a193446188837e9a1b02f451b86ff03c2104485e4cd79f5e432212ec0bd159e29445738aeb0bb608dc3948975191225bc1008f8715da078412e896f040233ec50d8187137a286420b8975191225dc6db90cd154a0534663c6ff06ff1044236843c84bb2b3c5288aeb0bb6053457686ff046e2b0c20984fb219d00d605e8aeb14a208dc57385db0e5225bc10081e1006a07ba0c0c0750159053617f8311203e2a9201ac0bd15d62b9c0a681450a32294411b85db0e5225bc1008f8712ee36dc5768a1913be26f456781e1049209bc139824b030200d451b837f1586416428d8a7f051e09721bfca370a320dfa60fd02915fd00d605e8acf15d602ec28c8a51046e2b9c2ed872912ee36dc4ba8c8912b225bc4a08201143600d4561851b17422b840c390c89743294411b85db0e5225dc6db8975191225644b782011432277c4de8acf03c22e8201ac4110a3229445758f870bb61bfc50c89df137a2b3c3ab84fb098612fc8628b091f760d845708625088a3e943088311077a194c2c58034830309cc1378145017a060460f4c4d88e2110260fca37099609bc0a2841114a208dc2ed872912de08044bb8db712ea32244ac8aed1432277c4de8acf03c243245708c1f0a363bbc7628471185a00d260fca370a322bb40f0824906fe2b0a0c0c0bd159e132c208851914a208dc2ed872912de08047c389771b6e25d4644895915da28644ef89bd03c2432457081810a362e867778ec5006a249456c41818176132c5768ac303021d5c7dd84c2829b02f452882370bb61ca44b7820103c205340f748a3836606420c0c4cb15da)) (q (ReplayFast.packedGroup 6 0x2d2c3f98e1989ca18c43b64b4b89ce09e43b848e78e2a11e422f8317064e297c2e8865b16961e844c98d4f0b6e05e44734b4b8e2a0a341498a530313090410e40bf8eee00d4531824f14d227a44d28a5d14722d2c19685dd07d2259405f87a3132626444ca89971ab612dc60689591b6e343473486b50d5a07443188e19143e09144f489c7134a15640c484e7009e2c8483c4e6994c61e8c4cb8db714ba2d2c32a865b14c239a452f4189943e11f44f489c70ab2158426584e709c205746e28a59208e04d437d841114a610f40f28211042e0bfc0c483409d2f0fa44998eed0ac2139c7cf4e698e2624cc27084d114b2296c37d8cb8817f00d45348a3914ba1ddc1278a6316960fa42ee89e9134a0a341498a530e2e090405f879f132626444ca8997096e30344ac8db71a1a1ab43188e191eaa287a70cc3e90bba007475f8933067e0bac27384e11a9b0c2c4638818817f00d4534829314a60a5414b828d147229743bb824f14c62d2c1f485dd13d2271c32d86611006234c70c8a1f003a353405f89849c33090438b8f549a9b343414a89c713d20a5c3308821134a353425b8d189acf074c35b4d4d8cb6297c32883e90bba00748074d199242382477687f29a1b09dc66bc6330edd2d2e52b8b4b0f46264c6ad86c314a62dc452f817918a2089c1208eca96970a4c473ca530d870904628424f8eee1da401a8a6913d2271c4d28a5d1472020c53287ef0d421b0c12785190a3a148c2908a5b082a239c52b85df0e4e25bc4ba896d181a22a44ce8b1117762d6c5a58a531d2a07941088e931cb2028c0bc882114be221438f8e9708c6253c50f8cd708e229625a5c5df0e4e25b45dd8975133a25bc606851d14b61484291851913d2271c4d28b4b0ce220844428e97129e287c82c8a5909c21dc43b6827704f230a25a5c723082a27a44e38a5f1696346450f4b4b8bbe08ec00e8b4b036a06fc0c84b4b9042221474b819291cf29944f489c7134a297451c88e71cd225bc4b68bc3181a22a45888bbb16b634345298e9503ca3a4c72c8b4b215205e450f8a5f1fde249452c4d0d8ca227a44e389a51472359c52f86711a1a296427087710eda09dc13c8c2904763ca2686c72308da37542318323016e40140ed82ab0391239e51c85d51a9a297c74a8f850ca21fec5ad424f8d861e8c4c98991132e30cc6068db71cd229944f489a514ba28e42ea8a5f1a1a1ae4340867f049e401452c813109c21cac3b8876d047609dc13c88e69a1b28e453285d514be172c3958f371d291b0e3508a6513d2271c52e8a39052e0a4c14a8a530d861464290879d104222146a68e6912de25d45e18c0d133a2cfc6868a1f1c32295c6f88e9783ae069c13b876e9c3328e411d8d4d0e4627a44e389a51ace297c74b8a5909c238647f74e9788da375418b85af0b0e3b845304d678bd23b526a6ca390b96177c2ea8f248d870a5414b8a6513d2271c4d28a5d14721b0c2ef872712de25b44bb8c33181a2eec6db8e0920ce1e7c77684d10ca2296c6a68d6720f535364d289e90bbe1c9c4bb8db7138e30cc704896d177625bc606906709a2296c2708a591dda1e7c4ba8c89052e437484546c394721b0c734896d177635343cf4e698e4e29926a6ca5714ca27a44e389a514ba353411d8a1f0e4e25bc4bb8c33181a36dc7049067099613842688a5914b6121c45b4d4d94ae299452e872912ee36dc4b78c0d186627a44e389a51c12419c27284e114b235343378ee504ee1dbc3128e398bde04626f3c7010b4135361498a5314be17a43908bda962703040c846c3851a299452e8a391626194435c86c30f3e093c4c98991132e29646198c0d1b6e138439587710aba089c1378e3896270a4c5298a3914ca175452f87210b9617023bbc0350106299c3ef8776903f379c3d040bf896e02fa3bbc03514ce29a404187771626207a66bc1e504223aac204807500fa41045ec4b498e3e2d22589ca6514ba296451c85df0e4e25b45dd8b1112ea32244b788a9178627a44e389a50fc6298c58985190a3a148c2908a5b082a335c50f8d0d16b6353432d8e9514be1c8c68cc0b51a320ca42344d4d8fc6298c32a8a610ca2287c20a89e9138e269461f8a5f204e0dd468c8a5303ca0844755840900ea01f482084229a3308fc85782ad209d343614682931ec6294a66bca5d07d229942ef832d017608ec00e8493067e0c5c22f871f0e46297c5298b1b852630fa589c3e90bbe1c9c4bb8db712da2eec4ba899d1eea24cc3d1879f09c62c6c3308ee503a637c240fc03514ca29745338a3914d2020c52b881f044e3a5411d87e3143e298c2ed872712da2eec66b8a1f0f461e7c146865b215e297a40fc03514ae299452e8a67147229a4041872b12da2c445dd881f143e2d2c1498a530fc6298c5898cd78a32147452d841516df11ec7d84b4b8f46146428e8a5b082a11ec68c8fb10e3e294c52f81791d25207e01a8a6514ba299c3bb8a5914d2020c53387e314c62dbc28e8a5b082a1d5c29085230a3228e42ed872b12da2eec4ba895912de2f0c4f489c713d6269437e881f0f420a547f78b4b097e1d5c4f581d30d5e1894315879314c20dcc64d4c738e4607b240fc6510caa207a5b7c72b12da2eec589c79f1a4e194440fcb7514c11dde01a8a6514ba28e453480830eee3a5411d87e3143e298c2ed881f14ae) (q (ReplayFast.packedGroup 6 0x40a46578f93819a2174795c13502c9257e5098f0315ba1954693899512b2203c40a8abf03c2264477788f51152264c50889db13723ea44af8ab1080a220c7958f930fe63b9430487f101e209824afca130a0a38bc7b586250c9a1ab44af83d7024616127d4ca13102a2afc7818add1422276c4dc83df06ce1ab43128f6b15623dee2028f929ed71bf428284111ed53cae0f0827301da097c30484ae9e3b259411b8ecb12da2eec4bd879f0ca2196c78e8f2b1e0601bc0398435140e27bc2c0844f1a913cae5f58f029e3b08dc765896d17761e7c33087a3052a0a5c693897b12de25dc622854f153a2c1c4eb8a091a8a20844128a2f10b620f47954beb9ef601bc03983ad0b09209e5718ae5104e2faa717c6ff0a0a33062088440904f08dc54f85df0e5225bc1008f8712da2eec5e1897712ea283c50689b713b2153c781881515b62af429285271d8a2b4c413847708d628c45578cfb122a0a5433687a0904f1c7c5078815157a3c0c56d8519141a26dc4ec81e1198a24a43798e2d08be028c1948cc1155e209c7cd4cc18dfa141421e857b06260ffa5f5cae3046e2a7c2ef872912ee31144b68bbb12ea32244b78201141a27644b2854f0f4625ec3cf8297052a29e46a28a3119f643741a2c821104a216c41e8f0c817f06fc0f08083017e1464717834519822ba24ffccc509ea10547d489ff17d533062398cc514262efc7818929102a2ac456e86f30dde2afc22f8405062e33041938ad51de7161c43f8b3f1a3d0d1604182371d9625bc4ba896d17760d147794d8999863ac24ffc16901fd0d16041851908e63dec041851903c2176c11b8ecb12de25d44b68bbb04022e8c4ff8b3f1b1210142398cc51206149c29289771e0624a437986ef1c5a117c0518317064e0c8c34a8827068a161c50289d51f350d1678e89d71412196c1a285b6904f10140f0808f01e2209a6c4c4731b123dee03780730b0536266628f03102a24a455d86f30dde195422f8317064e362455c49ff846e3b2c4ba896f0bb627fa792c6e90dda117a751c5051ef527fe0f082011746146412489ff0a4a149c5df89fb1e0611cc5568cc512521bcc377845f13f20c9c55589cf1d892bbe7e289fc93ff27fc4fd8815154d27fe23f850515de331461689ff0de624a2717c51915c62b94507823708e63314751896f0e52175456983270e3e38bc4944ea383c22efc5578473198a283c781892915b61bcc377875708be2af4193840515a60c062c38902817f06fc04183011d463b844b68bbb12f61e7c53e8651017d3a8e0f080831d463c945098a3302e212345df8ab11f522afc2028f0315ba3c447dec25115a93ea627a8f9f8a5a15fa7c9c4af094e03c407684d5163106ae13881d3032e18ac0d54f8b83c23d744338fbd03e53c9611b8ecb12da2eec3cf8d270ca2196c78ecf85140e2b44781c75504ae0a244944ea381063a8c11a81e11e061e7c4c9888f177e352c5584f038ca219547924ea3846a3b2c4b7896d17761e7c69386510cb63a8c0f082350402352c78e4ea38dfe11fc2828ea31e053dee3c786f308813a8e61685e50de21702180cae315ca3a8c18087a29d47283c146829314f23a8c5188171091a08fc1718c9b19860fd42c24ea39ef208047514f7992de3bc2751c23703c22efc6a58aae837f020c75181be922b206c57f89150a521014590830709aa10826a4c7210b9106fe4b281e10fca277450a8ae915ca3b84551823712de25d44b68977040222a44ac8c8916222eec6228f5d1e72307c51a817108ee352453e829304223a4c5828c27028606fc32a80531d5621f403e90ba9eab1d84241841309e212fc2be837506e60ffa60fc2371eba176c4dd8a1513ba153c00e8cfb1ed23d543d08c3f0cc62b5c38f8c1f156602546578139103621840b24c1f803a146423584111baa118c18b80a3067e033c1f28139183d3da65ff83b9067d3d563ce8ee507ca1ab41c78ebe9e733b844bb8c4512da2eec4b78aa315ca2ba450a89dd12ca153c3d1897b0f3e0a5c14a8a7d0cc2206c41f88611e5628d46a2c171047e11dc6a24f2b840208dc67d8f0d82ca3d4a751c0831e1a3a8a792cb7515b93c765ba8aac977f11cc5df4f13882230b2577c47f15dd3c363f28ae915ca3b844b7897512da2eec779cef30f42194432d8f8515ad3bce146829314fa3bcc7b18a349de708047c389590bb608dc50b89bb142a27740f08cfb1de63ba471d8ee506fa11cc7868ab31fc63382786c701062210444b080409de71494560841508e63bcc77ac1f3012a2aca45bc4f1116d3bce2788c2c960711cc5814ea39d463bcc3d14ea39d463bce4c98c330fca3b865748ae5046e3b2e2ed87289d471e7c32882930fca2b9453e80bf8cb62b5c3908fea8107020c12787e9017d3a861e4832a91cf1c4c2e0473989963c7205fc24f0eee00d453489e9138e269452e8a390106298c05f85190a3a148c2908a5b082a1c544738a570bba0fa439c881f1042200c73488d3130a261c4bf8c0d1ab612dc4ac8bbb0f42194432a865b14c21d848688a1f214e3f5423e8a5308c6079405182170306384c35b481f8cc6074440f473987d2177438a851d14b6105429085230a3227a44e389a505260a543ce8a5310423be450f801d1cd226144c384b712b23afc19f86ad05fe0c5c312845f0e721cfc2d04e699a1a) (ReplayFast.packedGroup 6 0x3d5656e84cb052a28444dc85190ec23d5427587f310ea105426180e720113d563b08ab120ae334445b8fbb02e23d527f0c7011d992ca613a81e1046e2ca47654ef384b217f43d04c57817e020c7f08c57204e3bcc81cc235205711dc5195027846e3bca62bc27515c627644db8a0d046e3bc462b896f12da30341008bbb1ade1dbc3d1879f216a0e44772881d0cd640aa80fc52d098540060b881aa9fc302fc13a81e10106257c7f087a31326223c5b58237046a08a45198a7b02e241d40d54fe1851a0a4c7798227046e08d483e4f9b8026064a7cacd6f1a1a3db627584e91dc93dae13a81e103e93d6e26d84dd1dc93bce7798b6a9e7322bc4c54ef384ea222c44a8bbb131625e43d1879f1a4e35bc3b78d0d1d9619443308add0c4a18c44dc89db14223b9426e8e11157d3b7e07880ed0135257e8098ae2922b08dc5b541ab847e3db205fc083017e06ac5278a4b122a11d44af4ec5979e23024afc6f70fba279c0f08d891db6292451d865505261e844c98d5b12be27fc108495f93ce14646628ec4926305c42bf4915949611d43ee89e70dee36245248d271326356c44781e11db628ec149871518121d2c1138211014600bc5218915148210147888930922b1f7437b87150e96089c4af41ab817e020c48a81aa9abb15fc091809e92bf1bdc3ee895f1df524563f5891515ca11d46ae43498fd605c4122857f0b061d3c1ce834907860ffa40fcaff1dd2207a766c41309e211026e4c5dd012a08d4433902902ca0f941838caf1dbe3afa6aec6f91db61e2453e8ad7052608a46ae49159b9211d448a482b905614a248ac7eb0dee24544ffc227212524563f58519198a2fac0f08915132626444ca888f1ab62e8c4ff829304223b160518e2d125127fe4ff858d0fd61bdc76d8beb14ee272453689ed1d9a177460485250a4e178c7628a74922b27fc2c68519198a1fac37b8edb17d6153c7f78ef30a4a149c79c8655160a272453689a713da24a438a8f6b1c5a1d2c53780a31f6a007404a905112293ce653b8b051812196c2f18ad09de73c7432a8b051d9b20545384dc988ea1fac37b81e11db629e414982290fd61bdc76d8a790a3233145078d8915b624a437986ef0e8e172c2f1845f15a60c5c2c386651b9138ee285878e95df15fc2c283c507fd257e28284111d9906fe37085ae835702fc04181bf03561fac23a86f91db629f414982291e423f8456b87130e8d06ae37b87eb13fe2bbc0d5820b88ea2faa0d5c7eb102a264c6a78d5b111e26644ca899113fe163437b87eb1c7611d44ac88a903c23b6c4af865503563bcc79085d11e22161c5a989c914da269c4f68a7104163d6c0bb880f1d8a20647a6829704e6096a779c65503c22a6c50289b313aa2ae453a85dd101e1c547778293045208447b980a719f62c62770c85d02c938ee37b8c1f8bc63022577cb07104e178c5d549ff8dee1fac3aa8f030c8210d43c5495f95a23c8453b48278f3e349c32d8ad08b1b1fac2458beb0dee17c43a386ef1252142c65941bf8fd62b9437b8c090e2a11d43a5824114f23c842c640bf817e292c52689e7149e020c3f281bf12ca28fc2ec88270a323dac520872712da2eec4ba895912de08045e187e5138a268c4f389e503c23c0c40a8a491486195429287a1160a28ec7cd8d45011e401c50e84d91c7608e413881f0904f29345258a3f0bb21f944f3872712da2eec6938f03149106fe05f8a4f01061f945258a4d03c209240df851908e627fc5218473198a1f944f38bbf1e0624a45208a490de61bbc202845f062e0c9c52385cd1de506fe0f08083177e29043f289e71e0620545248a43080a3c441288a46817f02fc4b281bf03c2020c413895f15d23b845518f39046e25bc4ba896d12ee1464100895919122c445dd8c45183e28d40b884771a8a15fc2c18a7d073a0a4c1088e9307fe028c0bc83c315ae1c7c233495f92ca020c4af851915de284c5508f6b15623ea42ee8a1113b6284c4dc81e11e06205456e8abf0caa14942938f95132626444ca8999111e3e5c45489590356219c4078ee5164220643fc8aff01e206641304f95880a149c29286551f5228444ed89b90a9e3fbc582882114f6216c6a28a33012a24544498bcf188a108c65784d902c9245657f85dd1eba219c81489151f2a203a7fac9590d592bbe4b28aee9ea702546574aef8a32407411b8ecb12da2eec7f7896f04023e1c4ba8c8912b22f0c2ed90010caa1e8458282971fea408c80f880f1ea62054577501f8a32407440a901ea04701ac03486b49ea7149411b8ecb12da2eec7f7896f04023e1c0f08ba312ee31145e1854f2046219c48a8b21139220ec42e8d4502ca3d4c4e15023939e29bc57f8d452052289a577cf87046e07845d1854f15de27445388aa71a8a219c5148915003a3da280fc1e1174627344fa8a97152a29b42928867080a351471d8ce114493fd628c8ff4a03b01bc03984350b01400628c8ff503c22e8c2a78f031e3a2a744eb8a09155a1494293886712293fd62828f6b00de01cc2c04fef852a3f6e33187a09ed711ac7b58cc5161d3f565138fc582e208fc1714f1d9e06205455d495f81063c744af8aa09f5308d41148a331a8a29ea4afc5dd1422284c4dc854f1e062b746938655132626544cc8575111e25640d5880f12be11dc2358a33156208d467d801d012a)))) (q (q (ReplayFast.packedGroup 6 0xefc13a81e10ada32e44c2888f03de3a5411c81f5143a021c8004cb98a3227144d189e504ea07846b78d0d093613a42758a431642257c619872b1d2a08e48368a1c92bf22ac4c9825b1fde309c09f8afe916f025467b8b4703e115b61df827503c21e8c4c98991111e30346b784d7148607bc74a8239197228721dfc9c5134627942a78a410ada293437d88b71a5226443d086550cb629245238713077e26144478b6b044e1fac3a543bf8e261bec4e289a313ca126c1df48b7948209d40f087a3132626444478c0d1ade132c83481f48adb29044e289a313ca09d40f0854f02161e8c3d085191a52196c4b78a470ada261444781ef1d2a08e43908f07143915b64e289a313ca126c45b8a42821709d40f089931322223c60688a91ade1dbc686825b0c62042c400890d106e07bc0fa82391dbd0cbe1498a3b065e11d44af432f949a0cbc2b68e7b08d6290413a81e10e5625bc10081f1012a35b22b6c29314760a34525856d044e08e480a48b7916e21622b6c54f0ada243c28c829314760a5c4d189e51ade343426b84e909d6290c590885d082a1c8c836846302ca2874051809519ee311c065456d84ea07842598a41138a268c4f282750a9e35bc3b78d0d0c6215b485a84dd112a290c4bc88b71c7a176451f4e7b847235b623b8a1c997314b48364859947e0f6e2ec8726865f29345259085065d0efe65c8a42865f09d40f084b3138a268c4f2827503c235bc3b78d0d065e1e7c1a4c80713250cbe31886610d463b9471e8b47216906ee05f8083077e06ec197834908ea0f6c11488589a5309d40f08c0d115235bc3b78d0d0936096c318810b12190f6e1ed86f91ad90f6e72283db1a5239ec4458b6a9cf735bc2758d0d09d2207443e82750ede189c0f088dd177609647f7819c87b734a437c8d6d07b534a639281e112be34a26b6cd6d140a1fac3c44d6d8ba2196c73d902287b7153c72282751ade420c24d83db139d0d2623a8348980302540664349865e0d246008d6c9b931fac7ec4d6d9c8a0a4c13a8d6f0ede135c31386f90fd61a9c76d8a7719631c54630c41519190d261a48c018526216611a86f910b12ca638b8cb8869306ec1978e450691216642c8afb8fd63e0a353cc5714e10d2614986f9103e1a9c5948c010a3209d42a78d6f0ede343426586310ada040c1a449998fd63b4242cc7eb2031207e62b8a6e86931c545b28dd50692027a2b6c90d0a4a3b92197c1bb136e2834197856d091e12045188aaf046a207a2b6ca0d136e14642b6881f046a08a45188a790fd61c5c76d83491e49207e72282751ade1dbc27484eb206620744a4863503c23c2c2d2c8ab13263bca2b6caaf0ada08d41148a3114f21fac2d2456d8a9e39145578a0d136e09d46b783db21050cbe23a8afa837711d40dd4031801e00340188ba320a226820ddc27503c2153c4cc81bb0f46264c4c888fb111e353c60688a920c635bc3b78d0d04b2096c3188627021615b4400881d16421fcc658885510fa23c41148b2918c2135c6b6819d1eee013433181b7110603d4004808f10b217442db881f07d60cbc2124d6d809e01446b680f498c308a4594810b0ada1fcc0f0854f18c23724486456d8086011402386a70fd63c8437c87891d9d06ee4cc81bb12fe2eec3cf865b0ada0a4c630c6f918c106ee2b68295052609d40f08d6f0ede343431886271652300435381bb09ba3d6c40e87f30cc21be443e879f18c2264c4c888a9033a097c6e4c0f1093e1fc42c4888283770a4c13a876f0d4e300459486270c6234346b7856d052a0a5c6e484eb1eda06ec400881d10aa21f4330879f132222a40f0819d206e097a6e4c6a7180207842a7890d022a1be4630865b2101318684f82350fd63dca2b6c2930d4e39142b646a792be27b22b6c2750ede189c3188d6f1a1a0a4c6008b290d4e15b262bc7eb1db530064af89a69653257c4e446a7852a0a5c0f090b502162244445899d11ba2eec12f879f0cc21a9c351819d10fa3e6c029499995f61e8c4c98cb10452266257dc293133329e44afc7eb202d0efe05f808318ae257c59483bf133240e457d49999652266450889db137209d40f0849b130a11dc235888f14662cd45584afb9c8a2ca44cc8a1113b626e413a81e10a9e420c804888b166a40aa4cccafb2072266257dc295052e28444ed89b90a9e1494774882110b611cc23b846b154228cc5588dc915f63e524ccce45052e28444dc827503c2153c6b7876f1a1a18c44cc84eb10022184239847702ca2a845198095166a31846574999942226e42a78ab108fe120c5508a330bba007460043bf92be2ca45098519077e089c11a8229146629ec7d48f270e4602d401382ad0556119c1918060877f3d544af8b291422276c4dc83bf1c8a126e293852504ea07846b78d0d0936136c26e825b164222bc57f89991fdd0efe4af8b291422276c4dc827503c22afc1df898512fe223c80481f11562021c7f043bf92be2ca450889db137209d40f0854f1ade1dbc841863109d6402444581f1166a021c5198171077e04fc0a1825b115606ac6ad8fcc877f09d40f09035208a0efc7f7500984ea078446e8bbb04b63fbc613813f20613d564af8b29051a0a4c53d8f55044e08d482d4f5592be2ca450889db137209d40f08b6b1116225446e898b1ade1dbc68686310c4e3d5455f85251eb5) (ReplayFast.packedGroup 6 0x126e2358ab0804f02fc0418249065e1da424d87ed17d60a4c2b686a714f6009c51946a7846e15b4041832f093621644b286a6922b05c407246a7846e09243b48293122a22544bc8d2914da289411f817101ca04a4145456d817e020c19787ed17d609d40f080bb046a009435388b7012a2cd44498895188a262c6b7856d0996135c5508abf195e05747cf46a7865e126c11a86a71c8a300a64ec52518ed300e05d8c0315611a9e353832e980710443808d6f09961104405c129013d15b613a80bf010635bc3b784cb0c4a300a24dc32f017e020c24d880b0ada0a4c1469013197115b613a8293052e0a340f0854f046a22dc04a8b35112a262c6b7876f08e615b2405c293051a02fc041880b193a32e63f68d6c993b404c19748599c8a020c05f87ed17d60fec13a8d6f0ede132c312858502e20094601480b89360cbc13a8293052e0a3405f81e10106153c05d8235116e025459a8a13112a00944c58d6f0ede132c3128c030adb202c550449b865e02fc041856d05260a343f6849b202635b224dc23508d6126a353c235202115b619780bf010615b43f68293051a1c043538c9c8adb02fc04187ed065e0a4c1468859193a15b465c8cc51ada40346944d6d94f63f145194d298bbe38f2662c227046e0b8c0b88a32997329b47e28a24993b3f54537456d87f61fb45f5856d004a05c464e4859846a216444a897919721cac5584cb9810602fc3f68beb017600941978859112a262c6b784cb04ea1dbc3128c0312f208d42a78cb9082211040438275112a262c3b78d6f05260a5c146880b912a25e47788a11046a224c6228001003a0e446578cc50222059456a885d0bae202c5904cc5803a22544bc8893188a08d477880cd214229ea64bc3f3192d32e63958aa098eb1194636c3cf0655300e3f68beb07f617bc1ae85850db21b3c1e8816903b6018242cc23516d60cba40fc3d106551a9e11a849ba0222ac2197c293017e020c06987e7065e41dc53e43bf89023baa197c32f08ea0efa197c32f08ea2e7c37b8293103e1f9c5f586f71936304c1fc86ef0b0a0b543a5432f8fce348c37b832e877f1bdc3f38b9b17d60a4c0f08edb1392269c4f68a75124e36243538a77080a161c3328f111102220c292888b120e250c77489ff1eba219c59084d506ca3e6412a84ac81a702fc0f0808301a62164137849b077e2ba224dc26f03c2126c5098c9b0c9611ac5588a130fc21bf440a8f03157e2b74202902b166a0254445889311022f3c2c3842515aa2f8e17f8dd0974b0c4c6e843bf846e0efa5d0c06b00ca0d044fa4b9f8a1213d40638c9a90b30a4c14681e1068a2ba442c82371de225bc100846b1de90d1637e834492bf13d40638cc2868b1f84323879509ea031c5d040d3817e078404180d3068a284c57487e112be09bc64d850907f2192c2bd85850a320b640b886d5146619445f18b3492bf1bf4509832e868b126c1a2402782e208fc145812d0252161407283fb004d20461fc85848937078411b826f077f2c9c7bc4345846e0a4c14681e1068a3e0442c43458dfa1f845f5832f8c8e2e82085c4050951034e14680bf0106034c5098ae915621f8437f850518261bcc220810b19360a241fc858502e2027a085c7e10f2a0efc61240d3817e020c069851902162acc4fd87e1198a3094494832f0efe0d12197c7e113f61bf45cf410b8a3208dc19787010216126c4088e0d0e5120461498a7d142a277428c8237052a0a5c0f0854f12de25dc1008c4503e2021c7f08ac10a4a206c41f8861082241642218a35062233ec7868aa289371f842828beb068b15ec1fc8c9a821708dc3808519052a0a4c14b828d0a9e126c0858a15142e216405d80250ada2a8c2ef801d0e5225bc4ba896d12ee08046448bbb188a33ec7b48344865f0a541498297051a09c4137849b0a3208dc35087010216285450b8859017600942b68aa30bbe0074394897512da26746448bbb1ed2014c44481d71be1042e3f0850502162fac2bf8c6d0f29034e11b80bf03c2020c0698a1513f21f8437f85051022257c19748118dfe3cea069c0bf0106034c4084ba18fc22e7e661879492bf1f842828beb18061bcc3be8e710882264c04381290f3e07c4328889512f21ca42e586cf07f2010242cca7d146a1fb47e248119de208dc805456d87f62e7a085c7e11d45034e146826f093615b4069810a8adb26ec4d687e10dfe1414197449b938227744e787e10dfe14143c787950de6309422083bf82460b94363858482173bc4483824d04e209cc4b7820102160efc7748ee5174a103420587f4877f264c3cf8651120e0934137866b076e12bc255840309962e84043905515662ab43f087550c7a31d2197c6470f29042e137823703c22f4c043810b156627ec55386fd124d042e08587011d9a110456086f30fc21e3a085c50509e22b0205fc083017e06ec4f289a3138a292c19783bf021615b424d8475149915b613a81e112de25b46198c0d177635bc68687a309d213ac590895e893733dc50e848d10b1042e4e289a313ca153c5208483090228745268cf7021625bc69487a2877f0efc2b68a4d10221e8c3d086510caa196c5248a47093626144478b6b044e3f7224dc9c51346279413a876f093618947088a429023268c4f2827503c2264c4c8888f181a22a46b7876f1a1a0964408825a8adb)) (q (ReplayFast.packedGroup 6 0x15c02c8ebb1382018c4cf827d04ea27cc67c81cf0ed618c4685842299f31d943cf8d270ca234f267ac7d9126d2bf63ca8a1715fa33ae3828cf895fb101426b8d3117b124de21a8795142e2704039806f00c6015c02a899f00b22fac2c0901d08e614642968a1b13ee3aec38284d7080a1cac5ec896f12da024c5e18c0d11ea2eec21090810eda042c253879f0f460c1c0d4813d076e3e0220fc41f0aa91fee4f186250ff609bc49b91270c4a1e5450b89810ede1c144c28a1b18661f546e7872e926f1e5450b901d14361c1469d89808ff7189421a8795142e01cc037805700aa016489387fb0b0240742968a1b1d761c1426b8afd0e551fee67a91270c4a10d43ca8a1700e601bc02b805500b21fec4fb84730afa24dc296872f1d7644cc4b747fb93c6189401e87950d42193c3fd9127142e015c02a80590bb21cbc4b7896d17862eec802809520fe3aec3b08cf90e0a1e8c7d48cea9ea31c0c38f871b140e36a450d47fb886a01cc03785190afa11cc4fb87fb228633e23fdccf9039f01bc21a80730a3215f423989f70bb225d44ac891b12de30343ca8a170a9e1db427584d709d21fec0e7491b875e0ef435647fb92ee311402b805500b2050c09c9005012a08e406541cf9382018c4cf85291226246c5908803039e198c35747958fca44e4039806f17d6160428c87950416284c80e8a1b0ff634ec4f1848d13ee3d448a18647141d450e38283da9ea31c144b68bbb1ea11fee1058a13203a286c382879500e601bc89c85810a32191c3208a0f14161fec69351418cc62bfa3cacbeb0f2a11d450947958f2a44e437e8d208f2b44e43c8826f17d6286c382847708d6278c4fd8d3b0e5625bc100913b13d51e463ca86eb0f2133ae1468ceaa27f01cc037913d8a5a15f289dc09503ed44e627a80c68aab08e445b80950aa944de0af855ca26b01cc036831106b1399e1008c0d04fa399c0fb4b4d8c4e2d32899cc0d2263135c3b6512f89c236c2896c5cf1a2d44ae6fd84e112aa30346d84cff80e201bc67f501d8a6e40726d0c1df03c236844f747a78532198c3d3512999b61c9a893cd3b13c544966739004a1af1c643ad90d6a24729ac5498f4f1515448638587a0a23f1d8c310511d8d1e186a88dc1b31fb544663b687710c6209e43f94e87823e3a1a88bc4110df611bc21e51158a820dda790c3a51e413d662058f58a227046c080511199861d643c7878b050e3092809c4052025443e1fd847f0af5443613a827b22170a7445987f2a2133bb42ac855d07ba043c59151078ea61f34638910321fe152c882c2b30f7d440e3e687530d26440615887bca1ff27bc03050fd89e23db287dc3fb0fda161287cc38f205d3dce2098f7319a143de3298a60a1eb04b40908268a1e73fd44ba50f1890e027a877c39506ed43b609182e4a1d708b438481df16551d461d78750a1d31c642e450e78e3e1722690c7cb1a4143960bb8fc90b6136263f28d88a1c7025411c81f6a1c3122c3a350df89163b0a5c9cb930849437605b821ea1b70abc58e43bf8fd60efa86cc7630d16186a86bc6870f7943363e487bca197053c08050c38d76160285ec6ff0de942ee2a18462a16f13c422250a7803a429a859c0b7044942c613e809103ed1b2e17182df0d961fba857c3f30d9d42b63288e10a14f0c6c19e509f834e064a84ec6e519c9425e34685450f89424609b81390f45423e04a907ea11b08fc05a8206a11702d423b802ea1131c2c041508782d215f2842c1e70812240a841c3031631420626b8770a0ff101426b8422a0fb1f9c5cd507987d21ad2042c08f010941de2708d6ea0eb0ee42d7507184de41b63ac8792a0d719543d050698a321eea832c7a3184e20aa831c587118141763ac878ea0af03346848212a0ab318c3b750518cd62082827c70d053608440a187a2a09b01dc0794cd784f6335a825c70d053602a4108504788261112822c51d0f4612a414680e704cd41061408801116140ee274876c9e6b3cd44864915891e245281cc22d107140de176836aa06b228410950338e221ef280bc405202d40c637886f30f7509fe40088b104fd40ae07e826ca04f151c25f50198a7a1efa80bc0951989404e3949011910225b25f2c70f02f208c45f28ecaa01b194c2c38b32a01307140ee4e55852e39527f6c405084531e63308c789fc3390435a4fd58f9637b27e6c47b08c53f160668f2b01a13ea613a89809f3f0a6472c8b5a9f3705842b14e6d82b239b27ccc65b1c3d3e5682881f29e870d6c7a1835e9f0307045914f79910225fa7b9c3cb098d3db62358cc09eab190c0204f3b97220cfa790c12d00813c3645086e69e1710147914f078c76186a47fc8ff08493bd6090826a9de71bbc1364eeb841e05046104edf8d5a2ed43944ea3836e066a73dc6e303dd39c63af82b904c9383650180609be3006459088589adb1c3c58888810422083c2c480a701522cf2662c27509ae2f1e0f88bc7084532e638d85490d221f12601c7d31f052c763ec8e649317053c05c485987721d460a28afe8e9f08440de82128d4f02240f181f08adb1fa483b449b8b0e2c72197c74f0dd21d42013c32f0106009c809902b142226e413a829703c2153c11a849b012a2cd44458893112a2374622898b1ade1dbc26b84e909d611cc550801d195e03340b2885b10ba213c59090991fd9) (q (ReplayFast.packedGroup 6 0x16402b8055200a45744f9915f9c8a21c28aec0e313f6031c501805900ae015480284e10eda261447d8c3318561cac4f786dd0e0a1c1c6728a1b140e278c15c8f3099fb09bc67e513584ea415263dc095045607c25cec52118ed21c613a876e8f871c647a840e393ce038c2e587c3140e21c450985df13ee0c9c89a487193ce038c2e58b7713ee1774507846f18f51f0e2ea85d714262ddc4fb40e393ce031c5018063133e038c50987c3140e1c1c43889ef02f208c4394896f12ea25b4606899d167e2c445ce915f0b6a16dc3b7876d0dc640d427284e70426083c590814122ba1c6c50d515f8e0e031c501887113de08c4394896d177625d44ce896f181a05e44e08063133e1c6c50d876d1cae1dbc27284e7206a2c848ae879f16b60a6442c515d9382018c338866f15fd40d60d2818c973b038c50984110f86281c38389e710e227bc11887290e022e7437a48718e46104438387010dea21c44f54b9d818e280c031805700aa267c02c896f12ea25b46068b3f17761dbc3b684e509ce134475d875d0eca1d8450d89f314162d4c13b85870cca05dc2d7879f1be24482438c0c71406015c02a8059046e1ca44b78c0d0ede1db413a84d113e61d9475d47c381c61c0443884110e42031c50989e70dea1f0c4f98b9d0eba34de50d8705049d2e760638a0300ae015402c8ebb09a21db44c28c331ad61cba3e1c0c71406015c02a80590ebe1d9450d8ebb0e0a13443e1876c90e3038c50989e713de1c24118872912de30343b680c714062e7450d87190e02015c02a805909a23e044388eba973b038c50989e713de08c40638a030e121ca44b68bbb12ea25644b78c0d0ed22704038806f00c6267c3cb876d1cae1dbc27284e704de2e7450787ef228e2ea457f8b2103a61adc2a88d36973b015402b8059018e280c2688ebb1f02132c50989e713de08c4384872912da2eec72b896f181a2e745059035173a27bc02c803d0f3e2c1428c89f30eca33c281ac0c714062704031899f0cda40d2071c46f01c541a62f188e6a06b205c4f54bdb97b61ab239bc5b70e6b077c81a893c81c7279c380873520d2281c0718a0f0bda1fa419740e3818e280c5bb89f701c6278c21a83e921a6031c50183e91242255c68a86ad03a2074c39b50698bc61c4c3a647378ca2031c50189c100c6267c6fd865b0cba282c50d8e970eb61c443e990688e6b279c07189e316ee27dc0638a031382018c4cf82270e6a17b42f187410e6e283c50383e9048227bc8ad892112ae34543568dfb03a2074c328865b0cba282c74b8a1b0eb641a28adc179003a35ce436818e8e6b1c0439a87110fa61d1a39ac9e718f6283c50d8f4b0e6a35cc0638a0316ee27dc1f480e313c610d4356895721a712dc78cd0d3222d31ee380807300e2015c02c8e010fd21e2436c8c7b0dad038e380848901c6283c2f68b178fd23c62071c05900ae0154802848901762ddc4fb8701018e280c037806d07d245641228a1b01c61c54051874d0bc6281c385865b0d5a255c6a98d5b228a08a458b51598e221f4c76851578dee1e2a8aac71d0441454e2438440a2a310545d94f81818e280c02b805500b213842688f8113f5453e13786a6a29b0aa43de514b83be084a8a4c0a9019d35963848d651425451e38283e10cc23b7a8a2cda103be3d8c4f74c4b8426312c0c7513f9db63e0c05c513d846a354a89ccda30f4144ce270876ca24f08040fb501d87220e2c2b14f8188263aea7abc7591b051e5631e878a839f198c35a40c7818e073c4fd879513ee11fc7894f518ebe1bd26e7c26f04c92fae3288f068f2b2fac3f58a130fb2286c38287ed141e031c0e789fb00e601bc8a1896d177611ac208857d0a32349c7a88a0b0f2a25ec4f98dcd8ec623e265ac4dd09b62c823cacbeb0fb2286c3f68a0f0fd6284c382914312da2eec03780c700e6073c4fd846b0afa14643cf87a30cc6198402a805700b244fc75d8977188a25bc606806d13de35144f1879513ce08ec00e8fc08f2b1e5450b8beb0fb2286c3f68a0f1382018c4cf8821196a34f64e08063184532d66868f5b22312fae0e789fb08d62faa063c1cf13f613c406346a380e601c465a41cf8d46073c039806f00ae015402c8405086a3aec23b913c8d47073c23b86a299f32ea466b8b228d4734f467c8a1b039e1e5450b807300de01b402b805500b22fac3f587ed1426283c21a8d450afa44fc4f785191d76135c3518423010e03946e68dce8d471c1447b8bc311f62eec4b789850f3e1c9c351876c9b9f1c144e0806300ae01544cf8059044e38f4802896f12da077c60688f517762c44827877119ae129c3cf87a704fa3d5a69ec795142e13a469e876d130a25fc47d88bf0f2a285c27481cf00e601bc02b805500b210d423b857d0a3214b475d8405094e0e042104d3d8f2a285c0e78631141e1fb423b8bea9a7713ac3b84d3389d20c1c2104d3180de01b401d8d3299f31f6480e4cf5894e1db41b086250c3133ae38e82af0f7d31ee31d869e9753198c14c8b5a841719c45ad41cf839e284c3f5820a95fb1d8c30c49379326264447d8c0d08421db43fdc2ff18f5107e5d4907e839f278c89389370ff61fb4507805500ae016449b8afd19ea286c3ca8a1719d61cac4b78201181a2f0c80281cf083e1dc20e7c96f181a1e5450b8cd7012a25b45dd8bc300aa) (ReplayFast.packedGroup 6 0x30344ac8bbb1cbe081c50783e90c6218cc2ec8c1919e21fcc2918821039f446c0e74207818e284c50d8705225225b45dd8cdb017a27cc1038a1314361c1406380bd13e6038c312803300e601c436985e1140e10d45ed86651ad7282c6a9c7630c352f6e38280e30c4a031c501805700aa01643cf8de50a323aec20a8765097e186c73f4207818e280c019832d00ae015402c803d0ca22d6c6f2828d1d7610543b2831504ca1c041378d8321d627ba019c2070df2284c66d8033040e1bf450b80e30c4a031c501870113f6138437c8a1300b2015c02a90050dd601cc0388cf312de25b46068bbb1ade27cc5ed8a0f0db21b4c3eb865114362d6c1468c299b9e1dc25edc2070dfa285c37c8a1300b2015c02a9005018e280c38089fb09c2038c3128cf312de30346b789f312ee36dc10086eb0dd21a843138933141614645ed8c2905521efc132826f05ae438c87589e313de324605a91549853015c02c869d0c352f6e2d180c71406081c37c8a130dfa285c02c805700aa401467989771b6e1c044fd84e112660fa42b1813901c6189c50586330c6225b45dd8975191225644b786250dd62704031899f13ce08dc30d8e670ca21a1c01c86b51436234c0e887050a4231ac61442079922281c38f80330b422be45078207142617640638a0307d200f469a864f0c4a354c4ba895917b5354e2ec872f2286115450d4c918066168457c8a0f040e284c2ec80c714060fa469a8a0b0c4a1c1c32986ad1922255a103c0c7140600cc2d08af9141e00f469a864f1416189421a805700b2445c6a98a070d32173c4f38d6b14363c2410389569ad71c543a987c719ba1d1c22486f49aa700cc38a803d0b422be469a864f00ae01642e285c10d361d4c3e386f508961d1a697c6871a5d34d631286411f7d344e38e915c806700cc50785ed1426279c6b589eb0066283c57c85ed142617845038707018e280c4f385cb1382018c4cf872d12de25d44bb8bc319122cfc6228d1313de1c8c68d89fb1aa61bb437e8a1709c220e47db89f305463d8c4f18d35012a0074672831701a21b8420385b5067e057c1ee882c9aa7346c4fd80c71406284c50387070e5a25dc622896d1776279c196805700aa01641958d5308061bcc20a8ebb1bc613345058ce10b0e278c8a288809aa71c8c37a8d35016a0894234828d0a321ee43d18a1a9a6b27ec063832d13c6124c04a801d1b09346e21a803b0e02104421e844508e2027a689ca0f0bda284c2e585e1140e1c1c396896f040210d40ef8d1313f61c0420890ce9a27283c2f68a130bc2281c38385cb0e5a25b458889e702f2077c109820f02820a345dd8975167e25bc6068435018e280c6898a1709c240e44f98d350e361f5c3038d1a9a6b031c5018a13142e038c14681f90b9627040378063133e286c14c8e5f0ee209bc0d486cb185202ec1234d1395f21bf42d487e31a26286a57cc6250c8e3efa303c651100a16c2019c4350b96015c02a80590c0e284c2f1911713ce281c4fd8d3512ae264c80291250066281c0bc805900ae015480281df00b2015c02a900513f6458c01ac01d15f2352a019c9e700b2015c02a9005018e280c38a83e913de354c01a801d1092322419f831d1af2286c385865b00661e7c3d086b5028a06cc69e4d35886a181c50991170bc6172c103cd5b0aea27ec50389e70e2a01bc036805700aa00ec02c9005224a00d40ef870f02f2456c10989e3014611f469a403593ce016402b8055200a449406389ef1aa6025400e80cd014635e41208207143627cc3858034a24b08a489e46078b96015c02a80590c0e30cc892872e9f7f038c50b4da18dfa1e2a67ec5970de9181e30386251326031c50183e900ae015402c8ced142e189c3188633141633f43ad876114363aec28e8cf099fb181c4c9862519da285c3138a0b0c6618c40638a0307d20cb42cb899319da285c3508cfd1436186c39286870be933f635080c71406015c02a80590f2e33c428e8ebb082a186c37a871f0d3933c60638a031326306438289211382018c4cf8e090ac21e7c5909091228130663828521183133b606384350ed21bf42d48a1b0e0a323c3aa90c519cf0a143bb89f2991f10d437e85a91436031c501805700aa016401e8a0b1a4e147428c8ebb0eae105467845a98ea616a2303c957124222ac0638a0307d210d42e5805700aa016407186ad142e194437e8b751416194c32a8a0714361c643a984550f9a1dd439790051bba1ef43c789f312de14642a0828d055e368413789331d76096c4f78259093e1c243038902985701cc036847b06bd1dd63e6828519fd038e0638a0300ae015402c80e313f6138464786eb0df2284c6739005121e286c61589851ade1dd467e89f29857031c50186f91426016402b8055200a1bb427088fb186633cc3958c2b0dba1c1c4f78ce5140e278c7df8cec921f13843b68705121d3c262ee8f08991f323c673916180b2015c02a900522c227bc11489e6a2c3016402b8055200a07e489e89e699cf016402b8055200a339c5094c8f991e23ec4c280e313f6031c8998a02a2bb0ae410e4c8fa2c227cc8ae8a1300b2015c02a900501c627ec0638a0309c21c548b2809519ca41fc2018c8f1d7545968ae8a1301c6458e4f1847d048a34c28b0c05900ae015480280e313f6031c50184e11c8b09d47228772a2bb))))) (q (q (q (ReplayFast.packedGroup 6 0x16402b8055200a3bc438187071766281a0dfc033023227da031c037037e283c03189f300b2015c02a9005046e06fc507824f0ea61f342ed86fd0e5e25bc10084351f5e1e3a127c725018e34da0dfc07300e22be46f040638eea1d64142824900b2015c01989f70d42018c0df869b1f0906fe21a90c880c71a8450d805700b2281c34e81bf0cb6016402b8055200a176c11b8e3d12da2eec4ba8b3f0e0a031c50185871a4e1e845a98be51832148c0bb8d3c806f016402b8055200a08dc392803313ee031c50189c100c6267c2e585ef0bca283c50387071d9625bc4ba896d1282256459f8bbb006e286c34e824f0cb627cc1d68a170dfa0a143ac843517b643143c989fb141618943bb85871a4e2d4c76f91470c160744291889703a63a2a44bcbc300b2015c02a9005018e280c4e08063133e025c2718809200e0bb441643ad81c6225c3128d6a837f282c69a861a806f00dc01989f70bde283c02c805700aa401411b85e5140e1c1c765896d1622172c038806f075a27bc0bc81df041e0a340df8a170f9a10b417241bf806627dc2f78a0f00b2015c02a9005046e17945038707018e280c765896d162200dc1d689ef03be05e4109820f02821e5c4ba8b3f12de080460685cb1382018c4cf80e30c6606fc3188c2117ca16dc2c48e5f00722c8446988b5063e014414f43ad806627dc2f78a0f00b2015c02a9005046e17945038707018e280c765896f04023034031899f055e1c7411f89e3075a285c07188970c66397c0df8631141627cc40c875b191e0b5c1324c8f806627dc2f78a0f00b2015c02a9005046e179450387071d9625d459f896f04022f0c2e589c1133e33fc3de826f0ca21a9c3fc85890b5e0bac2aa89fb0622346a1d6c71d055e00cc4fb85e50bde015c02c8ca30f9a1d4c1d68da10f7a34d434c41bf80b2015c02a900503c200cc4fb80c7140609d46b7883903e2132c7c089fb010e1c041888444806f339c01b8cd913f500de0638a0313c600cc4fb85ef141e016402b8055200a08dc2f28a070e0e3b2c4ba895912de2f0c2e589c100c6267c04a8809037e0bac64780370a563f9c32e905e991f016402b8055200a025410080331382267c18488c30fe2078c0f941bf80b2015c02a9005046e00cc4fb85ef141e17945038707018e280c76589771b6e25b45dd8975167e172c6c58a0b1a6a33b450b84e1191e06fc670480984022f0c02c805700aa20248024cf18dca07ca673c03313ee336423d8d3099bf0abc66dc71d043933663808bda991f038c31980c71406138438389c100c6267c32e865f0d4a15642b181391e512f6e21a80331a2227da5e0c2931d252ece0198b8f13ed27ae01989f70e1e3594503492d8b9616823bbc6251a6a37f4357442d84de43aa103c7030de900f63ad86f4806700cc196803d040e1be418a842d15f234d42c8864f0fbe3bea216c20700e601c421685ed0fd21b62216c033007a0cb418a842d1436081c21a82ff018e280c02b805500b2283c1f487771416195444b8a170fbe348c49686ef0eae3b4475d89e713c614742ee87a517823afa44bc62701c51dde0198207085a00f4196831500b2015c44b869d13d6286c503870b141e196c0638a0307d21be402a87770ec21d5475d8a17170314743cf89971b6e11523bbc0590eee1bd24f5c6ef0c35225e019803d065a0c5444b8206925b1f7c6d048978bc610d401d846f16ca389c122809e885b00cc01e832d062a081c3e987110df201cc03888970e8e10b437a87530eb6285c5058cdf01c5225e1038033007a0cb418a86f9086a16442f685a9141e285c0718627141620163ad8d50840f081c4f54777882624b2351c7590f19181e3b8855d0352424488444558a3a13442ac42079426081c50b845514361c143038777141e1a8c8a14777942e031c039807100ae01643f186d50db217843bb869f13e60a1412b46a392da2eec50b84551436181c3828c8f0d461d5467146a3818e280c2ec8a1708aa286c303870500ae015402c8de51d76285c3ab86fd018e10d467387928c0f031c501862515f234d45078a0b07d217648a1865521e5115637e80c7140600cc17f8b8108aa10d42d48af90b22181c507865107d21cbc4ba8c89066e0c5c69a8a0b0ca6281c38c85be8c0f031c501862515f2283c1f482158d5a2ed439742079426031c50189c100e601c40378063133e038c3128207042a283c3eb86a319b21b5444b872f0ca2201433b8a0712de25d450589e70e0e30341008b3f0c5e18b42d786071cbe0c6c0bc87f30fe227bc1578f6305ca453c4f1421581c618943138a0b0eb6338c2ec80c714060fa401982ff01c618943138a0b176644a44ba8c8912b225bc10086330c62018c4cf82151ad21dac27384e1103a200435a8889106e2f6c0ea82371d7e07bc0fb81e301352ece3ad8059007a1c0c384870713de281c15786870f8a445430c421581c6189c505875b0a32085438187090e0e27bc50382af1c65085607185d90c6618c40638a0307d244a44b7897512da30344ac8c8916221ad472f85d9018e280c1f4803305fe0cdc1dc831706822704031805700aa267c02c881d0fe62c844448bdb104221640ea851f028608dc75f81851d7608544f1841513de02d45d94bdb83a2279a103c0c71406284c07189c100c6267c50d8705225225bc4ba896d1866) (ReplayFast.packedGroup 6 0x29a411b86df232f430439751958402352a8c9c0b5193146461518266a31f25946a2518d87fe16125e8cbd111ad462e79580cca3132134863d0c70449461e64d8790a30b45e46be518383861b528c0c3d302b245fe0e38054a2fb45e42e4517b8d161a2402a51798cfe1a0402a51778cfa1f5c3e0517580aa1a4473e5173a06211a419480549c4b1d747124fcb89963f2a871c68521c545c63ad868d0f8945be0208313087945b601f812307fe15f28b5cc0d1c69311e11d801d0e5e311c0665169847600745d75167944a28fc5518a97153a2a7c11d86270e5e25bc6068e350fb22a628b2c4830a0611028b1c6910d2601528b0c32308c145762358a72a2b70ae43af87c49b7b14cc6de50518e0221ba632cc650abd1dee1d2877b21ea0102233c66d20a111862308466a29f135c256514786e601028a2c7e91b65450638a846f1ba944f63a987cb1cc944a6383870914e917ce24285f31c01449637b91218eb21bd288ac721057e0872888c5db1dbd10ae332842b16a544363ef8f1ea1ef1f9c62c50f38bc616827adc6251a2d32d6382896f12da30345dd8fef196a3d6c330852519293d6e14b8d0d1eb6208488c4cb592da2eec7f7896f181a34343d18c270a4e208457f8cb5223143a6157821ca1c71a0c02a50198fae1bcc37890c50d0a1a0c02a82b32031433e3c790cb85122c3a862c6f30de240c43de90c382b214ec1588054a147176c3974faf8e0e161c7d7509d8d261ef284bc53d00a91b26364857ea1170a0c02040578bca015a82fc287008141763798b2ea09b0d9459150118fc2404281cc26504da047c8655021829e09b280bc2a3043933563828b5b184e3352757cacb099a2afa019c0331d5d3c860198f20a02300cc8884d8980663622587c033161d3c760198f1c9eab00cc7aa4f1f80663c7a781c0331e053af60198ebc9c1700cc7054e9d80663a72758c0331d6118fe019863e830f00cc0c34c838066320a40ac033102930960198c24982700cc6094929806624a264dc0331935249e019892696bf00cc5af4b5580662d52020c033008119160198644966300cc598500d835209fa802c6fd0df22ba27f3c6f914c92c5638385d502f22c54394494d806625327dfc41108e2110a7d7d01115e93e063a9875715853de608f81009ee31f547324f298ec2186259bc033166d36ee28c8dba80c300cc2a5854900c13c463878b691622378437182129df729cc0bc8ac49d9f1bc44374ecb8afe160c1ce83fe9aff00cc3de87bb08ba05646bf4ec988be11a423d80b89d771ae486149fb80661c8411085c513f61702746c2bf04493a2e2ed8a469ccf189c6d88e4b9c361ab2719c3cd1c5f10542649151097e384e090841c9bfb29d453d891914f12c363af8b0c970b39845c2856087bb0c741ee833e8a0700cc2814def89f2131a6f1c0330c8e385c75e486f80660c4461685a112c221ba35fc7110d7d37860bc85d70b6937161e483769b7b00cc1b9804109ee03e42614dab8d261f126c7c62714c13616375861a9af319445ad4d6b8cca29826b2c5db147134f6709876c9a6f05c42c14d358baa28e2698c4ad094e04fc8264d238d061eea68fc2b305624012661c0330d9e0fe46618c9b0f210096019802487830f048514d1b93222c12688c3ff0af533fe3b6870d1b5533ce04080f299db11d422f4ce7920633664c887a8998b1ba42e04c9f8fd62972647cbbb117e1e8c3cf84a703820edc66a4c7194aa07945294c2b872e0de25f9cf790ed92f9626484bf024203fa5edc0330f7e27ec3dd4bb3950602545114ba594c643dc52f4b779c962aa426b8ab6961702cc2314af9a042362a50dc0331615285e15f8a0a94271524507c68d0f75282e34787bc940f071c34c4a0386463c924fdc15516a927de01982c11afd27ce05b846293df00cc6c749eb9c961db217bc6e105ed267e2e8899e912f101444b48b7847222da05fc797017d279e3858f108eeb1c043ba47518e161d4234bc033023a010234ac69500be1a5a4f1cec11d19034e3cb80d2938309f4886499f8e1e40320ddc797037524be2ea8be4912f078466240bd8f2e02f2416c017105921660f090169013019c6e247a793663b3a3c4c70d0f4d1dde38490388eeb19245d247518b0e347a2d5c6ff1d91117638d8c70886b199489043ad8ec2425a127c06b0ea106fe00c885881c71c4c49740c78ebe36f2050c68721d101ce391908a80e31c046f7406f8df21e22036c46b1c5d01660d185aa80af327c02ac03300c100ee53e86f714f500de4268900806700dc509916100b2015c02a9005006627dc01b8a1316ee27ec2f886f9018e280c01d8241048a27bc4f181df012a01b450b80e309c218942d082ff1ee2352a036c037142600ec12089ef13d600cc4fb85f10df210d43ef806313e601b43888bf280db031c0414063850a417201dc037142600cc62889f6806f279c02c805700aa40140398071046e00dc0318a1701c6189401d806d19e63bc42ed8705141e286c3eb86d880db25bc0718625037e27ec0638a0309c200cc4fb859f00da30ac4f1406d84022f0c02c805700aa401484e8d4a8077031c50180e30c4a06fc4fd84e100b2015c02a9005046e00cc4fb807300de01b401d85a105fe02847fd89f3049e25bc5e1880908420254201840513c63aec23d876506ba037422e86f4849f)) (q (ReplayFast.packedGroup 6 0x46c6894870514fe1c0c8d6c0b3235946768948e3f14f21c0c3828a7f220e29f479c872522a211a453886f309ae46c423b847b14e629b42ec83e9233a43fc15987c50ca21a1c7338a76a33b1c0c3828a7f233a44a28d8c4690de6105c8d882b321fe1a4422e8f8523671f6424951b1882e2c745c18492a35f025452951ada2c617228d5c7070e0a1c2453f8a730a6e1c0c8ae8dd4a34f1c0c0f647fb92b2322435687fb066d467634885c8a2eb37ac231832922cf02cc02a50e3828a246c150c05311760a8279ccf390e0a1c243838a7f22521a4c87185370fb21f02871c7090e0e38fc53c87030e0a29fc894910714fa28ec2ed869314e63e1453690e3222b3a5439750e38e0e1c24381870514fe44a43498f391c4a29c42688e3f14f225bc4bb8c0d1b6e36c44998a770a3243363ad87c49e731c143848707056229fa769c0ed1da538fe384870722521c1453f867d0e0635f26bfc5e10b7d23ae4b78975181a256472f8cd71f49201e0ab89088f5f14ec02a47ad930a30cc39747078e0e23ac38187b50f5a1ebc40388f98f82467411247af8f721edc58647ad91d61c0c38387b50eb61d743a987050f5e1eb43d590cd1e72172488a85c1044a0c5c1938453044e172c05a91770fb21cbc8b3896f12ea30341008c8911f225ac52748f98eb61d743af86f30dd61b7c47c8d7f1ade09d42658e3f16ed35fe3ad875d14c2296c52e84d11afd25ae51a8ae512d62b32866c8eb0e0632627b8ca450bb62b2279cc70311d645d43834d7f9b6245dc53148f99bbe21be5458a8d1c862a1a3dac86f11f21ed43d88b0d844a116c2e448f99afe21bc2a4869313dd21be40387c5233a2422403c2bf058245d2383c8eb0e0e43344378b0d15ae23e4569880709961bac3ae8ab909a2135c5628aab0faa41646aec46b1aba3db2403c70711f22b4c86688eb0e06469c866886f09961c1c4758b0d15ae23e45698f711572105426180e714be3ce43b58a47046e1b7c14682b91512096c40388aa9ee3134456287d51ee2377416090e29e731c0c20a84c301ce3ce48d3c7d70f7d3ce636f828d05722a2413a88711e72096a47cc707161a2b5c4378a5f148e08dc47586df234e2b1426884e115722aac20a875d0e0623e28d3c4cb21b61bac3af875d0eb62a2455c8ad109ae189c555913521fb021c7b64b0da19a328c475486f8e0e433447591a70e0e23ac866886f15721d7452f8a47046e1c0c1578ceb0fae2b4c2ed872f12de30346b787711b622a241378ad104ce2c348b880fd00a9329638090fc90df1c1c86688eb234e1c1c4378ac514be23ac652896f181a35bc544875f21b53296383886f158a291c6528ad30bb6297c52382370e5d3296866870714be329447551a9816a11dc71684611cca37741608b54994b1f5452386df0e060abc86d8ca50f821d7c7b18683151228b402a8d6f04ea02dc4c280c3111e2cd4555486fa19a1c1c52f8a47046e23ac38191a9055e3d8c51691ab12de1cbc2e585db0bbe2b4c4378a9aa3571c1c47590cd23520abc52f8f63145a1b743818bc3181a3c8c6b78aab151210443af8ceb0fae2b4c6d88dcd15a146a638388eb219a469a8d0c1bd031921be3eb87bf0dd61bcc8d08aab08da21ba8d3cca315ad43363838a5f148e08dc47585190a6e152c2a48541158a015455c90cd15ae13448d3891f12de156439783d70b96176c56986850fae076c36b51a78dba303447a87711ade12a41378a8901ce07f2866c8eb0e0e15242a58055057e06b42a08ab90a6e2b1428c8a5f148e08dc3818753219a2b4c2ed87cd142e2b447b18a2d0e5e25bc4bb820111ea36dc37e91a7099616a686785a8a34f28144ea89b30dba12a4253855d01ce0d9c1b2815f117a2bfc8148a88a19b1d4c34290cca34b09d472651a38886258404f4fd58a763f528d0c75f0eba2a2442c8ab8816302c410d519d816e458a64cc2c1216523ae382870715b21c0c8ce822523321c0c382919d044223ac11f8a3691d71c9405d8705233a1c1c56c88eb0e0608942e4918108c2104464c849314d22ad40e38221044e105456186f3233e0a8c16482cb00aa2a4c1e388590b022bb4285892899331c143838ad911d61c0c2e28411156a17a464c8ae6a33b1c143838ad911d61c0c22c85c5233a1794552519d8e0a1c0c3838ad911d611642e285cb14d2104455a80b5146e02540518c4714a145f619482b7856a0adc02a48eb91d64674382870715b21c0c8be919f816e0ab4112519d8e0a1c1c56c87030652466411280b700aa45e40ed81c8a3330ca48cd5193803a3982475c70514d21c0c3838ad92332464c51b823915ce277c50c89bd0dbe46748cf88eb08ca11a4552846b0a3229442ec872f003a2b3c4b7897512ee0fa4100899d191236dc75f833f0ac215641758161071a07bc0f9894f034a022458c519f8e0a1c1c56c80b7233a1c0c8cc9193146e381c382870715b21c0c2e4917b15c2028c3828a6904721c1c56c85e514a2172c5738aa5188e1cbc3808599010e25bc2228c0d0996061c6d88aeca33b1c1453487030e0e2b648cc9193146e08e4573831706520c9c55285d90e5e25d4644919b044a29440518453003a311c19e808705fe1c04221519b855a0aac02a51998e0a2b9c55a8c998e0a326405a8a3714a2176c8cc4c998e0a1c0c52885db2332326451b51998e0a) (q (ReplayFast.packedGroup 6 0x76c8eb525f8e46119292ec29314f5496e548829314f949665488ad715be29f43328b04a4af076c36a5255a4aa196c32a8ad0a4ab2b4c3328adaa4a71c7c22f51ab9d2a47744b7897512da303459f8bbb24522d6c3d18c270eda1dc46b5827d235610d49298523158946ae5688a49235629da929c4350c5a19b43d351db94fe29a40ef91daa4a3262c23051bd8a8246f45aa8ddca37b15048de5231a3e62bac56e8a4d15aa2b8c9188a7aa49f29dc3138a78a49b35bc52c524b951e35bc532524984622c52923c4f700814836921920d0ed949165418ab5017e2962921cd6f2483298c6d88a60a47f1944873523d94a635ac5824e1b9c3637ea91dc2c90596160a69bc7d91a6d48e60f2899ea46f2a4453e8ad715d2293c0f28b14a307071c8c152358fbe3b6a919c7df1f0548c68fc922f9ab210d2916c7651a0146965478add15d22b8c8d28a64a457488c57591ff0e51169621a8a8903c209d42d28870a413020c9048a90a4532b7c53e8ad71e9e293a913c77109c22ab47268aaea44b2b845768ab5154a2b9c56c912b159d485e549921715d948465588add24222ba2891ca89224628f2911c01b23d22baa910ca8f15d6477e8ef8a4ca43f2a4457680bf14cd3fce7f98a68a43b0e5418a521b95222bb45748a4f14ce006c0dd521992de25b46068bbb0f422a4c90bcae115ce4694534521595922b145638a7323f22912909ca8f14ca078412d521195422b2c56a912b15c5483e00089a0a41b2a2c3138a8ca4172b843138ae6a413481490380bf15062a2c5408a89151a44ac543520794c6297c52b8a5d14c244ac52c520581062a4a901caed0e162b5a900c6650f5135ae6b58a5ea3ff29fc1168a68a3fb1fa476d51fb95be199456b51f982f2126a8fbc90f150d47d63f186d4a3e7006c56a870b15d547c64c591d501c947be00d8726a3db476453f870f15b147ae4c98c3323b947a600d870d14f5479e15d82bd00a947966ac8f4ea3c72a3c54188b7144547860e3861aa3bf06ec53251dd9d2a1ca28edca5115d629a411b8a5115b22bac58a8a7ea3b31c2c3868a74a3af1fb436a44c582b20544260c4c10de613128eac11d01fd474e5dd8434a3a32bb456f842b15ad473e0f08bf0a39b1054391845ea397189c70f51c997261c9a8e3c5870b61471655685871555470e5748ae515be293c53e8ad72383194c8dfc587125d3bee77d8a44a37b10546f551bb8eae326c3c95053a0a62b728dcc72715a946de5738ad308562b6a65bccb7145d46d688f83d58d2a0f52649cc930f4546ce1428792a36329b453c8a7714ea37ec53951af94ba299c5328a6314c2296452b84e11ba546ae0ef8b1498df1c64637519d869e0e6c18a515d8e3e11927cec389121935b66b6888105323e72810c155204144a656b84d71571171e37785e70b8d43fe01f828a8c7f1d8c31f50e38fda34da395c01b0e554336147829115fd38ee313801b0ca6161c2e685af0c1a250449a49298fca38ec4945027803608e42e9872c9ee7057c2ae8f398286033a71fc1770cd216c2408c7ed102138c61cd83a10b092be62c38af89b730aac173483185c20b9411f81728e13104c7b98e7f098d1c1e00d8445010e20c200dc7070e12006a650c6790cf60152382c39b07fd11361fd8ca0836b161c53a419583d2220200dc9c913da1c0c36f8f391c7e1c148948a7914fe065400d8a6f124a29b42ec844d0262467453e90cd07d20acc73a8a770c4e36e43af875d14d629c471a84d1130a261c4bf89891866256446e8db70e5e345435685590ac6089c0e581b50cae438c0ae82df00a609bc444825b04b203b40cb8809047607526dcce3f14f2467453e870322521c1453f8f39032a113486682b31cea29dc313801b14de249453684110db638c46dc87c51c6a36c44aa865114e2132c4a0860b06c2409a866cf390e0a29fc0ca801b14de38fc226805d22522494539915d0186052c3ec8eca9ceb1a1c8664e31889a38fc53c8f390e0a29fc0ca9129003629bc4928a6d0e06261c4ac8db914e646ac0618bdb8fb22f6a6dcc5d90e060fa41598e310d59113679c870514fe0654894801b14de104438190ff065237546dc8468832b15242a590fe80371c1453f91291e72065419490ff056611348948195064e29b471f8a790bb23ce419490ff062e105c3828a7f0e061c948ce8a7d235e118c8d8875b0eba29dc538862709ae1db44c2898711f612dc619895920fe1cbc043822700361f640b487c105ce194473a401b94da29cc24983e902ce036c00d833ea3631f1458e86510d0e29cc53b84e107d2399a8d7c32714da0c5c20b86ed0de610543e28b1d16ee194434385bd14e629dc1f48db1235b1fec4c3519d8e0a29fc8948703220d113679c9129032a0ca487f80b31442028c1938a6d1c7e29e42ec844d188e28ea226d1af144106563828a7f22521c0c2268461235a1c0c3828a7f2252441c53e844d08be105453884d708c21bcc71f8a790dba1b6c4e489ed134e288405c813105661f14328868714ee189c6d88985130e23ec4a284230c1a182c045809306ce0d941b487f50fe22bfc0ca87f2889b38fc53c87030e0a29fc894910714fa105c36d8725233a11348d8898b01720acc51d8e890bb61cbc4b78c0d128246d47c291b30f8146d6328868714ee189c6d8860b0996135c1b084c114e1) (ReplayFast.packedGroup 6 0xc74482c31b15b2294453f817915d608c44ef8a1923e629a48ed81df22960c040a0807f2521103e2f786c90e0248b4482841723e6172c24a8cd113b6284456a8a4d15422b745328acb14f6161c11481df02f23d3c2158935127624f4290852312062db4450914b041e01fc14c8825107a103c05682ef214d33462f786c90e0248b448291f30b32172c74a91dd12de080467e8a5f14ea077c4a68cd11ca21c0459d8fbe9ca31c0420985991f7625342224cfd8e0248b439384131ca21c9c74a896d16221c045248a7714c2077c0bc821301464b5c238843d19fa118a8d5c821110a075a728c975167e1c042098751062e45a47288471087a33f46ea5169929a3342728c7011f76262c222846919fb132c8b449058d921c04209859909e22f5c21e844509063eea364c6c923e609242e58905143226f456c8ab515c22bac5678a5115da29a42c3872709c225bc4ba896d181a2cfc5888e5f0ee21db471f826f035218b459088b511722bac5348a51046e2b648f991db14fe0a7c0ef81790282084a482c6c90bde47cc2e58495120a26e44ed8a1115aa2ac45268aa115d22b745328acb0b0e19942708cfd14f60a8c728893512762cfc606894116da36dc4ca8e5f22661dc421a879f060a18b43178145138200e40dc88e91ec6184c81b8a33214e0daa728d2f3062e47347b1849299fb08a40ef81791e9e10ac49a893d0a42148c60688a11cbe44cc107862d0c5e3942482c4150d9217bc8f985cb235612fc75089050e46473423480b5092524162e591f30d9217bc3938975167e10548d584c301fa03ec25f896d177625bc4a08c0d19fa48a41b08249092a45a4020836f00aa0a940ed8265039209bc328876f0f421e7c0a292ad25ea241495d51ab8e4e25dc6db896d177625d459f896f181a132c8d592f70ee209bc45c52f7937628545668ab315ae2b7c5278aa314ce0c14332875116a608dc7db879f0636148c41651ab89961c9c4b78c0d12ea2cfc914876d0ee206a48d5828d23ba25bc60684cb18514bd65228ac71e9e29ca8b4c72323ba25bc4ba8c0d167e48a43b8876d04de06a4132828d235524165a9890509c24b9a364d2470bde172c36492591d420d8420a84c30a9e092424a916908d2028c4c582a325ea2ad497b8aeaa5eb47cc97a8a1115aa2ac45268aa115ba29945198235003a0254066884910864be659f8bbb25474a8c21a52f5a3e61c9c4b7897512da250459f8bbb043a089c97d92f525f2297a97ad2f508694bee54e8a49155a4bec53052f58cca4a8c2c38de900862854482860aa2d347cc39192ff25ea2b645288aa514fe28dc0bc9168a5ff2b545588a4d1542299453d8a3325fb08a40ef817900691b2623b81710d914bd620a84c301fa03ec92c87ed23ba25d459f922925ea0a9402a836f00814bd68ee896d177625d459f896f1282303420a84c301fa49641b0854f04921254132826f21161dbc1c9836f0b0201540b882d9039219445ad879f028a4bf497a8a5ea5fb24145248a7702f24b5a482c58716a61d44309862f07723a8c294890510f94bde5288aa514d24bdc51b52fba5ee28ba97cca4715362aac51692f7812a311a923c4f3248d4bd68758a74a5e72b543a88adca5e31c5423452ef9bf20152976c01b15aa1c3c53d52eb95520fa454a52e98e2a33b2973ca4102f229ba972cf1112fd46de8f68a4b15a629e40bc91b684d3422c13452e385ca1d0416f52e1a0121ef296fca7309c229ba96ed2bb158d4b6e0ed82e4a5b32a449018082a5af2a745249169145d1b26364857ca13b1c6484e52d58e221efa2cac5950de94b4e38887cf018d4b4637b8792a59f291c3328a48a59b49543cf52cb9622452a92bc6850fae495a964c0fb008138de69386551c6d4b1e1e783d30b914b165738a5114fe4b0e0ef899e96b3189c5ac8e4c97fb2ff441252c195ca195457652bfa5562aba95ec9410c194aee2708aaca57331c45488ad715ca293c5338a7d24b605e432d8b050452357a95bc0bf14c6297c51c8a1f14a605e432d822f0526357c58252b58cb616da959ca3917c2294a931cd5915d9475620992630e1239fc02e91d4a5632a748fc8a3ea55f1a3c02a52ada4ee2aaa955cae509c22b2293bd27715ad4aa622f83170ea14a9e1958460a4b3105429684be9ab348a46ac9258a54b3d3c6ac8b04a5132a2c524928914ed4a8e332875116a61e7c00c81bd0772051441548a7914e3afa949c6270d5d2c1e583929315154a860b7841d09854976547925d24614a7e5738aeb15c22b6452891c114fd369e28c8da6a50b483c942529d95162d4c544529b951a02fc5315299951602fc5304d8f9b1e298a94bcb6d12b92f7620a8bdca52b2a4454384e1150549ce939879ea527349c5465291881e2092946c0bf25194a3e13a928d960a294a945c09d08814a260f292678462499a943c0170b6d4a1685a890ca5071d841ba852f097d4a0618d8b3ca4ff267c50e41a78d6a069c356419d84be096c0dc819ca4fb19dc3e050ed825243b293dcec11401478e8f18a54a4f3079453d527789c22b1293ac22d04722882939d2730cb629e44bd8a8ca4e72a244bd8a74a4e3016c34e526f951a35bc5314e758e3239d2936c3cd1cfd49ae00d8de8a4d309d412f526785262c52931c4bf24c6131a638cd6118e149961498a6ea4c7054c8ea52618d02)))) (q (q (ReplayFast.packedGroup 6 0x3cd611b823b143d2e5e14a8297004e27a44e38a1f047600743978de912ea25b44158c8917762e5a794d0ad14aa28f411b8e3d12da2eec4ba8c89133a2a044f889cb03f237a45ad828d1e522a1c79a8f6314453cd62908145046e38f44ba899d003a228c6114f29828a27c44e584950a9e01cc511801d114620ac5cbcbff063a0cfa451c177114506fe8f991dd12da2eec5cb81bf15112e5e8f990ad162b2d6c5828a3b004e294a0dfcc711d2a47744b78201172e25b45888975167e272c4f88a3d14aa29ac0bc8b1504260a648568de90b6216dc0df858921561fd26dac139019d0fb619e833f070e0fb26acca3d046229aa2b4c5cb1ca217bc8f984950ad228644de8ad915d62a4c9028aed15c2294453481e104ea153c11b8b7b0e5225bc6068201060235bc4388f87083642d41c8890c8ad347cc24a8569142a2b5c574872795be293c53392d9046e153c6ac87288ad315a48f985a515aa2b745268a65151e009c0418275086a10542968991098622a407392128b4b47cc24a85a513d229545308a5f0106153c3938d5992ea4be44b645a5a3e61c9c67491f3092a25bc4ba896d1866303410088a9167e2eec2d280831ade21c42a783911ab236d44f292a3149136d613a81e1004e3e1c11b843516b61e8c6138ba3216a28244eb8f348b4b25b45dd8975167e25bc6068c33135227c45408a89147a2a2c94e82370cca16943a88de9062e0ee418d8519028a20b420a872303c611a418080a3016a01ec6238a2299d347cc8ee896f12ea25b46198c0d167e2eec8918ce914c2297c5298f4f147133a68f98ce91ab3291c6ac8ad099d347cc94486650b4a2c140138a3a931b08d40664569899647cc2b48aeb15262bb45288a691ade08dc6da4569a3e615a456b8ae915222b7c5278a6701a608dc4c684348ad3132c8f9856915aa2b749258a4d14ca2a3c4bf802723a515a62b481f9099647cc24a872712de1ffc8f9896f12ea25b46198c0d167e2eec3b88ce9148e2b4452f8a891ab3009c2d24ce999d227a452a8a610106153c9514ce984ea26a44f88a3d151608dc33292a30b0e18b471f84351bd2148c4e04569899615a2667cc7115aa2b745268a6514f62a3c1148f4f02f20a4c6744569999e2a4c5768a690ad248aa667d1f31ab23ca48ee8ad515ba299453d8a8f0cca09d46674f2992de25d44b68c0d167e2eec3b89123251e09d46b54e518b260b6a691d08b232133f61f48ff4931f2504305469d952a138454c45458a8a348a34ac6830da912ee34187c0896b0dcc88f42db85b61bf47d591b2881f1bf449342db881e0b6c88f837306ea3844020869d01f6478413642db881e47cc12482db15d62bb45348ae115b22b9c3298587241626f450c85cb096a30344a08db11c9a335c4c7860d022e0e0c40e887d11123a8c24d8b3f1a9e25d44ab87290d5e08dc0d781d4896b172c4b78729046e29421f7cc4f0f410dbe18b8d8a86a72b7c6c58ae485b7172c20783530b320b6c815851906de47cc966899512b20d4c92a869504da099425a84bb21160e9c1eb83c500aa072491681cb0d6a46da1b7d1f3259a2644606835306de2b8c5748add1b9e39321b7c6e9259a264c61992551bd24774113821c85b7172c207835320560b6a1a9d25523e633f41f742db8b96166420785f50b2e49548f9824904ca09b4137811f00823ca416d8a1115aa29345718ae915ba39343138587130a25fc70f8b591a9e2eec0e981d103364bcc96687a110ee06fa16dc26f0b2e17d434a836f00aa072416d82d906a63942794c413129a1114878843c9ca347cc728922d238539462e5872712de30343b89227257e39345634353a48e0d4a1f7c28d054648c216ec57b05ba15f21b7c3ef06de0c8c8da43538b020d4c2bf4cfd851a1e8415191ea881f103c2ab8cd100aa03f4153826c99a319ec7084b8588ee438a482c2a700a91b2e75084688aaf0dd433c8f28881f155c2f78aa515c2103c2e586cb0e02105c56c858714a22bac8f984950a7e150c02a81ad0e4e25bc4ba896d167e2c449168a7f02f237848e383bb12091b2e8f98ad90b9629442c38ab515d61c9c4ba8b3f1c7e25dc6db896f181a2bb44ef89bd14321464296853f0a862b3c02a84e10ee21db42ae826f0c5e0574884813702be28dc15286cb047e476a396c2a525b5181e4ca879e8aaf103c28c85ef23e616642e5852d0a7e150c30387010aae2b545268add085605e49168a7a8aaf181c38084150aae28144ea89b315ae291c54d8ad114be2b1402a8237035a1cb46f4896f12da30345dd88170f4625340a0843d088a11c40438c471459155e3038701082e1054393896f12ea25b44bb8c33181a32245dd8c451b6e1e7c3d18c7724f607046b5866513ae26d456f8a9d14922b1c7048eed129a10f42228471010e28bc623801d195e05045c28aff0aae2c84364c27b0ee1181e30389b913b6284456a8ab115422ba456e8a6515961384332879f132626444cb88fb1a9e30346db900725e644cc72f8f75063618bc58c46078e4e25bc4b68977181a2eec6db879f0f4649ec0e08d6b0c0e19944ea89b315ae2aac562881724ee4092303c7a30f3e070493d89d7136a2b7c54e8aad158e13843039132881f17bc2e586c9081e47cc56c8a5115c2161c575872712ea2cfc71f896d162225bc5528701082e12549168a7f1bc2) (ReplayFast.packedGroup 6 0xd3439a5263845208d4510473581a61be42f885992626172c20a8735262e11bc88b931109961d848d18ef923da498c9029255251a02fc906889b224533b6901921e8e6b105406987150be24c4c2e5932726564c3c67684750ec20c5c23180a323da4c9498c928d25ca4a6405f8d8b147a1cd453552e5954a294453f9217045205e4972528d94aa29a451c8a5314c24794946532ba64e47b463880d30e2a17c498985cb2412020c99192450ec228f45358a81261a08a40bc847d006a288a993c41501a61c5437c85f126264c9c994c47518ad4c9e993870b191a4822993cc8d24494c96573870b26394c8e52a908914d14c8611a81f2a63f4a5c19f434d882a1d74069871106994c7694d8ae6a6372b9432d8aeca4e3017493852f19d424bc298cd2550ca62b8298bc41309e2120421e4f3b9e7616ba8bfc39307fd0d36986873f25aa4c0c6ee834d142645fa725ce4b0ed94c2638887d325aa4c243dd53158fa633aa989c5ed01a54c4638a846f261b10549868462a4cb4994541530f8e2a11d420a802f261b117c7508e12a61735ac53453098d1e1a3494453038eba1c6c6ee93030f7d4c1e1148a64a60b267c52653039c66281a709c4bf1c261322980cd4f0b6d4bfe1148ffaa28f130c25f80f9228d4bee1e683789f9729bc5298ce514412fc60f08c0d115248347e58bf0a5f3017402d8698a5ef1f6488252f39eaa185c27b92f2a5eb18c458c4e798eba1a3473c4dbda48e36f425f52f381f2130296dc58721e14b5e2c483089c671d741e88e3281a7165c069871b01a64aee3ae8c84a5471c043ae8d5099d333a45448a8d0ca62a2a94fc3750c45260e2c38982a53b1c7415787c4a5230ac4944c2b300a94a16342927b85621f0293bc5810292046c07f4c2b898630ac2644f078cee3c1a712c71b1c49497e3428054a4bb19443e05237a5ba2b7a8adc71d22b51b2e15f87bc869b15043ae815502a2132438d834d0d9548c60b78580a45b0aec50d4a178e3a285a915c26f050a07c40f08a9281bf197c35280df15fd486629691cca3d71b946a551df94aa08e451151dd8dca108a8a9c41322a534161168d04a3b713943b651d3977a32528e6c4731e4906567bb81950fe146fe14b87a8a36b19ec30d5127920a099a878c1e1110142fe893896ea16f0c5c92f50b5a1160a941724c53a04e0254629896ea15b21d4751502b882640aa855ca8703c22972853c06b00ce158a815c6ff08793946151908b1ca140962148421012e342a7faca6104ea2a2a668c76d10e24a522abc55719a13f265438d6f14b9334666880548e6b08a40bc87349f7f1d8488f826506e6422a482c2a512093ce652a8f298e46423276fc083150d0fde1fb83a69ca31d8413242239f92088c5ad4db58032005c2da4d3b812a032a667c27d1a75270618b80a308c1249e18f85b4917b0ee417a831e902b1fb4226c17108991c9e14287908b4b1f843c8440f87f611cc2bd40d3881e2944069875715da2bac24a8ddf23e6172c6da440f81a61d942078a8f0eae1d842cc85cb0b4a293456a8add0cca2ba48f98a65010609d40f080270f42264c4478f288b4b47cc667440f881e034c3ab87650ec22702207c5ef01a61d5c3b2876123e6172c24a85a5142a1c9c56b42db9512199454540d3881e034c8f988150fca0b6c3208e5085b7103c06988150fca47cc902840f01a61bf449382db161e03ec45e929e9ca30b6c902440f81a6103c37e86410c420dcc7d591ba9c7747cc9104b1595b62b1c7a286ac881f103c85f80d2881f103c72885cb24ba103c7288b149bd32a345828a78962b49548f985cb23ba33a44b68bbb1629103e20780d28ad330cc48c40d381a639442b44db594d208dc13a900b0e512df627584e90fe5034e5be80d31ca22a3c8f991de9a03246c1dc89571a9e1d42674ca89151a28f454591bf14d52df672880d323e633a42e5859716f90d36234834d08c52df61968d01253631c474a91dd12ea25b459f8bbb16222df405f8ff725192df64e589f1151228f4535865b125e05e45d4904f0f3e16242db83b916f933a606985f4965729641168a6e938349548f985cb0bea4a6c90d929919d2189c0fc89c1017e020c52f8a3908e614b403991cd1e6a0c5c57a8e3b2432092c4c049c1a5324a6c3139255135227c45448a3d14aa161c11b8af51dbe37a44b789752432303459f81451c9a36c471f83891381034e72880d30ad32bb454991f314d2078413a8aeb14a229a411b85cb1655034e72885690c761a840698db515d10fb640188f307d936d65328a8f149a17dc8f980271b6a223c8568a65151e078413a8a1113721e844c88c0d115207d492590a90ede04541c8902e9e5310540398a33046a2cd40f88ab1010e1c0485b4db5932642b43d040d39ca215a431d85ef0b96034a652c3af067d2e5e0a18db4940b022441641bf84ea078412c40d3a3e612540df89dd142a2b5c5488a4f1546299c96c80d3046e153c91b872900e625b44bb8a351776311400e8b5b0f46309c338882b21223ce20dfd1f3092a06fc5cb8a05148e297c544827503c208dc0418e3d0a9e01cc4b78977145a30341008c45116e35bc4388f5d07224a125cbc1bf23e6125479480830a9e01cc65290ad172d329651c8a1d04ea078411c8b7b116e021c6528a40972f3cd471e896d17762d6c0138b9714ad)) (q (ReplayFast.packedGroup 6 0x17c412091ed263a2e649028083004a196c9398a3d14d60d6c4c981790ba20c5c980417383b60aac0b951d195ae293c53e817923a14e864da89d714122c8a327c3a50c9d4e7e5338a7d03be299c53e8a35273b08ac6a551d1a40647429bec6f70fbe4df2446c76511194e6e05b8054a73330347eb5397812a03429cac407085200e446483088803487488f435b86ba0d6c1cd8400a72702d41218c54a7232a1c8448ac4a71f32f45698a470bba2a6a9c6c7150df21d94642538b8a7e150c02a522fa45e1d429c4c64d0f254e1e0bc8034a70b262c2645383882a117c75084be82e70b9c170812502e5357e6af87a0a703318c3b84ec59d8a33929bfc2a90fa61bdc9bec77b00c54dee1228e20896b1d9425a908b25934b2413544b58c8612d29bcc71726ef0a8c0c445478eca151a324c6491c2d4dd601f864ea6cf453c50e53638be24d8a83cc5cf20f14a7e346929e9cf3089c11043ad875a4d9a706c6250c4e2b1c9168e7926d238329b9c6f90bda3a0a2a3c54726e30af43df536fa3ce4d9e9b38054a6db138c9b5c1610ab94da615e936781fa444a9aac7a30f3e0a343288a1a966f122c3fb45458fae1d749b38545166e4a449aa53678eba1f5c3df854525214d9649a8de0a6c7124419753618fda076c31d867b0da14d7e37c848b0be23bda9aec64115c14d6e36b8d939b261b42505c2b114154d6659a8a44a6af1c4415887cf26ab1a143de53538ca62ab29a8c22716d54d3e80d8a32a69b0c3c02043af877a0ebc3595319812e138c21151f9812e108a7dcc01b1f71205e3368816a233343488c47b58e3e1ed2586c2bf161947262a791c88ef71dec6eb4de38bde378a8a7c5d123f12fa600d8be8a0cf10148a74e2f8eba38ba042c1e301092d463509318942f1d6c50b4a138e36284a494c6fd0fca24a45a88c9a9d833b048334d6d8e1e35b2884cec122113e968118fa49faf1c347eb52b7a3b24ada95cd1d92571404e00d901285ef006417b53338e164cca9a5c76304d545ce38f917291f31c7447c51b38eb246ca01ac235006934b63af8d2c804f1e5c01351ab80d246aa8f8c14f23e12dee00d8b7aa6931bfc6ab534780364812586c6931619311e2ef8c46a223006c88851c9803602f28bac71f22e945b600d91c8825704ac8b64fc79c423f1a215c70b0855378e37e8de29e2305e47884555803615527d4c01b1f51260600d89809d7b1bf475e4bd980362f627dbc01b1f6d37d600d8df49be7006c6f952f38a664bca5f0c70f17c1475621c91d4a3f31c3c8fc51bd8eba46f271fc5871c7d37863878de087b7006c1ed4e2f8a8238ba661c7ed198544d60f09134a20f1c6488340858812021245bc01b116d20e600d88389ad3006c6b44dd38036374a670c01b19c1341600d8d049c571c2c715522d8d1e48b297bc53d25ed4c662d19318a68b1c8410e45458eba1512934c1e124d143163ec90c492531bf449447958eaa1e52581c71f16054d0e38d8c98a00311dc80051a98a6e46a28cfc723233d284e3ad8a129bdf104c6f74dab8e3236aa767c6e91d9d3b8e3868ee29e3b1f9478e4ef180363bc267bc01b19ed1ca600d8728a50b1f5c942502b89f640aa889c76304d917ce37d85f2a06f0e0481b51038e32440a781c7e51e0505260a49112a68314ac184533d8cba2bfa992c66902f6471a978c19704a5067603b819c9c371904993434d91b20d32646c71508fa1d3239bc1f121e2222a1a6c6f9069a302420a87150df20d3464682270482386c8f68b9925e21d1c231845f0fd2028c18b9323264a4814041865b14d628f40bc85d10e6d4c0e5a085b6a5e3323412086f91c3609141138479257747b45cc8c712646020c5418a23150229ac51e81790bae00d270dc715069a1f4c3a38e1b0e2a1d746ee930325aa284c34792f09c3f1c5495d4e1b8e2a1d746ee92d50a8a1a149784cbd997a175c2e78a4a997b2a7c2e88a3e991b1be41a6933925b21c5437c834d0e921fa499c8c512682489492a8e2708fa32349038e1b1362274c5438ac5215632f45648ac704ea1c2c2e786270b0e39345ac81bb1c3e26140cc819703aa220c7f188869c37386c99e8a88a6831c5499fc6f918c1386e2709207241a09d40f08985130e223c4ac901b196d32361a686f90e2a1d243f48c51082a2a0c5558aa914b22a5413a8c8d155e2ab470d9226a67b2a34545912b15014cee1959150a6731c443e98748a66f366454d53358fd6020a999c665060226443d053318c764c9a997c6250d594cb64458ceea657158c32f8808a64f168498bd21d0c414c4e38b874ca6231fac2478245065d4bc63ae841508f201540a8815525e21322937cc7114c629e4518926f04ea08ac04a8c62a61f0a3412d4ef9846a28da705c3a5073a1b621a6c34d0eae034c2f886f70e2a1054986873f1f56382a5ccc08315111cd67628420869b034c1a687350eba1bec5cc473581a60d3437d84130e6a2a2456c8599262e297c05e91ed1df211bc8d1434da626034c98785f106994c3e39a8ad715562a249898ad301a62b6452f81e104ea4c9c987876115a24954726898512fe223c5dd8b0514ea291c59a9310a61f034c2f8930ea64f1cd45448ad714be09d40f08aab01a64ab46b78985111e291c0418b3523da4c4677c8a2ca5cb253421e528d92ae1ad25ccc71117311cd698980d30be2) (q (ReplayFast.packedGroup 6 0x5c2108423002214ac756808b200e287a926cfc9159934366868ad6a28f10548a34e69951a4a545118a8914aa173467286e116551a9e00d871b082a1504951875d135a27e45548ab3150629bc5558af1155e289c8f7823312de25d46068201167e39a43538bdd029e130c265924c8d4f273c4d683170b5e29642c482750d4e1fc2986c71b082a02cc5dc933aa4df49bc5724fcd8e364a8c3ae849326193e2e3bb8541285d2ee60598fcc8eef150415d871b00aa50043ae87bf1c4a1ddc3eb86989657006c5dc47778eba1ed420a85410eba0aec38d8055276a1ddc7098bdc8eef4ed42a082bb00aa5004a1a92a3165645dc712865100360c5c19391af286e4fe4a1c8f8b15ca1ddc53c543994ee1ddc56f4f8b9f1613843bb8dd314d93e2e50a89bb13ba29f4551822d07b60fa42ec896f12ea08541008c890c520cdc1818f8aa7f34fe4566543795162a3454892951ba62a02595c2bb0a824a8c3ae8aa915662cac5565401882a1d740aa815128024542a1ac5410e361d743e687bea76b150415d805501fa1d749da542f857650baa19c75d280d34366b78a5e96fb34345be9118a8634924527542fa51239d293ec7d724f950b60bc8190875b1c7415c83aca857006c56f8ae50b9a471aa10ce950e554fe65438a73158e29745648275045a4fe2a05c08f03e550163f887f90fe6214c0cb8271279b03d412f4b2ba7be2abc3138a5916561cac7d493cd15054f7e38c867d0fae1eea9e6c9cf13f226b438c82a922ee1f145208aaf0ca21a4431385db00aa04c447552fb8cfa256a97ac7bf18de4a22773c6591dcd4aae31581d30d5d48de481896f23dd36ae2ec85db147d30ae1838b228577150495182bb069a30ac2f1940a98570aec2a0841525460d343ae805b0d264ebc3888dab0f76017c70984630e7e4ec215dc05b0a824a8c3ae82bb15961c6c55884151a7e2ba415885451b561efc3e28ae315aa1a3c56e912f0c4e261c4a2898306c230ac1638be498571d742a28ae305621f143478add1b562b549518ab1225e26146a78a7b229e293215dc75d0a820aec347871b2809256e38d8d7c8577150402f82bb0eba016c38d9405082a2f94615895b25f548b61188a46a3732a0c5438a9115162a34a118c0f225d0aee15d91b90d0a38928dcc2bb0a821d7438d87bf058e4a8c69f875d00be46e45578ae5255629e4531822d0e5625bc60693df0ee146e6a108d3f0a820aec3ae92a3245a46e4712805b0ca24ef42e6942b123225bc4ba896d178630344ac8b3f1622408ca16923715be29dc92089b58b9a2b7c951923713ae26d400d8541045a077c80393cd0b12333c3b68cd725e94f364da871b082a4a8c2d785b1062e454476480a3279a2a7410883b925030514940542da5463894328942b123225bc606912f238550ae8e28a6f125e2902a10d1b90eba15049de922d159229cc56389670b0e24bc52251b98eba0aec2a08d3f25464ef4916801b15561c6c71287bf0d0a509c163898514ea30cc8dc94210e5534fe3ae871b1a7d50a656285cd1591509e5628ad315ae44bc56854259682453aa11ca8d12322a226fed1ef0e5637f4a10c22d15e5507e2ea8a40a83b07bca0dcb470e55506617082e72116049414554178baa292aa0acf2105c9341e1428d06a79b2b6c91b93cca7bf09bc9ef46cb8e3a1b2aa09c985282330cc8f7540f8812101c7bb8fe30ff22334a07831f07c215640d384df1031503e1f48f75034e1fcaa06d0050de94bae9758aaea817016c38c93b11ce9035617280d505c15006a0084c8a813320c71c4e8d8e3a3a32a03c05d06ea2f92a02c2b10f89500e56b8a5f1f522a22a00c3c918554ffe0cd860ea7fb172c5e98728a7f7189c4c3894513054fe63138980a7ef2b94531827515194f669ec8a88a7eb1c642f28e7ea7e7057c83753f1871a0e1c2ac53ef804a0d629f6ca6114c6393453353eb85621a3c3e042bf8e3a0afa9f4c7011aa14f9e4108e68a7cb1f3478f53e38dca096a419c833219204a40204931890624c29f0c5cd0ba62a7a163c2c71ce14d6e0ed935aa7bf479c13253dd930a4f6e619872aa7b3297c13a8ad6a7af47bc48c85d915354f564c584689cff4e9473f85a126ea4b129e9c96f0e554f4680482dea79f189c88853cd95ba2b1c6b48a9c9c27384c1bc8c2b007e107215fc2bf0f894f2e2f89050a793194c70e53c7890a4142972c59925c938062f68e00a78b0ac484e4b958df617c45ca50eda1da027a9e1c6f70fba1d1a9e0ca81151a177451e53bf8d16188a9dec2bb1b554eee3f48baaa773332402a4da39b461e7a9dbc1c50b814e9e9d38aaea76b105461553b3953e195454e40e3848a038a9d8c5c516aa17029d7c34d16bb10543b28b5ca75b4b7c7e54b5d8df22d729d5c6f70fbe018a9d4d0d900a94e9e32a8aac92fb25f456753a5879a0f242df53a38b820f442e2434d8df20d329c8c3c30b05223638a847521ed0d36658852d111a0d329c6c5870c194cde0bc865b1abd4c068458264a58b16841cc8040a5772b849628a6898f7077c63d52ada4aa1e82904c76504d932c637c8cb09c3f0aa43df4cb19c3e1be46589145271a0d3429f8519260132c665887e91f061c549c6856d0bda1d2411392ba99632364658938d069a1464912920927224b64385920715a62a249569336a60311e438a8c5126f6) (ReplayFast.packedGroup 6 0x1664603c6fb0902301a7e6c48127853e2e3238e389edf4d1c5754f11959e2b843f48ae7241629441f48db1003a17744c28e4b096e19448074c4b86360c74580474394fe077c0bc82270ba228644ef8a37004a091c3f587150e8648145678f6f04922a9400e83e91e220c5c2088a7f03be11940518c4a9e2300740bc85d1067e23545b48b111e2216dc10780a918413dbe37d848518760c445ca85f10fd63dba61dc7e918753cf6269936a9de71ab42d783e107d20bac18f4eaf9d5e2ac2767cb7715822b342668ab29d9314d48b04e698eb2257c3c54e338b1618d21bcd3a506f1385e37e8041161e385a717c3a50a2138965718ad509362b72706c23903c602240f94dfd8bca168269fc3c707a6160a696c5f1090a3b3a1a7c5a11cee1b641a78f3c9a1710145614cb9923e398c6c84c99a2ce118a642c0851509319e542887114b52fc6535887114a52f96547913514c92f763f0910e92e31d5c8ea475d950a1474543468f8e3e113c2e24531826e04d410843ad84661caa163d3db13250af6a08899282ab349c5244085857a1d7494f82bd058e1d7404285310d1e0214298875d082a1c6c73283ad00aa05540a8802f22a213242398ea08d1f1c644b842bf8d1e0afa4dac4730655150643e819a857b0214298875d058e0af42a08e331bb915061638541010a14c43ae8e65280201524bcca2318f629523bbd2f700a90af61638541010a14c43ae82bd0a8e10547328ddd00aa2d548de83cd22a211dc9c245bf8c5a18bc40c45478e3a0ae43df45458c6240ea15ec2bd01fa3bcc2a345418eba021429882c7075b39940e38ddc858f1f6404242c195ea428c52342bb8d0a1b2a042c75d010a1c4437c8c84810b0aec2a092a3010a2b2c55882c7151e34fc57484e1075a151402a82c122a202dc0598a7b146607942df4545882a50ca160c545010a2b2c9518ab11a7e2ba427082c7151e1c6c15d854100aa1ddc05b82c114ca09d40f0930d1466025463393808eef021453d8085058e2a3c0f282bb00aa151456592a3156234fc57484e10a824c3451985bf94ca09d41158095270115161d685411cea0ca494843ad810a2b2c9518ab11a7e2ba4163871b15ba0eb471783610b7e2b543bb854515c51dde9fd912e8b7f16fc16383ad0a8238cc87343ad858e0eb42dfc5410576021402a94011c4a19449518ab11a7e0b1c38d84150eba16fc8a8845f1c5e02cc51984930eee0d8456e8acb15d213849ef8ae3225e189c4c2898711f6251430586e127ea33947f345bf8a820aec02a94011c4a1c6c2df87778a8a1a622dfc5410576021402a94011c4a194456e8acb25462ac469f8ae909c21d749ef832715c62a8431383e91c96177452642c78e3615043ae85bf05720b1c3df46a7a68601522dfc71b057615042df877726dd16fe38d85451a7e021438d84150a824a8c69693b500ba1a441e88ec9242116b64a0860e810b15042d680851c66389415785be875b150420a805d0eba0eb22dfc5410b5a021420a875d280e15043ae85ad010a38cc6ee87d7254634fc38d84150d4e454422f85bf12f211ec4c584c3099626d46fe896f181a0804906939e92f34a8c69f85410eba16b40428e331bba1f5c2df91b9082a3894146801b235e1d748e1938f222a2fc44b745bf8a82105438d86a722a2028c0428d3f0eba16b47198ddd0fae389414692a300363e142df94370b9646bc88a896f12da2fc45888d0514f91a9e04285410eba16b402e8415075b0f245f24085a54634fc2d6871b082a0aec2a0875d0d4e0eb415c915b19721a0c1e683d1097e13248a8845f0996039c07d80a3016a145c249837d065a26d404289d9136e28c4531809519ee08e45ec896f1f6e101c5e18c98810b15048ad865105760eb4042872b12323cd45234085a54626d44b7897512f22f0c6068959167e509c5ee933b0b9a0064706924117ea44bc0428a2f19c202546854e0d937628d45338ce1012a0214685c40719333ab421449b595662ab45788aaf282636c2353c5ad0e36150435387778d1a34b2353d2a31a7e16b402e801b0e3610542a0875d0d4e0aa47128cb90d060f3476484bf0992132c07d91af0a2e0df43bb8dfd12de3034a1389b515ca283456d89d914f226dc2c3877103be240c667827b1a1526d635384150e3616b402e85410eba34fc1548ec91c4a1a0c9518cb9079a12fc26587771bfa25bc606942727c2454405184c901ce006c8d78979010a25b45888975167e25645e186510752408c5ee8c99236244bc4da4c99a7c2006c4dd8a7d15460d4ca158d05250235a25eecacd1c1a1db23bbcab3155a2abc6e98a948d4f16b438d854107a234b22d6c71b0576015464c85410eee0aec20a871b00aa34fc9b48f8b261a3f3419682b31c4a194493e92a30262006c3ae86a7228e38bc5ee83730146053c26184cb0a2e31c46fe810312de25d44b68977178630341008959167e2c446db924d214e39a400c91e324de34349cf8d6f17ea287c529911904663ddc10985ad1101478e00c90a718e2006c4d48a8d14d62a448ef8a231512478c52a874f0b9a09ec6728fb90772503a734d3f91cd1451e2a082bb00aa1ddc69f92a326d23e2c159927d1c4a19449868fcd0d4e0cb43ae83171bfa25bc4ba8bc3181a256459f8e69228e132c9fcd26f1a1a493499dc5cd00362cac2db86e10b12))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3be617182e91dd7070c0ee4df78eaa190412b9157025a01026b8c7550bc6386a5ebc755169e35d2456d29f124110c647688ac823b2f5c9e38aa5152607842fb86fb082e294408e862526ba18ec7aa8aed15ce258413a88710bba0bfc4c2888f096e10c42208503159e0fa4a5188339d7e28da218c087013a3be40f8411d8df61684189811d15da1d546b884fb1065047620b811d294628da08eca9304ea1bec5288bd703c208d40f78ffb111e132c4c284410ede1bec2d0811d201e10c46b84bd79526104c37986f103c21be45288bd715da09d46b886251bee261444781ef044e08d43a68489146d37de3b78aec9ae3168431090ef079a186a5ebc6f30c82168431090ef079a41723a1c7150bee1be46ce8413086e1d0c9ae8aec8e871be438a8d9d082610dc31d8ae70c861894528876304921da4120908b294a3a04a3e8481090a0a9402a8acf1a1e2a949d1843b87d23baa21bc5a1295a43bc88f4431886e10ec21884950c4a1d0c3b0854f0722132c20b8a19137a0c4c8b7869702062f5c48685330c66155c57347438a9e0e4420b8a19137a2b84317890d0206522208ec76b09961da45678d0f023a1d943a18f6e823b10c421d8087296652c408e8129013a37dc51b81e103e208044b78cf71ae22baaa59c599087610dc11394b1013a28dc11c822b15d64c4c53f54b1886210ec21b916e9bef2a4c6fb934b0e113b763898edc9e1b07947868e92a95f2ef439454ad8de652ae30d83cd0c4139f63448e7ca9531054a53c61b0c460e641bb54a59dee1d3416582d71d01528e55a94a18df6527e1228c8ca93b110404e916ea93709145e65499899a2b0aa3fd47f1551411647a8bbb2089525e22e91e7213b117496a909d13dd418e5108a2d20c628baa4aca7915a62b6c831c1df0e1e418aa49cdb71265524628e8cfea91f099c0908040a73b077c9ce53e78a464f9a8e1d1c315ad523655a8aa9154e4bac22a548b883e44c291bc40520fe108469980930116420a338c671052a2d6a918c01b246d45763f6923092e716244b944a18c4e260c25087728393015434581c8a10f14e484340e9a2ba03a492954898a0645ba0a5c14b0af9521e51b8655145d37a66f48ae6a90b1db457654838a3a2aa2a40ca990a3a2a9268ed07f09ae3472a3fd2eb0ab151f61538264a8f717049d1869aa8f329c42668a72a8ef11a42318327092551d632a8ae2a8e7422c15382e4865f091423e832ea8e308aca1b546f956a135c56144479562135c55f443f887e1bb4223546d95d2368c575546b8fa62eaaa34c7d92789519e163897a96171bbc3798b0aa8cb11fc6165463a8ae4422a30c7d50a6e1f025f3cbe71dc5517e2f093b8a8bb3d3c5a08230a8b713443708c0d11ea1db42ff84a6a8b3005400b914b1391515e3cf81c10f4551561f484d11c95283e38892f70fa2282c02a853b141d514e3a989289cd31d647348b0f0a160a1c3c754518fa23bdaa27c6410eaa36842d0944d87423af29e1c47527854d4e9a98aae87470e8c21e544b887a11041d18696a89311bc19385eb124a3a3e747835aa88f18bc13d876ea88b13a4a21c62d0ed941060f981ef022606a48205441a7e21082a1fc01d07d908c600d823102f22f02a1ecc770cde0ee42db513b8dc6078c3fc882d104a19c42d8490b8dca1b842ea8be10f3a4922276c90b072244ec276543b8c8a1e4aa1cc30510121572a1bc4cd080a2f22a1ac75318252e4e8138095172550ce47d8f0aa85f14143ca542b9a5a2142a09c6ff0a0a1102a07c44307422d92a03c473064e1182a00c12d0a294fee1cd83a10b01364e55a84e115d9210605993b881d732ec9db86811b2503a638f845b0b89032600e83e9099a101449984a702162484491836506ce15d425b895918d62334469884127f22c840b080eb012603a406880c9045e02ba9fcc62b1acd4fd6012835ea5532cfc95451d38cb6474c48c53db87a20d726d7cdaf23dd2f3637b8bcca76b0d9c333860a9823304439453a58fd2122412285ed065d38ce4fe8085143102666068bc3080a42043b684210352044c1c787f3100200e441b88c912964ed49ed809903d64e947198902a7b7002418453b597861014210838f11ea0c0c31a93a5013201e403b89030bfe419a9d2cbc3200e1fc29c2c00900ee419c085936f876a0db29b5ca7f010a29c270fc75f1c3d4da69278e4a9d9b120476653478eb618629a1c19904b14cee576851d1581343e6878aeca61b213406752a39326356c771529f896e3afa940c4d707dd32ee9db8cbaa4df1f9c23a8746a49b00dc06852118a6e15ea8f1cc750656475602e80b8a3872bb498d879e87770eec0d351bd82f20c7432e85b6a373194432987c50eb62b7a8d7ca730a3a29c28b3c51d1265458655c851d158945465438a8112662a3263ac46f08221c5463a514780ba055c19591409e23104437d91a298eb31d46204eeb95b2174453f817923da08a40ef8a1913be1db472589851ab63bac5e8ca7f15b247b40bc914a8e87166437786fb20761d3412285990dde1bec81d874d044e1d1c5348311154a153c51b8bd109963fec54987631e222b6412087e914a247b43a18ae6a2330a34131503b882e32aa5e8c311154a1bbc3798a690b320bfc37d84410e8e1d340438a51003a1fa41138acf15ce0fa42ee8241068232a45e8500f8dde) (ReplayFast.packedGroup 6 0x25642108423094e0c0c18380930116002c3f888e90fe628e491dc5dd27f2069c330836c98b3052420a8411069e3b3c22484030dda1c5462c844b0bda15b42e291ed2476296c52e8a5914d2299c52f851d126e4c8c715935514c148ee38a87e90dda17b43a482270ada052420a8411069e3b3c201923b146a2acc98a8a7ca47710542088449029215b437687e90bda1c543a4822725ee316422585c523da0d3c767840324765364a69893729ae28a45168a230a3a38ac9aa8a2ea9b31bb454a8aab29062a0c9738a410bae10ac556863b086d535e49b8bc918e2077c53a91af1c564d5453b52f7959e2ad45618a3725ee29faa69cac514562a645228a731df6175c01ac1df006948ee2b691ed0105429614990a498b31bb438a87e918b12ece8f68c7117324c8c0418bb3270105263768c090bda1bcc49484750fd6376c37687150e96302462b84490bc605226edc05d02d214e47654149a3da105411385cb08221bcc20180b91bb61184750832b078648ec2c1857b05aa05bc0a484cb0a2a099c1d28c710c42533c90f920d298226144bf888f1a9e2eec6a5912314d2294c7fb8b049bb747b420a85cb08221bcc20185190a6a01547bc8c7129a6376c32890c5243e52a4a6084d729ae164c25383610c41535e48388f5111e26446a5879f14d1535655e8a3114c6216454654d3a3da534c52f8ad9017e2a22a69cc712576279c94c518da1fe0b54a00918c9ef30a941368f7904c9530650f8a2d146e288c38580bea9532ad4555870b248951c62a486831bb94c8651a8ce5156544fe89f8ac6a62b077c5e452fd8c4e5152957ca73148a2b1c9618ac8a06328c48958a2e9bb71bcca54468d8d1a4aba5aac9f706523522224c6f30fa64f145aa93150fa6104420a86f308061bb438a94d31bb61464224854b0a921d1c35f80550b96089c50582b126ae1ef432890c520622ab45178a6114ee4bde0ef9436a18b28a455c8aa7152e296c53892fd148540c68188a5f14c628e452c8a5714a6267c8958c7126fe299a818d03114de077ca675031899a40c47918fcb0b0e418e0ef90c4a06323dc4808bcf117e2254831810b1a96039c1368c709bb710445aa94d3262a1f4c20a87151c3e31c46ed8a6f14e2288452980951e16240444a93211475376e38a86f30fa64c5496a82b30562015450990310d06387c638828d0ca210445aa94d3082a100c6ed8a2d15722aaca388a5e9bb731c46ed513fa9822ab26edc70f271e533c8628587149228bc55d8a61046a3c2c6ed8b38a18b1c3c4818881126a23dc5f092b3143a3c2c5214b558fa61bcc376871525ee2c7423a8537218a44fc5aa54d3a62a1f4c37984030e2a2b1452e8a7303be53540308a0b26ae534aa6ad31514e6077c3e986f3080640c496a92910d06284ca69cac9158e267c52253158fa61bcc3768edb08924c52a4cd4991569534655e851d236d49fe517927f1459533e5578a41155a2aac4cf8a6ea99b1334a5e54cb8dee1f7c5eb54c98eaa3a846ba496988be11940ab89690a9a0f2c30c54c58e2a1bdca6294c7882236faa62c6f71c35530e28e8e2aa98328bc55d8f0b14c13c8e5168ab9158a3c8c52f54bf950a2a0c5118f0b14a952f628e94bb8e163cb2a5cc7631aed305638c8c14a09b0d9c82651f583b647d2a41d483154d52de55c8405155552d654b8405152952ce5218405148152c65138405145151369328ab4a403017402d869ea33b28f40f08a3892f329ac4bc8a829bdb1ef40ac8dec9d7b0acc1724d0b952607845344ccb9a162ad23edc29324010d3e32385ed0fb61bdc2d084330dde0d3c3a34433a89a36821a7c34f0dee17b432385a10fb61bbc3a482d30f2210cc23c8cbe869f191c2f686f70fb61b642d08ccb1d7a1bbc3a3834f09024672a52c4790bd60c9c074514d8ebe1c443e9914c9a233b2c01f81271a21528e23a806ea78b4f14944c45d25124272a47c1710fda0ba20b9c05b02e519262f78648a3970aec3d7514383b60ac417340b1816228e411c8a1d1d2a089c00d9143147a32440415143947208e450e8e95044e0a8c7935015895209bc073826298b70e94790948e855b450c62d8bec816328e411c8a1d1d2a089c00d80b10fda0ab47934cdb843a1bbc13240b1943a05c451c801b01620ab417382e30396006c1569009202a336c528501584de006c1568a4b017e28f41429345149e291c50d85cd0cb6472c52442ad855e0a8c52880bf147902c650e82ad12be28740b88db9016201541f982ad099628e400d8a4f202a0b8c14682af0546294451e8d6f12fe2eec3d18519170940565278a1d02e236e4058805507e60ab4265801b04de3c8480a828d055e0b0c52891d70ca244e2058c0b114390ab60b88db929460154058c2ad0161528e0b883f308ee16126dcc1db1b711ebe38e8ceb25ee1ebaa1dc171091a16122d2c5050b494fce3aa943a8863098421884aca6bb08bc8eac1791abd3a3e2ae93f30ab138be3f287909bef1e3c717878c9a83284c50b8d4100a9086e12082af08a2086a5ebcbd71bed0d6e747835b23aa11826b1c4790be2358c1938f85078e0d6a94fcd4f256145be28e8f2c9c371d5470d5097997e1e4282ec51d1a4d14ee29d9096a01f2abc5558aad0fbe1f4c5598ab51bf614744a98bbb2599281611a80cf019a057c5024b5596aa1182439c8731279)) (q (ReplayFast.packedGroup 6 0x1c04042863b1c76104c81f434b897212f49238ec90ec202147aa86430c8218ec31284150a5a4a0c26186970236185c1a586e91eda407c76683d70afa11cc2c9501f88ee15f41eb8ecda3e6486c9108e951d990d2e20a852d098602148f989b5131611dc9c1845f0afa0f5c1a591f1044e486c9108ecda63a3b345498fa914d13b366388ecd147a2a2432d91109d9b02fc5298a3924ce297a4dac463136a11a230bc7230b3631822c9d1f3298248849228c71271e3a5488a896f0402352c53492b714a912f625e86170e3e164c2e046f1943e02fc51144bd8ec24efc311868925e6015225cc4b90df21d847aa86430d2e03e4766834d0e26178c37a84bd2746525a25cd247203e1bc4209834d0972130430b8dc689731d84299852f0972525e9df8054a03f491c3b0901e823b047453451558bb62942764cf5501f64d2c321908a9d6f11cc7644cbd8546341a62ac0a322a9088623e82210fbe1c5411086f71d6d088637c8c031c0a29e453182451c0e088465e834d157a2abc57284d7080a4be456980bb141a27644db8a4b12ca05e41148c550146452c44c8bc30132108aa48cad30e1e356c8a59485814631d29b2c70f0b0e0c049b2547f813a13f42204cbd8df63e0c97c822115a632f4a3f848929421d04398915913322b4c53c870f15ce4a6c37d8ac90822367480794d0a8ff122497c822108223ec46368af6a7271d8c63f531589a2524297cc24518a14b9625484a7020e0bb458c52d1848a12247ee529f95ce48ee703929a9a731c4c37c8d38a2df1d7ca4b5151848a3f7289dd4c50e11088612282209c0f2b9c3868a790e162b4c00d8ae30e06381c2f190cba3321712703cae700362b8c865870d14f21c2c56985e31c0d432e8658ae70e1a29e43858ad300362b8c1208fdca1972b9c3858ad30e1a29e42298908a177116c484502b82b24ec2807c34d0df6104c972874c9fd32b147f48ace9d3b38ac3a889718a320c5c8a0484b882a11f405990ba8e672dc41a647098e120d3438986f710951c2638484fb0e6625c45b247339d3a104c3ab86f720561ccc37a470988de1c22405c80b04c51c263ab84fb08261bdc21e870901f60c4c587905f25a139c613782628ef71f1c03182a90ef50a1e15c87bd25f239c4136828702013d2637b8f489ef328e44cf8a609e931f747344eb38dda48cc0994c598292112c099847d082210543769233048a300c6468eb312ca315405985e30a9e3b3c3798ab915562a6c8f68ad315b214745cc89331ef2247c02a8c0d18b2509a759c1330dda300c22585a323da091464685cb082a48cc0a4854f08223b3c23e86f312ca31540598e9b1ef2015462c92251d662a548078aa69d67168ca688eb30a3a4cec54b912b15753ace2d191ed259a3cb44c9929f14d93a6e2a78083240a4c74540916f15090526225813308fa104420a86f308061bb40a485a31f06091460187eb0fd232348f68a5d12ca020c9578c55150e02cc7bc805518b3164ca56444b826625942254c2b8bc62b62225c47d08224e4a110c47d1fb9052609986ed1f0609143f58c8d0bc62b12099c411082a1bcc3768715029204cc5158aa9156e297404a8221158a291411a85e30b8a112c3a3874d0fbe0b5c1658acd04ca225c543422198b205240998ac908922b3c32d870b08222aa452e8a2b012a10542018083150e08847678acd084623dc47d8bbb130a1e843b88db1051a09bc7408ac68443100c9be94cb05464aba0c4ce9b146d04ce224841102662ad43768403082a316498a8ac3146e3c2c47d89851786247c5528ae707d252640a485590ac6146c28f822118562b640c48ae11b622bb43ef8e9b8bc629445d5823525ed30ae0b08ab51e1623f46448959154a2b9c1f48a1913be26f465e9079034e294421bc1d118563afa110c449026628dc20a841129322ad42018c59262a2b0c7858bc3123e2a9457383e90ac605842ac851f0a3623ec4c28a1913be26f4328822115b22d4432f8aff29964c6c2a28cd716410886224841102662ad4201841518b24c545618a371e1623ec4c2949915ce06245708db115da1f7c037844b1e010626208844902662ad43768403082a316498a8ac3146e3c2c5e1891f29322a9457383e90ab223ec4c294cb267652146b786251526178c21b41338dda10542088c5902921bcc38a8133155e0624328865b20d22aaa0c4d4831d3651fc48e8bbb0f3e1e94386828d031229ba099c6ed08061054208844918b24c540a486f3026628a41108e9b89963b3c3ef8c6b8f1e432c3c54221882a2a5c55e840314860fa46728bc3123e158c0b085590a42148c47e8c8912b223dc5b489fd13a226bc2ee8235003a0cfc75f82eb060e08844698c6b0e1644ec5e442218072200c33181a68267100c20a84110892316498a81490e2a147426691510266270c4f089a11462287449983e91242247c49188fb11ea256498c8421200e129c181830700161fc4474923b0fe504ce28e84cd012a3c2c47b890117862eec45f884d123e129c25490a70ab2157449983ab026627645258235003a033405182210106515c74d8eb284431c3453c8f4904414546266851d144a28fc785823511ee2f0c5dd891f22a21b7c5e45151953e020c693915126aa2a7298ac9e9138e26945318a1f14b6296452b8a6907d2133428e89331242247c49188fb11ea) (q (ReplayFast.packedGroup 6 0xfbc3cf8145053a22ec0298019250d313e5148bb3891e315a495c625039210ec37c80952916290c11a844b2726454a072cecf0eda26144c388fb12b2039404a907f12562af2072cecf0eda26246db898712b224fc11080e512572ae44958ab6927f28945158edf1e0903964c288fb048611f40b580e5010e41fa3aec43b0c8207244f786f90c7618945768a6915861b0c3ae8ab509ae24fc3b6898511f641fc04a847d146d24fe5618aed09ae2a945348ae70eda26144c488fb1b6e315c56789331e16112c28c8fb1146d1d7636186f91eaa1d742c8903b089625823aec4170e2e1be41208cab0e9910ee21d8de90c4a18ec32089ef23da10ec37885f10df2020c38a847918a24dec3a382cb27611bc62f887448d2f290c99b8ab888771a5c4f7864103923d54321863b0c4a10ec9b891ed0de21d7456c8a691586294453f8ab509ae077c114876d127e2ce23aec6f126e205bc3f591ed176602fc3ae8ab915562a24898908b130a3be447d8245211e28b25d9ca5b1fee4a0452c475d8de24dc43ae865b0442292c53c8aaf157a1c54099926303be44c423a93988ebb1fac8f683ef099611d49ae46f1a3da1bc221dc69713de47b4320863b08761bc65768a6715ae29f4527931b23a910ee4f786410c764e3c34b91ed03921894041843b0de21d743d18993132226546ad8c0d12b22ecc52e8ac514e629140ef8f16976738d455e8ab912573df454b475d8df2072420887151b3a1d72378cecf22520fbc3b68ff7130a25fc6ad8bbb0f4646bc0ef82291672458234bc9ef23da19040e486430c760a3449586f10d2e4eb4398443b88762bb234bc6970e8b1be460446978d2e1bc4495828d13de07247aa86430c8218ec31293ad0e8924567918aaa8e8b0a348f68e9b122a1cc40b78ef925c61d140ee805f07fe34442c28519099647b47649267189e49ca48ad1ed1d3609bca008125122a0b9c11387451f323b3c5d98ec89f3346342c283c50afd24569c781cb03ba017c1ff891508ea161248ad1ed240a2e6498e8f991d911a5e31d86f1271e2594495828d13de47b40e48f550c861904312822102d609143fb86971d36506417181cb04de04a448a920517323e6490f4e9b8fd61cc6767808317323a6c5434697848a422c77c87310e7e098c34b8fc68fef091472d46f1a5f211e4495828d13de47b438a85f10df2190431d86250fee1d1c16b87eb01061bc29d8c2d70de33a043788a86925724ac6f4c5f108224f1a495c9ef23da19040e48f550206190c31d8625271e4dc49d89205257224ac4c3897f12b22eec93991af028a1e7480d82931bd2426c4d489cb1f4a2a1a9d8c643051a4eb68458e80a6e31fac283848126bb05bc577443b95ce29a45288aa51a1e10ec56751d583be08a48ea533f8e224c26030937100a927be3ad87110fa6282c9798a1313dd4bce3ad93089aa31d6c37c8d50a5371f4c76d515394b644d45424a0f8eb6283a894ca47148a292c51f8f2d2037291428e8a429dbf28ac28e8a289d9347b45768a9115ae293c51a925b14fa079498d935c964744a455544bd9b262b3a25ccaed15ca4c6c8a941c9810a190431d8ec92036486c25c81c90e02104c7649283010a0d2c9118edf03921c042098f55097a021425c81c90e02104c7649283244618ec1a58f5502061894902922101064a6c74489a913e2272c52a8a3d14d6428c4c0896f12da09ec6068bbb0eda395c60c8ba909ca2c8a941c7611aad07263208ec90c4a185c0e4901b15d22a3c5328ab1146609d40f0809520aa47de11a8a4ca03712e4389933e97e3138467246f1a3ee499c3788a6b17e2020c4c288fb2035499e5498ab5146e29445348235012a44d2378c70d010649143788a5522662614923c88f273947de576921f0e1a29f280dc6dd0e1a4eb27feca8714ba2b348558a2b155221c413a8985111e406a0e4c6170972021431d834b1d9212c40e48acf150e2b2c041870d1c0a29ca258cffd010a488425892228393185c04286410c763b2431281c915d22b8c5758a8f244229945588a4d154213848fb41c989721c4c2f1884b27464ec402a93b7039147de2ee83e91c961e648214617810a0d2c764801b0c2e40fe0418a548c2f0214320863b0e4a3b2490d834b0c823b243128cd1130a30cc30b87ff9de228f230bc0850696164e00d808289730214320863b06963b247aa86430c4a12e400d8593263a040c31286170ffe47dc5348a6714ba40fc52a51f7923225dc622896d177625d44ac896f181a173400d8cd115da27745668a9115664c6c7f78e550d5a28d40f08239000222dc138906e8fff28b452f82392805185e00d8b990c4a173430b87ff15262b3c6c98a6904ea36ba3ffc6170b9a1c943f7801b0c4a47c414687ff044e020c8fb94a8a3e3196c8a9c01b0f4238ee2b489928fff18940b5941905c6072c1378f988c2f1c9490d45938e02253430b85930e4a021490d45938e02021471d8a9315122954543865b0b9a164c51191df19ee0854935896f0aa21ffa71dc0851c7629a452e8a5f207f271c4d289e9203f006c48c91d312de25b42908c0d17763fbc9f34e3b8e0221c44c28c331c762464766ccf7145938ee04e915327ad185e5728ad3151a298c4388985186633dc518809d22a64f848f74593882612f6238947e897312e4042863b1d920d3471d44b99d92) (ReplayFast.packedGroup 6 0x13344998921123e23ec60688f526e1315637c8c55151a17b46048c55151a15b45c0834d150a2a0c3f485ed0df22a1c6c88a230e2a1d2452a8c71044e50da77bc5ed0df23bda62aca891502173c5c08a830df2315454387eb08ea3e0c52a8edb147a288c5358c71270d315654485cf17022a0c1a68a85080a3644a668a9313de2a2c2c3865318aa090452a906314d531565448b8115060d3454294cd152636445118a3d003a2954a5f8235012a23dc4808b69109a453c0668c5514d52e0637c8a89277e1c5c1df82410ada2a1ca158a8d15020fa4237929b179a2a4c548870b0cb64e7c5c08a84a7af166478850f78df243da9dfcde927ae2a1c5448a3d14d64edc5468a55277e288c11485d102f21c3c54092cb87d211bc78882ff18ea3afc05192cb11a94f5e9db93bf09021fac5ca93c79bb602e463a53bf9b222a1c38a8998a76f17b49dac7e91e952e566968b94a76311bc713536385fe3c42624cc4914d51246248949a9b23091437c8d910bda32326c8c6f915122a346c88a83069a4d8c6018a92a6c72a1426682450e16196c28e8f2d0f3e2a044c9899126c623ec60688f50fbe4dc45484d91951a1be412280bb151226a44f89159091250ac5498a3d27822a044b2870b0cb60fa49198a9114aa4e7c542851d09a251543cf8c651b4618c4319899302ba043c5908d5b1b2221745358c7102c608a4298539f8e2a403a9ccc6fb09121d329c2c171047e0b9a637c53b0e3231bc3bb51bb89f61bfc8dd4c858a42146c6428a92a6e3101426684230ee210843b6838f13e206a44e584a900ee3b229a3c4050952129c9c280f3009e0db29a1c5390166501a99bc09514a94cae275932581262f62990c23714794c7635786b30bb20faa7e9cfd30df22a3a7e9cfd325cb1c04541523f8a32116c91f879ea5c742440b152b18a464a1e848855ca26f148c89b52818176138452a91df19ee02544b78bd9040247aa7e9ca3d1fa608dc52a4fd3a49a29ac7e98a54a4e72f0c04c907e9fa72a1c395896f040249cc3728fd31a96288a939c72b12de2f0c5f88fd31445324611f8c909fa708fc7e9526783c6502a926c6fd1521475620890bd8e3e42f25fec13f028a484a308c60f0c22196432b8bfca38705a42c051bd83ca1fe43fa8825219a4d0a8a9c5cb15c629342e885dd15aa454c550518d8de60c9c8b0c47301d1454e3778b8ea27b504c894c09d29113fae3778feaa14b1bcc828c46d20a140ee7dd8262a067189c32a9454a0630ffc1e185351ba93e6623b8fb09efb1f1c3a990329e2f49342114f05959a0fa45724ef38bc63d045624ec9801e4b92143c085050d3a6e385943c9b7b47649394d5f8e1a357a6d7c70f256133f638791bc99db13846d74c9f8e1a429263fc5d528b9313e2c393b496731c3c59c4bdd8a6636f25d9c50517b92bbe3879324942f1a1c9a3493fa06228aa402d4b3296a3afca58459193ee44f22b4c09522d912e657a94170e510e1e20284d5060e37ca150cd7b1a2d048e2838f6d02462bba094c6411eaa190c31d82a10e0210441c3850708d63db4a32944b02524d743ec934b19d90e1e150863b0c8205b45728ad71eaa18941c38acd08221c0457485cd097225841888aa31a2e15a44ab44b9959a2ba42e6846d127e2a8c67e8974870f1c0431d8641100a4c6a150c63b0c8205b45748ae515ae173400d81c9158228544ee8f55020618945598405070e2b348f78ecf12de25d44b689771be6256459f8bbb1b6e16443cb871b09720a3450b865f0cba46e428c8d690aba4fc409b8c2105422bfc0f288c512e60c2250bc4050b9a37cc00d8a1513ba26ec35686af03662ecc2ae8137142e41ba5d9c6af03661ab41f08d170a3e093c41288c516f24d042c48ef28973190431d8ae515d217348f789771b6e25d44ac896f17862acc0e48ecf158210147aa84b902d64c8453344b98c820724560840515d22b3431d8ae50b9a3d5425c8ce114cd12e62028423010e2b942e689dd0206189451a84b9154624cc1f48d17077a147c99544b988f606ac53e8a6703be50c21c3c6410c7605b45748ad71eaa12e43ec863b0c824c6c57681c91eaa2acc57285cd00362b0450a89dd1376040c31291ef23a625d44b685270a4a25645dd86ad0d5e446c57f83871642285e0e98a4e870f101426a83871be512e60b78ae515ae285c576931b09720a342e6862523de474c4ba851912b21ab435783d7039650542c04a178eb62c745099290927f246457447af8eb61f6450b87ae925702742838311087d1d0e49f8a368b23480c99d91c288774e7c559411d8e860472092ca5b017e2a1208dc12502364d2a0b6cf5508761c5c07282410df2104423789610b221d32072c43b0c8227bc321863b01ca33b412082a32116336a072c75d087619040e486430c7618940728a6314b6297c7fb8a3914b2135c898870b07de17444c3897f051a25645dd86af0f3e072c28e8241193e5062072c43b0d861d7421d81c913de3d54321863b0c4a4e3c0728aaf155652a45538a950cb6515455482410fd605bc8458ef881cb18ec9c789650eba10ec32081c90df23d5431280e51256313c26b9131130a261c4bf8d4f12b22eec0b6870b017e34445d98a3d0ec6112c63f4d11844228c25d9c65b176505b6516816d1b212ece0fc90230d5e07446888bb3145934463858c9d017e)))) (q (q (ReplayFast.packedGroup 6 0x2a4452a876b06b625bc100855503c607d22aaca910ed60d6c4b7820117864b9452a8cf901322a044d489f11396155454585bf17ba07c4372842506061fe25eeca5501924c84547435b86b628f22aac099150203245478d3b15224b9426b8a850ed613a420b929514aa33e404c8a81135227c44e5855506062c6431286ed0dd618cc5ee8557151915560648a8f25ca47bc4b78bc30aaa45b451186e500e62dec1168a6a99f329540648a8f01322a0467c8d3b8bbe28f267cd2e501922a3c37e8a91181f47bc6078cce95ef11dc57b4c85845a077c8274c6f8cde2342624c1df045a09f47278c108697006c7cf4099869602642f28a888133295451e80990696172c0648a8f0b46034c54287010dfa2a0c54884d7080a338462e8a2281330d2c2e580c9151e08dc394896d16222eec4ba8b3f12b225bc60685a3003629ac63881791672452c0a085ef249a1c045418cf901322a4a3a2d0c30f750d2e04c8a9306963f4c3a28fd303f203245478a87003626a44f889cb0e021bf45418a5518e22a4494a872b121e4a047db896f12da25dc6068bbb162236dc66787711cae0c1413d8c49053241ec404901c9893006c7558b5a86970d2c3a281f918de2a2404c8a9301922a3c38086fd150629546388a91189230346428e3d12ea25b44ac8b3f17762c448278cf90fda34ea67cc0c9151e333c0fc8a89135227c44e58a8d1b7a196c5d48cd70a8a2d6c5908cf9049e3a6c35a8179163d34ee1a5874518de2a2404c8a9301922a3c239870114aa321471e8977188a25b45dd8a830dda1ba41fd8d5908c611342c180a31446057469d4d598a3214d429c8e2b00aa4d845454c8581922f6c5474c498e8a0324547896f19090d2e0648a8f0696089c62491de869729ac2398c5d144631bc54486ed0dd61ba40648a8f00361c0437e8a8314aa2a446ac896f12ea2f0c1008b3f012a41fc54292190a5a00bc18b8323016e384c02a834b26c2186c54686511a9617346ff4d5981922a3c642c72917b7175451e40998dda1bac3748d71013214dc7928bdb08c502666b88085150a3f4c37e87450e0203245478a871fa62a0c6ac8405152213440fc86ed0dd2006c4d489f113961cac5ec896f12da2f0c60688f501322c449b885451c6a2ec428c8c850a3e06a408984631642028c57f8c710e9d35c60428a8508da11cc23d8a83150e3f4c6ac8a228f7f4a4403087be9ab303245478233099a101499b8bd899a30c9c37680e898df1ba45c74789864e1bb48b0474583f203246ac8a8e8bd71f64a348c6e86b703245478ef114a9032637c80c91e3229ac1ad84790bd61c4c6ca40c986b60324104c5e30e8903266688a8d219e2a4c5438a810f122a0c1ad8f1914d6381451182090b4626a44f88a3d2782399c5488d7115161c24542851d01923ffc4994e6799a20d6c78c8a6b27822a045468a8707d2433c5498fd30412418c542841525062a2c32a8e66a0c7334454690cf15262a043c48a830a3a418a867cf1914d60d6c7fcc5e30df251aa78cc35b0bc61be46048a8719a22a341ad87f71ac62a041f4835b0f121fdc5118a81147a007466893c115061c4c52a939d112217146448ff89ac700946b14cd199a20d6c3f4806e99a311f423a8cd114453b0e33e8dc699a33c644c2878915060d6c2f38a55012a0d3c5488cd10c4a433c480889514aa1e247618a82a19f1e245418209085241f617f86f90b413c663c48a8314aa223c761c56d273a29aa758c6fb090241f23c4c35b0f1231563ef8b658bc63d2a3c4cb6506b61c4c2f18c070f120094a248c549b370bfc1a04c5596ca0d6c2f18a9118aa2a4c630c7d31e9531565408a8d150e0fa43c48a23147a00749e0835b0bc61bec1048713082211bc0748317067e235c6448c0d1246483422a8c6115092d961ad88db8bc64ed23c4d2d106b5082610487eb06b631545418209090201ba39cc39b2061082662a8a8308de08245468c5515060d6c2f386fb0e26366a2a9d1790b81082662a8a830df60d6c3898a870aa62a4c3c4820909ca2a4426787388f13315454186fb06b61c4c27384d315221ce6542841311b5154e5438c5515061bec2658085150a134454887530f8e433c8ab420998aa2a0c37d835b04122a443ef8553090a3b0a2a9cc5515060d6c389820915221f7c7688a23150e236437d84cb1d622a2c51e86a115024f041f48f190caa2a1428e89a913e2235464484b71776248c4ab879f0f4a15849558ee70e1a057c8854209950e3154541835b09a22a14209855325a208222a9cc550e722a0a104ca2318aa2a0c5438a3d0d4226a44f889cb15024f049cf8a6b045e1c3400e83e909962d9488b808705fe3afc46a88df19122eec426880d1246034406685530f121e7c3d1866104123a5c0e98190a73f3154541835b04823f7a9c3c65120d1315620b8c550a9e133494a88d9150935c637b8d70a5431054a524d91884a00dc0664c5586b6178c54384cb06b61c4c62a84752786052454884d7150a00bc296847518121fac37592a10afd31561ad848b17031fac037435b98aa17c437c8c091b22288c9c386a118aa17c45c0834d151227c44e58a87273e089c1208a6b18e252fc51e80250e1e23dc2e8817916d22c441098b39015211e41ad8c21062e16da9cfcc5118a9364662a85f1262236445435387951a1be48a28c54a0c7) (ReplayFast.packedGroup 6 0x4ebc06486f92486105439d43ab82a20eac55e873f1b62112c55d89211ff91cfe23c83ab152e2b0c55e8a430d3a261c4c489591b6e3ff455d86271e11112e1d58abd08f22a5c52185dd0d3a0fa423e8a29003a12dc1a082ff08ea1be44e889fd158607e40a8876d1b62189455d8ffd0b42248c48e85e312b22eec55c8f3f0e16196c5ce8f2d01061e842918c2287571a740a8846f08ea11f423c83ab0e860bfc39f8a371dbe28c450e89330bba247c37c9033181a28bc3b686250b42178c225939329811cfe237847908fa11d40a8869d07561cfc5738aaf115a23ec3e848ad924226144c987710eda06a492c473f88de11e423e847502a21a741d5874305fe0fa445686f916c224844c285630ee21db40ae824104de18942d0873f1df12d862378ab511f63c2c53448ad87d2147422a8921123e247447d84b7181a23d45dd87710eda36c40d48631115a1b7420594b3080a1e7c2ee830b0cb6198446188cb21a122b600884a9094e042417688ad13f23532456c3e91e1627a451c8039003a1774474833f07660db21d5ca9f154a52d454a8a25075622b45b0892087572a54a5a8a9f169a0eaa456c8ad16c323ec7858a56915b241c4c28db116c10eae3a189cd153e52044d589f5154a52d454a8a25084223dc5e188fb177622fc48f89851c12042c2538559226e1dc43b6854507561a940d487f30f4a213c4708ee506da002407947438e86289c9758aaf148252342ee88ac8e87101421088f711fa2f0c47d8bbb1912247c4c287430ee21db40d4925914a22e2c5735259a26e147449989d9136e381ca314ffd82a211f423a84790e861be4521844b14b64e4c11a8ffb01912d8628e84a708aa24cc9f882ed07560c245b0836c8e7711d4237928319611a7623a846f15921a743138ac70df21cec55b8cb1112f1054941473b88ea2b2434e8627158e1be4522847d145611bc5548479089629745a29393046a225c064469d88ea11bc554815108fa1db44c2888f0e761a7455b473b948a28ac55493af019242ac52e8b4504ea08d40f8469d968a522a0a8c76908de11d423e8b77275e4a0495f815125ba189c92c869d1ff905463b4847508de2ddc9d780c9097a132c9398761082a11bc23a8cb10e2a1cec2e086890d164e2c02a84c302a2425239dc41508de11d4658873b25054a0637c846f08ea2ddc65885e7275e03249dd8769097a49ce96f92638e1a020a92cc769097a4b7c3868a0f16ed493604180c88d3b11d42378b77082a11e42708a410ed212f45bb93af019232c434e8a59010609d437c928325ba15b470392eb274e17743138e1ca47709ec73d43cf847e360482c83cf246f466c7935219803617541808bc4a3bf177c11d8728a2db11bc788419d833a026a8b1c4e117914586330852524d51ae62d086b91b8d455ea0d81f68d93134436443d98a36133c1ec8558a0630c4c818857c8f631ec405991631b8d1ec623e806f0e3e118c3d88dc6a2171d646bb50118dfa40425a0c0c314b1283e04193af0191281e5a08b388fa32af46888f0b14c50b263e8871108ea1be4a2885f121ee281c37982c9103f14dc6f593911d950b2650386f308ea1be438894510be21f443a5806f059214dc3e0881f1bd5281e29b8a0f0fa21c4423a86f90e9601bc87b87bb25aa281c1648d3e8cbf197c99e4fd594e2135c5374ded8ea63f546f686cb00a943a642c8a2ea19f498c50f822f14a5430e51c8a431482216450e50b3952e295c54a8859144942be55d8aad145e2984524823510b1420e26b9236a0eb28a404a8aa6a0c71e5c91d471784821c5c8744fd3a7b61a7a7cfc4d724e53c962738c109e33132c2be49f38e4614e44f94ebd8f9e4b4c3af9471267d39de3178e2b086a37c43a84e5d89ba3972733c40519c11a561f986949c9f1c449ab94710f7d1aa638781df0d5231ea4fdc71f13f51b160b487ed0d8a0fe4a39453d8a7a3562709c6ef21651a563eb86949bff1b4473b869e9b2b007478b4d718bf6129a67cc7ed22f242bc67c4d59856645da69dc7ed0a6a14e467cd17900aa076c368484186521c7c4204c778a761f0262ec7d70cfa0aa44114b19930a25fc6198bbb0e561e8c55f851d159527ee235832908bd19be0b48ebc8c2f438c92b853a8aaf31dc33790748aab1f84a17435b8eaa304a04cc9fb043900be37e8a9119f20324547809915024b944d489f1139629542aa835b14d608b47db872b12de2f0c606877104f600bc6999083084100be5488a5501924b942aa835b14d62a3c116872b12de0804606876d0c4a185c511877104f625dc6db896d16222eec7db8c7119f2006c4e58405080e2a140428a93209e0d2c58c8631071651145468a8b005e2a1c2b18305101100be3748477005e02cc2ab4b1999f226a44f889cb1631185e9ce92e486b7155406492e514aa2a3c1ad896f0402317451191df012a47ac5ec4555a5ca105c52a8a9109964a5426b8a850aaa025430b8a2297a709ec0f74617a5ca105c04c86ed0dd61ba40648a8f24b214b423b84c3005e4e0c792814f0792015470986170d1638422aac0c914aa2a3c2aa8a6b18e208b45e9872a8aab155454892e509ae2a140428a9309d2138420b92950192295467c8a8f01322a0400d89a913e20d6c4b7896d12ee30345dd8c450ede09ec400886117ba28f4657807314452f7684881648aab)) (q (ReplayFast.packedGroup 6 0x1bc420b834f031211f4a6285e3069a53142f186410eaa0d3c38a94c91d6625a208ec11d069e1bdc3ef8bd70311047608e8a690de2391c53f81df156a28dc04a8a51045e12f45768e5b275e4bda72dcd9b0191391e08e86f1097a2ad452886f90ada06245348aed146e08d404a8133272603246858d9b84ea4e0208ec11d0e2a45b412085991809047608e87e7a3c61f9a08ec46f0df61e0408e818898af35bc53447e7882211bc38a84652282055c05c46f188ea1bc457387e71ded2eb653f91ed17591bc63f586f0823b29a42f1811d1fb90d461a8843c8de3315c240806f0d421be43788afb077e4f1a62bc6f908ea315c23a806f15b21bc45528ab51b3628dc52885dd14fe05e401a8a689b371be424782452125353630d8621079a0dda696c0bf0191337615b82649957189c98a4bad83be22025d2ca6714a6363c98a44b18e4a0d349d784b08e874abc5624189974a1c2438a87430bc633740c4474394a22b9c3a189851a9e2b8456c914f14fe1c545d286f7175a48cc9948d4d195533765d2870919ba3f3455a4ba59a5a2b843a189851a9e04346cd86fb08ea1fac604806f0b9629445d28ad89b3734b45768743130a366c5618ab514d223ec37c8afb211e28da6cdc209069934b65708ae715da189c3a1898712b204346968aa5169a17745284d2d94a22b843a189851a9e1c5457386c326f629fc8a78d6315b1259e696937b12cd2d365738d17159d06260c48b4c8e871d0c55a8d9b09022b845738a69077e1fac53f935f00de077c56c91ed14a2453c0bc8229127a22847238c749b371d0c55a8b4d1b36259c5528a3715c22b9c5768627159e28644de810d14d2335c72f876d09ca00e44648a5107d2177400e8d17252e39826cdc2450e2a1d0c55a848915c22b9c5a68aed159e3f748078e4315852d3655a8b4d0df648ca5a6cae1169a2b9c5288cab946e29a411a87df15b22ad465584c514fe453c49e88a117a22e54a424b4d98aa2ad23a1cae1169a366c3a18e5b0313062420b8ccb1efa2b627fac0a310c53df638a8bad2575062637b84171e1a1f7c0c48a689e1b1bdc9194ef388420bfc8794e5b959e2b9c8978aec8e872d345678ae115ce44bc3a14d9b969a353656784170df2178c2f88ad9244a0d345288aa51996526453492bb0fbe3e0c1208a37003a08d4672809512023c5c44a815d24563be25a6cb4d0e862bb466ec41719963372686c7152785337637b8c090dee178c56c932925752e962c38be1265229fa5a6cae115ce189c3b484170eda135c56193af242d2c963f58d3892e31d7c0644967804a3e323a1c0850e122bb2388c2452731043632887110e2604342e0471199ba2d44328873f0e222d343a1471199ba2d4439f82c9010a0434328876912ce25c48a687d30e2203245d293d914ea34344c2888f164a28b463d8f4b15552c961228b2492e333745a8873f021a25c412286f9267125c666e8653145e2d4466e873f010a0b244b3810d0ca245343e987111fea2e9453b8c7104564e0404a8f4b12e12c960868e5a92cf259c59284d10ca62ae266ecb51021a19445738711021a2d445738651169a2b945318d1114f208ac0428abd1a2245343e980c91e96216455747118fa61c44157946b0dd61ef2658c85501e612b2615c7df1e952e361208d38971714649744b618bba074c3198d1496a34e1c92a473b957a195455d410d821a178c92a410d821a194439d8b4d9efa3374158806092e34d4c55549638ca21cec08687c70ea63374365c6cb00c122b626590d2821b178c086483389a21db428e94931311043692a88330e7e0214086473f96a22b62086c5f1106622b43a192550b96194439f8ad915a2291c55c82c9229a195c32c89671de60324268810d22b228b400e8d0d130a262425b8db7067e25c42ac410d9572134431394b7155627ac4c2898713122d3447d89591b6e0c1c83f93f91266158c28f810d0f4d1cfe37c86510ca62d44164914d164a032439f8c03215d1cfe5a882c912ce19448a680c90ca645642378ba51e2235bc17f8985096e1cfa456ca9b0ca62a72419d25510661c5c573445788ae1bd2419ca790be2172c5258ad315b634443a18179045e20cc316862f0bfa194492a8ae7229a03240428abd15a62b6c3338221141a26dc4ec8ba529aa2abca4888ab037e49a486680ed164120ce54f865124aa2b9c8a680c915b62b4c2c38d11045e05e400e870f05922b243a18085157a13443338669141a27644198405155e2e949fb877329222612419c1e51e1a220c4408291130a21a441087730322221413b81d68e872b5c572865315bd1cee5738b5118551a7698d8ad6898b1bdc91a444b94f229dc8ec8d8b14e90ce613a8c7a81ff02140a8847d069a4a8437c93af0d3a03fc2258985130e25fc4c488fb096e25644a28bbb1b6e0ce4905873b20c503fe1d5846f08ea32c43b485e30d1e1be465885e3275e1c548798e7f26ea193c260841d1212131407f4339a75e032465885a305fe4a7c853873f067227344d58aa5152a289489b8655084210a437086dd0812024c30683051fde4bc219cd0a707d215642b181390e8627145288a1d14821954290842108521acc36e8407018a446c5c683388e870fa42ee8f0910651cfe5248f45153a258c517473b8c4a189c5248f45153a28bc2f1801d0bba366c2d0444b88de) (q (ReplayFast.packedGroup 6 0x1aae3cb94a8891f303413a9080868f123c4fc86ab142208045c0834716d52e063558a11091e27e46068a0d169a27b41008b6b045227925a6c6fb04ea0efc5008bb11c9a27f45948a08868f089c37d8047008a010c016802900561fa476e87a7169a286438580bd0fd20efc4f68347045627825a6d15913c208d44f248cb899643f243dc0870f5b140c7b646ab84022dac11b89e4891f30346b784170402138426b8a0113fa1aac508834d1ed602544f0848f17011aae4f28c0d09ae38cc438801b0e4a011402180291152080413a81e1046e009c0f881bf239e023c20d80f51206215443d80588d4b0bbc7e145c383b61fb40b8948f05ce3c848c145138f5a1db2038c5d50bbe2a940388ad8897b175452843e1810a0382178c0e114a208dc57542e983d647720d5c3e10a36156208cc71f28ed035e053821281a72bb45758ae701ae189490580d3035601c456c8a51023230cc57a823714d1046631281191d66343c380831115da2614208846d06fe25842898397223e2e920d5c0d315da035c9058ae715d60ba477b892112ae06ac76f896f12ea2cfc5758aed0c4a12f45e19155159e2ad419686330c62006c50c89bd13be29a45dc88471032170c46385630d4a0bc481241ab959e2b9c57580d7097a2ed4576920b01a60ba431986310ab21aac8f7896d162206ac53442f1865a0bfc9a08dfd05e20bac2d78ad883572b3c55a855d181a2f0c1968a19137a2ee442381ab174a278c75484210ec604dc2018d0516990ba65678aeb156a12f41968aed0c6618c450c89bd14d22ee417488cb17862ed648f896f18ae1562465caed0c6626f43188a19159e2bac55a8a69065a12f45dc8a37176a1fcc46581ab1dee1084490847b0dc2332c20385591d660f8435586a519a20c7c5958ad8835726f450c832d177228dc5da8819118e0c2476f840712da25dc2118b111b6e021c2ae89e302ba3aa423d81ab026e341453f4bb999ee025411c896f17b22f0c423939485d329a45678ab5097a2bb431986270c62189450c89bd146e2ed43f9884f11c2170c68a8bc3181a23d45d28d6f1772379c17482a51f7d379e55a8aed1586332c83f851b1a621084176836c9773146437686e91771345648f896f0ac6315e35591ee976b211c4b78ede908f303466745c3900204e479740d395d62b3c5528ae707b625d464483e90bb2035c576920b01a60bfc1a089771b6e18cc3188a19137a211c3b58d690ac604e4087880110c2170c0b14b4d9b0629fa423cae715da2bac55283db12de303442384bd0ee1211e57680d724162b9c5758aa507b625bc6068c5701a617641898aeb14d23dbc8758e5114fd034e5758aa50bb22bb431986310c4a211c3b58d0f097a1c0420985a101a64a0c53f90eb14d1211e5678aeb154a0f6c4bb8db712ea32244ce896f181a0fa42ec8aed143226f46b4856302721dc408788191002231c4308163108e2ad42ec8a19137a277c528801d129e0cfc1dc8436908f26f420b8e610b87007452840d795ce035c5768f7d15d50ba602a8375223d035e2e18d0f097a1c0406b8aa51d66379c0e48847097a1c042e184cb1a1e104c21e80d7154a121c823839905d23eec6f742e99a1e1d947b740d9a3de2ed435b40d7897a170c6878acf0fde2b9c57585d915da1c042658413087a47bc4ba89591a2a0fa482384e509ce13840e58aeb15ce17648f78975191225bc6068aed143226f43b78a5104de069440c88c71cc2007451b80d901ae0ba22e1caeb15ce2b3c17f8fb31a1e12f42cc8311154a17641f491ef12ea25646448b4d066e0c5c3288fc70b861cfa7e3c1c91c213ece5768aeb15ce3df677b89850ed93bde6198edfa2aa47ba759c5e501a539de18f83b30772129a723c6fd00c532ae400881910aa1fe41768d3098af343c3b88aec98a3043c08980d0974b315c54947338c5a39da018c73316e200c25a8c7eb21bd00c66aa86c300622acc5608ad718a210141208c368063355437887eb1d9e1b0c97c80e116a23144113824123da32ac0188a5b174a2972655caaf155a2a9c5378cab155100c65a887251c8e1e7c3d08edf203646bc0a2829903be3acc0188ab7080a1d0a018c095270209f413d851d0062274455d8ab920de189c2e88e4a9d672af428e8ac89c8f264c4c888fb181a44fc6d88cb98fa22b2261bca4f15ca299c56f92c314f91b0e3998b710be21be4070816d03121bbc3b1937b01921b0c5d6cc71256d25a661b91308ebb2aec26b8aac8e6336c4563435f87ea0c3c1af40e38b421d8c07146f18be212c637c8fb283131684071c30f1a99038639880e10be21be40c480e30fbe513a071c0e10be21be4398818901c6168418786f112ce294457684bd14d212c451b82351ff603249d787631a9912c60c489670be21be42d0830f09623534377937a81c71bc407087310312259c55a86f9159e18943ae86410392038c5768ccb146e27ac4c288fb17e229a2398c6f9228a038208ec76103924c5c87940e1823a381408e847d22a247b4378811d01c2481455a84110df61c549d28d9d0311038608e847d048a3f7420b86f91f061fa40c486f1159e2a9457383e912d20d3425e8aed0e2a25945348c5901c21b6c6ce873081c3105c23e8fdd069a332c5618715197241fc0438fc701c2057405a8563175a247265cc8f7178632e45d64969823a) (ReplayFast.packedGroup 6 0x1cc0c484b70aea27d403389e11ea627e41a3d363174106262ba806500ce11f423789e113f208d49cb407388f200dc50685f10df2010c022802b008e00a401681510f4e1744034806b068e21ac436807312ae27c435b86b50c4a043432d8763143202140c4434784be3f3c4f68227262500de37c87e9008601140158047005200b40a887a700ce27a48a289f50bae0d1c5d082ff1f0645b44f089f9069a02544fe8caf006e41fa1a3c043008a00ac0238029005a05443d389e9228a27d42eb88df101a097c2b689ec84bf010c022802b008e00a401681510f4e01a40328229285906fe3f48edc82a306fc032806b04a227d41c88a110e26178c0a88a0d021a17742e28317263e408a0a8c39114220d3c50a89e9093e097c1c88a11068e09440a8449f844e1fa469c4151893e27a41a78a1513ea019c3c0815108de11f449089f913c215d47a9449f8e263b0a223c647230d0e4612889f50bbe075411b89e8868f1ba437c8597142227a411b8ef112ea26747e785df171e27d212fc5e700ca019c9888eb113c227e404a80d1108a2f0c1a3907f13e24ebc4fe41519402054485341d583aa1ca20fac63b0cea111c1c841bf93d207d40df825f141a18ec33a83919b0a3a0a12fc9e9037e097c50a81f500d201ac1c88a110df21c4c87986250b824e8c328868b0c2a01543598955181a0f843b789f104de51f20dfc59f0b3a097c50a81f5088e28341c88a110e2606fc24f822704523f7499c83ab13d906fe0428761037e188425a84130d86487225ad0b91b3a27b44f8870d017d127e4fe849f0c36188434490ee893f28343ad876301c227c405f8b6b1ff61c3444784d713da26145a689f8872308dc1c844478cea186c708861d0dde0e546e28f908723176c0ea90a284bf07d437e944f0fbe1f8c3e68a11141a28642ed89e9046e075471e41f58bca27d42f18a110b9627a411b8a111b9607564ba899d1f9d072688d81d4837f12d454980e115d629440e48ae70bb606fa0e4c1c903ea19d470841f594a212d454980e115d62b642ea81bf94d2067603d8237178903d604a8bd88137229c8ef407b8402078413a81f5001e33bc02c83471152303443887710722045403d809b100240bc42a8837037e006c11c89030c02096412f813d00ee067407a41bf868e016460682750ee221c41c8820103c207d40078115013640bc03d83c307c222a4575844723d229ec4818293037d111e1f08275040233bc22391f71465111e05d81f907860f845758c0d04ea1dc44388391040207840fa800f022a0d1c04d8b21114a0164817807b00e633bc113823d088e47cc2f08c87246d111e606887107c222a40f08903004e06fe30081be8137080413a8cef091e026a20dc7ed2709026e10081e104ea22a460690a9051a33bc11383c307c22bac1498a7b20b60f84100827523ee33ba03dc20103c209d40fa8c0d0ee204544388cef07c20d1c454841b00f6111c0d190a904be04f424f80f510a620d404d444780f6106c08a8391001e200441b809b888e026a250cca10c350676840809a80e701641e18249253d01661f0834711520804606827503c221c43b88e4d19ae0e4402c841700e6137467781f5001e200440e883710fa0674223c23923ed01ce4ff82490ed230341f083c30d420164910801b244647cc55f91a5082a1c049414059981a09d41f083c30402078422389ff15d62afc5589077159601648f48073269d0166606834707c227fc4dc83c315622df443a884f199e2bac22382750ee221c4454820103c207d420d808f0942240c02c825a8943303466782750ee221c445481e10836023c48180f5027a128202cc295052e01649e644a1837e473c5948058888f303413a83e10ee221c41c88cd71c9a0d1c454820103c2125484084dd088e26b4400881d106e21f467781f5047206721e1cbb9176a02141f089411152303413a81e113fe2afc57183c30dd21bac2f58ad50e0a2b74250930f16391c163ec8a0b0eed0f0e1f08bb913fe2ed4606827515c61f64042853719be2b7431387730996111c23584111bd6484421e834307861c1266fc5370fb24fac66f47458eb61f6438c86870e891dde3ad87d90eed337e3ad87d90e361dde5098776977308045dc8c0d04ea1dc42658bb5010a0f84100844716d61f541138cdf14f608ac51981711262450c29d4cd182de320a665d15d19052c2e23b8b0a9603276c4dc8b0098af1f543e092910d2a0fcc16685030b011d163a287bc988714f467c4bb9891e2daa5dac085181a09d43b883e11d2227fe621848f846e02c2240c3e91cc10f8624083e1091d1afe86b902b25e5123e24080e1091e09d460682c90ed21dc42378ece8d571c3c59c81792605123e10086f9090203849a886be890308045b586ab091e12043f586fb13fd2ec68678a3b04562872355c6ab0bda09d4247820119de089c9d84ba58ada29c25c0c22b254625ea594c04d01e91aae3558b29164a2b12594c6ab1652476405e4b298492418c13a8c0d1762123c37d8e4d164a2ae45948ad0964b1c2c05e46ab891e09d41008cef044e3f7a247c48f0f2e303413a8771069a0804677822702a23f72247cc0d0d5608049a88b250402303413a81e1091e2a9c3558dc914522cd452146ab8ed23b3c6b7448f8402092424786ab0bda15b45378c9f15524c44513822b16d5))))) (q (q (q (ReplayFast.packedGroup 6 0x68481645a5800a515c70494388b3f349c55d459d880a13345ec42178fb214dc2bf41ed87f6438c2e1804b8a6a14e402a4049a50a015200cc7e30eea326c0c387908027176468b4005800a2712003c6471936257c3c84005800a275400389db0026177c4e685cb1d49004e00389db042e004a00bc2bd17d1004e00289d50e3e001c4ed80131b9607b44e64013802e004c6404015864e1c645c14007800e09040038227000a27542f18017002600544ee834f1a1a27644e289d316e227342ee8ec7119e063a00ac01913a227240038227000a27542f186f90e26271c0ef804913be1c34a2c889f1b6e00543a387e913b21fac1228d6313a627342689166809300144ea85e30e26302c16489d30032274437c800513aa27644f78c031ac627144eb810d139a189c2ee9454803300144ea85e3254244ec4ee89c9010a277c3868007044e271ca2c889907c22d740644015800e089c00b8013002a11bc23e89cf1386415c04a89c6800f271c00289d50bc61c4c602800713a24ebc4e5808513be10547ee847513a61be464689c3139e02540f0801913924a0c4e28709046a27742708e5a8033005c009801504561c3482b4007800a27547ee847513a61be42f18c8d13861c4c60289cf002600543598901109a012c4e34005802e006400280070e2a012436d870b0e1e277c4e482c90df2274c37889cd138a175c2ce87490bda276476388d516d227bc4b185b28b3b001c024870f04822722024c007000a012437889cd0bae2712024c0070e2a00142d18017003216742c389d702da01242db86510b4a277c32d89d90bda167a2d2c75b0f7a37748f080608b3f1bc437c8f4b0b42487430e459d9b6a01264e3893d114224ec6228049139e16744e49459045227122cec007000a1be400980151dae270c025c9c5012a2632024c8a1000e00142b2822704825162003c9db000a001c4ef804b0092275c2c3859d138a006c00b80130baa21cc6da459d842e271225dc5490975012638d875b0cee0122025c01b000e277c4ec85cd0096271425c8217846e271a025c71b000a005c00a801912ea25b459f8b111b1616d42db89d70dc619443ad8d410f7a272414682168093284c94887bc800f01244e4804b000e2712025c22d138d012602480b50e46271473c8006809301244e240078baa006c0028017002600643948975133a322459f8191106a245c2db81cb13b2275c328863b0da21b542f780068093270c11d85d5002e004c5d74007939a0f5c19f4005938e1b0c4ed859f13be00142e687d713b100162ce80290b3e277c04289d10f9a27743ec89d309a21f5c4ec86c313b6006c0258007009200144cd896f12ea303447a83c3167e38d43648e431cbe36d431889bf10021b84658459d8d8616744ed459f8d86276c2cf8b3f12ea16948f7459f8d86276c2cf8029106e30345e186c313b620d44ec8019002e245c3bb801b133636d437086fd0e0227744e78ccf0fda274c27091330ee210840d490f8906f1b0c4ed896f0b4a16762ce87288b4b1b0c2d247778d86276c2ce8776906b006c00b80190b9a4ad23bbc6c313b6006c00b8019106e27643f687e313a6277441a896f12ea25b403d8b3f17762c444e5891728b2275c39187771b3920de36189db0036005c00c85cd0cb6370c57a48358d86276c2cf87288eef10549aa851d13a11b0e36187d313bd1b0e4e287150b46005c00c87970e161fa43f5933513b2274c064865b0ba216dc59f89950f3e146428e89d1069a1d942378967129a4e0a359cf0b138d185601484d11c6a1dc425384a903520e14084902e8b4b276c2cfc5d51389167611b89c4849b12a412687a28b2f17a438c8cba8ab7298c7bc8a5e896b1d0c52e449f95c62b545268add24722a3a1a3c4771a6d09765728a63176253520eac7550c7a1f8c6d0825719360e5c6ba41898eaa378a0a8cabd069e2afa039c8e906d901ae92d843b17f61e82034c625142d008e0309174801b00a4006825d004500a601489e480cf19f466240658b9a194c10a40478036194475d8519058e1e7a022c64719361692021c4830e0244f201bcc5b0f1900b689491648057189c9e4402993d200dc5088237008601140158047005200b40a887a70baa075201bc037142a0d3c5068043008a00ac0238029005a05443d380651432196c0344065806e28543ef806513f205441a689fd080a010c022802b008e00a401687a7069e283437b806700d60b243a9877b140227c44f484cd17ae4e8491c89ed098a33ac0c485191242156a034c037142a010c022802b008e00a401681510f4e0d3c50685d100d201ac03989e903124a32039c037142a1f7c26289ed13d20544032834d13fa010c022802b008e00a401687a713f2101401b8a15069e283437b81df133e2f5c504406593d201cc4f0823500c901ce01b8f0d142901960398043008a00ac0238029005a05443d38037142a0d3c50685d100ca019c4f0846f068e31d446f80a3261901ce01b8a1500e628643e386f080e701cc01b8a15069e1e5c1c8c9670061097e28e92cc80e700dc2c68a14806f27a401b8a0d008601140158047005200b40a887a70ba201a4035807312ae1ad4086865b13de2862039c043008a00ac0238029005a05443d38037141a1744436825f13da381402180450056011c014802d02a21e9c01b8a0d0ba2) (ReplayFast.packedGroup 6 0xb249bf8753156e2f5c06483e91576078410d8a71045248e48a78a0712760a345b68db725aa14649198c2b100a2a9c20c893284371bdc651821b1db5143e881928889232afc37b8151156e1dec6eb8a5b01c218949be828d054629c4386850f157641ac4ca895909222a5c7848a428923077c3868abf0e2a05442488a2904562dc434b450f8dee2f5a24fd249148511763a987cd093e440c38c845d0f7d127e3e687530f1e1e346e08dc305520abc53d8085157e2c3c2878ab1080a127a6e1ca650f9a021455f8add0ea62b8c587850f024e2ac417284051b861c749704dc395aa29ec0ef93049b831f3412b4db5993643226d0c187236507d62f081f49b0b08bc59c4c8f807e323a6b9cea71ffe3cf26b6cc9b1c5d358e8f287da8033191c00c4d418bde4292692c199032e282268cc4850de64f2a68ac7df1da12f2e5e590569a1f43445bc8820901725ec7b38ee2856b015415a8fbb1015343601c88c89a03255c4a98d4f17763a72675d14718e932ee65d836c929323843de46379032252431b4a07940e453a615c46f08221c547888595185533561b2836913a50a8615094c2989b10446264cd38f064a2c3224cc788224d2221fc31319350fde0c3843e861b1434325830d07ed329e56585190a3a329c6928abe9977238c412412b8256027a65aca990bae2b1235cc7150d7132c64e9826099571d6c3104c8f8626027c2224c8181463b8a635cdc112650ece1868cc6830711ac566417d87020c2a001c5cd0006045e2c3865b0e1634043cf89931322353c4a085af0766260a001c5cd0e1638ec69380032822250a001c5cd170e47c40a28821041a200c47488250cb6260c9c68003130a261c6a78c3312b22d4c71e86af03f6060c0be40038ede1db408b81a1070612643f9800306d52e1e2c3865b0e1631ac4ca906b223606e45c3929298d7196c4ac8b3f0d5e06c45a94c658cb61c2c4ba896d12b22eec88d86ae9897494c1948eca984304346104c3184f643aa611c11710e53086a3a8adc981703f4904876501fa05648b44bc5a4ea50725dcc249151e0a1454786fd0eca2ee47d5938897731d949644baf8fae0abc3e0496188f64bb444045ad8eda2d2c1e2c62f0c5a1ef21a8c3110a322b2c57486f30dd611b48288961088638b47598abf0a3a2bac3af8a65013e2a3c1a880b5175902062d6854f194e2afc47a89410102184c5508369078916b63a98aeb0a9e329c36d858b1a4e264447a8081078a2a82040c54f194e1d4c57580811f790f1655f86a11596454c1f48baf15d21d4c5758bb9078a203c31483650b5a25525dcc62b034e25544a989411776183436d879e975f189c7488e4a970f4af44aa43c593721d643a98a8f15d6274c1ab8367078a134c75386dd0dca10346938c650fea264408788a120c10f163de889f0fe21e940f48991115209821abc4af0956271c269881681031c2c35091531c56264c6a78d8b08560cb418b87970dde0204188846d170e37540ab8a4d0a9a05e41e28a7b06ae360401240819c56264447a8abf13722ac4757810b080a129c4f38369010239dc005c00b11a52eb674a8a4d260e29ea5d0cbfb03ed169611581df132626444cb8d5b181a36dc82586c90ee2271414c8e5902f6357a179c9210b4901ce47a8c0d1d9e36c43b687710952129c319863102120bcc1d9803900e52df63fc882096d71bbc3748c6a969b2eb40644b3d82f200741178d7296531fc43de4b21903a1ef2580c01d186100a60148b00963f00a48174aff80523aa2002c005005232aa50cc0291f39285e00280291f3d1cce0148732942b001401490648cbf0014014865e94230014014901e941b001401491bc8c2300a40028610941300a4002904c886f00a40028436940b00140148c22940300140148ec893fb00a450249f9800a3a3a4fac00500524f9a4f8c0050052312a4f6c0050052420a4f4c029208127960028029287d278601480052809277e0148b7c8b7f00a42df49dd800a3ab24edc029163d0656002819481bf001401480de84ff00a413f49d9800a46aa415c029000a20aa1f6c029000a0fb24ebc029000a33524eac029000a43324e9c00500523b4a475c005005223aa233c0050052119a4e8c005005235b24e7c029000a32d24e6c0292019272e0028029191d272600280291d69271e0028f58938b0014884424f800a093a4e1c0291a3126fe00280291ef5266e0148df0931b00140148e9692c700147f1494d800a3dda486c0291f11237e0149028919f00147d248a7800a00a47dc48a1800a00a4774489f80520014772487380522432438c005005241ea404c0051011094e002802904a5214e002906e906f00147604835800a00a4755400b800a002a3fec0050ff91fd600287f4905b00140148f4c8ff300143fc47f1800a1fc2412c00500522bfa410c0050052209240ec029000a2082401c0050052200a40dc0050052206a029c0050052014a400c02910012066014881c807300a401c4817805220623f9c02916411ef601487f28eef00a44164713800a00a461046c38052001440b46b3800a00a466945e980522cf22e1c5e9231916ce24693ee88f749e454743bd8c460f2ca5341ed82e211ec0f690fa80931f5ca38804880ff00a400288a900360794582897b05263b8c1a5904f077a3aac029807f00fa21f44818e0f04c2)) (q (ReplayFast.packedGroup 6 0x3bca347cacd1d9e4cec4994607851a2b9416584190bc612c4566856515461be45768715082a4ebc92d92831cfe171c26589330f36487a2e3c5e30df21c54120874d0d1e1304711821f08a61074780811f27a1106637c8c1f0df2159457d8a351546293c00e84b10d3a480c1658ab315da299c0998235012a171c05180cd10862eec20c8317182e4ba220cc2cb15661be42b28afb146a299c04a8a4f046a2a8c00e85c70146033420c88488b8f1c542b284750df22bec25881330d3a480c576846308ca146418b86070833293c2b28aa315ca2b5c2e784b10d3a480c37c8b3f0b6e05e49948a7c8597159437c871508de0b2c60383bf15f61fac2f193c685a3149c3d442cb95ca1594551846f149e17744b286f9159a106416585c70ff64f5c2588aed1f06091416892b88ff712c438a87630eca4cec9bb91d08b8f0b2c2b28715180a1c4412087e6859715945518f0509622b34572846f0e2a293c2ee84110df22bb42f18fdf00de03a4388824105ae0b2c18b8a7d0b8e3a043868b5d021a4cec3fd86068b8f29f438a8c05044e12c45728a4f0bba10442378aed01922d34074831712d623545dd8b1110151596258847988f20e4637c85f10aca1c5461d83908acb1c543f590e089631f4c2e384b10ac9171e2f88564889f1f3c2f3867d198a2e6c60a87c1089e171a2b2c5650f9e393c3758b9115ae179c5cd8c870b8e19f4948844f0f812e462b287cf1c9e1bac5c8846f1c012e464f78adf0b0e15943e78e4f0dd63e0c51a875f059202140a88ecf156610142b68a7d14ce31c43878ec48acb15942cac7d31fb1159653387d305922a8c51a8a4f003a2b942ee8f050b2a2b5c4f78adf186e15948b6824105fe29f475f8b91229d30de527823505922b340428151156610147858095186e24041578241109a38540664595949e08d43e986f905922b3404281510e2a178c630859528d62acc70f8c71286d31862f18c609af71be438a8f5096b32ba456e8ae315aa161c3298b5890ef21dc4124d6f8c4e250c4c2898309321db2680c08f012e2ca2669c81d078931664c28db0987b0fa468b9297068130ae0d3863697bf28a4542823919f52ed637f8da0975744341ad8baa8e0f0c4c383443f88e2061c21f4bab8bea2e9221fcf1f08222eac37f8755161210fc21e4bab8dfe334a5d2c6ff0eaa19042d08313237635325cad0bf0e512cde37f8bde92cf1c7c6be48ad85262ce2402c4e50d2f139c59044918cc22092224c2991fb5054637c88ad0bc605443e987e9089200c44b38c8d145220142488a71152e290c55387df15821fac38a8a5b18b24e746ce869692cf112445686f902a21f4c3f48031100a29c454b8a4309222a9c3ef8ac10fd6091452d8c5914524e74a5c86979122256434b48ad8922112455381510fbe2b043f58ab70fd22af43e98031152e2ae48958abb0df21c5462c8d9c900b05443e987e9089200c454b8491154e1fac55b8abd0fbe2b0437c824107563f7455c912b157631649c947b79e7e35ec7f74491892205443ef8ac101921fac2248ecf14b635bc4c2888f03c209d455387d301c21fa437c8a43024a2cd43868fb5191a28a2248c1510fa603843f485e3024a1c2c55c444982a21f4c07087e90892178c55c870b09221e3c06480bf14b51e3e20886f90d7f1c546ce449182a21fac3f487df0fa6259c56084490bc62ae452185cb152e038455d8d010d2d112623781510fd62adc3ef87e90fa6259c54b87150e2228a455e83e91582038437c874d1486090416582d70bba29c438681251d022aec08686970c4e255c4568e4a88331c5461e4151883227bc0a88ab90de22a5c20c82c9156e1be455d844914e22e9476d821b157a2b04895846f154d11260a8844914b505463788a9708320b2438a8a430bc6296c0a88ac10922165470f80c9176a255497d869795762adc55e810d0bba189c68b45958e2a4f143db8dc689231c5435f4449883227bc3788a9714862ae42eb870f02f20544560822908320b243cb8abb0892377c5da8899126a3a4c8e3828d0ca204343e085ed00c215249ad44499576054455c8ac10de2106438a84911da211242378f4b0b2a3c42248c6f1152e10641648ab7154e44ac7278abc82a31bc420c87250ea6143c0a844198de2106455e85ed0e4a3d2c24844198e2a1c943508b9509223b4420c8a5b0e2a1c943508b9509223b4440280e10f1e290c59b8a7104522eac34b80c8972b2e540184bab94b61c545218a29046a201455c8b3714e205e4070878f0df21c94248813318ea028c6ce914b284a2aea59bc7150e4a09041df8b370921106635080e10f1e1be4392841915822eac6158a7097571c94070878f156e296c5218a29046a201455c85d102f21bc454b92cb092120163928804892312444028ab889232afc7ec84908d2f0794149869689232afc070878f0922032404180e10df230242f6812489232afc54b8a430bae168c37c849126524312248cabf0df212445608bab0ada30ae1d58eda97572a5c52185d70b464312402cabf01c21e3c10480830192124437885e31e962b0438a85e30df22eac69c8227048a082455b8a5b14e2077c51489af154e3b3c83a9381026609f413d8d9d1576458c6a5894d111e1ef44c294448f1f1c2c3868ab9171a29c220cc4910249054655c815114862a5c2ee8abf0dee) (q (ReplayFast.packedGroup 6 0x41420b856d0486021420c9379019242bc23c912b240e28fc11a90b288f3298ca6a82351495106649f8a248487090c2b6806e87571c546be424d8a3a2eec45f87a328ae2e74254813d1409090e37c806f082e03fc12689891b6e25fc5dd898511f601bc08280e1082e13841a681510fa2101428e893304863c8c3858da88487038438a8243191a42340648083070b1c2c78d424d80de0414070876909c21c543b88385049a4234064908927b10e16037841701fd093608284e1082e1dc43b681a90062105c1a68151020a03843558a9f020a038420b834d02a2147420284e1023a26dc5698e071a221f4447b8bc311f62eec48f89c3173a515c89b881c823b24cc49088fb29763c8a037c10501c2105c270847900de054408e824d0e1a29b41c28e07021a493c1f48e4b0bba28ea1c2c24d01c21c3436e8417020a01bc0a893af01920d342708a5320ee261447d84191f95093620b806f141e054208ec34d0df20472037c6f9020a1384202806f049a178c49b424d820a1384070806f132230343b6851d080a23d425383850ee206a42548109132e36dc4c98d4f049a0eac00882ed0072232418489330c3e1154569861506661d421d5c06f132623ec082840509c21082126c06f132623ec4c88405020a138421085ed09c230343b6862520f901be08280e10a3a101424a8479082e1384126806f08420bfc35c93730756091448a8e2b227d1ae607091ed259a4d546de406f820a11e412680e10a3a1c542f1806f1a8d03ce03b810701e501be2f1810501c2147420286f908f2138420b870d14da108417f85a10c4a38d44c48db7126629e47e5847d0d7201ba126c0e10a3a101427088f7178623ec45f891f130a129c254876d0ee2039c137824d0e1a269c53689330c2a17ec94787a522320322126c1a90952042431284a7070a0d843d1879f28ae093409e86510bf60edc0648afd27411cc660e88248b2b025450b40e38df205b407144018df245140184105882e041420080310e960412200c1050df245121d5c6f90e2a1fa47d14105820a11f412284171fba389c2ca834d0bda03840a884011591041652e841714562a641d5873101c21e040a893af019209d41f08845113204142b68a72820b105c0a893af2156032404a822b18f6412c771888b11ba383c5228caf020a42640b28c1d10b91e061d58a2b012a41fc480856d112a4e74539473187561fa45158095010a054483f89010ada22545398e4f067225c21d5ca2b012a105c38a8731075602143e9815116ee41fc47b8901117e22543c080c926f20aa470f8a730a32405463d478184ea07849ac43ab959228ac20b80e1080205449d780c921560f8444c89910f020eac539478184560a4c825870d1fde2852398c4170dba10140a88085275e34b407044b58df23802200c4010f2e101435087150df21fdc2f18ac50e16020c0a480c9211a367425a440189ae101420b8731168a108ca4588fb0c4a189c37c898521e62b1c2008fc88e971f4c3784731882e0d343a581508757105c350873101ff1be42f1824128d63f741d5889701fd1cc620b834d156e1d2c5678085156e101420b8b77168a108c47d89ef130a1cc23a5c40509ae1d2c562870b0d423ccc26b89b1130a264c89890811b62151464e87a10c6609bc563828d0f023a04064478184f2227a3a5c8fb168a108a355c4d70d561a849c78417080a12543b4851d0e9628b454d8a4707d224cc00e8921123e12dc039833e8e97147426b84050cb61c2c796879f144a28fc4c98991132a23ec60688f512b2108421185452136022c50046ab936226cca5e89aa8c9f2a745688b3d1491163601a8f49006a16343ee86f70e2a11d43a5822701924ca463893c30b96193c09982c911b205446c480e1069e24a42f191ed0f021e6ca6786ab14f229dc5298a2114da28ec53a8301012a007457c88451b0d1aae099810d05920384149855b0ff60c5c3558adb15a6292c9b28a9e8d5711d416480e124fe02543558a9b148e007442580a31c5a14643d492471325212e1088d0901991fee23a82c901c21c5497484650a32028c6c687a88d5711d438a87fb14922a7400e86ab02f22f2a3fdc2c901c2161c57c8ce7062e2e2a3cdc405155a29bc93294b3296e281c55747818c9e1f9a3a6c2c901c21c349948a6e8d1f182c306836906ca065c594464f8dee2bea2c6c58d0069181e3fc88788b8f14d45014565a8ae2092258c08b0fe10b2e33181751abd01ae1f5803911e500d62b286f909622bb438a82cb0bda49bc5668a4f006a299c2e38a35026608d42b6878114fa11bc38681df156650dc6be8d77158219443b2806a8b8f0b2c01a86f908fa1e0220cc5ed190e1c5442593b8806b0b2c2f686f9006a11f458b40358aca2a8c5278ad70bae0b2c2f68a350ada1fa453e8f4b14ce05e401a8ab2859715945518ae5059610642e38acd09622bb49018ad7069a3b3c99d8f2c8b8f1be42f1949f15ca15945518a4f0bba10645668f050df228d400e85c712b232244b58341062e0bfc78090f30ca23d6a2e3cae5059610642f184b10aca2a8c37c871512461a3c20a93af0c9e29f486592830c0e39fc26585c68c9f4ebc2588aed0e1a487a303c923096215945518ae5059610643478607275e10544ca88fd0bc62acc37c8aed0e2a432c9418adf1cfe41ac2e386dd0c9e) (ReplayFast.packedGroup 6 0x2663908098824700fc23581228297055c0a5448992ee36dc35f830514090bce61986bf05e51216189930087c33dcc66943ab89a235a21cec5a107230bfc7e8403b875600ec244839d0fce12141c8439d8076122401282c907c229b42f88485062217cc7d38f43073a445a1f0c3e100761a6c2f687cf1e951a6e51d83ab14ea175c53e82c914e6021453884d114f20fa44f7810d26d10f8601d8489004a0f843b4858d069e3e321f0c48900760eac3f3403b875629bc0828a7d069e00ec018889d14d900ee1d58a7514de041453e803b0fbe2f5c1a7810d147629e42e8848914421634539834d28f229c420287530ef6294c8678fcb18e2025447e8bc712b209bc3c686f10c4a345c53643ab96e200ec1d5885114e628ec2448a2114da007434d87df0fa61fa453e8a7f14f204142ee83e914de11bc2088a5307c20d0417f91a287c3235c64483e11246032422a8c0b02a11a6e34d834f0bce29f47a587408d370eac02d805d0076122438a85e31e9641a45378133020a29f46df91070d35214660484750fd62d442f38dda8f8f0c4c9d643ab875629e424487c714de041453e858d11b229cc5389479080a2dc48838a6d14fe0fa48d78559124223ec7e547c787561224012803b0f8e2d447c647c7875629b43e38a5314f228ec2ee84891442007401d85e3183e29cc1f4846f08223d2c07487d3062e29fc19f88d7191201ec49180c908aa2d740a847c798aa29f21d5d179075500ee39286fb00761d060828a6e8913225c2f187c714a63f643f4915914fe47b405f80c90f1e3f6444b87410f8e1c548ac87e909122f344288a6d133229cc53c8a7f14fa172c53b900f2066054244bd4a10f8f09143928a6f020a00ec53e87151c4229b444b87c7113a178c646489d94fe29bc0828a7d069e29e42c68a7314ea0d348f69479235e3cb244bc715048a29bc082872500763dfa41bc921130a264c70485590eda1dc441b838b13990eb65748a7d075a28d244ac1790bae3614117801d11322274454899d167e096c12c81911c7e03bc0cb89d886e326e453282750ee626144bf888311ba102c206825b01de2832019cc9b00660dc2063c71b28e2031c98448799562212e20283008ff72dcc4e3475d8eba136c26b89ad0fe51d764d78aa709d21fca006c151157e2a9c04a8bc3084a08e4100842309d613a45f88941181a26bc66b8cf70fe625d44bb885d167e31146a5939d03ee1fec3718fd50ed60c0c17582ed152e1d740068fc48ebb054455f87690036176c3ae8c7316451d763b48ecf0b5e260c32d875d0f5e51ba3fdc239012a38340fb87f104f61ef23fbcf2b188d1f761008aa702a22afc04a823919e11f4609a80cc8f73176c0c9421788ee05c410b47b384763e823d8c96f00b2273c52d455583be1d3a186c3fb08fe1f84282858517661bfc2aa816f008230e418643f7961e02741fb479b8bde0c4423f83fb27e91e0656b8ac51c6a26146198cf6839b1c040e6474986ca135425346bf92ee36dc4b68bbb2561111e223895f24aa111c3a486bf0fc649541a7879723e6020c16d87590dfa1e323a4d255069e414c3cb8c9b050a35ac28482db23923fa2223d2550fc6111c92a834f20a61f8c3cb864b0f220a146b582db23923fa44af9255069e414c3f186510e92192c3c88cc304de0a142e58d6b05b64b3c11b900b0e511d2692a86471ad91d1e4b68b11177601fc4b746bf8c8e495235cc46d1e2505b65028c3102f205b2355c41120a1193e27294428b8b515c502448b8e162cfc6a789951ade4b3223ec5870e16146429385251ade37546a78883062e16e4205840d0bd111e65308095145d10663fc88e48293052435f41058df2041212ec05507e614d45c24105820a307c082854f04ba052423a87150592038420c815108f243dc57d8b4d0d7e11f428c84630fd6376c05c447da71e47b426b92cd236e264c4c88c0d0eda36c4927864f145d11e699481048833105c1a685e31812041212ec417020a0b2438a848b21ee00c2121ca6d153628fc91c8a9c82db27640c8410584ba11e4121808502a2101420b87150df204145298a5f0e1e10643e784b50bda3af46d9874908fa31c40b68a57044e287c530830110d62c0451c441984861d2c082825d0486105c4f79206820b1be412e8479048602140a88405020a138435587d3180627bc3788bb10b8a10649c788591e16032447b88fd17862f3c3af82a916d2256448f94951b7646c44998dae8b8b090c23c86f918062ec420b89ef0d5617140428151080a3af40648275215e161c878932c8b8b1714355c6f904ba11e4121808502a210143b48c0313de3c8c5168bb111f621644c280c91d7a509a2e2c6f908f2090c0428151020a1c3c3e98c0313de1bc45d88a2114ee29b442c912b01923af453c425d8bc60972227c7d30cfa113c72782b305621ee405c917284bb090c04287d322de03244f784170d56041423c8b71215e1c543b486f91a72089c83490b32186194433e85c504ba0c5c89783e90bba46b2355c2430d561bcc38a87b08d57090c3e986ab213a090a355c6f90bc6090c35587b311cd1aae38a85e308fa1d1a23cc4791ff2090a30fcb0d00c111e612186f918061be412184790be251aa23cc24313de11e20b6c16d0eb61be499344798ada0434121808502a204149c7847915a62a6c97e8ad088f3)))) (q (q (ReplayFast.packedGroup 6 0x2a1415386c50b02132c1a2c771038709bc740406594b6054455f81c300ca2af41a28ac10daa290c3638abb0c761ec455c85d5110e25bc03d8e8115091b1e5218151157e1b1c3d88ab90baa252444349ff87f617bc36749498d8e1ec455c81c300ca2af436a8a43068a2b043f68a5b02a22afc4b7897512da01ec59f8bbb150a244456187c118ee495c2b8872c9223006c2ea8e3f0b0e155c7a784351c5623c60a28a048f63070c0328abd0daa290c1a28ac10fda296c0a88abf0bc233e436783fb07f22a5c02085df033a2a1407bc0f704c51b1e0328abd1486054455f86c70bbe175454b8ff115711b360dc836a8d8f054455f83451582070c0328abd0fda1b54641816f05ca1b1c0ed862512e21b3428946d5868a2b040328abd14b61b541fc908b150a01ec4b787b1110f25c40a88729157d1ec60328abd0daa0fec54b815110a22afa36ac345158225c40328abd02a22afc52d86d50c4a320c1418fa915091b561378065157a0d1456089710fda054455f86cf0daa172c16c81db18221b36265804b0b010d160328abd0fda070c4948f1d0c8e40446618a850bc20d1464d877f07f21b541698b6b1f022ae45218151157e31fc10e8a7080cb019456086cd150a019456086a102a22afc52d801b017e514c561406580ca070c0a88abf14b62c8c50d896f13fe2a121d7c9af0c621ef448888b30fe608040a88abf0a9e006c265876b10e60ebc028852928ad0ebe52d8151157e006c41283a9184e015414e908718f60e0e23b8a28842b054455f8971003626bc64a8b5b042a1fcc1c188f100a2446c98e421582a22afc4b884e907122a9c10a86ad16a22ae2032c151157e25c43508a5b003626bc55d86270f622c8c39d896f12ea25b4606894112b22eec66b8e4d1b6241ac693827d06d606e41c184e907122a9c35685d9152e132c23f80648707051400d87bd0fe62074443824f075e44440e4436b8c1a183c2c58383076a25241b547b19576189c0a88abf0386296c591896f181a27fc7268c671bbe373a032cabb0c4e054455f80650d42296c2a7801b135e2c8c39d800312de25d44b68977157230344ac8bbb188a36c469385190afa05740b887b1082e28643568b518bb2208e2f88a968f6328a44b89075001a032c20180a3209101963508151157e0f5c5a88ac112e20194561882302a22afc5a88ac100ca2b0c59181c3135e1ec450d8a8490472aec39d86272222290a032c151157e2d44560897107ae070c52d87d9164625bc4ff8a851046286c55c8abb0c4e0192591c97116452d46a298ac30d420b3258bcbbd1f1d0b360a88abf00360b32366c75912510ffe38e8dec8387054455f8a5b127e296c0a88abf07fe2b040e186cd157a0fcc4828a850daf01ec9e946cd82a22afc3668ac307fe2b041468a5b0a9e006c4d786a10dad070e5a886cd07fe2b0c0e18abd162e256a5a8c151157e1b3456183ff15820a3452d854f003626bc3f68abd0daf1b5c4ad4b2382a2225c55f4b1782a22afc560828d14b6153c00d89af0daf25b43d88bbb16222a145ad82a30cc629c40ef904f1429070e0a88abf0d9a2b0c1ff8ac103860a3452d854f0036475c36b86250b9638f44b7896d181a2eec5888c6716b60a8c53881df0e63413c72c8a1487ff070c1ff8731157a191c8eb473187fe1b34561828d02a22afc3988151157e2c5c4b68896962f054455f801b177641ac3d18abb0a32257c3f287910b0205bc32247318fca0a3400d8c9b058a14242c0851918350ffe3668ac3051a054455f8a5b00362c5c8cd8a7103be241454283ff04de326c1fc83f5157a2a5c2ec8b7b1c7a25bc4b688a917762c44707904f1fde309c68281070e6242621ffc7e5167a0ffc5918abc967b14241cf87909647296c0ef8151157e191c66185cb0e5225b458885e115722ce452143ff82a22afc3508c3f07fe2ae47f58928962f054455f801b07e60fc455e8a970bb21ca44b68bbb20d63c72366c1c305520acc1588a8500aa514c3ec8151157e296c56089ff12de1b344ad86d7161b172c394495b82a22afc44b8abc8d9b054455f83f307e22af454b85d90e510b3649487590249070e1668eeb0386296c0a88abf07e60fec36686c71486015454b8cc3054e177c560819d15090b3677582cd0386012a167cbbd126d0b3652182cd059e054455f8a5b0b02257c265850315822a9c4ad8ef112de303403d876d150a189415186cf14e217843a0495b851a2ebc1548a71150a358403d88991672256c55c491582a22afc2ef89149603246c4154afd8a62059257dc72b12ee31146288f24941f0fd4a1d4a039fde20744ef4a01821e158a4e1c4cb074d25c60a88abf14b624fe11b8a42926f054455f8a43126e08dc52d493782a21cac55f49158baa2a5c2f88ab891e7175452148e784922b0c6ef87d5018d08560a88abf15ea25bc60685cd135e196c3b6821511cb0e24611489d8bb6290a44bd0a3148521462ef8a428f9f1f548d4477b87161fca3aeca7112de01ec54282011786105c3ae876b0e46423483a91dd03e51d764b7820114e2303420b877116ee07dc043900120e91d0655c89af02a22afc5618a4312da2eec58881df069632144b78c0d199e25d459f8bc3082e175461881791d3620943ae8fb704a51a6e04287971bbe2a141548b1c8be745e402b45f18bca1aaa0abc2ab05c9) (ReplayFast.packedGroup 6 0x2afc4b8872b1582028408f83af05522a121d7c96f01420f0c52d40a1823e0a342b780a11572054455f8ac312e230fc55e893712da2eec5f58b5a85af0e4c542411f85ae028455c811f075e2a1452d8151157e4f9493e8ac1157a25c402cc0591b590ebe08f856f01422ae40a88abf14363a04346867704de408455e85cd14b643ac2d38a70823f1c042b780a102a22afc1c98a8514363a04889826f023e04047aa8d4d24e20c4c7418a5b0b9643ac8cf8a70872700340a88593157d0b5e0068151157e006c1c98a8505ae1d6c04142d785ae0e4e7408e8722250b5e1de80a1001a2a1416b8393075e4f9456043af82a2151c55f439387a649c42a642d7950a194428c8151157e006c33b8ac30f3e264460983af1581028616b86870eb6028431182d70d0e1d6c1e494a68143028416bc5a30bee054455f8ac307260a342f48ac112e21cac4b68bbb16b61944208871f0e02367454282d714e246646a445e98eaa4752285c651165d0e4e561839314e2142c56086ff0ade10446bb450b82a22afc0068ab70b4617dc00d89af12e21cac16b896f12da2a146068bbb14363a049aa8e570ca219d413785210f422af43b78771053218c43198696872715bc3908909043a331c560850b150a0e4c50d450b844e05442858abe8adf054455f87550ec62b04542854792e2142e395896f075f01ec52d42d783ca0a4c4b88151157e003455b801b135e519c58c872b0a4614844b68bbb16220d2c4fa89d6842b1c043e1414f829e07f638c861e829f053c97d8abc829f053c5428151157e328c560821514b5053e38c875f277a0ae42a3915b0d2201546898225029e0b5c0fe4393a04245ea1a2c15111e62afa186c50318590196368856f0da5011e0a99112801b054455f80650ca2011c55e800d0a320c345618971113a49aa186c537001b25c400642cd91760a7a006c00d1586296c0a88abf008e2af41668ab915ea25bca298ac100f61a6a166c00d1586011c55e8151157e296c2f58f811bbe2b0410ac07b12e225bc44b406d847e336a006c00d042a2b040368065008e2af44b88627157611342f483af12de30341a2400d859a0854560806d001a05c40238abd0c4e2aec226830d09960e4c241857d0a1635321c9c2cd042a2b040368065008e2af44b88627157611342f483af07264eb21d7c971008e256a1c9caa709d61dac0a88abf00ca19444b7896d17762d6c64a81450726296c4b88b268727054455f80650ca22d6c4d78047157a18cc31887f3116a189c55d844d04920c3452d81df053a06b41d783930c4100360a88abf14b6011c55e8971089a18c4319854f135e28a430b826f211619f435e8aa719ee22dc4b786e500191af620b8701062621cc2d085cb21622d1c394467d92e2054455f864b18221c04189892c8c9728a44b88151157e2a9c83a8cf717b21f744b7461780ca011c55e89710c4e2aec2268e810bd3054455f828d120a30fc3448ab88a170e4c88f444d82a22afc00d8124861b054455f801b0ec60492166c62500da2b0410ac047059901b60238abd02a22afc032865114b6153c44e897102a22afc289872912de25d44b68c0d12b22eec66b876f04fa0852023c06500da1aec2858ac1089a132c6658065008e2b0c342853a808f0194036850b15821134265897102a22afc18680468a171aec35e87ed0c96309464d850b02de0b948c08580889b25c4036862502a22afc9ee876c861b3344036c7ed14b6054455f806d152e290c11b830d099617a42e585d5122a2ae455386170cfa113483a8bd88cfb054455f8a430bd2175455c85cb1a75185e2018d3b160517a618684cb14b6221c4b782010c2e140c2f4461782a22afc52d806d152e290c11b83fb00ca194440a848d0c2e14649358ac28bd32a9c0a88abf148608dc51491eb19c10c360a88abf14b6290c11b85e90e520c345608a5b12de01ec54285e902a22afc52d806d152e290c11b83fb0fda0194328847311ce15ec28c926a8bd301b454b83fb0fda50ec5148a4300ca194452d8151157e006c2ea8ab90cfa45e456181690b02369c67b430d82a22afc52d806d152e290c11b83fb0fda257c3c8943b04de0a141448a29061a2a1455381e1166a08044b787290b96385a1c1c7ed1cd635b2036c151157e21443638abb02a22afc52d83831582514c494901115862a1436a8ab900da119649f872880db161c37980650ca2296c0a88abf003625d44b68977167e2c4462291c70ea231bc18b831b00da08b411c8a7115ee28a2036ca5b03c21bbc3798065135e119451485e914e225240518a43003a0334043806d20e9252637786f308d208940e3804a8bd33b8c82580a70bd1119623b8af708ca320453846d594b6404454286fd065a1fb40a88abf0bc200642d08a43046e372c4b7820119de09bc84b43838d8e2aec3f680650ca2054455f8a5b0a9e26bc4b886d5157219f42f08cf9158604c40b4926b1c7a14644b78977181a01ec6229447150a1b142c085830996144c3b88a430a0618b413e8aa70fe621740b28f5307051ec60ef834a8dab25c40a88abf0e52161c4b880650ca2054455f8a5b0a9e006c4b7897512da01ec59f8bbb150a471c2d7831d11ce49ac3d08145037a20aa363c7ed00ca19440a88abf14b63c0c33b867519422b045618ab902d225c42e9872924d625bc28c8c0d00f6)) (q (ReplayFast.packedGroup 6 0x28a42ed8f3f0f66154454b85f10c9503160318151001a2afc4b8804f15721cac55b8ac312ee36dc4b68bbb0036031484886bf17da208c76740c582a200340318ac1157e006c4b8872b12da2eec561945714b625bc6068cd7156e397c4bb8db7135e031442987f309ca15620a7c2a91ce903160a8800d157e25c4395896d17762adc00d8ac318321592023c15100c62b044b88a5b157e03140a981590e5625bc03d8a852226018c5608151157e296c0278ab9008e2b0c0a78a71001a25c4062872b12de01ec5428c5d157a290c2ed8c31186604c428c8ab7135e2aec31383251c1223ac3f986590cae2092023c151001a2afc52d801b0786003403180c5026214640a88ac112e2296c55b8abf003626bc0238abb0e5604964b7896d181a2eec361879e808f03140ac8046818b0034062854d009e2ae438f92c6818b013c55c851902a200340318ac112e22afc52d8ab7003626bc0a7806114e21a4c0ef8f8514862a5c6e585df12ea25b44bb819d186232245888db7150a3bb462e8abd1ad20fa45f684e109ce14c440b8aff118e464a031c0c500c6013c55c834502a22afc006801b01062a143ac82851cd9018e0278ab9018a0d14561871f00c6054455f800d156e006c2a6832907a635fc5c18abd152e04941ed8d69050a25b42658bbb2192167a1a2d10300c107064298aff0ac103160278ab9093e2b0c0318151157e003400d89710e5625b45dd81c114e2519c5428759018a2aec69387a3157a0a3460983448383054455f804f1572127c006801b010632f4542406392e2013c55c851900c6104437f910b009e2ae400c849f089a2b0a031c151157e013c55c85190e5625b45dd800d093e1c7c561801b07922aec2d486fd0bd229c45218083150a42340318abd0bb607022f4caa702a22afc52d872b12da2c445dd896f0402003455b85210a4626bc0ef834b104a17a42c592670fe917a652d81df154e054455f801b135e258c48145a982a22afc0278ab90e5625b45dd871f15860a345ad86510e7616a41948d7e8b53054455f8a5b001a006c48283c2893f1d4c3e691030e324bd21e4c519009e2ae40a88abf14b6003400d871f07922b0c06283c287931f3449c43c3817a2a121c9c2a31d010316142804f15723a0438f8e7d1209013e0a88abf14b6013c062828d054629c40ef849e868b1bf4031c7e3050a1d646fb90f500c503160628ac11a0e013a16bc5b10b6e162418f42378e36284c50587be809f0b5c1c98a85018a2b040ca804f157506563e687530dfa190412b8c9b169e32aa027c151157e003455b8aa7068a47bc4ba8b3f12b225bc100896d018a2b043a98a5b03c2006c4d785f70b0e48c42038049157a194c52182371f0e453c4338a71032a013c3de8629119d0e4e54280c515820e4c167c18702db1bf43a987cd0b51031652d80c5150a01ec4b78936818b17a45618151001a2adc1e48aa7018a24dc4b68bbb173a25d459f8249157e1c0435c8a970ba61044167852302da29c43918d9d157610d45a98341837a28120b6c00d156e17a456182cf0a4605441e183c9154e031449b896d17761ae454b8b9d14b625bc6068e5f12ee36dc4ba8b3f133a09244b88abf135e082c1a08b5b148620942e9801b02f230c40b685b70fe60cc400e861f89ca0ef640485628683296c0ef8151157e1e7424f42cf87922a9c2f4893712da2eec5618e2b0779031649b85e91586003455b84cb059e148429183c9154e0f0c55e815112e22afc52d801b135e25bc4ba896d12ee30341008c89177636dc72f876d0ee2189413d861f14e2077c105882510361fcc430838b071e38e454b85d30682407497180c503e5187e1e48aa702a22afc2f48ac312ea2cfc4b68bbb0e02104412487231b3a2aec4888a42859f17a4561824902a2003452d8ab7157e006c167893712da2eec3d18617a8ae1222167cac3001a2adc30b82cf1cad185e0a8800d12e22adc55f89af00361cac4b7896d12ee30cc6068bbb1b6e38243b68771173a515c2ac827b0ef620922f4c3c308ca2af22a3c27b15fd0f260a88abf001a2adc4b8872b12de138460683c3157a1db41e484658ebe01221e4c151157e25c439585a314b61d043ae43c382a225c455f8af512de30341e18aa70a8a054455f800d156e296c2e683c3154e151c4b88af512de2f0c60687691d9e0f2400d89af08c915be1548e8088cb211c3de894d08c9151e13d863319d911965e189030846162468040df8cba037a1e4c2e90ee10cee1f3833a8787054455f8a5b12e2003457a897512b225bc4a08c0d0b9a092455b89af14860f0c0bb80a11576194c192862725564e3472f88190a810f0e0a88abf12e22bd44ba8b3f0b9a006c24d83bd81422aea1d7c11317b1082e14c820a864b1394316851285eb119c58240498e361f5c02480610d0a4402024c7d70e36441402441c1945229c43918151157e006c8358863016e296c0e08975167e003455b8151157e006c6938523183241ac521823b0e5e25d44ce91c9140a06b488d81bd1c7e01543d98ab9064a2a5a0e0c15108ca2afa027c04f04922aec0068ab702a22afc0f0801b135e25bc4ba896d12ee08044a08b3f177636dc72a8ac3029e0abc6518ab91ec614646c585870ca628a45ef890302be0bd476c8bed063e233447187f3032e340a08fc1c10d99028605093e502a2) (q (ReplayFast.packedGroup 6 0x8ac19680e2828f0474115832d0e4a0efc55486fb08de051c0e680e381c64a6c01d4147958a1c2c3cb8146880308ac19687e6877f047420083bf1555100616480e108ea047438a870b077e100487b8aae88030b2401886a124890efe16480e10fd600c406487151da23d2c1df8c710bda4ada1d2ccb51489047611581050b1a00d41a7811d158a00c452e87df0dee003420280c90e2a3e0c5158b45074a03843858bd7148a1d0c563801d046a09042c390f110862d9c06643a5820a163401a87df158a0d3c4f7821b255d047608280350fbe0d3c2c68417001a101408e83a5089a298c5e789ef043652521d2c105006a1bdc08e87df17ae0034202834f0062086c638803b0ab613346018bb1179249fa08ec00d099a041401a87df0dee1634202822b01c214745eb83a51f0604721d2c105006a0d3c2c68417001a101401880c915a611347038a6315b64b6c47b422b8062032411583a5152a04142c6840101c211048448a9a888300c406483a504562a54082858d006a100407087df01061c347a38d38880327bc1d2822b152a041401880c9080207e401a875311b252d41a78a9f0fbe143c121440184560e9454a8105006a00ec3ef821a874b1d2c1158400870b498c01d422b9bd21bec237822b25361f4c01d83851736038a1c2c6fb08de08ac51f89ef153a1f4c7a5929b00760b2454c8085001a2a7c08682cf0b96295c01880c9006a09d43138e1d033e3d02115c0e104561c5452b83a5180a0e1401880bd01910e9601880c914ae0e943ef803500f6264444c822710163d1a1d2c0310192295c115846f0df63b6c1d1c03b0e1a02f2115c41108de00c406487150b1a0efc4cc803b18e2295c5128293045601ec7eb43578d961eea197c5871d8908a64e9819a84430214006419b86ae133c25541498c1a3494305414780624932071cd5101c5049e3ad8f0681c7038c167803481c70b2409380e322b228aa093c0e308de021400684b5024e25548ac8cb6824f00c4064807b1b1e45aa071c0bb03f21f9a039c1e502be02a414880ef0426356c0a3406f90ee066a018c127275e1be4071803126f20884039834f1d7a4514037407382921be438a8073020a00d43ac87df0de21592039c221024e4ebc00680e300624de401d8aad15562904557914f126a303411480350fbe4dfc378807284532abc7218aa88443049c9d7800d0df2038c018937900761c54164858d08ea3024070810521ee172c5568aab14822abc2458f4e80df00d4070806f29062ab45558a41152a4b9c2eb842a833f390c44d914e82933724786803525f2041409386f9293e300c2f6807380e60382093c1270e2a104437c86f50eca0034892803501c64de46bd91ed01c211bc018803b008252241898551074610f478880870b42132c2f6810d044205240ef819f0c4e292456382290a3a07cc5fd92cc833f039467f8ac7136211f456241499b1e0522093c71508221be437a80e326f234642378c7519d602e404e89650882049c3bc4149a616039452e40e381c61c542f1937900620cbc3af814916ba067c388947b2746016c2a680b918810cbe07184112005067e46d80e28293038c37d8c1e826721f40cf40e58a3a45ac78740e381c6041401a87590dee1c543ef85e31aaa1bd4197813281c700c455689ad275e00349bc803b01c6038438680e5069e00d452c81df02922aa4a418ecf20d2194498a8da30f3e18bc316827d1322205ca2d87fb1205052607287e92945039607180e116e20824039ca9525d601ca071c75f05521f4c84e40739552290455785dd0062043455693af001a4de401d870d290640cc3cf8035132a375c4ac932e80631e3c03986f90592153c07180310291038e37c888c80e715842d1878f0ec603944f780e119c60e9401a81050f1e4de42b092e700761c3c52089ad275e0034a41879f132626446a780e30b9617b42db8be1155e1b8403940e38f1e15842d187630df24ebc38a949f01c6159609986f48ac30e9401a81050f1e4ebc767937900762aac2b080e10e1a520c83486510d12368c48281c28ac31a1c8a643a59bae2cc4322934b02424eaa1d1c3a50745154637d846f281d113665c8aae87931bf40b681cd0a3a00345dc8715275e531c38443c381922a3a0e6c0e115d505661b483651651054643a88e1033640dc30740c5816a1c7c234917d044902867048ed90f79018e80e91da809f11b40e6404783c61fe2006c00d156e054455f8a5b009e2ae40318ac112e2011c395896f12ea303403d8959150a028455d80c51586377c38c93df05521f1455e86510c4e004c41189ea818b028455d8a5b02a22afc4b8804f15721cac4b68b1117761e5c0628abd02b219b43d88b5b14e20a3438f85e1212a154a0acc00d156e05440318ac1157e25c40278ab90e5625bc6068a5b0142397c4d78abb0c9e511c3cb80c5157a1fcc4b68bbb003605640988e5714e21c848c24159824a148441240a1801a018c0ac80a11d9d05660278ab9008e296c0318ac102a22afc4b8872b12de01ec542814f018a2af433a8c0d0ec634f2062c063158205440068abf12e21cac4b78c0d156e38640278ab9001a031438f8ab71586148c0318ac114b6054455f89710e5625bc6068cd712da2eec60c8e5f00f62a144ba899d12b2006c4d787f3104a198c5d4911b16b629c40de908d1486) (ReplayFast.packedGroup 6 0x52e11082cf14b2101410d896f0036052a019c96f0436006c11082a91a3e31c41678a59080a00cc530814b8602043452f403385661f343a982570d1a00ca01ad45312de303435087d90442299c732871b0a6e337c37592410996135c10b8a59018600d42358dd506fe02e41a1814a8e2f0abc3eb84ba8e2b1a0c5d747118dde380a387c1e10e6d1c36357838b0d6910de00d8c9283b3074c21b41c98392076209fc6e5027d0a1e38e828680db0a8c03646f788822e62307c46f0ded000e31380028a2b14d43074495892a1d9a288c4950a29131e24a8510820312540804377892a0dda1bdc49506f50036263800c897f12fc00644c38986003227cc4f9001913f627e800c8a03140400640f981f2003207dc0fb001903f607e800c89f713ec00644ff89fe00322a1c543001914ce299800c8a5f14bc006452d8a5a003227bc4f7001913d627a800c89e713cc00644f189e200321bac375001914fe29f800c86e70dcc0064415882a0032209c41300191c263ab800c8b1b1d9400641a18ec20032015c5cf0c4e153c35087690ca60fa4356895512824bf411080d3170e168c220895317761e7c2918b9d12ae12dc2c6938d005606844028e4a800b003c00244378bba10da382c4d7268d1bee0f089e08df31c3c59940818eae0202150c653054108b611687b085970a6416545578e16155a143c75f050d03ae02f80ea8def167c90a46f18dfe527236ac70f1ac51b4e01f935c8d9b1c8486546cb8c4e38da227c44f160d07f60fe88f88b4f27dc2d346c7880a1d2235ec5df0f6508ee11d8cac8d37003c68046978e42154a2d9c5d918d5026e2ef809a86ab16cc1aa407180e20732349c70b18dd1a1e76681be8cfb1bf470d46778e1e1f6a337c701291119762e88cfc8cb3508c1e14011802227721abc71b06ad195e3868bc08c971d6c38246238fb219ba307c41113f517d6243892a8bdb1f5c8e5404f8822013a063c75f018d171e23985c68bd331f41ac43b38a1a0eca0bec2ed02f9179e29c8b0a87ff1f2c1ff45e38dfa39a215fc75b057d16a6a1483848b3f3dc41c2458d97f20d622b6caf104551596579821a816302c41d1456180360f6c6b482ad12de25b44bb84e709ca30345dd8db719ae515c84888708983130400644c9899200322adc5cd0b6100c6018905286e300c41b843ad80620eb22a8c03110f10d4601883508a9b00c45d6450f8062329a22ec03108b902060188080898b00c44b044b580622d62069c03101a511ee018847a823300c408c4029806200a224fc03117f9124e0189152891700c4a36447d80622f9223ac0311edd11be01892ec889f00c48f4444d8062488a220c03123e510e60189212880300c492543f58062486a1dfc0312441009e0188026874700c4526438580622b2a1acc03113710d3e0188adc848f00c4123434d806229ea1a2c03115c50b2601887ee857300c4574424580622a82120c031092508ae0188ab0843700c45324209806228ca0eec0310be906fe0188ad4827f129c256813f19e5063e53384d114b904163fe883e81ff1ca403d896e81c700c46a78c330e523892070c3f506b1021615c871d044a0ae43af8085207103260f18158813b200c4a84073a8c212ec92f4067806226e45478cd515b900ee51b8aed0dfe1d640e6803b14fe29a40ef91ff050a019c0c38c4c80cf1bfc043809d161e2c2421c93fd0b4100ee37f87591b4900d637786f30dd611ac061843d01721ce40a54031807600c401a858d01c604141648067248900ee07180350b1a041437c874c806b01cc01880c9031e038401a87df01061c345c6803a806b019c0718035020a063c07080730062491438680ff0075063e07180310192021438b803b031e00d4767810514b24bfc520418f821a01ca033c0730bce07740df8067031d06fe0ee80730bce06fc9dd8245089e063a0eec20900e5063e071834f006a041403987e914b2038469c8031019209041d1414783ba0b9a08ecd0d1cc104361a2849e81c71bec03980310192307c07187d301c23f7c120838481c72d94039c07301c64edc1a640e380e60d3438a846f01c6403c2cc82451e21038e039808501c20d3401887150e2230141208b4c80e71c94006811d028e038c52c80730a32147428d81cd13de471455687d3006203240f08aab04561be46018a41144e175c11a810d0d420d3c2b6803500764b9c03d82750e1e225449a85b1051a4972086c22b1556175c55687d3155e043497e80350ea6086c96a803b051a281a039c11d028e153c0718a5915560034115832d0df20efc0c78035069e1f7c91994cb25d604349c78a2714820074200821b00761c3c0398f3a880304740718031295101ce5208235155a08ac55780310192078455589ad0076533c9738a07081a01cc14789f0831f1be452c822b0062032403d886b12aa10044f78c03215e289c5208dfb0bae007411a8aaf0ada4b9c0c74401806203242a78b2501c10efe2a7803101921b6c8e289ef017a0382071c6fb028e00341158031019211bc07180e10a3a0efc26291fd006a13442008a5f1b322b4a200c1470a9e038c0708031211203221dfc1470a9e038c070800d0062032438a803b077e100468a8035193e4c8a1dfc031007600340a380e301c21474115832d01921c5452f8c9f006a34545168c7501462e02071c46f0df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c043128da1069e1e5c2e283850c4a0f0c0c387bb037e00642f8834518420914315862907d21efc28e87c309261f2417f82550746020446b899106321e7a040c6290c560204301822884ab18941a785c5030e1eec0df801918420d1431586290f920bfc1e187bf0f86124c1c2825507460e142f8824507d21e5c1ac82fd06331ecc75f820884ab0da428e835911ae235447a80811776066c12a87a485fb0da42c5840b0a3a0fa4315879f0f6e264c4c882fd11ea0c640cd8ea701de20743b047c98f2e00641c287bf0a3a0f0c3e184930de60d142f8824507d21c0422280870746086c1df85f1048a105c1ac86dd0f66082411a801d1ae607cc01c8891119240f2114c35911ea08a23e1c3850a3a1c04584826f1936086c1898411088a081c9a480870f3e15345d047bf80320d141e1870108261c24584826f1936086c1898445010e4d241a6854d17423e3a3ddc3c30f2e42221eec5d7003a161c42288d7126a26441ee85af16a61ea418d8ff513f91ece2268d8120b2466485d47b1882239ba3cdcb3907451e3e12285f1037d1e2e2098d568e9314043a4477b812a086a3bcc4151aed1d9e0ef83c3010a0d323b0c62b0c521ef231cc039129618e22e2c5f50b8a086c0ef87579e520d322e2c5c5069a1d2e0ef821a8e83172c2f087408b8b1d5c3a582b9070a171426884e10ecd17163a5821b03c20f0c04282a30eae0ae40fc82090dca0e141a785c50ec233943b3c22b0ecb104c3808d828ec307843a683c28ebb0d8425f474d91f6261461445c5839a078c0f082b90c5e1b7c37283590a3a1d340ac84a711ea247c4c89137060a17143d147578e96086c1a782b90c5e082436f86e5070a0d640f081e3078602142c681cd09a214743a68159094e23d4476891f132226243cf91370d851d3615c86df0dca397413e897f091622fc6b8474b997a17d62fa83c28e9313fc02047419e9e06fa39dc3850a3a10144f347398fc61c92393c0fd04cd1a063f18726818b105406287370d023cda39bc5430a7e0152397c227046a3c9c10447258e121e343c584ff19351c5e13987bc8d2308d4104423d86b2258c4a688a50f7a4db411e88668beb078410d45f38f52339c4c8840b1152274c12d4597a33620c2246c4711f750fc62438c34868f271c40b434391ea22a475380ed27c50afe504861285771f5463b42b39b56292c2ef8a9e84af27dc3488b5483cf0d3c31383448367002c18f41b18f921d4c65182bb00c1063e2c3866711a105ce3cd85f5281104fe47a830103ce056409f414ba95a479c74040b989ae101460688f519e900d67468060806700cc05c9421043500ce05c803514ba086c00d89a5044225bc6068033024e1f5c02480c714c21d4c52a8c7114ce38d45a585bf25f6297c4e38300806702e4019854d029500ce531803314ce25bc606803514ba08840c7877104de49045a5856f14a9052e01a8a5d0442052c28f89771b6e298c019818f043606ac533896f181a38d43188771035225b458880b914a6006c4d289cd0fe627540b98824829725dc6db8221006a298c019818f14ba086c0d58a6712de303471a86310ee206a4312924112da2c4447a8c330172294c00d89a51c1215744e687f30f7a27540a5881d15fe08cc0b9ce9302ea28e20a5c75b044204c4077868d21a902e605c80350296298c38b87d70e3a0abc10d8c910e56089c10f8173273502e611080350296298c38b8a5d12de25dc6068db70172299c0c78e350c4a06bc28c81b0835f01241579285035d06c602482af0ab20f5c92b81af9c26015205cc0350296298c03cc753009100d610d80350f5e298405c8a63192228e42ed8f3500f21ca205cc035055e17b470987d9006a015e1578072806b28e410d80570172153401a87d90bbe175452b8a5f07f6165c29d9176817306bc5318d650435015e10d82b10566347c05c8e89006a06c453185650bb21c64348805714ad06c615882b3043628e42ef85d514ae297c38c85f281730ac429d8d1f043602e452b854d1472177c01a41af8a9a00d205cc3f1091a34da01ac03514a606bc4ba896d167e2c4405c846518e102e651c80b9051a049c530853728c245dc3288a5f0b0e2f8205ccb3925f6297a01aca63043602e401a8728817314dc3ec871b1c3e31c4529828d0566347c0d88a571d6e0fc41a380b88363298c66f8a610436006c110872912da00cc5888a670422374c05184d7168106be394821a8297052c52b821b0d4200542b291ef0d4208844b7803317863034533818f0ee249043ad81af022641fc9f48a58835f00cc5338a5d12de30343508221031e49043ad87711c6a06a44bb8db7134a219405a80b7143e1a3494e851900c206b44fc414b8436297438e82af0d42006c4d2822107b60fa44b7897512ee00cc60688a912b22cfc6db8a67031e158c71a83ab0ee249040d5815d035218c428c851f021e1d6c15f8e750f8a45c43de89cd00aa297c328881d016e41e40d881b302b606bc2ad80e70dc6098203cc6a10066299c4b78c0d044236c426584d7031e29643ec87010d7246a47b68123013d00ce4bb8db712de23d45e1821b04421d4c494816d059e00cc52e84cb14b2328c202851908424fc42118d69032a29840a584a700f20da4008403380661f343a986fd02da00dc0a58a6104ae190464d8b4f0c4100de6388285006d) (ReplayFast.packedGroup 6 0x8ac20281bf0b0e0e141ac820908ba09bc142821b0d520f0c785834d11ee328c45f80bc806b00840e6834f0102019c1a2862b03ce0ae4083846f006a0824651822b04420e141a783590f9a0a1c10d83c31e163a7c05e4035994602d401a4107804207342e28221069e02040df8067068a18ac31483850456154449a834f037e0d141968587080a220c4a188c111da220447b84cd0ca60d6439a84230742147c28d830900120da417584ad0c2616e408381b704a50c261ac8309119200e404b821a87431014253810b06d20c240838d0c80cf00840e6807900420734033834f0b8a020415c8221045610140df85870742086c2328c91078615342628275111607ba1d0c3a30456082410d8221046a216423283c286a31f5c25d83a100c2152c92b81db07fa00fc87f859680cf00840e68221070a0b3c15c84d1069e1f5c2e28081037e161c1ac80670a32147c28d804908ca0d441e182450746175c1d0834d08de05e42008e3f0b62207432885fd0b5a0f143e0897f04f20a345d34401870a0ae42688935181a10021d0d2850e2a1a9a033c021039a08841c282cf057213441a78081037e0d6431280670dba11941e18e39048a0e844c2897f1312353c45f8db70746175c2558e3f031e0d3464882091e7a15741e2815f103912ae2c385d702f238fc2d8818f0bf612ac340c0ed01de334a1d0c46504420e1416782b909a21002033c021039a08841c282cf05721344232806711da26242004067804207342328221070a13441a7862f094e019c254413d894e3ffc2ae40c59b0231b482c40bd84421334202851900c2042c2538ea7035a03bc50440818042073497d8021039a079c08682b88043086c0108081069e189405e83c3018a079c1a28c210572401431591b3027a1d643bc413d89960e8c115838506b2101428e82b70b96179412283e91266248448f8923123a23ec47a895917764c6408584a71dce1e9409e8a08856f1d642d0843307421e1c77a84c6818b1e5c05e83c30042178464380c5089a1a5c15b9094818b00842f0834f0b8a020405e83c3190e1c7c11580c5080610142c693b901fa150c199c4c909860e5c1bc40c58bc2321c38f822b070a031428e858d082a1bd4802862f0c5a1384482874d09c210842118251048a0c0c34d40c584560e1435188f7123a21a4397899313223e5c44188f50bfe1a042f083a304560e1467284a704120314128854d048a1b3421084230ab20cd434d8333213d1cbe38f85e11a8d1a0631284cb09c21a0415c46a3977622042fc879e86330a1435140bd810208ac1c280bd0e060c6427084cd0572401420a8738863300843cb80bd0e06092418c84150e5e17840f383f5200a1ce638486f48e5f1e5c0408319082a0924010872f03ce0fd480287091aed1cbe3cb80bd082a11343818697016e150c6fc81188d9b18941be862d062a40142d04319869e02040108797017a1134366822b070a147418c86290d8e0d1447a85e1123e3dd476a82448d9b18ac1a284938bc210668cf869686330e1428e8081017a1b74010822b069e0d6418c85e10bca0d1461082451266248448f891d11f623d45dd9319094e1e941b3889e86330e143cb8081017a11341d18021045617143668f630e5e50dc10441d78b1a360a0c5c58d1c8e1e3427f905e80430c641e183a3069e06fc01887970882020411585c5070a00840fc8f290412062c202858d03ae38ac4cb8db726da100c3918359129a0f14a0641d78456101c20481f907860e141ac85230a421ddc0eb8a05104210d45bc89931a9e2d4c48b85d71179075e115840906b20e1429084070a461ddc28c84050b1a100c79482090e460a8c20c81d7065a175c00e824116a6117c49e8317101a48bc10d872f114510660dc8d0704ca0ae413784e12271075e20284070812161c1ac81d7122e24d44a084191a05075e203840906b2002c45e418b8b0e279c44189030a32147429185211286264c49a858d082a10d45028e3f0372175c309836116c612fc265873480430e8c1a781bf0b0e00c4040822b0b8a0e141a6817905f20a6c14c80210df210ac20484070a4200a2010c34d0b8a0be414c829b074606fc0bc808104560d3c1c283590bae17442a6818b200a00847f3418b837e0e8c2eb85d1068a15341a685c505f20a6414d8179010208ac1a7838506b2189410d87390572008627084930042025c13e9380804318b431783c50b7e206440e881311122e7401081d7132621b40c547398e761ce2249c09509c24e0413e83c5103a352c5fd8b9c85f30e8c0df834d02f200c42a68d5e845325341e2408181020ae40f3822907860be418cc7970882020a17ec29316850be62f083c30f2e020c381844d2746467c9dc422981020ae40f382290eea178412ad08b0e3e321c48285e1277203dc020422981020ae40f385c5070a0d3c01882290f2e11040df82b90c5a18bc31283a304aa38e412242558b1a104c2c382b90e02175c17e8b3f10fe2cfc4ca879f0a462e7421a89351282161c124825500de0be430942fd8b0e2f846c1834c84ab161c1248359126a2cfc6068941132a1e7c21a8b9d0a4601bc68188e90072397c10d406f837201ba114c1bf0b0e1e5c22082b9070a0d64312851d2986264c4c889971a9e36dc1808973081a0e8c71c82450bae2f841a687f11e520f1479e82088103)) (q (ReplayFast.packedGroup 6 0x8ac202808104920d34010834f06b218940f3862f09ae02f40e6844d0746024c1e2884f036e03840b7816919f206fc0bc813f126a2d4c48b85d7062e09141fd934d06a903861a7834d006a0204124822b080a079c31784d7017a073422683a301260d641e2884f036e008431280e105ea2f0c083820919f21da469d8400820f08ac1ac810713da091217ac0210a9e024c1a7862d06b218bc3f9885d03ce0d3401a8081049208ac20284d7017a073422683a3078a213c0db862501c233e409881650ed2211417a82451a7610041048f530435100615387ed170a11dc2f383f90afe43d428843398532207217ac02103ce0d3c1a680350102092411584050c5e135c05e81cd089a0e8c0498359078a213c0db862501c233e408393430411041e3f68cf901760bd43c4810685eb0a9c845825b848e0b8a070c34f069a092420284d7039a11341d181b70fda0d640df80e102f204fc84589350e5a2d4c2eb824513fe1a7c2398d3e836f0d642f08741037e04fc49a4093817a073407681e700420e8c01a822b09ae0d3c3178405069a189408181b7037e161c020809301c2172c3a586f881c30fe41a781bf0fda0e8c0e683590db21b3c0ed920100aa0f4c1e893fb06aa09142eb8f4f126a2e145e189ed0411024e1fc87ed074608ac0ae816902e20824012822f0126094c2f7830f13fe1b6407081db07a2015212cc3fb1bb1094e104822b1b2a09120dbc103008200840f38625006a08ac26b8405069a041c7f3854d03be09f404b8bc6820f178467c81690fda374469d93fa81db079c01087ed069e0d6431286510062178467c86cf02620fe4233804102060f1205ec1e7010200843ea80c6810300d4115834d00420d3c1ac8625078611ec0db80ed0572020411080bd09ae10140df846f0b0e1544460893511da041c1158221080a0e8c0bc86f90b72172c2eb8317048a0fec1aa82ff0e69041e33386690bf61a048334081869e03b415c862d0c5e11ec1e1803504560d341ac81cd089a0a4c04084d704a6264c0838279160a25ec61383c50cda149c40e4081889a073407682b9036e11ec1e18035069a00841a786250102096c2f08cf905ea162c2fc86010bc20a4c582822b06b218944c9899111f622a403d826104b23f9c084876b0b420f1417f87f100ee109a17ac13106b21b9c44188af13260ce4149826104b2042417a83c48673220c4c985fd1609096e04083c3069a0734149834f08f64ccc0df4081839a03b415c8021036e1fb41e18035069a0d3c31284030a5a0ce437586ef080202040df803108fe10c44ff926d04b511fe31285a10b964a941d14431869a487412dc52d07860734149822b008213cc12d84c081031fb42f08dd1010233e40b493fb0629100601a822b01da0ae41a7835908610ce60108035045614b420183c3069a073407682b9036e11ec1a783590c4a0ce4374871f037e00c41d084bf08020104218c103045110061fc8395170a168410485cb074608bc17e43398a5a100c19c83fd89860e8627984f700810ce629684030fda0d3419c803f02de13dc2bf84bf08ee13bc9ea433987860a4c12dc25b04350c263a083a284b70f0c073841d239e118c4558477111e0ce410441a380f21132076c769004206dc3f686a108f60f0c01a822b069a0d3c1ac8625200a514c39281cd089a0a4c12d83a1041205c40d1830901d9068e31281a90346257c12c83831152146466c43a187860d340109453039a0a4c2268625036e1fb43b490050e4a1a8423d803504560d3c1ac83a101da06a40d182591156086c4478c7a87431894010830986fa0bae4af8d6c84b7514c0e686510062178466140ed880a18e426c80ed04a622ac48382610c0612b20dbc3c3069a00840f382b928a607341498c21006a08ac4948709080a11343f2834f068a18a4315847b06b2086c12d888b0a9a06da12dc8dd21e2162c3008cb0836f0a4c314862b0c4a219c3b081b704de1e4426582531156250c4c987a90a4e149440e819904c21294309858b13a5094e2028f97110618042ff89d3086106de0f8808f020e3e5c3f841079156264c12d825901de03b42fe81990f7a1ea4292881c8103170c6bb40358e020084312803503ce0ae4033c50512521f946b6879105121bcc189843d088a120c04f403580ce00d401087010102082428187b081031c0405d84112345019e2358020806b0084235831300421fb401a862500ce02040e681070d2a188c02a85990d0a1b42083c7ed03b6140c020853b02de15fa040c081048a16643cb81bf0fda0d341a783a30bae05e47a7893d101a041c3688dff038e0b941708171048d041e0e5854d031902062f0850319f205a43f68d3b0afd019e1a780210626011415c8035069a189484583c3043601ec4c880670b0e17e40df80bd160a0732033c62500ce073429b80bd203202046f540bd8bc2310a040c32b0d06315a033c313008a0ae410d908b078601ec4c88935113209141a6897b0a32104403380a308c6118438f8317037e37841d14067869a15347714035804211fc31281730622079c15c85050fca2cda010c021039a019c0f382b9059e0d3c0408067068a18a431581e7200a0ae401081cd044217141c2822b099a00d412280bd037e0d142e78221045610141a7858708ba0a1410d8c9108de131457c88f706361a6c21140bd8442) (q (ReplayFast.packedGroup 6 0x172c3a889350fca1c942f18405045d03862d0830f05d5031601a8723018a2e0c312803500ca079c80280c5004211cc1d182b90b220734610834f0e460d143158359037e11042c387e512521c942f186f3165a10141e1845f0412146402581ad0436078412d8ce710fe09cc1258297128a0afa062c0bd00ca008401a81e7057240143128965074609143f28d450bc608241e1801d018a317c0519345044e086c04a81e11f2903161d18245003a1c94202872303ba168411282ff01460314113877b1b210316391821c817b466c01a40938a5a14d429c85370e461c040b98f6d018a1bd415a849480cb0084049822b0a06008407081690fda024c1158065221e00d431280bd0e4611ac6ea857b01f30fcc19540e1812608ac03280210fda11ac2bf409380ca00843f680350c4a03840838791057204b42c083f907e6086c8cd82e505c6076c113823f008201541048093078602dc42c80f902b504b607086250042041c032803502d2024c1e180bd043605c4104815d0fda1e4415c807b108a0e8c7a9812d0489041e010895f004200d43128157020e178467c919b2129055e070806500421fb401a8625043e0d5414581930db237fc2bc8156832709140df81cb074625941d085d71a8a064c104428b888207342e589651a8a082414581cb0742064e10d83a3048a007415c8095046a41fc47e899d03250a2e1d1824512ca3514104801d082e172c39181bf09961fb41a7821b012a08d414583c305460b940ae857704a6034420192a910910a2e1d18235012a091400e82b900f609d44228caf0fa20aea10fc065004200d4312812d8bde1fb41fd86d903b6205401289ff06aa11cc7e940e180ca00843f680350c4a038409683fb0bde11cc36c82d90b0504b60968b9f0996010427989651a8a082415c872304de087c14582270436025439e907e8517101416182a305150b0e1d1824512ca3514104801d0fda086c1738095046a057478b421f85a6405c14540e1806a0c2420c830900421fb401a862506aa038415582c31bfd038618480350e4600843f6862501c21b3c36883f303b60b4c86e805481c31894010803504360e8c1aa81cd006211040df83090e4609bc3f69201043e076c20d86d918d2038410483fb1ada0f0c04a8235048a0ae40f081f10bae01ec44582bb1322237424f91be843f019401a80210c4a01547b18093043d0d563f685ed055e384c039430984de019401087ed006a172c2f085ef074625941228d450412024c00e83c30436078404a8235166a224c6228f53019a057409a858105761b045d7844085770e8c0f08b3511222cfc1a781bf0b0e091412d8409080e063c71f8028843f0f0c104834f037e161c1d1872304de1fb438a83f3088245742c082c505aa0b6410f91d7083a0f3426084050436096e04a82350e1d08be1e18eb90435041e01083f30fda189433f85e10d9d019601080350c4a019407bc9290dde1fb402582ab03b603dc6b68791044a114410e82d5102103de2b5877f05c903b637e864905d5019601087ed006a03dc02d82ab00e600d415c80650b9617bc2f081bf074603dc39180210a5a11040e682450556076c20d8209003a146410d823501da132c281822b012a10142119189120103b610d80ed04120d3c2c3862d0c5e00841ac8093078609d403d81e110b224d42f9822b031e1c0444f8f6d0206027a07bc04b0041019601087ed006a0d3c31280f7037e041c8cd822f0ca2199403281cd03b60aea117c0350c4a00843f6810723360d3c15c80f7037e161c316862f0a320d6429c805503b6106c36c86d104120fec2b385710d0a091410d80931b720b940e6844107860e8c113826f00f6175c49a8991238e1d440c787a906360a5c44f852d0eee0244206870e820f0fcc1e986ce81ef33e4390902b100d024e01080350546024c2c680f704c9024e01a8021012603de39180e1a1160fe415187ed202e089416a881108a2160205ec5e119f1024e010803505461fb404982e502de05a408082628127008401a809303b60a8c05e80f700a902f61f9804b22b9024e15187ed00820fe4131810102a6470a040c01d045e064201ac02101260e841a6821b012608840e680210102163449482b901da0d3c31781e7049200d411583590c4a0384146810706aa082463d8891167e2514200825b02de0c2467c81bf0b0e1aa4201852d098612fc05e898b122e0c5c23484610dd211cc90e92c484b710043f6825b00aa076c12382e68803163407e8533082a130a1aac7ed02e2096c1aa80550a6608442c083f921150d560b887ed03b642d417ac4771021096e1f9852f0b0108462c68726820f024c11081cd069a038414d8299051a086c01080810b1a24a415c81e70fda0d3c1ac826f04fa0f1440e83a9020e05c439681b78e4e0152083c7ed020e01540b4825a820f076c12382e081c3189401080810126163449482b903ce15341a6821b03be08840e680ed069e18bc22680350456041c3d089931ab6353c10880a301c24e7410440e1844207341a6834f02e20e8c17c874119f203f429980e0827f162c34d41078b1a08840e6824906b22244445894517762c443d4820f0422146405180bd1102161c0df85e119f203f40b480e1854e056a05ec4030dc2102420384bf06c2184c3038ea28127020404982b90eb224a40104093806a) (ReplayFast.packedGroup 6 0x1842254c22d1dde2084252d2670ff112463ac8b0f0f0a099e07d8266891b1044243c71b1b39120e5448a8b147a470453543f78622121c1fb447b8c82354a0c3c1870c821bfc23d447f8112029c065447ba0da09bc82f8313088a021c8ab445986b200841a78653029111462698f9a888f1bfc21e850d1e8500361b9800d0833106407e8ca0885f1d5428543f1882200b21e4d4ab06ed069e4048aff1cb2069a1cfc00d085e130a1ccc51d24d50d0e60980210dfe006c3128da125310bf62d085cb17290b7628f8824847b17dc01083590d1d054e11584050bee00841ac887f1106339c4a28907052e18340a484d90d65001e0df815312be001c80885f4800f091400382090fc219943858587125240443238709078635b43c883f9043609bc1d185d7046a0bf41a680f705ba11ac115840504b5054e32380ec800f1f8400381710a120bd2070c5f7088e054c0df8345047a05c41a1847701c10d0e3f28509141e09142e783d7167a0a1410d83c303c205c4385822b0bee00842c384770afe14642968551080a25544c88ce70d6219dc14681cb270a0d3211ec769070a0d0c28e900504790d0e1c281bf0e1617dc2238153045600841ac879f132223d44a0938d0dfa08f420284cd0d6612a41e180e70eb20a14135423d882a086c38484ff068a06fc2fb8021044207341a189911282260c1b0800d01ce12fc28c8447271a265c6db8993111e0e1422081530456161c1be823d078619348d9423d91520d640cb8eb9037608f44a687171c1d0d0e1108345039a110427f87091a4e146420a84bf073246cc150c0830785054e2fb8021037e1bfc286839f070a0d0c1a28653054208842098153039a11044aa895312822eec4c18d2706c2143a150c1bf073e0e141a183450a1a1bfc2fb80210b0e11440e6844107922644150824507e2116410d42a18b9e0a8222cc4031d72240c1e181df1a0e0a8c1a644518a1a05b21e4c385298607320a9c345070a104c1f8912d048900fe384803f0c8a054a1a1c3cf06b60f241a7806518261d641e19435039a0d6428687e3007e30943c8826f0e120d3400c81bf00620d0a1e4c3c9079e14343f1803f184a1e44609875914aa1bfc379826f18e2153438343c9a86a164c1cfc50d09061f940b880e1073e0f221cac01b0dfe2fa4209870909f6114464d87a30a3212fc2618395087a1234222445197d21c24209801b0dfe11446bb92ac88a313ec864443189f61bfc8d982a509f61c2420987370986109e07d8b0e87970dd425f411b87e61d8c31f8e8502360a0c1e58ef50b0110763b1875f069e2d4c0e6441b83420dcc310441981f618fa200c6511aa630821dac3b5033220aa1a1c2930b0e147433b8991115225041a18e0f01de05221ffc07b1a350f5647d888325ae109a0a9c25306e6003425f8153292d0ede28e8405099a24cc490891f123a23ec47a8bbb0842129c693879f05d60c1c18183b71d3106de6a990d90d1224140db43d387d2196c2e7895712ba23ec6a783d31b6e401c04b89330ac6148c1d3885f02c50a0627184df0502200445843d39a9e23ec32d85cf200e108c37094bb0a4605ea1e6c4df0a5610a21e4c4831c622cda1e3c75f22390e9e0bd85890ff105ee2d885af02f627c21cec47705690e6e224879f049e1e82193c375223d0c560288528861327042db4167a1b2354c344890500aa059c05980fd02b50bce331849085d7112472b84910f3d0b0e2248e570f3e198440442538d12094a15fd1310eda163420a852d0996494c25f857d065245fa0fdc97512da2cfc5dd91c703f61e8215dc1a10c320dcc02042b580963262046c359103a00a404687bc851703ec9a542899f1e1e7c1e483c284af20242af425386ea1862125c34d07b625b45dd801b18f225dc6db896f181a0fa44d3822f1cbe335c5ad85230cc6187c438422f869a269c1d5856126d500b6380802c843f0a0c33741f792da2eec28e84d105e506ce1b984be832711dc62541578512385a083c65b0b9a2cac91891d3080e10241dc81b281c31f944af8584818b17442e683a2817b2b4c3138ad680b32b6c02c8a8a80cf29f40428a90806b1cfc57340218c4a008403281e70572401401a8067045500d61a78021006a01940f382b9200a02f406285350e460384239845f0de624a2070c3a3069e008401a806503ce0ae480280bd018a14d420b8625048a041c4af815705fe48740c9821b01c2028c05a8209003a07dc04a8d9081c314d448480e083ef08d410d41938806101438484be82af09141d186250b42077448480a3016a082400e821b046a02540668f95108a078410083c320e207da083c28d074601941a28245004202f429a8035069e079c15c9005018a105c31280e104ae439c0e683cd078e041c05180b50412007410d8235012a0334422884317862eec096815705fe364436e906a82af0e9c6b6412d89963fb427a4107929224a2070c1dd0b42487418a8cbf073634841ea40c5868a0c5c19483d1064606fc1ff82450b9e0734062828d245d03161a28245037e173c0e6875112762db431283a303ba3d8c1ce8208817b01940f39005057200d40108625017a0314070832b0e460e8c112821d1e62116422d845316921c242028209044e105c3f28ecb0436057416a80950f22132c12940e18b220d3c0708327037e161c2208317039a)))) (q (q (ReplayFast.packedGroup 6 0xe4c28e85db02a906ee744872b12ee3114907896d16222eec4ba895912de2f0c00d8a73158e28ac4be8a451552167c0ef904b08924aac8b08eef037503c601f80ab0036020c744872b12de080407887490dfa43240f4826f12f103c6320803f0156006c0418e890e5625b45dd86fd01e214742178c9481e302ac5158a5d15522a1c04a84050ace46ca01fc03f1d1202ac00d841105d649541d9870909f61ae4159872b12ea25b44ac8b3f17760d0c3078d270a320f2c89191c901e10ece175803f1d1202ac16392550036140412f8a73148a1d0c56286e1125d0bae25580ab1d1217c43958977188a25b45888bbb12ea25642a582b30e3e104401f86fd003614048b0814d0a3a4484227414d85663a2400d8a73158e28ac4be8a451532077c64284492556007440788250fe602446288b7a807f19043aa803f175605341d98d75079213ea01fce89089610445d285cb082e02ac00d85e50e56020c2a5897512da25dc6448bbb1b6e0e5414682eb09f6432401f8c9a85d73a2400d83990a3a194450d8a6b144628f454082eb003a0fa477e88c51cc1112e32086fd0156006c52e80bf1b422a1a213c54d0e5625bc1008a73145629749ce8aa887970a1438486fd0986109c836434386862c521c9c54d0e5625b45dd896f040214746f2820d274d041e32d810719290d9e142839285e3148c50242918eb242f2130c261147109c600d80f283ff105439b81fe81e725b45dd896f0a3a133472b82eb183a03ca130cff7125e297a121c6ff09f607a2106c54d0036349c53b8a2f17aa29820ffc3cb098603f402a4119a8ce146408c41fb882a12fc2618ea124a107a6142828b27e5079653c8ac9151a0a4c1ca4193847e1c420bfcf35016103c67c78a5281571f9400d812312523c0c2f18709015603c455a8ae715c22a4c56c84050b9a161c53490f112da123c39440f19e0602ac49487090dde1bcc3f285e30246006c92a80f103f204ec29594a9253217342c391d31232101459592310a321494293896f12ea25b47cc8317233a2f0c4ac8b3f1776117c5c48e3f255a11cc50280bf041904ee5578adb15a62a345318a4b080a0784247921881e33c0c05589290e121bbc37987e50bc6048c078925519d204ec0c9896d02fe165a0c9c9190e5648b453a417f8276101400d896f12ea25b45e18b3f17762e2441381ff1f1e14642ed8a75089607a418b8e73048504ee53c8adb15a631fc52540f1a4aa006c557856d155a2aaca268a6f187e07ec48c40ab92521c243f285e30246153c0bf89bd156a2a4c2028a69015631cc1788a51056625945528dcb1a8a25bc4bb8a370402311404a8ce1003a33ec7a980cd09aa03be09a88df1dc102ae3f285e302fe342c53489290e12048c55a840515263c0c5708ae7137a1bcc00d8a7f04a2153455285d920261ca42c5896f12ea25b45e18201115223d44a08c89162214ec5288f87027603c407782910abe341426a80ab165104ee5528ae7137a0d9c1ef89bf0a320ee419f801d146e05c40c940f1827606ec0788199051e09820ddc821104a1fe43f984d5200d04ee3f887610fea1fe40f28a0d104227541388555033209840ac813a82ff24a438487e50bc63c0c091801b02fe07e46398965056635140dd91ef253249144b7897512da19545e18959133a2eec5ad879f17120514292820d017e2a045028a3d1446446c0de86bc841b195451c8a5514ae287c79a92ab070e138a0ddc9651a8a0acc2a789b7155e2a345318a9f091e292c51884050e520254670801d12de25dc26a84d90402311446f8f931ea505fe2d189290e121bbc37987e50bc63c0c091801b04a212bc6b0854d037617a4395896f12da08045dd8b110b32113c292852709523fbc410820d02fe29dc77784a48953358400d82010a9a2a2c2548a6a837715346b08a79151a0acc5578405153e2b6c00d8729202625bc4ba896d11ea32245dd8b110376292a257cf030fca178c531854d14c2294c52a8b170e5507fe5248f8f147506ee14981ff1dc6028c32b817503ca153c0dd87a90ca2181487384af062e03bc07889e5106906ee2a785190a4e11a4231831708ee2794518417f837605fc32b4599955a513483541238fca1bfc5df89290de611ac091866e8257145423589250255165e6668a76808724a437980428b272aac7d78aac8afb1fd42be45918fea16162be85318a3e14c42ae457d9076209405685548af325cc3fc42dd8a360b722bbcaab14822abc8e29353125d157e256860904c10bb6266851d080a25bc4b689770d7e2f0c47a8bbb139636dc2af8421094e515c64e82ed197515c64b7904512d915ae1b9911e8acf132c5ec455f89be5102079c405178603ca101c737016611a2079c8f5084603cc085411992de25b45dd8b111dc601fc05180bb0231041e291852116b6041c10181bd03c228122a5c5e913491406530905d14b9062e37e8e470316140458741e98cca25bc4ba896d06022cfc5dd81e91c7e1d444f8829705a114ee20284d923f114d626a869a8a5f03f429984c28a572a2405f8a5e8a1f0c3c1bb86208a1b10546c1450b810e322a248d06b051a1242284c145068113fe20a852d08bd01ae386806a89eb105458144f38bee0c0c42b44ef81f60102035c06b0d69027604e867289c71014292889f09b24c92255c6fd0e121de209dc07d0276) (ReplayFast.packedGroup 6 0x3c2c55a841114a211d48a7875916922b6201fc6fd002602ac3aa864108ea03cc8d9803f1e2a0e5ca5584c7120a43d201fc43f0a9a004c53f8a69015628dc67b896f04024e7455a84750822061a009c07f020e01fc055801b0026264c6198cbd01061ffc52a401380fe00fc3848013003601b465e80d91a4e06ec94c852b0c82044206cc51901b106ee32d8f650f49044611f825323364d1206cc41516dd01b606c807f03f201b401f80130156006c0418cbd05662a0451e91ef07d225d44ac8f3f02222a2c693906b18320bc206cc07f015632f4078407f807e004c05d854d01b21cac4b7896d04022eec588807f0e9206ea03fca7900fe2a320ddca6314f2077c2a686fd050a46cc587816b01f62cec09740d98a9a0b1c06c80ab0036020c0dd81d904a233a20ecc03f0e920a1400d81bb0a9a00fc00986fd23662c3c0ec816b01f629dc5308a49025e077c7af90a281b307a403680ab0036020c0dd854d002602ec159854b0e5625d44b68959177603649228c71253228f45358a8114aa306472b82cb0caa41ac95583e9104a243408740d9807e1d2406c410f92ee36dc4b68bbb12ea25644b782011e7e158c244880903be025c08781f081b30a142a6806d01561cac4b68bbb12ea25644b782010a960acc0f4801b010606ec01f80130dfa1da48d98625161e0764081816b01f629dc5308a49155a2a747a28b15025e077c79f80d90cc2021c0e981f10502229c2918d6883d306ec2a6803f0dfa02ac00d8ac7148a03c4851896d177607643a491b283b312440c541bb8a9a00fc00980bb01e606ec5468a790e8e1caa0ddc03f01e631c42a680ab0036020c51e8a55214625bc1008e290e924322088cb750cfa077434585bd0b7645ec20a820281e71bf43a481e881e3006c52e80bf150d01b601f801309f6104c23886f0807f02ac00d803f00da2b245318aaf080a133452590631de21d64142857080db004c055801b010603c40798243050a01b2079c0f1007e02ac00d80830a9a044428e801b0e5625b45dd8d2714ee03cc55641118a9a03c401f80ab0036004c05d8a7313622b1c4be8a5d155229142cf81df21464584935896f12da149c1008eef1622499c2be40f181e206ec28e811102c2474c00d83670a5506ee055801b01060d9c54340f1807e02ac00d80830a9a03c408881610a3a1cac8e98a7504e22aaa0b0c6410eaa1bf45ba8dfd0d12143a088c2b316ea19446f240f18a9a190401f80ab0036020c37e8a7314ba29142cf8a8703be0b2c8519161236625bc4ba896d056e2cfc5dd8b11209e20844018b7901e20cb42f28ac51df63ccc16b40f183be02ac55484050036240c4d88a991786080420281df0c821bf48d99267099615e42798420807f004c01f8a6320c60f3c0558ac9091e03c4009851d0dfa04442f883f7062224b48db411181562b24078851d056646dc3ac91d4807f02ac00981610376044401f848f01623bfc5304111803625f452e859f0222123ca5741bb8026058400d87550c822e942e5861b0ca20af408841618a9a05840dd803f802602ec37e803f0be20fdc1889255125a0e6201fc51d056600fc1cc41bb8156006c52e859f017e4454543841112ea2cfc148860e82c310fc0094111a0e61e7a01fc6630cc24ecc2ec82ad0b6610dc09b81111011004e009803f020f32f48314013815606ec01f801b0026020c1198161065a32f494c8a55150e1954255810682c302ac0dd817f0e5625dc622920f12da2eec4ba8c8912b2006c0418013007e0acc65e9299248a29545438a23147a2a0432a8d2718323d4c1f4852302c2076435a42338156006c04180130466090e00d9299150e3bfc51e4233997a00fa106c2391801041e00d8a8b13522a0c54486590b9a161c4ba896d167e2eec08391c6802702ac0dd803f003619041b3817f010649143958a55150e288c51e809512de25d44bb85db178608044ac8c4500260cb4106852b0cb60f3411990c9099610a48038ce105de0042119c6fd04de326c18782fc841b190437e8dfd05fe47ac2b44013947a176c52a8095135217dc3b48b75150219447a983e900260f340b08c2a83cb28ac52e8e67155106ee01f81bb0e121d920ddc1bb0156006c0f2802502fe08342f8831104be10442368993088e30cc586420d82fe079428e81bb007e07e4055801b0e5625b45dd83951a4e30642809457153a02fc50290910559079601f86fd0156006c52e8411017e3d5c54341bb8c8206ec20d84fb1b6906ee3aa86410c3619445d285cb02fe0e6422541558e5625bc100939d155d00fe0aa803f14f228c4119872b12de0804557939d14c5055601f80ab159228c437e8a6319ee25b45dd81e5072a1d64142828d02aa13ec3c98267161d05563ac8a3114c633dc4b68bbb14f208cc078801b23aa097a078cba50b96418c121847b0ca20e6201fc1bb015600fc744872b12de08044b68bbb0036020c078820d0a42148c28c8155082a0bac92a8ce90796132c1a1839314a6297c530858704c10e4e744872b12ee31149078975167e25bc1008bc30036401c1c98fcb14ea29dc51d84070b9a1ddc8e34393a73a28bc9b38a2c868715dc537420d8036349c1068aac85d7055425541bb815600fc213415581e202ac01f8e890e5625b45dd896f1786006c2808155155214ec0dd41559d121cac4b68bbb0036)) (q (ReplayFast.packedGroup 6 0x1c2478186fd00ee292451c8a41143a101404a801881db257c008407780221f942f180f718e2153432380ed12521c2478194530f2209bc088807701e62ab4570847914ee2b440f88bef046103ce0798405243228b454d81898bbe00ea088c0110c8e35b41fc87e50f22178493086d900960b641c140198e1e23fc2c3801881ef00444af80110c8e24a437787e50f2203dc1c182d5058a0872079cab514de31fc55540ab920a01540b482e280e308fc0f6403b83c2465a00ccbe3148d004600882cf002201c400c81d50075006603881cd00220e141d180f3069a00841a78019068a30840558d270512147427d40ab932626546a78959229e3c243c740198dfe0e8c08880ab00320f0c28e81bf1f161b542eb8244802301c40088189032a0d3a0c4c071045600441108405043603cc1a681df074601e41a2899f021a06fa0b0c28508ca1172008c01103aa002a008c07100220a820a9c153069d00460798071069a086c0e6834f02220d140ef83a30a9a00440df8161133d00460798071069a0e1410d822b039a0d3c0888345002212aa0b0c22b080e10241a681df07460d3c0888345059600840df82f9018a045c14d80288023077c26684050a3a0edc6938993132223ec7cb88f5200e1084363801082231bf43f18647063101de5348a6114a628e452a8c7f14bd01c6079801303aa1f8c37e8647063201dc167801902223e2c63880ab0a9a40fc0b089bd14fe29442d5807115262b64552813b8e5248644ba896d081a102c59f8b110fea063c4ea8b38822329145398ac7150e2b3c63f8ac480ef004c3f186fd0c8e0c6409d801300f201da083ca8b147a4864544407780ee062c00981d50fc61bf4323831901e631c4055854d0312374417f8a51156a2b84549811112de372c1288aa480ef062c00987e30dfa191c18c80ab03aa03cc2a6851d2392041c2a580771505062e00981d50fc61bf4323831901e631c4055854d148a29745548ac7150e101490c8ac50bc2374417f84330dde04444b78dcb171e2a62088c40517860804777842508423e1c29a40778a3a1cac4b68bbb0f3e19aca2b896f11ea1334202859d0216129c35f807706d22df2079c1110fc61bf4323831901e60f0c10d8385074607541a780ab03621c8c0e6818b182600640df80311f1609140c9820906b214741ee82350b0e066c2068eb88337161c28e835907ba08044a08cfb0479062e079838502221bf405581b1039a147410d87e30c8e0c641e181e103aa0d3c2498153837e00c42c38152827700cc81f40f382221f8c37e8647063206c481f80f3022206c43f186fd0c8e0c640ea80ab091e062c60980191f1605844de8ae114a22a4c6858ad9154a01c490c872912de25d410088f5167e3e1c71f818f02b233ec09d4159881610343fa882d02b20b740cd41b58b0e0564305418b836207543f186fd0c8e0c640558493031103ce0798a5c8313123c0b08ae114a2342c55a8ad9030f101490c4161a39228f416d8a890baa3792079c72302221bf405587e302c20d6c0c48b750f2a124c07983a50cf2132c97781e482c304443f186fd0c8e0c648558a8703622b3c52289b1091e02ac563816100323fa45628f8b153205ae2c385d524321ca4206840b12ea25b459f8bbb0b5e38fc0c787f513e2228416841618fc61bf432383192156291424780ab155210142499219158904ee0c98a36825f50cc48341118dfa004c10d811104421d4c3e682cf02da117411584cb19360a142028b4f07863c540f0834f021a32440df832f041104460098cbd077d041e53b9467151502ae38487e3015503ce31e87550cf618841e091f4800f001c1a740ab8e4a30943a48cb280ff2414172403f880a1334762400b8026002c1b383bf088200fc5ba868900db466c7b1403f8dfa002c1b38013070a00fc1df844104561d540e6820900da1054103406d8026086c1a2851d099a05847858c2f048900fe37e8723298d002e32086fd00260e8c0e6838504360d141ac844d0a9a0d340ef803f04560efc07991b30a3a0edc20284cd056e09142e58161037e196c0bc879f0df2264c4c885891ab6353c47a914b0b6e042c73b807d001500fe009844d00770efc3208bb4806f082447b8f0a8027004c019848f007605b437e82cf0f9a1d4c1108237007e292c5698aaf15b6101409d9219050e00da01fc0130ea61c6c37e803f1946152422b85a6807f004c3a987cd046e00cc247803b02da132c37e9453059e0884036807f06861674202800f0e5625bc4b68977162236dc11081ab046e00fa03fca73148a2b145548ac7080a267a036c7cd0ea631c401bc2a9006d00fe5e1801b1206164c7858421200e1a942c881b514ed00ee08680138076004c0558cbd08e900ee37e801314d202ac5738a7f0a9a01b401d870914a211d4851828512de08046458087007e1d243c9403f83160a14587878302d603ec097403b80da02ec009803f15c229a453f854d01562b9c3b4807f007611d203fc1df159e26f400d8ab50b3a1334395808f12de25b44bb8eef162236dc3fa81ab0b0901b6009803f15c229fc53480ab159e2b9c51b8cf712de25d41008b3f00da294423a914f15b2094455283e901360bfc03f80d9a73a2ad203fc2850dfa13ec209843120761112036c0ab00262b3c5348a3719ee25d459f896f178600fc5708a7f15ce) (q (ReplayFast.packedGroup 6 0x360c1638ac5074a29cc5228efb0e52077c618897512da49244ce8b3f17760a6414d8e9b13b20632163c2c70a3a4d52040c5ef0d55005e35089a915122a1c51e85d50e5225bc4ba896d12ee30344ce8b3f177636dc72f8911173a2a2c31d8e391502005c53581791cae082c61888250fe627641f184e501020ef200bca890baa1ca44ba8b3f12da2eec4888a8b08221c0439181f90e5225b45dd8975133a088c197896d177613442448016865f068437a431981f6163427e839e861f511c3de42ff886a38ac2848b5280af1f54237841108d627cc02b42fd92fe1dca17cc26304ca3eec3758f6c854b0be434582a514350be63b1876d1c6a0bde26581fe85eb119c40e82990f41024e72b86c30f3e1e842908338800f001c04942f1800e0d4205ec00701790bbe003849485d7001c28842e5800e0eb216cc0070f010b5600384b48307001c0c140d3800e034a168c00725810b3e003869c8593001c78242c5800e10ea15ec00709150ae600391b8856f001c6c942ad800e0d4a155c00727d90a4600392be8513001c96c4287800e47ea142c00724510a06003929484e7001c92d4271800e0fd2134c00712d5099e00389ba84bf001c56f425b800e0b22129c00714f9090e00382b88483001c533423d800e28d211bc007156508ce0038ae4843b001c56b4219800e2b32101c00715d907a60038aa283b3001c28b41d5800e293a0ddc0071521066e715842b13223a8c95e400d882206840068419120a14fc0cd409184ea078427380912701068e3b181a303630dcc98041a3882613c40d084be82fb38f4935851312de12644c740f989e21fb4235817d0a5a15ec88780f8801b1d8c006841904d100362c684f90019066e1ba84c8832b1cdc2644067800e07840334193a3ae0fe49d6418b84020c04729834682fb11ac278852d09fe24c488786ef0e4607ea086c7ed19421b3c36883f3021905b656c801b21ca29fc5e881df02f22ce45f0814103de063481a866713b1044e0ef8c8b022607ba0b0c00712de25b448190f100cf077c0334157800e3cfc4dd8f2914fa077c82790eb1916209408987f313d2359a08ac58d0229052631884db0a2504b65888bbb05262f9c3d141238342044408ac253275104462c6852e801705bc005410d83b60152083d07905ad03de5ad81450036014488d81bd0d6a156c2db82f709ae14a2035c051223601aa079ca2b1e522a1a076c1e103be1d5c1e140e183c21d9a04bc27d09d6025c9c040a584fa304408a8b7a80ff13a41838c5280f308e48f7896f04022f0c6078d3319c215a4918830303c6011c3f8881704f613b44c0404584de02aa00cc01b003247ba01bc01b0e56152c00cca1712dd004e296841508c5004629684f480170a0c03f4007800e006c008834507460d6436d821b0dfa004c20b82cf088211340e687b30be2048c2088209048a0e140058f57046a17741f4801d00420d3c61083c30d5a30f44ab8955111e250467d8f5d0c1605f41c08d0c80271bf4003801b04360d6436e86db0456004c220846f04421d4c3e6816d28a60584157823706ae132c1c283c31b7600841a78c910ca2272401b4013800e006c1158011068a0e8c086844d039a004c0218385001600841a78019048a3c244ae8db7095613348b3404398e6463a009c007003608ac10d8209012a0e8c11a8011068a11340e68013070a002c010834f0032090412285dd07d23c2400e895711f615d425b8f0b019a0cfc20a80a3216d00668d380068027001c00d81cd089a08ac10d8209012a0e8c11a801106b21b7c36e86db0fca31cc4948f030bc61c24010834f18420f0c00c8013099604b45e388f704e62d5c4e4852702910066003801b0746091400e87090436025411a83590dbe1b7436d826f166a2f1c44884d91f2a251411e80a50291004e49486f3000e113463987e500221c0c3c88b0f02de1b4c0798ef88023001c00884930345004600380790881001e00880070026011409140138022001c021850512521bcc37e8c8e800f00444af801112521c2400380130456101410d87e50bc60f0c0f08f03069e0e8c1a280e10a9a0d344cf81bf01da0064587825108ee1b4a00cc01102e2004c781834f07460d1449487e50bc60f0c0f0870904561014070834d133e06fca2981cd05263084379879104de006423b8c4b0a320d243d440ed800e004c10d80e1068a004412380ed161e05bc08840e18022004c7819453039a0d3c07b8171047e04446b6810701c1044600889290fca1df477c410780221f943c88019231d03de00889290e12004c11584050fca178c1e181e128a60734781834f068a03b4587810301ee06fc0a985870a4e220c4a1845881ef0044009834501da2c3c0b787e512521df477c86ef0de631cc36980f381e60b94804822508a61722079c2ab04324664025846881db08ac1048095074608d400889290e1210143f285e307860784781834f00420d642a787911ada09bc1be8b3504b6224c4478587179e31140df8019048a0074657853b019a04d40b2885d0fe6074c0cb8828803317940ab400780223c0ca298019039a001c4af8110803303b400c4077997e374200cc011003205c432382f51ad9006600887e50bc603dc638854d12521c2478180ed022200645418405020d006600887e50c8e03dc076879104de178c638854d1252) (ReplayFast.packedGroup 6 0x5e22684930881003600b806f001a0e140e6824303ea019409280e480df005c04e800d0bc2020c03783c2813b005c0068083027a0f0a00bc017001a2b3c04e81f5158e26c410c8a5d0e5625bc4b68c0d17762c4472e944702c606342498a72831b08b46428467103a14943cf4163878a1ef426d876c813b005c10c8a5d001a178404e872b12de01ec0378a86813b005c0068083027a2a1a00bc0170406027428e800d0e5625b45dd872e824b19444b3409d802e00342f0809d010601bc0dd409d802e0034041813d0375005e00685a30d42027400b872b12de00045e18ab5137a0d9c5344017801a005c04e85e100df1c7c64393b900b6150c037409d801a17843ba8255002d000626889771b6e31144b68bbb186614740fb879f28ae1afc1828001013a049441b413d8e02104c097c58d1aed005e00681f501061cac902903f1352124c00b406f8b1a321c20a890500aa03f426484c321ea0e5c0ec401792de01ec535809315150036006808300de086c0e6822b070a090c27081bf002e0d3c032803122660fbc4c2898712fe23ec4a28bbb200e4e345ce8e2b0372148c502802903be3e5a00bc385048613841e18359002e264c4c8899711f630344238db722661dc4137827b06ad005e1e187630c760e1412184e1037e2e7400b834d03be395c04b80c1080a14743cf94570ca218641b0813d094e04bc40440c18ec6105420c83530506422c15d83730cf6065200bcb9d03f2005c202851d049a1e8ca2b891d250e2812037c00d00de2b6455a8203159e26f415b8a6914a2481439585d5181e25bc4bb851318222f0c6db81a904de0ba41ab8ae104520c02037c083001a1a84060806f158a297410c89b1150e29142ea872912de25d44b68b3f17762c440c68081002e29cc1058c8505e9020626b840519c2285a037c00d01060304395897512da2cfc5dd806f0512090410e81d5173a1754135872b0d4217dc18782ed04a6077c163924880df003404180c10e5625b45dd8975167e25bc6068bc318661a84270890f17ea1dc413781630102297c51c88371222146428e8a61082a01ba040c96f181a13843b8826f03522f0c5fa89771b6e25b45dd86a11cbe0d5c0408ad106323ca41e28a2d129a2fc2040c96f17863034270877105d2397c0d4896d177625dc6db83050d7e0dd412b884b01010dd64b78c0d09c21dc413781f90672163445c419192da2eec4ba8b3f012a11e44888a1c82c71cac4b78c0d09c21dc448781a912da2eec4bb8db7060a1afc5e18bf512ea2cfc4ce8083147a1bdc52a85d51222397c58f838f203a108421486e1012a439440440c18d42296411b89ad15522aac5418a410baa1ca44b7897512da25dc606899d167e2eec5888db71cbe24445ce8aad06ea29bc973820b190a30c48a5881d0f7a276442d84e50322144c80e80c102c50dd60fc8339002d0d9e7858a1686b709bc6cb43578d4217dc58f838b071e1564210851908061014037435388324d2a1a1c23700f62a0a00bc2a3002d0c3e15186a10bee0bb400b42f5942a0b1e146801684af25bc606913309c21dc40d4896d177625dc6db83050d7e2f0c5fa8941108e0ba418c80810b0e199421a830101260b1c502840711c206e4681408197ea138458f8a77071e40741058429012a2022037c58d083213241ba9126802f1064889400d802e020c0e683c3074606fc1c2821b06b2090c04082450bae00341a780650062161c03789931322353c6068941238e511c16390ad0c1901be1e183850486039410d835900de075c1a6400d8746020412285d70822086c1ac82430e021a842fb800d0ec6360c28e84d1069a077c9aa89931322265c2d28d5b1a9e303447a916b1b6e2ce472f86c90c2a0a6c14c8b1f0dc20e2c349825680df161c0ef8b9d1cae10d417a82c7130a261c44789450c1a2f4c03742c79cbe193c187409392de25b46068bbb1cbe024a0c6cac5158e2444522416d8b1a1bd200bc083002e29a41208a5d14be28e452a818d0baa29846b587290686161c5db92b2802f1a8400b8ad904062b3c52892050baa02043948aa512de25d44b68977181a08044ce8b3f162231146db8e5f058e2b842c3818f1c7e05b44de8acf04063ca451b801d03ae13441f08e34858f080c56c85d50e5225bc6068e5f12ee36dc4b68b1112ea32244de84110e021a842fb800d0ec638d43648d83163e2f441c5838f1dda028c04d83370a3228dc18b847108c1005e04180170512086410e81d50e5617544ba896d167e2eec5ce818d04d7097c7a782fe831b0b1c0064017802e02040c6826b158a0e945638a4506a31ca41a4c97512da2cfc5dd891084d7005c0c683430e5625bc4ba896d04d6303459f8bbb0bd2189472f831913021db45ce834704f6139472b820b164109ae00b8343031a1a844b7897512da25dc6068b3f177636dc2f48319173a0d1c72b820b103a251c1358e350d921154a61838b0c6909ae4b68bbb12de30341358318868f29dc4888a3a8633397c5688a750127511c32780930f7909ae20883190b9625bc6068e5f12da2eec5ce83471cae082c40e84110632172c2c690eb04de09ec3de826b06fa13ba1a3c96d177625d459f82ff14ed0c6638085a106260c64020434383f21cac0eb833992da2eec28e84d10c2e2fa20ebc4110e02075a0c6c08108221c04350800d0ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x19c4399409d9ff62a242f7806f03722f6c71e40078182009c00686a10fda02744d28a690482297c52a8a570ba61ca44b7897512da303459f8bbb0ce2001c52c83872262420413b82790e662c7a003c701082211ac21e8c9706560c4c1bb8175247a1c8c0038dd4813b03040778ad9013a080a077c0c1004e00342a7812504ce08740dd81e902d608dc202819512de25b44bb8bc304022c44622853b12ca075411882531a8a08f404a8b93003a08ec18380ef041905ae10e81e903c2099c3f68701082211ac21e8c9706260ddc0ba828704be05ac0ea4125801a030401386a1024a1b5c040ca8913522a0c54081950ba602044b741258fda1c04208846b1eda10f464b8087062601541bb81ad03b603a40ba812503c209d489a8b7b0c4a172c36881c721d904965448a231502409c2e9896f12ea25b46068b3f1776397409241758c76328430e412593522a2416d8a8b0b0e1ccc0be40e988d60fc2060c00d00cb11cc1fd87ed21f615ec0b7804b1906076c12c4027801a009c074800d0742009c03281cd0182082400681250a66090c10d83c300f6226413a81e10bc21c7c0ba846b045602540f8888b0fda07d4249816911ba16041a68e0f07f2039c1bc84c082eb10544f9801319020d32092c027022345e44b340c1804e1784060800c80cb009c006806501d316342f0871f0a5a1054643945f01fa044419984f70cea18ec15d406580ca080c5348a9300f625bc01385e1001a00440608aa5146e477c5284065804e003403285e10a9e030450f872b12da2eec588849314aa31c452982930696412c50a4065801a019401340c1882a1c7c23b80c080cb01940dd849304e603a207cc96f01f103a62498253002207a407480f99b960752074c01103d21054296871f0a9e1a844ba896d19122eec5888ee30cae028c00984691afa11dc18b865122f2075411e87a90262177c00e8175194a0fb2032c06527a503060748841002501962a780110bc21fb406080f900ca321c20a871f181a080403d9445288e333c1028a8110021cac430896d12ee2eec6228bdd147a3d4c5118cc9073903e61a193d2818314b438084f112623572032c01103ea097c5458a9d00f625bc6948a48804f03e40bd81bf039a086c013800d018200c41d180c100ca0d3c115852d082a04940ec82450412175c04a801d049a211449a80cd1e9e028c1a682a318bd09362c3858d1282182c1b083a1097d08b62eb8587031e24d44c88f4f0d260bfa0c7cc0d12821db430584cb0eb905ee01380f9001a05ec5348ad914a217540608ae1137a2ad42a786a1024a07645528a37032a025400e896f12ea25dc6448b3f188a38fc0c78f53019a04d41f6882510420c6c4b18047060105ee0bd802714be092400680c1024a298452b8a39069206520bdc02701f200340bd8a47043a2aac0608ad11366153c09281d9153628b469485df12de25b44bb8c0f181a2eec6229445288e095a114ca41155a17541a8417b804e163412480f9001a153c2968415024a08a406081d902f6097c11e81d503d2409c00e85d512ea25dc59f8c45050a1d4410687230b1d05ee395896f12ea25b44bb8c0d04022cfc5dd8b11188a333c9078191045a07c413d826b259e28fc524824d0ba6161c642908502f509ae4888a9d145e01fc12bcf530fe6095642e8bdc849b28fc52485d30b0e155c17f422d8e5625dc622920f12da2eec4ba8b3f082a1b940ef8bd9068e132c39184bf1d4211a4051822d12222a746238a2e845b1b943718a3f143a174c03c422984922a542e98a411c7a25d44b68b3f1776244455680c18c760302013c02715b229a454981cd040607ee03d896f097a1ca20cac5d30e51009e07c800d004e090c10d83c300f6264413a81e1045606fc2a78195069e0194018858703f61ea40ec8209012a07c4448888b128a2374306860b093e0ed20ecc52d0fda05c423b81d883f71054296824304ea07841ac829505260a5c1a68f99041202540f8870f1122222c44784070812251446e89850052182c3b9836309d61bea0cac22b082a14b410d83c3024a090c03d889904ea07840d0819503f6082404a81f11116237421c80e707f907ee0df84771f621e6c1a641958c7610542968245048601ec49a827503c206fc14a8293052e0d347cc81950412132c04a8bc707461b8420384090bae1a4c01441f780f6264444c81e105261cc41ff41398baa0752013c00d0a9e009c092813914be295452b8d6b14c2161c2e98b2b23de0c744b68bbb03f504e60068125004e03e40fb8267043a08dc0f481bb050e097c2c385d30e5225bc4ba896d12ee3ae459f8bbb188a101c20485b10d2625940ea82850eee351414b823d0f5204e47a941fba4d61e843388297105507de01381b90e5507661d0857e837325bc4ba896d00f62cfc5dd8a89147a24445454027801a18ec092802714be295452b85d31c7a25b45888a390462294c1d081958e46068420a852d097e3a8423480b70941009e006812501f2153c0ca821d046e07a40dd85d323de25b44bb8bbb16223114338896503aa08c40138253142a35148488f5304790656006812503421fb40ca83a1034218ec20a852d0986186c3609276832b4cc436b802e824b1fb429683a1081d04362ea85d3147d03fe29681fa81f303e4006409d954a2a4c2e980fe80df18ec086400d801a) (ReplayFast.packedGroup 6 0x1c61408a831446101407a4017800e005c019405da432075200bc2af010a1f5c110804903fa350402e80170c4a01c412183850786134472240718fae0abc02481fd1a82017400b8c830206189425d8c91024e0214110807104ce086410e81bb047a097c0f490270b0e25bc0b0820111ea250462781af00c206b40ea8f8702b10176039846b00b901c60428221002e1894037c72b1f5225bc8b58a86802f01246a082af010a0bc2003c017000d016e0c68162804f009c121404b8bc20262022c4d701e9009e1e1821b04122164115400d911e30cc0f9872b0435001e00385e1190e009c00687ed008e044402d804b00de08ac10482430436135c42c8095078641fc48288fb03ea261484a8021048e01143b9406f801a009c037800680970204025406f822204e402386a100de26941208a5714b2135c395807712de2f0c6068a170eda06a44f6406f822214e409c816900b6011c3f685e1190e01c4482806f03ea0dec84a8247015609bc141908b07f24fec04e8c831385027603b81e9046e075411e84050bbe338203bd3dd0ee101c60888139008e1a8403881bb03d208dc03b8081047a06240ea40818a72178438f847721c61aec2e04077822204e4350804700e207a411b81bb03c2012c11e919501f101c636b872b13520274541404b8a7204e40b4805b0fda1784643871f08ee0e742bf86ed00ed011e2f0871f00e2154a005c9690f3d001e0068047037e073410d8243000e009c0408245013e08ac05b8209012a41fc47b8901117e2134018863b0ec646d4005804b02d20a9c1d1801d019a028c0ad80e720ce0d8488f4031848641fc47b8b57080a06fc1ac834f004200c42c38d1d1102182c13d827d0191002e3f6800b1942046a05bc0ed016e15441a7863b0ec646d412e82a700dd02de49a8899010209140768f29069a0e8c0bc8b390bae3d3c20e828d069e01bc31d91b504b9027e00680070a0611ac208821f00e2027a04ec15312dd011e0238a6904062b640038027001a020455285d3013a0a9c038806f156a28dc26b8e66813b011c56c800d004e001c0408aa50ba629a410187ed016e2ad426b8405032a33844b78a3704023ca40b8825d14fe1cb40ef8e28808f001c01380470482297c4d28249001a020452b85d31c7a25bc60680c1054e01c4037809c8183090452f800d0102295c2e98e3d12de30344d28249018203bc04eca59143e10148409131070e017e99589cc808f02740038027001a153c02f8131054e14e4038806f024208f4133821d03d2075411b90270ba610144bb8ce11726311426c8303008e3d4a090c1690fda0924350872b12de25d44bb8c0d1912311472e920f02a62aac11485f70c7604d40908d2a82a72f0c2ca907e826b2a545208a270ba63044289827b163e0e3c1c58ebe82431b146a9406f8a7205a43f6847701662e142bf815b07f20484175405f813a001c013800d0a9e01bc133821d03d2174c05b8237080a06544b7897512ee2f0c59f8c450a76017c11e8b93060607547a9801d041a04d4023c16502a6011c42f405f9e520974142805f001501be0038027001a0304077872b12de2f0c0378a2d211e2aaa037c06f194218ec6a9400b99421fb402a890503b6002c641819280df1cac4b78bc3049201bc0c8907e81df1fb423b817104ba076c39690b504de31a440885cb09963042060c00d016f140c208846b043e027e38087ed192e330402a890503b60354005809e813b00340038027010304e42f787ed00ca027401281ed0102422c1698e0a813b019423981730bde0fec3f6835d06be0c8c175805503b6002a040c7ed102a05c4396804a80df0924114400780de0f0c10d8007004e003409c824300f622640f081bf039a01c4077405d80ba14e405b92a680df01bc101809d14d101be0038027001a1a8403789a50482297c52a808114b2135c09c8a570ba60e1c28980c1182209dc13c8b1e8103297c0b98a570ba638f4208896d08d627cc5888a53046228e2037c007001a0174013808103c201bc36b821d046e04e40f4853902a608f423b80b3254d054e8608194827305a43f6813880df05a43f6854f0dae060c29c806e810305a43f686a1037601c4040813987f614e4239858280e305a43f6853908d601be281857e800f001c1e1800d004e086c037824300f622640f081bf039a01c4077c0ef074625944568d45069903be115824310b20822038c00d0fda009c10d81cd0a0611ac2088701048609d40f081bf1eda10f464b808706260ddc0f881751122222c447834f004200c44a289850b0e43c4305849d0ee501be121827503c206fc0e685ef02e608ac26b806f069e008401881530b0e128a003c027000e132c03880ef048208740dd81e903c2174c09c8237080a0654809896f0b122f0c100842108460c1c34d8f8703a904e60068503000d03be03880070996009c00686a101de26945348a5f14aa295c2e985131822030413b8279163e0e1c2818a5881df01c4003802701de0032092ca890ba62a02077c4cb1ff61a842818080813b2b640fd8a9280e3001c2658071040629a47fd8a9280e3003400384cb004e027412081bb02e608dc20281e1043a17bc037825f060224d409c8ce1047a01c4142409d801a001c265809d14be29544d285ef099601bc5308d35018338f42898c1112ea25b413c8b3f1776)) (q (ReplayFast.packedGroup 6 0x422c60884cb01f2458472e8a05223606f435e806a81f310540d940ef810200640bf801b0106001c06981f9015614ac34383390b1a22e4137807709c2075c55540ab82fe006c00380c50972196c61f896f12ea25b44bb926b181a256459f8bbb188a148c2908cd71cbe0cec90780ab1409020600c817f0036020c00380d303f22b4c56484b9067201d600380d320c61634391841511721bd41378701052201da00cc0190482020412981df000e123c10e84b912de006c077822112e607544ba8b3f0466453c12f896d162205e41099249028225dc6db89590402031410c8267017603e42b7826f16f601d4082818081f308840a0824104a6001c11980bb03763d74089828f04ce214c07c84cf07b20ef207cc28f04ce18dc3f981c112362752077c241091e0754003821d097225d459f823303be25b4588801b02f2084c9248141177625bc10080c50432099c06982cf173a11245f088250b121fd403a8c8a81d73ca413840198176001c00d80810a9a027c3cb8221006600644d88ac5159216a45398a451df612e40a48c3103be49240ce896f12ea25b4052897312b2267459f8b11103200e410988bb11a60504389829f0b6e014472088a3063e031e19886b4803302ec040809f006608842a684d10032031c52385db033a144c064cc111512189c137856f15a1031e00380810a9a12e44bb8db712da2c444b788f50176027c019822109a200640628c1104ea09f413785130c66189c31281490f2e006c058854b035600e440088170fe623a442a806f0182077c4b98531138e15f403ec36d104a12b403e874e81831c6c53b8a6f02963732058c0070a9a12e44b68b1112ea2cfc4ac896f018a006c6388a6b135228f44b98819007205e492488bb11a6084c0a08713053e16dc0288e4120f20c7a00cc0bb013e1534003801b15a629e452584b90baa077c0bc924912ea25b44bb80a5167e2c446db8213014605044db822109a202ec00d871b00322abc208847117ee118c18b851900c216dc2ae8559035a0ec4404409f8a9a001c00d80d3013e29744d88f33158a2b242d48a731df649ac25c8c3f03be30c40a2897512da0a640528b3f177616dc74d899b029220aa04fc54d0036001c04f89a51fee159452f8a5314c628e49359115187e05e4291852112de25d44bb8299104220946068959167e36dc5bc909b06760b5c3f983e909ce28043b8409f8a9a027c05880b794ea291c0ef90a30bb60b2c052896d18622eec72b8c190f4e18c427285128163153400d8007018a12e432d8c3f12de25d44b6897724d630344ac8b3f177636dc29185211cbe335c19d854b10e202ae01c911b037a234c083409f8a9a001c56989b714f2292c25c85d503be05e4924896f12ea25b44bb8c31014a0a6c14c8c0d167e2eec6db8e9b1012209403187f281033244040409d95a62a3452585d50339020600d80830102123c79c40819e52001c06990630dee3d9461f40738e02350a037c72b12de23d45e1801b080a167417484211a620196352836c80af13444e2851b05ba202480e87f280971fcc4ed839b0d6901262a6800714be294c5318b1b14a9011e1518a1a802f3cd4348821a800f001c00b854d044e012a00bc0070a9a005c01fc0330162123c11a8c910411008687882fc802f005c023821b000e15341138021007d011e00b80070a9a089c0bf802183da463a00bc007002e086c010803f841208d41d14021802e001c2a684411e520a8200bc00702fe001c2a684411e5240fc2478007800e4bec00b801b000e00cc110846f010a00fc0108057004d008600b801b000e00cc121812708de02141e1827500421b7c110838509a212cc3b9403f88de1f3c00d846f048602141e182750dbe08841c284d11b2d005e00b80070fae00cc09382210f2e01240638ca9007e011c121834f00420f0c115827509ae4bec04e4047807e001c01981270442011c032807300de08dc12f821d03d210142c38161032901ce003853d022101be0038221024e00cc3eb80c7007e01240238537250a020402e8065002e1e5c654806f00f625bc394810d1536372c523406f9512161c037406580921bac11083fb00ca19245bf816f05d501be54181252025017654590e91559011e01f8017000e1e5c01980491952049c11092fb008e08dc12f821d080a0172023c00700661f5c063803f044201cc003812700661f5c063803f008e005c3cb80491952088435080bb00de02ac04f8aa9030e2912055caab10722b1204fc27509a220e4a0f8c1080df00dc5414047958e2a2c41c8aac807f005c00387970066012465487d7018e1c6c09382211a82011c01f838504860d3c01083c309a209d4037809d84861dcc4bf8987128a0f0c1a68359037e161c62784c506e2103420580998fea275201fc047007e001c0248d4103d2049c12f801704a61f5c06381bb04ce1e5c0198ca90442075404c92fb043902662ef813a808f001c0248d410e361f5c29b804708d637541958683192e141c6418c568103179c12e403f800e01246a0871b0fae00fc037c5e1190e03ac0308d5900a900fe0038049002e1e5c0198ca90fae031c09382211a821b5c54489a9151604940378587014a48c44e385be802f005c00382af024e02143eb8033044232440fe8355004e01c403981e1043a08dc12f823d0432161c01f40738dae) (q (ReplayFast.packedGroup 6 0x2e8c3de88b3013a020450e4049803201bc0178af512de303466b89411e520214003858d082a14b401e8049137a28dc55a8545199e1ef44a680f5099612fc1b080412416260c57040418a5a163420a84c301f603e402040498a5a10542c68af512ee31144b68bbb12ea2cfc644899d12b225bc1008c0d1786173479481f90492153c32d8c3f24d6012404f8059241e028202ccf2903f2092400d822900fe0162050ccd70a8a333c3f9409f828a22d44898315053901660a28a27152a00744518f69140901260a2865b19ae17340fc82490a9e29044d18545199e1fcc45a891301ee0a72017c02f00de297c00c803314d2000c53080070aca3fdc93585191c7a25dc622896d177625d459f895912de30344d28a55139e068461f8295052e01242a7801b0e4610544158f9907522ffc2ab8e9b143e1ad42c489b514721bd405181850e0229644ef84b1019900be037801900360b044b7897512da3034100894100f625644ce8b3f17762c4466b8205151228f42e6802f1cba05243f9805918e229ac24181792492337c8a58a9302823274165882480b317340a487bd10ea1fcc45a854f0036001c0fc809d15261f643d782af0a6e1f0402c86510c4e126c751938c813b173400d865b187e49ac293829d039e05dc03588a3066216da017c2c112de01ec54485cd147a25b45dd8975167e153c1108a930cb630fc9358145005e31c4535817905963a6c415402f882a1c8c110896f00f600bc549832f037102662e6801b0cb62ea40254079849206b450d8a051af101be003806f14622b4c531848f097225dc622896d16222eec4ba8b3f12de0804606809d0492292c2ea89b70032153c00d8099155e054c110858d082a14b4573891115b601e454f807f14f2077c0bc904b0416452c74d8825014e258c4e8407f8546027c6c14079999e175400d8f5300fe2f7442d885d129a1fcc91d8078813f47342e383171436194466e85af04de39ea04cc00700de28c45698a63091e12e44b68b11177625d459f899d149617544b7809d136e006400d803d013229e40ef8179186225cc8a580a30152029c0618ae7193a082c4e8882113b21b845bc86bd124d02662088701049202143918ae71b3a244456d403d88221c04278858d28ca143401e406f8176001c5698a63091e12e44b68b11177625d459f896f0402292c2ea809d136e006400d84771e5229e40ef817918624924624914b014605040748aaf02a608842968ae708c2082c74d8317103620942da883f0fe61b840c084e917b100f623584f10b1a03fa00cc01b000e006403782670482086410e823d0466246411c896f12ea25b45e18201167e2c4401e825303be07540bc914f2296097c05480a7013e080c1108f0b046e1c04208848703763d740ef891912de006c133823912da2c440bc914b0152029c04f8203044225cc92489771b6e25d44ac820101420f6404c409f923225b45dd8975167e474c5ce890b13a101f600d85310a3e057c03e4081820a205a01ec06f0482006411e8007043a08cc10c81d5013e0abc48c896f040208e404281bb1eba24644b78bc304423c2c11b84110e021c744bb8db712ea256410082390b9a099c67d808101420f9c26785590a320ae44678629007a097a050c23919f607842e6826711be205c32f88cf138e3ebc31b409f83f2001c037821d0466006448c896d177625d459f8241047a08e42e682190036034c167827101062e741cc858d05fe22e412f908b0252106a040c267009a147c0af89f900fb2fb426586b903d101be00c800700360204744806f14ba26c45628ac90b5229cc5228efb14562bd40ef819d186249244b7897512da02946068b3f1622084c05480a70e262f842c487f9102e18c43b68389222101be00c80811d12001c00d806f134a00cc2b28a5f14a6287c5318a69147244548e9826102f225b429185210dc21b8c58880d713a101be00c80811d12028404f822109a201bc5238a2d05b2176c0ce80c880df0064040809f044213443cb80a11d12006c0628af50292144c608896f12da25dc31286330c4e09bc13e827511ea2c446db854b035600e440088170fe623a442a806f016203040ef89730a62271c03e87f8813f028474480070036034c04f8083016e33dc05580c50cb6474c61f854b12de25d40ef85230a420a646068959014a209466b833b0fe50286744800700362b4c4db8a791496027451885d50972077c0bc9249033a30c44b7897512da25dc61980a5051a30344ce8b3f162236dc10980a90142034c11084d11c6a3044137810d064a3a0456d410d963e206457782cc814305e400d8b110426029c0548bbb2492175474d829913a220744ec890b16260282082ce0d0ff103c613d8bc4810300640038081006603c42d48a45033a021454341039552135c0f240f1844203c40818a47145a1a1c2ed819d12de2a245e1875f1e164fa4555410381e20214003817f044213440628c1104ea144c313871d00e200bc02c8411007903c60038085013903be0a98aae8103006400380d3010226947fb856514ba297c5318de50006474c5088a610a3229543b188b902fe09bc8458c11099603e2040c0810036020c00c817f000e034c0fc80ef13623ccc0788ac50b522914515926b0972000c61f8519028a25bc4ba896d158e30344ac899d17761d8c66b88b904de) (ReplayFast.packedGroup 6 0x25dc622896d177601449078007056636dc588896f181a000c12d80d30b46006c564929f14f2397c0ef834b190a024c61889d715b60a341528625163e4364031815d028d00064bb8c45009625b45dd8051241e001c1598975191225644b78c0d0036020c069800119ae01bc0798a99150e291400e80751cba0524081804500721fcc04088c9158e25f4730906b2526349c0e8824e80eb006c0418a870006163445c826f00ee39343b784cb158e189486c81fe80df012c4b68bbb00a200040fc8977188a483c00382b31b6e25d44ac896f181a000c00d808301a60ce420a806f0b1a355c45c870104de422c91380770c86436417b406f9832335c5118a3d150201b61f48f3f0092148c4c640018006001c06985a300362b24000807480a30944001404b8006006c041800701a6012c39482510565012e05d80030e3e001c00d896f12ea25b44bb8c0d040225645dd8b111b6e012c00782510566014466b806d175232146248049150e291400c858d00e62aa405082f307361e7c88885190c4a189c0b38ac680db29cc51d8a6d07d208bc1258f3f028a0122028c0070566006c5648a791cbe077c6188e57069621c42728063060a2022025c96d177625d44ac896f181a02ec00380031e5203cc8318a3d1352176c6398a8107d2158479f85230093335c72f802f9832209470c87f2805b077c03d82931fad00668b081491641001666b80a10a8a0bcc0254003803200bc01a800303aa001c119821d048200b411e823915ea25b45dd8975167e173413382cf040649ac5ad814500920014129404996222eec11c801b03be05e44858e9b2296029c4e840058006080c0038233043a0904016823d04722bd44b68bbb059e2d6c2e6926b028a00bc12481d512ea267400c801b03f2001464e8a0522364682002c20312da2eec1678b5b028a25d459f8233043a173400d8041000a0122017c003000e09040dd827103c200ba024c203049225b45dd8975167e08cc10e85cd03f2012417f825e805f0884003800304660874120802d047a08e457a8975167e173400c801b0e3614dc66f825f055a3ebc18b8403080a117c2358236805b00640168035005a001c00182330482123c160896d162225d459f81d5043a173400c801b059e080c935851908ee3ca412981790612452a016c007000608cc120848f058225d459f81d5043a00641388c9104a6453c66f825e800b0ee415640038032000c2a6817f1a8a02d44b28eb700d9000e03780190a9e001c017802d134a00cc2b28a5f14d238f47fb8003187e25bc4ba896d24d6303447a8959167e2eec0a28051029245840028a530416209441089c711c601e404587f317c213742c48c1106da0424256408b9c7a25b45dd820b103a23bc442882511c620844ba8b3f138e05244ac896f11ea000c00d80990392137435a8c1107d604241d384ad00120db203cc6330d5e06943b74005a2c2052471e896f11ea2f0c0018a61187e09240fc8f290102281450f8a5918ca101426b907f0c664cac210808b000901460168a5f00de00640198a6900a200ba024c76312da2eec146824903f201e45028c650c4a0122028c00314c201061d0804080930c9c310805506e603f4691400f801e322c4d3402d805e01bc00c8049005a00d40288a7515b23a2c0ef8e3d02924584052896f12da30345dd8b1119ae2ea464287a680a300640178035005a0124124806f0a9e006c2e68af5029225bc4ba896d181a25644ce8b3f1622335c72e809d14a22f444de8a7f02f21fcc0ef820f116a23340a0829f0e26014472088a30b6e031c16b409d95ea25bc6068e5d19ae25b45dd82010b9a052400d865b22c21e7c293809d03be082c5d18b20813b2bd44b68bbb12ea2cfc4ce8959134e28ec3f988b5013900d6154875f163900b6024802f00de00642a7801b000e08842c6852d005a26cc53a8ad903be0b04523896f12ea25b42ed82cb181a25645dd8b11190a2854146803503462aac05082f30736444431281b10c4100d61108ad915a2209c05e8b00805b00642968415005e16341108049049201bc2a7801b0b9a2bd44b7897512da25dc6068201167e2c446228cd7005a26f45288a7f17a200d40bc81df249231240518141051a1c4c0d18be10b6e2ad42c483170a8a028423087bd10ba11dc3f88afd08fe28da016caf512da2eec4ba8b3f0b9a09242a7865b187e49ac05580a9005a00f2055cc3f0b9a196c935814515ea25bc6068cd712da2eec4ba8b3f12b208042a28ccf00b2077c14c8ba3105602640bc8e9a815305149738a6f1d360a64415402d88ee105401640358442001c01a920b15c2161c0c74059934e028404f4049805e092403780190036001c0fc80851e52012456c8a2d00b2011455580810582291c92a8ad112ea25b42ed926b017a25645dd91610a4e1abc956807f83a22812022c405008901667948a2d010a2b644d987230a9e006c01e8aab19ee02544b7896d12ee30345dd8c45199e0284523885d17ba3d4c0658a9b014611cc0094049805e3ca400c808503f20924037854f0036173457a896f1786303466b80491cba052402c8a3700fe02048478ab481031c8c38084111b3901fe4de8941000e00d49058ae1036a078c0c5405995ea25b45dd8975167e26744ac896f0402173400d865b187e32749358527140a06f42ad86e30b12)))) (q (q (ReplayFast.packedGroup 6 0x137413f4051a14625dc622896d177625d4644899d12de30342ed89a5143e153c00d80110092295c52c801d00a22e5c7b482231055014600d945724d610dc3308fc114062812011c0030002010c00f81f90a9e006c011805100ca011455a89ad1482428c2ed8c7312de25b44bb8149152a30345dd8c45003a335c72e8817100220f44308bdd0476033c04480af0a4e3f0421b40658036268450e8a37144e428c2ed819d22c2101426b896f029230442898bc311ea09f413d862700722004474885520fe37cc031cd3103d60192028c02300060004021801f0e3e001c2f8846b0a2a104415989f323361ca402a896f12ee06b4606807b188a335c72e805100c6483c03780190a4e01b2037c70115262944040822515c2028c6d888cb188d01b60a487f30e02153c43d806880c7001c55289ab150200640408527276649aa028c9a1146e288c00c80810a4e521c935402380060004021801f03f2001c2a7801b00220acc394896f12ea25b44bb8c0d128201ec4ac8bbb188a335c0118049241e01440318095181e028442e806b147a29440348041013e41ac524406b812a1fdc7a9406990ba1ca44bb8c4512da2eec00d8bdd24d610dc065814105e5018e003800300020044159872912ee31140218049241e25bc606801f0a9e006c55a92451482010455693a70c4e36c472688e52221014666b82b30a9e006c5528a81152a303c2a280410f7a2a749d9894d0c4e349c035856912360542024c52d000e13c4380812b1ed9008e66b804303f2268451b8a23005e01045139487145e303c0508b5b192a189c6d888b5028a047c14e401f80061c7c00380010036298c94f8ae714963ca41518a31003e011455785f108d61c0420882b3153e1ca44ba896d19122eec112923f0256494c22183170721007e7948a310546292c008802f153e2abc04a8c470146317a000c01f0442000c024854d0002090412981df000e08cc10c82670b46006c011823d05ca25bc4ba896d12ee2f0c4ac8c89162236dc78582370be201f40f482c90bb2114402881d504d2007403183d91a1d018e24088c3119220741dd803880a339647f04023803e088400082410092094c0ef80030a9a001c119821904ce006c05d801503d20f6c16485d912de25d44b68977178625645888db7004608dc26683870a7606ac2b18531034d008e00a81e907b625b45888975191225644b785d90e3208840ef801b082e1c042088471004606b415881d500a2146416e8e751b3e3754462825f01460c5c777914b066e0cfc18581850c521ada028c3db12de08046b484cb0a16313200fc00701a600040248253000608cc10c85a30036007c11e82e512ea25b46448bbb1832112472b882116f209440f482c90bb243440ea401f800e034c00180490a9a00041298233043209042d1801b017609440f483db059217644ba896d12ee32245dd8db71832112472b882110262de47d6801f00a214746b48bed09a60b0a028c21912da2eec72b8c1900361124410883d162225d44ac896f04022f0c05d8415009a08dc08c8051200e043c0568d0480a306ec60c84df02ad013620a871f0e0211c4096816d037501260038001043209040018049047a33dc4b789751786322402682211e1608dc11985f103d2176415787b503aa07f413487ab062e439a026c007000208cc10c8241009208f467b896d1776034c60c8977188a25d46448959000608e42d1801b03aa176c63981e9059200740e790d111a6200c2918fc10f450126001804b0002001c0754001800200cc028854d0092000c395896f00f608840268a871456011402b8aa8809b001c028854d0092000c0008033002a1cac4b7807b181a2f0c2a58221003613443b8826f00c601c415480ef009a390c7858e811559018e00382211c6a189426880571a5e483202bc4110429014600080330442001c00187b50eb61d7c247872b12de303403d886e8093000c028854d009202ec0008719006608842a5872b12de2f0c60688f500f6397402b8cd7009a29cc5438a9903be1d7c2ec807302922aa43de907f080a404c26b884f1a6204fc3b6836100d22b1a026c0070a9a1cac4b78c0d0066335c1108e5d12ee36dc4b68b1100f6152c00184d11c6a390c31887f300c606b4026806115fe158c1f48f45029e2a02031c4d10356209416e855d0756278c09b8d0514d9015e00382210a9a1cac4b78c0d1cba25dc6db896d1622152c05d801b159229e454f803709a21b2471a81df155e1dc429884710822015c0d6802280a3000c000804b855e3d843da404980020054001402f8b1a1c043c540018036020c000854d091e3ce40bf40018036020c00380d3000600044d28a5d14c6295451c90a30bb625bc4ba896d12ee30344ac8bbb1b6e30640248a1f04a2295c1f4801d16c23cfc57d898d0a4600ba024c00714c6428c4bb8db712da2eec4ba895912de30342ed8a5d134a000c794825114a6295c5d48e5707d22d8401784e714023042000c72b0096000c00d8083000e034c4b7897512da25dc606820112b22eec5888c451b6e0144159920f0002018c66b804914e62a645438a2b148a2ea46428c49003201b40378aa9014209547a9406f882a1c7c6e6406d948a483c069801b029a2b1c4be8bff279d01260368ba9190a0122036cc1919ae288451d806d14d9018e0258001048e) (ReplayFast.packedGroup 6 0x73432d825b070a086c1ac8243017603b4794834d02f20b2c6af828d0536004c11584e1012e000ca5d83d30a42426c19d8b20800705e432d8003132626446a78c0d17c2335c2a285890d36003a001c65b173a000c41080a116f200664c28d4f05ad004e0038001068a06fc06282430e02004c12281dd00560d3c3b1801918b612142d040198e021f1c3d840138822000410d80ed000e0d141ac8243009e3f9404384cb270209bc13e827b01aa214c725862503ce40246a9400f89c2196c007863107ce392a007c7bd0fe6205c00188c7132625341ea400583c2366a001ce5708922e744124001800a00cc24780050002000c2f5875f001e06ec01980670e8a097c00382330de6088429b8b0303d2004c2ec82370e52404c202838712de08040ea8f87007604fc11e8bd90996085a007c019000a000400185eb0ebe1bcc3ec80330e8a088400385371606003c00d817108ee207a00dc05d0c4e3ea454180451445006600180050002001c2f880138bd61bcc3ec853708d614546f58ddb00aa2d7c93d400f800e2a3403d896f05661ca2002c0050482123c003800504660754851896f0402003c00982c5000e001411981d5214625b45dd801b0406003c129844904822c4464285db003245844128013046e10144ba899d12b225bc1008bc3017e09c40018267000205c423b825103d225941c3853b0fe6074c0ab8c8b0f720f5c043833501ba37d491f8f1880330014009800704660754851800f04a609044b7820104e2000c00080230589004e003800504660754851896d1776006c101800f04a611241208b11190a077c4ba8c8912de176c13880030002168c20b84110be21c040f4801301d2458411e8825104200744628b791f5a0f94a5c825f1dde0c84185833c80270134024400f8006001c002823303aa428c4bb8c4512da2eec2ed82030036090405f82710002010c151823d18e607a400e800f046e4284106400f83f2080c0038233003611ac28a8411010200bc4f9825f22c20154168926b20d606b45cb8a04800b000400180050a9a010c0bf40058002000c00d801f005a004c002800f134a29a45298a1f004a28e485185db12de25d44b68977139e05246068959133a2eec6228a5500ca112401c8a57003a014401b801909ba016201cc76308e617947c2835f22f6422ca3e400f800a004c016801f000600042a7801b001e28dc12889bd154a29fc02285d903be2ad43948149014a1c044b7896d12ee30345888c4519ae1fcc42e8afd00722942007c0030002001c02d800f0566176c2f88a1d008a290202dc54f0036269c5108a3b008a428c2ed8a6f12de25b44bb81490be21c046068bbb188a29b466b8e5d0fe621745ee803990f632ba007c1df00361ca4052896f12da30341008bbb1622335c007805a800b004c016801f0006000400d80110092152c395896f12ea25b44bb8c0d133a2eec622800514d2294c52b8a1f14b211242ec85451472007401b803900a21fcc275805998a23042028c1d3129d00de8489148800b000c000801300920044395896f0402007c20a802d000a28dc06c8a7e800b1cac4b78c0d19ae01ec4bb8c4512da2c445dd897512b208042a580030002153c00d8007056600dc642844918920144050800510ba0bcc412926b12361894313805900be01ac51783a10245017e9ce8a2480b3288c0358a8080a3289c5208a95003a00e43f9863107ca144c1c6809a80731cac4b68bbb12ea322400d82f3104a3da493540378e5625bc6068a6f0142006c395896d177625bc6068ccf10ba2f74489807b12ee31145108095019601a402c8143184e14a2009c02d000600040098251006e26945348a570bb21ca40a4896f139e30340748a59080a135c8989081075e273201bc00300020944009802d003e006c01b89bd154a29fc2ec81df0e520524052896f181a23d403d8cd700722004474885501d22ad420284d71be636c45ec86a51a624dbc3824037800e000c128801b006e02fc1598729029245844b7896d181a08045dd8b1119ae3974007805100b71124642801880a3303472e8201001e335c4008855007223a447a8bc3003629bc20284d721022f642108db100c500de07480008027000423b81710176007c001871f000e004420a8013016600dc159872912de30340288a6914a629643a38a550b1a0afc37a859b022a363a028c0070002000c00882b30e5225bc00f805100f62a4c0118a7e80a3007c00380010006004438f847709fe004c20a8329056a0acc394896f0402003c4b68b11177625d46448959181a05c401b81ad0166028c016801b017e01440118c8522962a0451e924501420bcc4128c9507363da40c286b480a31c7c20a8011000e29ac537858d057e1bd42cd8115249d00de296847709e21c0481887b0805b007c001871f000e000453189b714f22b9c0ef8051006e28c40228aaf08d61c04208802d151a1cac4b7896d181a2eec58880f100b652e456d405b9cba006c02d4037800e007c53c8ae700a2000405d80e9006e2aba028c00714c6000c000854f003607dc5468023146201240aa40238b1a004438f847709fe0ca44828265056610b200fc003000207e400f80430046287c4d28a691472428c2ed896f12ea30344ac8051139e052452a806501022964202908100be44c2032c9a5000e3fcc92082ab2136)) (q (ReplayFast.packedGroup 6 0x261c4ac909b252607441278a050fe6077c04b401b8486073412882450746177426b802506b2008c1a681df0596025c00d85250a4e209405087f3130e256484d40258c620f94725401b8bee135c20285a300161e7c31886331326264440c888311ea006a011c047233e45ea00cc00700020d141d18251048a1774121870108d6104428a80e90032087c48281e7069e008c0fc8247004a1464014c12b0f5900960038001068a090c7248e370996072c7b682df05c215cc09540238a2a24142358411043e09240038001068a090c1a689f300aa06b417c84cb1c960fbc72483df11e1002600081cd000e000c0078013001a094412283a30b46153c1a2821b06b2090c3288c210caa198c3308763003208ac2028047069a077c04b80230f3a149c179881d00a6028442d898512fe15d46ad8883177620bc5ee80091ea620d2011c1df09ae101433086630caa194405c88991322413c1798053014226144bf8883117e006e25382fb105d006638084112971004e001800f0002001c0e68013184200342c68249069e090c0f3854f068a086c1ac8011082a14b412283a30bba00640ef82cb027a08ac04b801b004626444ca8c0d1282256466b85451b620dac35788190265008e835829b10562ffc48d8e1d1c96255413d84e9128220642a0836a8037349c72486cb1322132c27481d3128212fc40c836110fa4ffa00cc011048a1774124854f06b2090c1a68043005e08241158095003a006400d8993132215d460680d1172e333c0508ee0803717748358145013e02844c28987096e25647b4807f0d5d00666938e490d96264c27584e903a615d43f98f9301a1004e007800d0026422c0118327022a241410840138c8615aa007c001001e08ac0e68007068a06fc32d8003043600341d180c50026091400c8029069a00947948209012a006a014c243080a073432d835903be05e416580970df2357c2c4829b0056149441280290142023c20f402b8486135c0e6865b06b21e7c15e800b132609ec3188d4f0f7a197440e4025848a092411581cd04860d347948025041214942938095003a41fc47b88fd177626743d088a314090066124800700020d1432d8243082a14b42c6804103ce08b41a74013800e00041a281bf018a0e8c0068249001e08ac0e6865b0006086c121832d0026135c00c834d0056079c1a7800b07de045c6b78527140a353c71f4019880a073432d83590486077c0bc82cb012e1be46af8589053600b42928803104a234c00c80a0805b090c26b8405039a196c1ac879f057a002c4c9827b0c621a6c40b88c707a900ae00382a314363a04889927105060402012c24309ae07343cf82bd132209bc47a919101ce042a009c249000e00041a2865b04861054296858d0082079c1a78587022e063c49a8991229e0bfa007c001000e1c040df8003039a0d1410d8359048611ac208800d0492087c1d180c5004a00f400781e7069e00ac0ef81790026038c62c402b800e00041a28243039a000c0df800d082211ac10f83a3004a003c0f380c5069e045c01e82090492196c1a6802b048a007401684cb1b6239241f789850a4e281443688a2805b0a8c208846b043e0be2015c41108d60c32007c503001d009607480028027161c32d84cb09ba136c7b6808720aa09ec3de88750336125c4418d6e801f1c047b68fbb269500360008007077d000e0038001039a0d1410d8243070a000c00686dd089a003c1e18f290412004c115801f17e209bc47d88b9130a1d8c0f391328027001c1a282430be20204017824503ce20ca007c44d070a090c03d8275123e003c11584e1003e00141048087047e02d4639824512ca0fa473180da801f090c03d8955123e235c1d18385039a0d6420b87b30be20824122809107d2177400e8b611e7e003c19d811c801f1e64330898c801b001c00083bf07460e14121800f0456000c0e683450436004c1a681df004a00ac1048095003e09bc01681e7226600344c2402d869a0e8c1c28243045613843b1802d048a0fa41db85dd1c9618940db402d9f0a45ec1538e808057000412184e1000e07341a28251048a0fa41db85dd1c9618940f390d90e6e059a012c00700020d143288c211f0a09141db840100473d54141828a8027001c00083bf001e08ac1c281cd0436090c79482090026007c13788b90b1a1d8c0f380e4803f025427087712702261437288fb17e1004e1518001000e194450d8c20801f001c0008003077e0e1400784110e3e001c1a285f1048a0e8c2ee83e90e02090c0098e4b1b3a079a009c4110e021344097400f8002001c0e684110e3e1c046ce8c208007001c0008441077e020c1d181cd068a06fc32d825b070a086c12180030412003c11584e1012a006c00981f903be05e412393811abe09bc14682e31c46098a009c095070a090c2708345018a073432d834d002622e41379380803716343b180308027138437186e517e223dc5e18bbb16d2247c5ce87a10b6244dc1a0400f8006001c0008441077e0e8c0e68345037e196c12d83850436090c007834d048e077c0bc8d5f051a004c122802b069e006c0a38e232225006e3b18a1b038a09b471182e680271c04000821b0486013c18880871f760dfc2658e712701003e0038001068a196c1c282430102079c07281d68007001c0008441077e0d140df80c50746) (q (ReplayFast.packedGroup 5 0x8d46398f29001609141e183bf04560fa42ee807b20ee1b74270891f12aa261482185631e7e23ec291852126322022006c0030a9a000402580048017002400380030a9a00043d98f29077d00260048003007e1532004c4410002001c1df80030a9a00047948005802e0e8a001c0030002001c0028009048617ac3af83c30e8a079c121915f0435002600280030442001c000834504360d641218385001e079c0708e35130a262447d888f1b6e0024115800b002a0912005c4d1080a339404b83e9126634cc2b1851f0a8e07ba004c0090006015c002c0030442000410d8243000e001438186df08de0abc00587d90c9600d486d91a903ce0f0c1048275001a08ac26b809518c61dca006c6f30fb214dc3e0800708d637ac1e8832b0d32013c0e290ec8017001423786dd0db600040df80030442001c1a2821b06b2090c1c284d10016079c1a780851c6a11f432983c3130e25fc13a894513920b544c18c4f0a3e06640cb836506d20232005c001070a000c002846f055e088410d824319220824005822b003e070c0134005800206fc001800d0442001c00083450436090c01a8cdf0786079c1a7807b04ea161c49a80050456101426b8020800b00142e585cf0d560912006c001037e000c1108243070a1344005822b080a003410d8243000e0042006c0030e3600243af82a904420004005822b080a090c1c284d1000e06fc1a2821b06b20e8c062800d0412339447b88fd178623ec5b48959123e26140d58e350142189446680df078e01843e2868d026220940e88177020d0036000800305520884121838509a2086c076800c8017002c004401183ce0d3c070858717e5003e004800100060e14110824309a20aa410d8085069a077c006c35b1d01002e0008385037e000c1108007068a090c042834d00160d3c0cf83a280171c0424680028013000c110800104860e14268821b1ff60f0a002c71b0a6e337c2358dd506de0d3a001c0010436090c00381cd0006002438186db089a110402183a304120014005822b012a008c0f3834f1842522c15182090486004420a852d0b1a09140c7801d108a431a005c2a3008611ac208821f0a060be2002c00100121104001844d008608241d186df0a9e001c1a2821b06b2090c1e1807b108a002c1158097012a001423e84d709d218cc00887f3048a217400e918b1ea5002e00484410006113402187030e021044024800b05de081a005c515082211ac4f9919b000e45ec6a4822508b600a2004c001074600341248013001e000c00381cd068a086c1ac824304a209142ee8009003208ac26b80250036079c1a7800b2262392c1f785250a4e) (ReplayFast.packedGroup 1 0x9000e000c2a6800100860012003c009001a00040e68009070a001c001854d068a086c12183a3002e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2300978 : (runProg 6 (evenMask 217) (s2300978,get4 s2300978 0) p2300978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h58 h61 h64 h81 h82 h96 h107 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2300978 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1332,Z3999,Z1332,Z1332⟩,Z2061,Z2707⟩,⟨⟨(R u1 Z385 1),Z3531,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1505 u32 32),Z4078,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2261,Z2839⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3715,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1694,Z2365,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R Z924 u17 17),Z3874,(R Z924 u17 17),(R Z924 u17 17)⟩,(R u6 Z1912 6),Z2485,Z3196⟩⟩,⟨⟨⟨Z163,Z3382,Z163,Z163⟩,⟨(R (R Z1372 u83 83) u89 89),Z4017,(R (R Z1372 u83 83) u89 89),(R (R Z1372 u83 83) u89 89)⟩,(R (R Z2138 u44 44) u58 58),(R (R Z2751 u85 85) u113 113)⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3579,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,⟨(R Z1559 u32 32),Z4110,(R Z1559 u32 32),(R Z1559 u32 32)⟩,Z2285,Z2859⟩,⟨⟨(R u70 Z668 70),Z3760,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1772 u43 43),Z2390,(R u121 Z3040 121)⟩,⟨⟨(R u6 Z1065 6),Z3903,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u70 Z1949 70),(R u114 (R Z2588 u113 113) 114),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z3430,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,⟨(R u96 Z1408 96),(R Z4037 u84 84),(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2166,(R u114 Z2784 114)⟩,⟨⟨Z532,Z3625,Z532,Z532⟩,⟨Z1579,Z4138,Z1579,Z1579⟩,Z2324,Z2891⟩,⟨⟨(R u7 Z703 7),Z3803,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1825 u44 44),(R u107 Z2420 107),Z3096⟩,⟨⟨(R u7 Z1130 7),Z3940,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z1988 71),(R (R Z2642 u83 83) u113 113),Z3261⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3472,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R Z1454 u61 61),(R Z4058 u90 90),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u107 Z2218 107),Z2814⟩,⟨⟨Z577,Z3661,Z577,Z577⟩,⟨(R u96 Z1635 96),Z4161,(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2341,(R u57 Z2926 57)⟩,⟨⟨Z752,Z3835,Z752,Z752⟩,Z1852,(R (R Z2460 u44 44) u64 64),(R u121 Z3148 121)⟩,⟨⟨(R u57 Z1223 57),Z3979,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2019,(R u114 Z2674 114),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1339,Z4005,Z1339,Z1339⟩,(R u57 Z2074 57),Z2719⟩,⟨⟨Z424,Z3550,Z424,Z424⟩,⟨(R u96 Z1523 96),Z4084,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2265,Z2844⟩,⟨⟨(R u6 Z641 6),Z3739,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1716 u50 50),Z2369,(R u57 Z3003 57)⟩,⟨⟨Z959,Z3878,Z959,Z959⟩,(R u6 Z1920 6),(R u57 Z2502 57),Z3204⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3388,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1377,Z4023,Z1377,Z1377⟩,(R (R Z2143 u44 44) u58 58),Z2756⟩,⟨⟨Z480,Z3591,Z480,Z480⟩,⟨(R u96 Z1564 96),Z4115,(R u96 Z1564 96),(R u96 Z1564 96)⟩,(R Z2299 u61 61),Z2866⟩,⟨⟨(R u70 Z676 70),Z3765,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u107 Z1789 107),(R Z2404 u43 43),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u6 Z1077 6),Z3911,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1958,Z2603,(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3436,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1428,(R Z4043 u84 84),Z1428,Z1428⟩,(R u107 Z2197 107),(R u114 Z2791 114)⟩,⟨⟨(R Z549 u44 44),Z3641,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u96 Z1619 96),Z4143,(R u96 Z1619 96),(R u96 Z1619 96)⟩,Z2328,Z2902⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1831,(R u107 Z2425 107),Z3100⟩,⟨⟨(R (R Z1158 u83 83) u85 85),Z3949,(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,(R u71 Z1997 71),(R (R Z2646 u83 83) u113 113),Z3292⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3508,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1478 u85 85),(R Z4062 u90 90),(R Z1478 u85 85),(R Z1478 u85 85)⟩,(R u107 Z2222 107),Z2819⟩,⟨⟨Z584,Z3670,Z584,Z584⟩,⟨(R u96 Z1639 96),Z4165,(R u96 Z1639 96),(R u96 Z1639 96)⟩,Z2346,(R u121 Z2930 121)⟩,⟨⟨(R u96 Z775 96),Z3841,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1869,Z2464,Z3158⟩,⟨⟨(R u57 Z1235 57),(R Z3983 u90 90),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2028,Z2679,(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3351,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1345,Z4009,Z1345,Z1345⟩,(R u121 (R u107 Z2093 107) 121),(R Z2725 u61 61)⟩,⟨⟨Z433,Z3568,Z433,Z433⟩,⟨Z1546,Z4088,Z1546,Z1546⟩,Z2269,Z2849⟩,⟨⟨(R u6 Z648 6),Z3750,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u114 Z1733 114),Z2377,(R u121 Z3026 121)⟩,⟨⟨Z976,Z3882,Z976,Z976⟩,(R u6 Z1925 6),(R u114 Z2579 114),Z3208⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3410,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1384,Z4028,Z1384,Z1384⟩,Z2152,Z2767⟩,⟨⟨Z506,Z3602,Z506,Z506⟩,⟨(R u96 Z1569 96),Z4120,(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2304,Z2882⟩,⟨⟨Z686,Z3774,Z686,Z686⟩,Z1806,Z2411,Z3083⟩,⟨⟨(R u7 Z1116 7),Z3923,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1968 7),Z2616,Z3245⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3443,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1436,(R Z4047 u84 84),Z1436,Z1436⟩,(R u107 Z2203 107),Z2806⟩,⟨⟨(R Z553 u44 44),Z3647,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u96 Z1623 96),Z4153,(R u96 Z1623 96),(R u96 Z1623 96)⟩,Z2332,Z2907⟩,⟨⟨(R u71 Z726 71),Z3825,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1841,Z2437,Z3104⟩,⟨⟨Z1170,Z3961,Z1170,Z1170⟩,(R u71 Z2003 71),Z2654,Z3296⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3514,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1486,Z4068,Z1486,Z1486⟩,(R u107 Z2253 107),Z2824⟩,⟨⟨Z599,Z3690,Z599,Z599⟩,(R u1 Z1650 1),Z2356,(R u121 Z2937 121)⟩,⟨⟨(R u96 Z784 96),Z3860,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1881,Z2470,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z1292 u58 58),Z3987,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2042,(R u114 Z2687 114),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1354,Z4013,Z1354,Z1354⟩,Z2122,(R Z2747 u113 113)⟩,⟨⟨Z442,Z3574,Z442,Z442⟩,⟨Z1552,Z4105,Z1552,Z1552⟩,Z2278,Z2855⟩,⟨⟨Z656,Z3756,Z656,Z656⟩,Z1747,Z2382,(R u121 Z3036 121)⟩,⟨⟨Z1019,Z3886,Z1019,Z1019⟩,(R u70 Z1941 70),(R u114 (R u82 Z2583 82) 114),Z3228⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3422,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1391,(R (R Z4032 u84 84) u90 90),Z1391,Z1391⟩,Z2161,(R Z2779 u50 50)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3610,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1573,Z4134,Z1573,Z1573⟩,Z2313,Z2887⟩,⟨⟨(R u7 Z695 7),Z3789,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1821 u44 44),(R u107 Z2415 107),Z3090⟩,⟨⟨(R u7 Z1124 7),Z3933,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1976 7),Z2620,Z3253⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3463,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1450 u61 61),(R Z4052 u90 90),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u107 Z2211 107),Z2810⟩,⟨⟨Z569,Z3654,Z569,Z569⟩,⟨(R u96 Z1627 96),Z4157,(R u96 Z1627 96),(R u96 Z1627 96)⟩,Z2336,Z2911⟩,⟨⟨(R u71 Z732 71),Z3829,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1848,(R (R Z2456 u44 44) u64 64),(R u121 Z3138 121)⟩,⟨⟨(R Z1189 u32 32),Z3971,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z2013,Z2664,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3521,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1491,Z4073,Z1491,Z1491⟩,(R u107 Z2257 107),Z2835⟩,⟨⟨Z610,Z3708,Z610,Z610⟩,(R u1 Z1658 1),Z2360,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z907,Z3864,Z907,Z907⟩,(R (R Z1901 u69 69) u97 97),Z2476,Z3187⟩,⟨⟨Z1322,Z3993,Z1322,Z1322⟩,Z2051,Z2701,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3328,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1333,Z4000,Z1333,Z1333⟩,Z2064,Z2710⟩,⟨⟨(R u1 Z386 1),Z3534,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u96 Z1510 96),Z4079,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2262,Z2840⟩,⟨⟨Z633,Z3733,Z633,Z633⟩,Z1695,Z2366,Z2999⟩,⟨⟨Z956,Z3875,Z956,Z956⟩,(R u6 Z1914 6),Z2486,Z3198⟩⟩,⟨⟨⟨Z164,Z3384,Z164,Z164⟩,⟨(R Z1373 u83 83),Z4018,(R Z1373 u83 83),(R Z1373 u83 83)⟩,(R (R Z2140 u44 44) u58 58),(R (R Z2752 u85 85) u113 113)⟩,⟨⟨Z474,Z3581,Z474,Z474⟩,⟨(R u96 Z1561 96),Z4111,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2287,Z2860⟩,⟨⟨(R u70 Z670 70),Z3761,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u107 Z1777 107),Z2392,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R u6 Z1067 6),(R Z3905 u84 84),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1950 70),Z2594,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3432,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1411,(R Z4039 u84 84),Z1411,Z1411⟩,Z2167,(R u114 Z2785 114)⟩,⟨⟨Z533,Z3632,Z533,Z533⟩,⟨(R u96 Z1615 96),Z4139,(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2325,Z2894⟩,⟨⟨(R u7 Z704 7),Z3805,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1826,(R u107 Z2421 107),Z3097⟩,⟨⟨(R u71 Z1144 71),Z3943,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z1991 71),(R (R Z2643 u83 83) u113 113),Z3262⟩⟩,⟨⟨⟨Z315,Z3501,Z315,Z315⟩,⟨(R (R Z1475 u85 85) u89 89),(R Z4059 u90 90),(R (R Z1475 u85 85) u89 89),(R (R Z1475 u85 85) u89 89)⟩,(R u107 Z2219 107),Z2815⟩,⟨⟨Z578,Z3663,Z578,Z578⟩,⟨(R u96 Z1636 96),Z4162,(R u96 Z1636 96),(R u96 Z1636 96)⟩,Z2342,(R u57 Z2927 57)⟩,⟨⟨(R Z760 u32 32),Z3837,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1855,(R (R Z2461 u44 44) u64 64),(R u121 Z3149 121)⟩,⟨⟨(R u57 Z1226 57),Z3980,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2022,(R u114 Z2675 114),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3337,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1341,Z4006,Z1341,Z1341⟩,(R u57 Z2081 57),(R Z2721 u61 61)⟩,⟨⟨Z425,Z3563,Z425,Z425⟩,⟨(R (R Z1532 u86 86) u90 90),Z4085,(R (R Z1532 u86 86) u90 90),(R (R Z1532 u86 86) u90 90)⟩,Z2266,Z2845⟩,⟨⟨(R u6 Z642 6),Z3742,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1718 u50 50),Z2371,(R u57 Z3010 57)⟩,⟨⟨(R Z972 u18 18),Z3879,(R Z972 u18 18),(R Z972 u18 18)⟩,(R u6 Z1921 6),(R u57 Z2505 57),Z3205⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3390,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1378,Z4024,Z1378,Z1378⟩,Z2144,Z2757⟩,⟨⟨Z486,Z3593,Z486,Z486⟩,⟨(R u96 Z1565 96),Z4117,(R u96 Z1565 96),(R u96 Z1565 96)⟩,(R Z2300 u61 61),Z2871⟩,⟨⟨(R u70 Z677 70),Z3767,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1795 u67 67) u97 97),(R Z2408 u43 43),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z1079 u18 18),Z3915,(R Z1079 u18 18),(R Z1079 u18 18)⟩,(R u7 Z1962 7),Z2607,Z3239⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3437,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1430,(R Z4044 u84 84),Z1430,Z1430⟩,(R u107 Z2198 107),Z2793⟩,⟨⟨(R Z550 u44 44),Z3642,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u96 Z1620 96),Z4144,(R u96 Z1620 96),(R u96 Z1620 96)⟩,Z2329,Z2903⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1832,(R u107 Z2427 107),Z3101⟩,⟨⟨Z1163,Z3951,Z1163,Z1163⟩,(R u71 Z1999 71),Z2647,Z3293⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3509,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1479 u85 85) u89 89),Z4063,(R (R Z1479 u85 85) u89 89),(R (R Z1479 u85 85) u89 89)⟩,(R u107 Z2250 107),Z2820⟩,⟨⟨Z587,Z3680,Z587,Z587⟩,⟨(R u1 Z1644 1),Z4166,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2348,(R u121 Z2931 121)⟩,⟨⟨(R u96 Z777 96),Z3854,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1874 u5 5),Z2465,Z3178⟩,⟨⟨Z1275,(R Z3984 u90 90),Z1275,Z1275⟩,Z2033,Z2681,(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1346,Z4010,Z1346,Z1346⟩,(R u121 Z2096 121),(R Z2726 u61 61)⟩,⟨⟨Z434,Z3569,Z434,Z434⟩,⟨Z1547,Z4089,Z1547,Z1547⟩,Z2275,Z2850⟩,⟨⟨(R u6 Z650 6),Z3752,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u114 Z1736 114),Z2379,(R u121 Z3027 121)⟩,⟨⟨(R Z977 u18 18),Z3883,(R Z977 u18 18),(R Z977 u18 18)⟩,(R u70 Z1935 70),(R u114 (R u82 Z2580 82) 114),Z3209⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3413,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1385,Z4029,Z1385,Z1385⟩,Z2154,Z2768⟩,⟨⟨(R u107 Z507 107),Z3606,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u96 Z1570 96),Z4121,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2305,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z688 7),Z3784,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1811,Z2412,Z3084⟩,⟨⟨(R u7 Z1118 7),Z3927,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1971 7),Z2617,Z3246⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3445,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1440,(R Z4048 u90 90),Z1440,Z1440⟩,(R u107 Z2205 107),Z2807⟩,⟨⟨Z556,Z3651,Z556,Z556⟩,⟨(R u96 Z1624 96),Z4154,(R u96 Z1624 96),(R u96 Z1624 96)⟩,Z2333,Z2908⟩,⟨⟨(R u71 Z727 71),Z3826,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1842,Z2439,(R u121 Z3132 121)⟩,⟨⟨Z1176,Z3963,Z1176,Z1176⟩,(R u71 Z2004 71),Z2655,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3515,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1487,Z4069,Z1487,Z1487⟩,(R u107 Z2254 107),Z2829⟩,⟨⟨(R Z601 u5 5),Z3696,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u1 Z1653 1),Z2357,(R u121 Z2940 121)⟩,⟨⟨Z787,Z3861,Z787,Z787⟩,Z1886,Z2471,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R Z1293 u18 18) u58 58),Z3988,(R (R Z1293 u18 18) u58 58),(R (R Z1293 u18 18) u58 58)⟩,Z2045,Z2690,Z3318⟩⟩⟩,⟨⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨(R (R Z1369 u83 83) u89 89),Z4014,(R (R Z1369 u83 83) u89 89),(R (R Z1369 u83 83) u89 89)⟩,Z2124,(R (R Z2748 u85 85) u113 113)⟩,⟨⟨Z443,Z3575,Z443,Z443⟩,⟨Z1553,Z4107,Z1553,Z1553⟩,Z2280,Z2856⟩,⟨⟨(R u70 Z661 70),Z3757,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1749,Z2384,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z3895,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R u70 Z1944 70),(R u114 (R u82 Z2585 82) 114),Z3230⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3424,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1395,(R Z4033 u84 84),Z1395,Z1395⟩,Z2163,(R u114 Z2780 114)⟩,⟨⟨Z527,Z3611,Z527,Z527⟩,⟨Z1575,Z4135,Z1575,Z1575⟩,Z2317,Z2888⟩,⟨⟨(R u7 Z697 7),Z3791,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1822,Z2416,Z3092⟩,⟨⟨(R u7 Z1126 7),Z3935,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1977 7),Z2625,Z3258⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3469,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1451 u61 61),(R Z4054 u90 90),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u107 Z2214 107),Z2811⟩,⟨⟨Z574,Z3656,Z574,Z574⟩,⟨(R u96 Z1628 96),Z4158,(R u96 Z1628 96),(R u96 Z1628 96)⟩,Z2337,(R u57 Z2920 57)⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,Z1849,(R Z2457 u44 44),(R u121 Z3142 121)⟩,⟨⟨(R u96 Z1198 96),Z3973,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z2014,Z2665,Z3301⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3522,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1499,Z4074,Z1499,Z1499⟩,(R u107 Z2258 107),Z2836⟩,⟨⟨Z616,Z3710,Z616,Z616⟩,(R u1 Z1659 1),Z2361,(R u121 Z2975 121)⟩,⟨⟨Z916,Z3866,Z916,Z916⟩,(R (R Z1904 u69 69) u97 97),Z2482,Z3192⟩,⟨⟨Z1327,Z3994,Z1327,Z1327⟩,Z2054,Z2703,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3331,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1334,Z4003,Z1334,Z1334⟩,(R u57 Z2070 57),Z2712⟩,⟨⟨Z391,Z3545,Z391,Z391⟩,⟨(R u96 Z1511 96),Z4081,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2263,Z2841⟩,⟨⟨(R u6 Z635 6),Z3735,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1698,Z2367,(R u57 Z3000 57)⟩,⟨⟨Z957,Z3876,Z957,Z957⟩,(R u6 Z1915 6),Z2487,Z3199⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3385,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨(R (R Z1374 u83 83) u89 89),Z4020,(R (R Z1374 u83 83) u89 89),(R (R Z1374 u83 83) u89 89)⟩,(R (R Z2141 u44 44) u58 58),Z2753⟩,⟨⟨Z475,Z3582,Z475,Z475⟩,⟨(R u96 Z1562 96),Z4112,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2291,Z2862⟩,⟨⟨(R u70 Z673 70),Z3762,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1778,Z2396,Z3052⟩,⟨⟨(R u6 Z1071 6),(R Z3907 u90 90),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1951 70),Z2595,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3433,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u96 Z1420 96),(R Z4040 u84 84),(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2168,Z2787⟩,⟨⟨Z538,Z3633,Z538,Z538⟩,⟨(R u96 Z1616 96),Z4141,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2326,Z2895⟩,⟨⟨(R u7 Z706 7),Z3806,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1828,Z2422,Z3098⟩,⟨⟨(R u71 Z1146 71),(R Z3945 u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1993 71),(R (R Z2644 u83 83) u113 113),Z3263⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3503,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1476 u85 85) u89 89),(R Z4060 u90 90),(R (R Z1476 u85 85) u89 89),(R (R Z1476 u85 85) u89 89)⟩,(R u107 Z2220 107),Z2817⟩,⟨⟨Z579,Z3665,Z579,Z579⟩,⟨(R u96 Z1637 96),Z4163,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2343,(R u57 Z2928 57)⟩,⟨⟨(R Z763 u32 32),Z3839,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1860,Z2462,(R u121 Z3150 121)⟩,⟨⟨(R u57 Z1229 57),(R Z3981 u84 84),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2023,(R u114 Z2676 114),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1342,Z4007,Z1342,Z1342⟩,(R u57 Z2083 57),(R Z2722 u61 61)⟩,⟨⟨Z427,Z3564,Z427,Z427⟩,⟨Z1534,Z4086,Z1534,Z1534⟩,Z2267,Z2846⟩,⟨⟨(R u6 Z644 6),Z3746,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1730,Z2372,(R u57 Z3012 57)⟩,⟨⟨(R Z973 u18 18),Z3880,(R Z973 u18 18),(R Z973 u18 18)⟩,(R u6 Z1923 6),(R (R Z2511 u17 17) u50 50),Z3206⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3401,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1379,Z4026,Z1379,Z1379⟩,Z2145,Z2761⟩,⟨⟨(R Z496 u43 43),Z3595,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u96 Z1566 96),Z4118,(R u96 Z1566 96),(R u96 Z1566 96)⟩,(R Z2301 u61 61),(R Z2880 u64 64)⟩,⟨⟨(R u70 Z679 70),Z3771,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1799,(R u107 Z2409 107),(R (R Z3076 u44 44) u58 58)⟩,⟨⟨Z1110,Z3917,Z1110,Z1110⟩,(R u7 Z1965 7),Z2610,Z3240⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3439,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1431,(R Z4045 u84 84),Z1431,Z1431⟩,(R u107 Z2200 107),(R u114 Z2796 114)⟩,⟨⟨(R Z551 u44 44),Z3644,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u96 Z1621 96),Z4145,(R u96 Z1621 96),(R u96 Z1621 96)⟩,Z2330,Z2904⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1833,Z2432,Z3102⟩,⟨⟨Z1164,Z3955,Z1164,Z1164⟩,(R u71 Z2000 71),Z2652,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3510,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1480 u85 85) u89 89),Z4065,(R (R Z1480 u85 85) u89 89),(R (R Z1480 u85 85) u89 89)⟩,(R u107 Z2251 107),Z2821⟩,⟨⟨Z590,Z3684,Z590,Z590⟩,⟨(R u1 Z1647 1),Z4167,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2351,(R u121 Z2933 121)⟩,⟨⟨Z778,Z3858,Z778,Z778⟩,(R Z1875 u5 5),Z2467,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z1290 u18 18),Z3985,(R Z1290 u18 18),(R Z1290 u18 18)⟩,Z2035,(R u114 Z2684 114),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1347,Z4011,Z1347,Z1347⟩,(R u121 (R u107 Z2102 107) 121),Z2728⟩,⟨⟨Z437,Z3570,Z437,Z437⟩,⟨Z1549,Z4102,Z1549,Z1549⟩,Z2276,Z2853⟩,⟨⟨(R u6 Z651 6),Z3754,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1741 u66 66) u97 97),Z2380,(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨Z1008,Z3884,Z1008,Z1008⟩,(R u70 Z1938 70),(R u114 Z2581 114),Z3210⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1389,Z4030,Z1389,Z1389⟩,Z2155,(R Z2776 u50 50)⟩,⟨⟨(R u107 Z510 107),Z3608,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1571,Z4122,Z1571,Z1571⟩,Z2306,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z691 7),Z3786,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1812,(R u107 Z2413 107),Z3085⟩,⟨⟨(R u7 Z1120 7),Z3929,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1973 7),Z2618,Z3247⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3446,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1442,(R Z4049 u90 90),Z1442,Z1442⟩,(R u107 Z2206 107),Z2808⟩,⟨⟨Z565,Z3652,Z565,Z565⟩,⟨(R u96 Z1625 96),Z4155,(R u96 Z1625 96),(R u96 Z1625 96)⟩,Z2334,Z2909⟩,⟨⟨(R u71 Z729 71),Z3827,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1846,Z2444,(R u121 Z3136 121)⟩,⟨⟨(R Z1184 u32 32),Z3967,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z2005,Z2656,Z3298⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3517,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1488,Z4071,Z1488,Z1488⟩,(R u107 Z2255 107),Z2833⟩,⟨⟨(R Z602 u5 5),Z3701,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u1 Z1655 1),Z2358,(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨⟨Z903,Z3862,Z903,Z903⟩,Z1892,Z2473,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z1294 u18 18) u58 58),Z3991,(R (R Z1294 u18 18) u58 58),(R (R Z1294 u18 18) u58 58)⟩,Z2048,(R Z2698 u84 84),Z3319⟩⟩⟩,⟨⟨⟨⟨Z161,Z3378,Z161,Z161⟩,⟨(R (R Z1370 u83 83) u89 89),(R Z4015 u84 84),(R (R Z1370 u83 83) u89 89),(R (R Z1370 u83 83) u89 89)⟩,Z2126,(R (R Z2749 u85 85) u113 113)⟩,⟨⟨Z460,Z3577,Z460,Z460⟩,⟨(R Z1555 u32 32),Z4108,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2281,Z2857⟩,⟨⟨(R u70 Z664 70),Z3758,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1752,Z2385,(R u121 Z3038 121)⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z3899,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,(R u70 Z1946 70),(R u114 (R u82 Z2586 82) 114),Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3425,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1400 u32 32),(R Z4034 u84 84),(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2164,Z2781⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,⟨Z1576,Z4136,Z1576,Z1576⟩,Z2320,Z2889⟩,⟨⟨(R u7 Z700 7),Z3792,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1823 u44 44),Z2418,Z3094⟩,⟨⟨(R u7 Z1127 7),Z3937,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1978 7),Z2626,Z3259⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3470,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1452 u61 61),(R Z4055 u90 90),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u107 Z2216 107),Z2812⟩,⟨⟨Z575,Z3658,Z575,Z575⟩,⟨(R u96 Z1629 96),Z4159,(R u96 Z1629 96),(R u96 Z1629 96)⟩,Z2339,(R u57 Z2921 57)⟩,⟨⟨Z739,Z3831,Z739,Z739⟩,Z1850,(R (R Z2458 u44 44) u64 64),(R u121 Z3143 121)⟩,⟨⟨(R (R Z1212 u84 84) u86 86),Z3975,(R (R Z1212 u84 84) u86 86),(R (R Z1212 u84 84) u86 86)⟩,Z2016,Z2666,Z3302⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1500,Z4075,Z1500,Z1500⟩,(R u107 Z2259 107),Z2837⟩,⟨⟨Z622,Z3712,Z622,Z622⟩,Z1661,Z2362,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z919 u17 17),Z3868,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1905,Z2483,Z3193⟩,⟨⟨Z1328,Z3997,Z1328,Z1328⟩,Z2059,Z2704,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1336,Z4004,Z1336,Z1336⟩,(R u57 Z2072 57),Z2713⟩,⟨⟨Z421,Z3546,Z421,Z421⟩,⟨Z1517,Z4082,Z1517,Z1517⟩,Z2264,Z2843⟩,⟨⟨(R u6 Z638 6),Z3737,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1704,Z2368,(R u57 Z3001 57)⟩,⟨⟨Z958,Z3877,Z958,Z958⟩,(R u6 Z1918 6),(R u57 Z2499 57),Z3200⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3386,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z1375,Z4021,Z1375,Z1375⟩,(R Z2142 u58 58),Z2755⟩,⟨⟨Z477,Z3589,Z477,Z477⟩,⟨(R u96 Z1563 96),Z4114,(R u96 Z1563 96),(R u96 Z1563 96)⟩,(R Z2297 u61 61),Z2863⟩,⟨⟨(R u70 Z674 70),Z3763,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u107 Z1780 107),Z2398,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R u6 Z1073 6),Z3909,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1952,Z2601,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3434,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1425 u84 84) u90 90),(R Z4042 u84 84),(R (R Z1425 u84 84) u90 90),(R (R Z1425 u84 84) u90 90)⟩,Z2169,(R u114 Z2790 114)⟩,⟨⟨Z544,Z3635,Z544,Z544⟩,⟨(R u96 Z1617 96),Z4142,(R u96 Z1617 96),(R u96 Z1617 96)⟩,Z2327,Z2901⟩,⟨⟨Z709,Z3810,Z709,Z709⟩,Z1830,Z2424,Z3099⟩,⟨⟨(R u71 Z1156 71),(R Z3947 u90 90),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1994 71),(R Z2645 u83 83),Z3291⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1477 u89 89),(R Z4061 u90 90),(R Z1477 u89 89),(R Z1477 u89 89)⟩,(R u107 Z2221 107),Z2818⟩,⟨⟨Z580,Z3666,Z580,Z580⟩,⟨(R u96 Z1638 96),Z4164,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2345,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u96 Z771 96),Z3840,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1866,Z2463,Z3155⟩,⟨⟨(R u57 Z1232 57),(R Z3982 u84 84),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2025,Z2678,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1344,Z4008,Z1344,Z1344⟩,(R Z2086 u43 43),(R Z2724 u61 61)⟩,⟨⟨Z431,Z3566,Z431,Z431⟩,⟨Z1545,Z4087,Z1545,Z1545⟩,Z2268,Z2847⟩,⟨⟨(R u6 Z647 6),Z3749,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u114 Z1731 114),Z2374,(R u57 Z3014 57)⟩,⟨⟨(R Z975 u18 18),Z3881,(R Z975 u18 18),(R Z975 u18 18)⟩,(R u6 Z1924 6),(R u114 Z2578 114),Z3207⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3408,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1383,Z4027,Z1383,Z1383⟩,Z2148,Z2762⟩,⟨⟨(R Z500 u43 43),Z3596,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u96 Z1567 96),Z4119,(R u96 Z1567 96),(R u96 Z1567 96)⟩,(R Z2302 u61 61),(R Z2881 u64 64)⟩,⟨⟨Z682,Z3773,Z682,Z682⟩,Z1800,Z2410,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z1113 7),Z3921,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u7 Z1967 7),Z2615,Z3241⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3441,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1434,(R Z4046 u84 84),Z1434,Z1434⟩,(R u107 Z2201 107),(R Z2803 u86 86)⟩,⟨⟨(R Z552 u44 44),Z3645,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u96 Z1622 96),Z4146,(R u96 Z1622 96),(R u96 Z1622 96)⟩,Z2331,Z2906⟩,⟨⟨(R u71 Z723 71),Z3824,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1836,Z2435,Z3103⟩,⟨⟨Z1167,Z3957,Z1167,Z1167⟩,(R u71 Z2002 71),Z2653,Z3295⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3512,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1481,Z4066,Z1481,Z1481⟩,(R u107 Z2252 107),Z2823⟩,⟨⟨Z596,Z3689,Z596,Z596⟩,(R u1 Z1649 1),Z2354,(R u121 Z2935 121)⟩,⟨⟨(R u96 Z781 96),Z3859,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1880,Z2469,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z1291 u18 18) u58 58),Z3986,(R (R Z1291 u18 18) u58 58),(R (R Z1291 u18 18) u58 58)⟩,Z2038,(R u114 Z2685 114),Z3311⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1348,Z4012,Z1348,Z1348⟩,Z2117,Z2729⟩,⟨⟨Z440,Z3572,Z440,Z440⟩,⟨Z1550,Z4104,Z1550,Z1550⟩,Z2277,Z2854⟩,⟨⟨(R u6 Z653 6),Z3755,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1746,Z2381,(R u121 Z3029 121)⟩,⟨⟨Z1013,Z3885,Z1013,Z1013⟩,(R u70 Z1940 70),(R u114 (R u82 Z2582 82) 114),Z3211⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3417,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1390,Z4031,Z1390,Z1390⟩,Z2158,(R Z2778 u50 50)⟩,⟨⟨(R u107 Z519 107),Z3609,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1572,Z4132,Z1572,Z1572⟩,Z2311,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z694 7),Z3787,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1820 u44 44),(R u107 Z2414 107),Z3087⟩,⟨⟨(R u7 Z1122 7),Z3931,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1974 7),Z2619,Z3251⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3458,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1445,(R Z4051 u90 90),Z1445,Z1445⟩,(R u107 Z2209 107),Z2809⟩,⟨⟨Z566,Z3653,Z566,Z566⟩,⟨(R u96 Z1626 96),Z4156,(R u96 Z1626 96),(R u96 Z1626 96)⟩,Z2335,Z2910⟩,⟨⟨(R u71 Z730 71),Z3828,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1847,Z2450,(R u121 Z3137 121)⟩,⟨⟨(R Z1187 u32 32),Z3969,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z2011,Z2657,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3519,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1490,Z4072,Z1490,Z1490⟩,(R u107 Z2256 107),Z2834⟩,⟨⟨Z609,Z3707,Z609,Z609⟩,(R u1 Z1656 1),Z2359,(R u121 Z2973 121)⟩,⟨⟨Z905,Z3863,Z905,Z905⟩,(R (R Z1900 u69 69) u97 97),Z2474,Z3186⟩,⟨⟨(R (R Z1295 u18 18) u58 58),Z3992,(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,Z2049,Z2700,Z3320⟩⟩⟩,⟨⟨⟨⟨Z162,Z3380,Z162,Z162⟩,⟨(R Z1371 u89 89),(R Z4016 u90 90),(R Z1371 u89 89),(R Z1371 u89 89)⟩,Z2135,(R Z2750 u85 85)⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3578,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,⟨(R Z1558 u32 32),Z4109,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2283,Z2858⟩,⟨⟨(R u70 Z667 70),Z3759,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1768 u43 43),Z2386,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R u6 Z1060 6),Z3900,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1947 70),(R u114 (R u82 Z2587 82) 114),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3427,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u96 Z1407 96),(R Z4036 u84 84),(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2165,Z2782⟩,⟨⟨Z529,Z3620,Z529,Z529⟩,⟨Z1578,Z4137,Z1578,Z1578⟩,Z2323,Z2890⟩,⟨⟨(R u7 Z701 7),Z3801,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1824 u44 44),(R u107 Z2419 107),Z3095⟩,⟨⟨(R u7 Z1129 7),Z3939,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1979,(R Z2641 u113 113),Z3260⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3471,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1453 u61 61),(R Z4057 u90 90),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u107 Z2217 107),Z2813⟩,⟨⟨Z576,Z3660,Z576,Z576⟩,⟨(R u96 Z1634 96),Z4160,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2340,(R u57 Z2922 57)⟩,⟨⟨Z746,Z3833,Z746,Z746⟩,Z1851,(R Z2459 u64 64),(R u121 Z3144 121)⟩,⟨⟨(R u57 Z1220 57),Z3977,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2017,Z2667,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3530,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1502 u32 32),Z4076,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2260,Z2838⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3713,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1693,Z2363,(R u121 Z2978 121)⟩,⟨⟨(R Z921 u17 17),Z3873,(R Z921 u17 17),(R Z921 u17 17)⟩,(R u6 Z1909 6),Z2484,Z3194⟩,⟨⟨Z1330,Z3998,Z1330,Z1330⟩,Z2060,Z2706,Z3324⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2300978 ok2300978)
