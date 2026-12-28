import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1831831 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (lf 3154468903) (lf 129207314784459) (lf 16175145161)) (node (node (lf 14429642899) (lf 3375485) (lf 14429642899) (lf 14429642899)) (lf 12819259543) (lf 6107586579) (lf 132507192058063)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (lf 106115557138605) (lf 68725718605853) (lf 8523849851)) (node (lf 1324114368627269666) (lf 14161600707) (lf 123709890961569) (lf 3326221))) (node (node (node (lf 1417373) (lf 3408215) (lf 1417373) (lf 1417373)) (lf 35737416622121) (lf 14027432133) (lf 1071986469458690218)) (node (node (lf 119307817394325) (lf 105563317338136) (lf 119307817394325) (lf 119307817394325)) (lf 12953526441) (lf 122610110881991) (lf 1974385)) (node (node (lf 14966841503) (lf 139651399532616) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 1135030266232406172) (lf 139104127525053)) (node (lf 89464347826474012186542088) (lf 56630687899719) (lf 1859747) (lf 3277079))) (node (node (node (lf 82814444134824463330082835) (lf 3539297) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1080969475564880044) (lf 14027448519) (lf 132507057873069)) (node (node (lf 120407194837147) (lf 119858042454056) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648923) (lf 15101272279) (lf 1085498367919390896)) (node (node (lf 1008911880453079196) (lf 123159932829786) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12819325087) (lf 123710025195735) (lf 17114710206)) (node (lf 129204361732267) (lf 1035945575865450695) (lf 129757540286628) (lf 3178789))) (node (node (node (lf 99516339658901) (lf 3408241) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 62128917192781) (lf 69826572574827)) (node (node (lf 85837127663781805736280084) (lf 131953475846196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860061) (lf 121510733439179) (lf 111830139851395718072385586)) (node (node (lf 29139809902627) (lf 139653681234026) (lf 29139809902627) (lf 29139809902627)) (lf 7121298999747529801888) (lf 8265145767599913156766) (lf 3195139)) (node (lf 90673421238059478307651620) (lf 119310502109321) (lf 1908841) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 981897982156300482) (lf 16175145161)) (node (node (lf 18143619768341) (lf 3473789) (lf 18143619768341) (lf 18143619768341)) (lf 101167016493206) (lf 14698569923) (lf 140203773485287)) (node (node (lf 6375596055) (lf 128655746220096) (lf 6375596055) (lf 6375596055)) (lf 139101174472861) (lf 12839492372788972978204) (lf 8523833451)) (node (lf 127005338443943) (lf 1613893) (lf 1013431976714698912) (lf 3260687))) (node (node (node (lf 385055) (lf 3539287) (lf 385055) (lf 385055)) (lf 62125695672361) (lf 15906480325) (lf 1941613)) (node (node (lf 7969822186296669536392) (lf 119856968712216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515673) (lf 118211661586583) (lf 70926084186193)) (node (node (lf 53328528793625) (lf 1884262) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705567) (lf 53332690001999) (lf 139104060407996)) (node (lf 128104984289445) (lf 113812943986883) (lf 15772442819) (lf 3473689))) (node (node (node (lf 10403111059) (lf 3424615) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 14966972619) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 131952670539816) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844221098) (lf 15101272217) (lf 1007733)) (node (node (lf 2885984291) (lf 139652607492186) (lf 2885984291) (lf 2885984291)) (lf 17114325167) (lf 123710025162959) (lf 70927023841393)) (node (lf 129204361715875) (lf 99135754527527676485877828) (lf 61029808365607) (lf 3375401))) (node (node (node (lf 98966516727957) (lf 3506545) (lf 98966516727957) (lf 98966516727957)) (lf 93091568025198314593337380) (lf 12396716473473078771788) (lf 69826572574799)) (node (node (lf 14832345243) (lf 109963645616186) (lf 14832345243) (lf 14832345243)) (lf 68723839311917) (lf 122610245066907) (lf 15168323762)) (node (lf 1315079681447600162) (lf 869299194036617376) (lf 53332690051105) (lf 3449251)) (node (lf 15906218155) (lf 8560262142083443769480) (lf 62129453998121) (lf 3391803)))) (node (node (node (node (lf 40134926082057) (lf 3424585) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 5436448837) (lf 59930565173291)) (node (node (lf 48929945329673) (lf 3383707) (lf 48929945329673) (lf 48929945329673)) (lf 35737953542185) (lf 52232641372183) (lf 140203773485231)) (node (node (lf 10805829783) (lf 1638472) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697964) (lf 139103053766861) (lf 8255266875)) (node (lf 15503515811) (lf 13758963909) (lf 7181492323) (lf 3178773))) (node (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (lf 11216124835161333678124) (lf 5436465223) (lf 68726792478797)) (node (node (lf 50029725442067) (lf 138548666662936) (lf 50029725442067) (lf 50029725442067)) (lf 12953526441) (lf 972895731106496662) (lf 111225898279995991999184944)) (node (node (lf 53330676293661) (lf 2080894) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405471) (lf 69825498701855) (lf 115457138711704186634747998)) (node (lf 8560118009301034107016) (lf 127008023060679) (lf 15638225061) (lf 3195163))) (node (node (node (lf 14161240211) (lf 3211625) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 16040845519) (lf 16175177901)) (node (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (lf 855786745484361882) (lf 52233044189211) (lf 974947)) (node (node (lf 11476967587) (lf 138553498501216) (lf 11476967587) (lf 11476967587)) (lf 35738356228129) (lf 140202833862815) (lf 70927023743041)) (node (lf 1053937981860438178) (lf 114912455614661) (lf 108203214782563297027211302) (lf 3522857))) (node (node (node (lf 47830836387863) (lf 3424627) (lf 47830836387863) (lf 47830836387863)) (lf 101716973740197) (lf 1008921229322191048) (lf 69826438324303)) (node (node (lf 12684861589) (lf 123157785346106) (lf 12684861589) (lf 12684861589)) (lf 106115557187757) (lf 999920078253801626) (lf 8523800663)) (node (lf 11611218085) (lf 5033730115) (lf 106390194929471084095471648) (lf 3383707)) (node (lf 12684992677) (lf 58829979623499) (lf 1908967) (lf 3277119)))) (node (node (node (node (lf 11275534473) (lf 3457359) (lf 11275534473) (lf 11275534473)) (lf 16040452263) (lf 14027432139) (lf 109412288176132714901618730)) (node (node (lf 84628054252200188107194376) (lf 3506559) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12953526453) (lf 103367511432038939215052822) (lf 9372026984762366017710)) (node (node (lf 12819095707) (lf 126457259802696) (lf 12819095707) (lf 12819095707)) (lf 9298023808193998979228) (lf 1135030266232520908) (lf 114852675792889672658419772)) (node (lf 26940786663461) (lf 47833655337027) (lf 13060772241828601151522) (lf 3293461))) (node (node (node (lf 1812111379) (lf 3440993) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 7449731143) (lf 13429734148749316948012)) (node (node (lf 50031738707987) (lf 105564391079976) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124558541550665770) (lf 53332287348809) (lf 132507192074449)) (node (node (lf 123705863954589) (lf 128657222615126) (lf 123705863954589) (lf 123705863954589)) (lf 17114341567) (lf 69825364451407) (lf 115457138711701987074490430)) (node (lf 58827831861283) (lf 127008023109831) (lf 15637979301) (lf 3408159))) (node (node (node (lf 1243008891927830546) (lf 3457387) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 1466531) (lf 62127843434569) (lf 16980484269)) (node (node (lf 6241361947) (lf 119858847760436) (lf 6241361947) (lf 6241361947)) (lf 33539064504365) (lf 104576584825608357357895706) (lf 1007699)) (node (node (lf 12013854883) (lf 138553901154406) (lf 12013854883) (lf 12013854883)) (lf 96718788228421268019740704) (lf 140202699612367) (lf 70926889394241)) (node (lf 3020251173) (lf 128107668906183) (lf 1071984270166999206) (lf 3391789))) (node (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (lf 846776247694688404) (lf 6107619411) (lf 132507192090855)) (node (node (lf 1302559) (lf 138550948364346) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 53332555817037) (lf 1900728)) (node (lf 1368103) (lf 13624713411) (lf 123710025179345) (lf 3195149)) (node (lf 1433647) (lf 113813212455107) (lf 15638257865) (lf 3440961))))) (node (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (lf 4228243499) (lf 120410416439491) (lf 1908937)) (node (node (lf 14429708439) (lf 3391869) (lf 14429708439) (lf 14429708439)) (lf 12819161239) (lf 14698602707) (lf 132507192058031)) (node (node (lf 4228112411) (lf 119859653066816) (lf 4228112411) (lf 4228112411)) (lf 106115557138589) (lf 68725987057741) (lf 8389615723)) (node (lf 11342766243) (lf 15235342531) (lf 1013431976714764496) (lf 3162383))) (node (node (node (lf 1679517) (lf 3424599) (lf 1679517) (lf 1679517)) (lf 62125695688745) (lf 14832771277) (lf 1071986469458493610)) (node (node (lf 119309428007061) (lf 109961363914776) (lf 119309428007061) (lf 119309428007061)) (lf 12953526425) (lf 122610110881943) (lf 62129856946281)) (node (node (lf 8191210140627843104918) (lf 1753174) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956079) (lf 1826911) (lf 16980476124)) (node (lf 89464347826477860678582280) (lf 56630687883331) (lf 15772475619) (lf 3375385))) (node (node (node (lf 10134659219) (lf 3195235) (lf 10134659219) (lf 10134659219)) (lf 1080969475564880040) (lf 14966989007) (lf 16980484331)) (node (node (lf 102814874558611) (lf 123156577386536) (lf 102814874558611) (lf 102814874558611)) (lf 105015911276699) (lf 14564384969) (lf 1085498367650955440)) (node (node (lf 1008911880453079192) (lf 128657491050586) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 17114325179) (lf 123710025195727) (lf 17114579134)) (node (lf 102815948431523) (lf 1035945575865442498) (lf 129757942939812) (lf 3309861))) (node (node (node (lf 85772108734610) (lf 3441009) (lf 85772108734610) (lf 85772108734610)) (lf 64325524299813) (lf 62128917192777) (lf 69826572574823)) (node (node (lf 10805813403) (lf 138550545711156) (lf 10805813403) (lf 10805813403)) (lf 35738221977645) (lf 121510733439131) (lf 1859795)) (node (node (lf 29140078338083) (lf 138554572243056) (lf 29140078338083) (lf 29140078338083)) (lf 869299194305118384) (lf 9371954918370892693662) (lf 3219847)) (node (lf 11879686315) (lf 8560262142083443769540) (lf 62129454243913) (lf 3473717)))) (node (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 1053955576194228418) (lf 16175145129)) (node (node (lf 13745439023113) (lf 3506557) (lf 13745439023113) (lf 13745439023113)) (lf 104465954029718) (lf 14698569875) (lf 131407411994831)) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (lf 139100905971885) (lf 123709890977997) (lf 8523833435)) (node (lf 15503532199) (lf 178125984538690) (lf 1013431976446263456) (lf 3293455))) (node (node (node (lf 647215) (lf 3359067) (lf 647215) (lf 647215)) (lf 62126769446957) (lf 15906611405) (lf 68727060930667)) (node (node (lf 7969822190145161576584) (lf 126454038577176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526453) (lf 122609976533143) (lf 62129722499121)) (node (node (lf 53330676293663) (lf 1917034) (lf 53330676293663) (lf 53330676293663)) (lf 11732417495893935505438) (lf 69825498701911) (lf 139104060407996)) (node (lf 8560081976655523119240) (lf 118210990497987) (lf 15772442787) (lf 3490073))) (node (node (node (lf 12013723795) (lf 3457383) (lf 12013723795) (lf 12013723795)) (lf 3557187619) (lf 16040714443) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 138549740404776) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221082) (lf 14564270233) (lf 958563)) (node (node (lf 6644080675) (lf 126458870415456) (lf 6644080675) (lf 6644080675)) (lf 17114325151) (lf 140202833862871) (lf 70927023841377)) (node (lf 129205167055019) (lf 99135754527523827993837576) (lf 61029808136231) (lf 3408169))) (node (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (lf 93091568025198314593337364) (lf 123709085573325) (lf 69826572574767)) (node (node (lf 10805813397) (lf 1523770) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 120410684874907) (lf 8389566517)) (node (lf 11342749859) (lf 869298094524989600) (lf 53332555735073) (lf 3482023)) (node (lf 11879686309) (lf 1663051) (lf 1621357445551800392) (lf 3440955)))) (node (node (node (node (lf 145140366901257) (lf 3457353) (lf 145140366901257) (lf 145140366901257)) (lf 12819226795) (lf 6241787981) (lf 59930564976683)) (node (node (lf 84628054252200188107210772) (lf 3408255) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953542169) (lf 103367511432038939215151174) (lf 140203773452495)) (node (node (lf 12819112095) (lf 117661166649416) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697948) (lf 139103053766813) (lf 8255135803)) (node (lf 15503581351) (lf 112163609419970) (lf 6913024067) (lf 3195157))) (node (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 6376005711) (lf 68726792478765)) (node (node (lf 50031738724379) (lf 139648178307096) (lf 50031738724379) (lf 50031738724379)) (lf 12953526425) (lf 999917878962077846) (lf 111225898279995991998988336)) (node (node (lf 53330676293657) (lf 119861129461846) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117051) (lf 52232909938767) (lf 115457138711704186634747966)) (node (lf 1400875) (lf 118211393151171) (lf 15235326117) (lf 3244315))) (node (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 2214830107) (lf 109963242962996) (lf 2214830107) (lf 2214830107)) (lf 1548349) (lf 51133398278171) (lf 974931)) (node (node (lf 12013838499) (lf 139653010145376) (lf 12013838499) (lf 12013838499)) (lf 96718788228421268288241712) (lf 122610245099727) (lf 70927023611969)) (node (lf 1053944579064430763) (lf 119310502125765) (lf 131407277777063) (lf 3162411))) (node (node (node (lf 1252017190694215698) (lf 3473779) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 846777897163571364) (lf 1080978823360118984) (lf 69826438324271)) (node (node (lf 14832345237) (lf 126456320278586) (lf 14832345237) (lf 14832345237)) (lf 106115557187741) (lf 990912328639266970) (lf 7986798679)) (node (lf 12148088997) (lf 5570617411) (lf 106390194929471083827036192) (lf 3211529)) (node (lf 15906218149) (lf 50033081278531) (lf 15638257865) (lf 3350935)))) (node (node (node (node (lf 13423018121) (lf 3211601) (lf 13423018121) (lf 13423018121)) (lf 16040583343) (lf 13758980293) (lf 131407546245323)) (node (node (lf 119307280507029) (lf 3539327) (lf 119307280507029) (lf 119307280507029)) (lf 12416622761) (lf 103367511432038389123694614) (lf 8855513644349823500462)) (node (node (lf 14966579355) (lf 128656283091016) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 1008927827197264028) (lf 114852675792889672658288700)) (node (lf 57727649128487) (lf 56629748359235) (lf 1892579) (lf 3162391))) (node (node (node (lf 5570207763) (lf 3473761) (lf 5570207763) (lf 5570207763)) (lf 132504104607913) (lf 7449862223) (lf 13429788191944845393964)) (node (node (lf 10404224882845128286226) (lf 109962437656616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178124558541550665754) (lf 53332287348761) (lf 1085498367919587536)) (node (node (lf 123708011454621) (lf 131955757547606) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117039) (lf 69825364451359) (lf 115457101795695841518534718)) (node (lf 10994520702001000833058) (lf 963883583378350274) (lf 129757943185604) (lf 3178785))) (node (node (node (lf 86321931657363) (lf 3309933) (lf 86321931657363) (lf 86321931657363)) (lf 1466515) (lf 62128917192783) (lf 9298240007368015970476)) (node (node (lf 2214830101) (lf 123157382692916) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 122610379350227) (lf 1007667)) (node (node (lf 15235080355) (lf 139653412798566) (lf 15235080355) (lf 15235080355)) (lf 96718788228420168508112928) (lf 140202699612319) (lf 70926084087873)) (node (lf 7315234859) (lf 128106595147913) (lf 1044962122311188646) (lf 3309873))) (node (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163456660) (lf 5839151171) (lf 132507192090831)) (node (node (lf 2214846491) (lf 139650460008506) (lf 2214846491) (lf 2214846491)) (lf 139100906021045) (lf 68725987057755) (lf 1769656)) (node (lf 56627600613411) (lf 14161584323) (lf 123710025179297) (lf 3244301)) (node (lf 3288719399) (lf 120410416455883) (lf 15638257833) (lf 3473729))))) (node (node (node (node (node (lf 141841429446674) (lf 3227973) (lf 141841429446674) (lf 141841429446674)) (lf 7449468971) (lf 129207314800843) (lf 1908905)) (node (node (lf 963857191877664914) (lf 3416479) (lf 963857191877664914) (lf 963857191877664914)) (lf 104465954128038) (lf 14430134467) (lf 140203907735759)) (node (node (lf 6375596059) (lf 123158187999296) (lf 6375596059) (lf 6375596059)) (lf 139101174472885) (lf 68725987057693) (lf 8389615707)) (node (lf 127004935774371) (lf 14161633475) (lf 8302034753247350751392) (lf 3211535))) (node (node (node (lf 1679533) (lf 3473751) (lf 1679533) (lf 1679533)) (lf 62126769446959) (lf 15906513101) (lf 1062978719843958954)) (node (node (lf 6789122479188201341064) (lf 1245208) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1581241) (lf 122609976631495) (lf 62129856946225)) (node (node (lf 1318945) (lf 1785946) (lf 1318945) (lf 1318945)) (lf 69823350956063) (lf 53332690034775) (lf 16980476092)) (node (lf 89464347826477860678565896) (lf 56630687948871) (lf 15504007363) (lf 3408153))) (node (node (node (lf 10403094675) (lf 3359079) (lf 10403094675) (lf 10403094675)) (lf 1080969475564863656) (lf 16040730831) (lf 15906726093)) (node (node (lf 120407060603027) (lf 126455112319016) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 14564384921) (lf 1085497268139327664)) (node (node (lf 1008911880453062808) (lf 131956025983066) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 140200551866543) (lf 140202833862875) (lf 140203706269886)) (node (lf 129205167038635) (lf 1646665) (lf 1892455) (lf 3227943))) (node (node (node (lf 98966248267922) (lf 3457393) (lf 98966248267922) (lf 98966248267922)) (lf 64324987297813) (lf 12396644407632502292552) (lf 62129856897103)) (node (node (lf 10537361557) (lf 139650057355316) (lf 10537361557) (lf 10537361557)) (lf 35738221977629) (lf 121510733373595) (lf 1859763)) (node (node (lf 29140078370853) (lf 139654083887216) (lf 29140078370853) (lf 29140078370853)) (lf 869299194305118368) (lf 1843297) (lf 3227907)) (node (lf 11611234469) (lf 8560226109437932765320) (lf 62129454243881) (lf 3506485)))) (node (node (node (node (lf 13020446866) (lf 3375433) (lf 13020446866) (lf 13020446866)) (lf 12819243183) (lf 5436448843) (lf 15638012073)) (node (node (lf 48930482233367) (lf 3539325) (lf 48930482233367) (lf 48930482233367)) (lf 104465551376534) (lf 981902380672499858) (lf 131407411994799)) (node (node (lf 86441664369572614550798358) (lf 138551351017536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971869) (lf 139103322218715) (lf 8523833403)) (node (lf 11745419427) (lf 13490495683) (lf 1013430876934635680) (lf 3326223))) (node (node (node (lf 148439304618014) (lf 3391835) (lf 148439304618014) (lf 148439304618014)) (lf 62126769446953) (lf 1695823) (lf 62129722712141)) (node (node (lf 1269787) (lf 128653061865496) (lf 1269787) (lf 1269787)) (lf 12416622761) (lf 999917878962176198) (lf 62129454063665)) (node (node (lf 35736342732825) (lf 1966192) (lf 35736342732825) (lf 35736342732825)) (lf 12953575611) (lf 53332690001951) (lf 2089087)) (node (lf 8560118005452542083208) (lf 127007083520195) (lf 15906709731) (lf 3522841))) (node (node (node (lf 14161207443) (lf 3506535) (lf 14161207443) (lf 14161207443)) (lf 3557187603) (lf 14966972615) (lf 16980517101)) (node (node (lf 837756402579759250) (lf 139649252048936) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 1008925627905540248) (lf 958547)) (node (node (lf 2886000675) (lf 128657893703776) (lf 2886000675) (lf 2886000675)) (lf 9371810785588751483038) (lf 123710025162911) (lf 70927023841345)) (node (lf 129205167022243) (lf 99135754527527676485877768) (lf 108203214782563847118798918) (lf 3424553))) (node (node (node (lf 17044108140563) (lf 3359091) (lf 17044108140563) (lf 17044108140563)) (lf 93091568025196665124454420) (lf 132506252353743) (lf 69826438324327)) (node (node (lf 12684894365) (lf 117660227125306) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 999920078253867210) (lf 204517485223988)) (node (lf 11611185315) (lf 1597507) (lf 106390194929471084095537232) (lf 3514795)) (node (lf 12685025453) (lf 50032947060803) (lf 1621357445551554600) (lf 3506491)))) (node (node (node (node (lf 145140367032329) (lf 3490121) (lf 145140367032329) (lf 145140367032329)) (lf 16040452267) (lf 7315497029) (lf 109412288176133265261609034)) (node (node (lf 84628054252196339615170568) (lf 3441023) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339638497305) (lf 103367511432038939215151126) (lf 140203773452463)) (node (node (lf 14966595743) (lf 119860189937736) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 139103322218701) (lf 2072701)) (node (lf 1035923583082487970) (lf 1630279) (lf 6913024035) (lf 3227925))) (node (node (node (lf 13825851550) (lf 3375457) (lf 13825851550) (lf 13825851550)) (lf 132503030849705) (lf 7449747535) (lf 68727060930637)) (node (node (lf 50029859659795) (lf 98967321215016) (lf 50029859659795) (lf 50029859659795)) (lf 12416524441) (lf 999917328870719638) (lf 111225898279995991730552880)) (node (node (lf 10625612834976808796184) (lf 123159664394326) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12953575599) (lf 69825364451415) (lf 115457138711704186634616894)) (node (lf 58827831877675) (lf 127007486173379) (lf 15906709701) (lf 3277083))) (node (node (node (lf 29138736029715) (lf 3359083) (lf 29138736029715) (lf 29138736029715)) (lf 12148170899) (lf 1712209) (lf 139104396091565)) (node (node (lf 1946378261) (lf 1474612) (lf 1946378261) (lf 1946378261)) (lf 35738222026805) (lf 104576584825608357357961290) (lf 974899)) (node (node (lf 15235063971) (lf 128658296356966) (lf 15235063971) (lf 15235063971)) (lf 96718788228421268288241696) (lf 140202699612375) (lf 70926889525345)) (node (lf 1053944578930204834) (lf 110514274869385) (lf 128108608413863) (lf 3195179))) (node (node (node (lf 1252047977422446610) (lf 3506547) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 846777897163571348) (lf 1080987069898670284) (lf 69826438291535)) (node (node (lf 14832607389) (lf 128655343566906) (lf 14832607389) (lf 14832607389)) (lf 139101174472891) (lf 999919527894007962) (lf 15638143161)) (node (lf 12148121765) (lf 6644359235) (lf 106390194929469984315408416) (lf 3227913)) (node (lf 15906349229) (lf 58829979607107) (lf 15638257833) (lf 3375425)))) (node (node (node (node (lf 13423149193) (lf 3342673) (lf 13423149193) (lf 13423149193)) (lf 8781505959783715651750) (lf 14832738507) (lf 131407546245291)) (node (node (lf 101715631349911) (lf 92369177608216) (lf 101715631349911) (lf 101715631349911)) (lf 12416622745) (lf 122610110882003) (lf 9372026984762365821102)) (node (node (lf 12819095703) (lf 131954818023496) (lf 12819095703) (lf 12819095703)) (lf 35738356244527) (lf 1135030266232520860) (lf 114852675792889672121417788)) (node (lf 57727649128485) (lf 47834058006599) (lf 1925347) (lf 3211543))) (node (node (node (lf 1812127763) (lf 3490145) (lf 1812127763) (lf 1812127763)) (lf 864788446912544936) (lf 100949364644900102929465414) (lf 16175177963)) (node (node (lf 10404368998033204142098) (lf 1376296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178115550791936065562) (lf 48934106505241) (lf 1085498367919587504)) (node (node (lf 864779649745649816) (lf 138552827412566) (lf 864779649745649816) (lf 864779649745649816)) (lf 140200686117023) (lf 69825364418639) (lf 140203773386943)) (node (lf 10994736874783114616866) (lf 1035941177416278210) (lf 129757943185572) (lf 3211553))) (node (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (lf 12550824099) (lf 53331750395977) (lf 1957999)) (node (node (lf 6241394717) (lf 126455917625396) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 122610379350219) (lf 811091)) (node (node (lf 8338730055520019054755) (lf 131957099724906) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691421857) (lf 140202699579599) (lf 3162371)) (node (lf 7315267629) (lf 119311039013061) (lf 1071984270166769830) (lf 3375413))) (node (node (node (lf 14429659287) (lf 3187075) (lf 14429659287) (lf 14429659287)) (lf 12819308711) (lf 5839151123) (lf 132507192090799)) (node (node (lf 4228128799) (lf 109964048269376) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 53332555816989) (lf 15571026104)) (node (lf 56628003282983) (lf 15235326147) (lf 123710025113761) (lf 3260685)) (node (lf 4228259887) (lf 120410282221763) (lf 128108608430249) (lf 3506497))))) (node (node (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 129207314768067) (lf 15638012073)) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (lf 104465954128022) (lf 14430134419) (lf 140203907735727)) (node (node (lf 4228112407) (lf 126456722931776) (lf 4228112407) (lf 4228112407)) (lf 139101174472877) (lf 12839366271999406604316) (lf 8389615675)) (node (lf 11745435815) (lf 8338874188302428700867) (lf 1013431976714764448) (lf 3244303))) (node (node (node (lf 13691617436) (lf 3490135) (lf 13691617436) (lf 13691617436)) (lf 35737416605737) (lf 14832738501) (lf 1071985919098699946)) (node (node (lf 7969822190145161576596) (lf 117657945423896) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515689) (lf 122609976631447) (lf 62129722695761)) (node (node (lf 35736342749209) (lf 1835104) (lf 35736342749209) (lf 35736342749209)) (lf 69823216705583) (lf 69825498701915) (lf 16980345020)) (node (lf 101716705222821) (lf 12027736550504854511682) (lf 15504007331) (lf 3424537))) (node (node (node (lf 14161191059) (lf 3408231) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 13893198023) (lf 15906726061)) (node (node (lf 120409073885339) (lf 128654135607336) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 15101272265) (lf 974965)) (node (node (lf 2617548835) (lf 138553095848026) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 123710025195679) (lf 140203706269886)) (node (lf 102816082649251) (lf 48933703852103) (lf 61029942616163) (lf 3309863))) (node (node (node (lf 98966516703378) (lf 3482023) (lf 98966516703378) (lf 98966516703378)) (lf 93089501971846011145191444) (lf 12396716465226540220488) (lf 62129856897071)) (node (node (lf 12684861595) (lf 105565599039546) (lf 12684861595) (lf 12684861595)) (lf 68723839311925) (lf 122610245066955) (lf 1728691)) (node (node (lf 1315075283132653602) (lf 139654889193596) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 869299194305052832) (lf 53332690051153) (lf 3350935)) (node (lf 12684992683) (lf 8560262138234951729288) (lf 57731273269289) (lf 3359035)))) (node (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 7315497035) (lf 1925227)) (node (node (lf 18143619751945) (lf 3359103) (lf 18143619751945) (lf 18143619751945)) (lf 1515577) (lf 1761367) (lf 140203773485263)) (node (node (lf 10805829787) (lf 139650862661696) (lf 10805829787) (lf 10805829787)) (lf 7084401006900703232156) (lf 123709890977949) (lf 8255266907)) (node (lf 127005338427555) (lf 13758931139) (lf 1859683) (lf 3358995))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 11216124826914795126824) (lf 5436465227) (lf 62129722712109)) (node (node (lf 32437673631771) (lf 131951596797976) (lf 32437673631771) (lf 32437673631771)) (lf 12416622745) (lf 999917878962176150) (lf 111225898279995991999184976)) (node (node (lf 53328528777241) (lf 2064508) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405487) (lf 69825498701903) (lf 69826438225983)) (node (lf 8560118009301034123400) (lf 127007486189767) (lf 15638225093) (lf 3162395))) (node (node (node (lf 12013756563) (lf 3539303) (lf 12013756563) (lf 12013756563)) (lf 1482931) (lf 16040714439) (lf 16175177933)) (node (node (lf 981871590655615122) (lf 102266661453876) (lf 981871590655615122) (lf 981871590655615122)) (lf 846779546229620890) (lf 1794139) (lf 958515)) (node (node (lf 11208532131) (lf 131956428636256) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 140202833862863) (lf 70927023743073)) (node (lf 837765199746654370) (lf 99135754527527676485861384) (lf 108203214782563847118798886) (lf 3457321))) (node (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (lf 93091568025198314593222676) (lf 132505178579145) (lf 61030076833839)) (node (node (lf 14832378013) (lf 119859250413626) (lf 14832378013) (lf 14832378013)) (lf 106115557187765) (lf 999920078253867162) (lf 8523800679)) (node (lf 12148056227) (lf 4765294659) (lf 106390194929471084095537184) (lf 3547567)) (node (lf 15906250925) (lf 58829040083011) (lf 16175145191) (lf 3522875)))) (node (node (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 7315628109) (lf 109412288176133265261609002)) (node (node (lf 84628054252200188107210760) (lf 3473791) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953443865) (lf 103367511405016791359471638) (lf 9372026984762366017742)) (node (node (lf 10671579287) (lf 123158724870216) (lf 10671579287) (lf 10671579287)) (lf 9298010295745849426076) (lf 139103322218653) (lf 114852675792889672658419804)) (node (lf 1384489) (lf 43435608825923) (lf 7181459523) (lf 3277077))) (node (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 7449731147) (lf 68727060930605)) (node (node (lf 50031738740763) (lf 102265856147496) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 1777753) (lf 111225898279994892218925104)) (node (node (lf 10625756967207516225564) (lf 126458199326806) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953575583) (lf 52232909938719) (lf 115457138711704186097745982)) (node (lf 58827831894059) (lf 127008023044291) (lf 15906709669) (lf 3522845))) (node (node (node (lf 29139004497941) (lf 3391851) (lf 29139004497941) (lf 29139004497941)) (lf 1532083) (lf 53331750412361) (lf 16980484301)) (node (node (lf 4093878299) (lf 117659824472116) (lf 4093878299) (lf 4093878299)) (lf 68723839311931) (lf 104576584825608357357961242) (lf 1007715)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (lf 96718788228421268288176160) (lf 122610245099679) (lf 70926889525313)) (node (lf 1053944579064422562) (lf 119311039013063) (lf 1071984270166999238) (lf 3309867))) (node (node (node (lf 10268893331) (lf 3277173) (lf 10268893331) (lf 10268893331)) (lf 828761849185206420) (lf 1728595) (lf 69826438291503)) (node (node (lf 8117414157133615939732) (lf 131953878499386) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 1810525) (lf 1900760)) (node (lf 810742502202319010) (lf 13356277955) (lf 123710025212121) (lf 3178765)) (node (lf 8707709976289488486564) (lf 12175256455500821782594) (lf 16175145191) (lf 3408193)))) (node (node (node (node (lf 147339658756124) (lf 3359063) (lf 147339658756124) (lf 147339658756124)) (lf 1450033) (lf 15906480331) (lf 1071986469458690250)) (node (node (lf 119307817394327) (lf 98966247473176) (lf 119307817394327) (lf 119307817394327)) (lf 1515701) (lf 119311441748119) (lf 9372026984762097385646)) (node (node (lf 14966579351) (lf 138551887888456) (lf 14966579351) (lf 14966579351)) (lf 35738356244511) (lf 1135028616763637916) (lf 114852675792886373586534460)) (node (lf 89464347826477860678582308) (lf 56630151028807) (lf 1859779) (lf 3227927))) (node (node (node (lf 5570256915) (lf 3514795) (lf 5570256915) (lf 5570256915)) (lf 1080961229026328744) (lf 14027448523) (lf 132507057873101)) (node (node (lf 10404369013426501148690) (lf 117659019165736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105016045559963) (lf 53332287234073) (lf 8892402629997261095088)) (node (node (lf 1008894837821505688) (lf 139652339056726) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 12819325103) (lf 69825364418591) (lf 17114710238)) (node (lf 102816082665643) (lf 1035945575462789314) (lf 127558517031076) (lf 3277089))) (node (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 62127843418185) (lf 62129856929895)) (node (node (lf 6241361941) (lf 128654940913716) (lf 6241361941) (lf 6241361941)) (lf 68723570860077) (lf 122610379350171) (lf 679987)) (node (node (lf 1351717) (lf 138554169589866) (lf 1351717) (lf 1351717)) (lf 106115557171377) (lf 140202699579551) (lf 3187075)) (node (lf 7315365933) (lf 128107668906181) (lf 1071983720075411622) (lf 3391797))) (node (node (node (lf 10671546515) (lf 3219847) (lf 10671546515) (lf 10671546515)) (lf 12819308695) (lf 6107586627) (lf 140203907735783)) (node (node (lf 6375612447) (lf 1572928) (lf 6375612447) (lf 6375612447)) (lf 139100906021021) (lf 68725718605901) (lf 15571026104)) (node (lf 56628003266595) (lf 13624729795) (lf 123709890961617) (lf 3293453)) (node (lf 7449485359) (lf 129206375243971) (lf 1974505) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p1831831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bea58cc12106992c5e231865f0bc618ac3574b1584ee09cc078806296270cdc03c8286962323d416b8908961f1d6455c4b0d8c1629ca585c349161521be43786e096172c0457d4ac78e861cfc3438afa8cff2c0433f8ac7141217dc3a0855f0942282c2ee4b098d0e2c1e1a28740960b182c581c2a70df12c062ae899e95ff2be457b8afd8e86267c57dc34b00692be634383490e812bde2af855d006927de26189f695eb157c01a4af38bfe170a578c34900692bbe01a89a30abe1d0a576c11d09692bae01a855f15d30d2c3a14ae789de13c41c2840a8f0721f43c14ae586f2102a53fc6e114fe124a571c02d00e61e2442e87a095c309241344ac58de62b1256fc70114c92b76380871695b708b435b449189220f3256cc2570dd12b5e4cb86e88f4f21ec3d34ad395a6225a56ac87b10212b4e42585cc95a31c243994acf809e0332566c59b1597093c3744ac980920b2a563c67f0e7d2b1624985cd1587212c4124ac1955e1fea55fc4b915052af65408730957717c42ec4ab985ce1bac38d4ab78b621ba255ac47914b52ace54e8a7895631ad4557c86710c92ab61d0846307912aae19087329553198c1d08aa7945e1cc2552c007001612323c3c78700592a8e507856e907b20fc41e4a698e0618ac38b48558012032c534461790aa185a550c70705ba1c6a4f3c70713cd2a7e40f8834953b1abc447c88f1537224442f4a998d3e187a54bc25105952a5651a871a952715bc38d8a91910620da547c2a901552a3632f8a8b8b221732544c4c5146d29e63848a78950f0ec42fc84c307d12a1626186fc9507118c2b64a81912a212643d884894ff2084442886e94fb08b40d14a7b845a1ac252cc2a714b129e6330873094ef122c0664a75854e0a22539c2ad0df129c6094857294df06442ef4a6d8322176a535c50d0e4d29a620584f48fff226c1aa876f8ede1ffa533c66d0b992996295873094c7118c3aa86b694c30a7c127827294bf0a9c0d849838cda173a3b0c5f70df104b609680570125186643f8760881f260c01643f78c32185c20783f694bb015c135497f82f2173a3bbc777003d1d7e3af897e94b70e8424949e38906278a189c75106421cda188c31300420c4252cc18b035d275e18489d694af109421085ba94ab1a0c0c785d894a7294c28a86570e45294e4f087230e4a145c4eb4a51884e0e4a527c0830069293652689170982244a526c4c3098e24d2525c6830d851f7e3ef88c9117600d42f1869311891f7e52585e90bce1f7c4ab4a4b923a00d42f286931231291e18386570cb2291a524c59b0b7d194e18386550ca6291e4c98027148b0c2439343078e461c9418389938a26264a521c3390e8529061d785d68fbf1a4c01a47cb8f961f7a51fc1830511204e4338812947b18a42dd4a3b83220a2251cc1f1004d28de15786fa946b273c4404a338c521aca3e5c8850f9528c62958a19145f2714249482390f6208a40fc891103d1fc611681a4865700b4195878910ba1fc23c6c30d06161e32516c3a10b99280e2ce86e8886710cc501478d8ca6009a3b3c02d0ece1e32515c2dd057528a64228891101927f624189fc944f1bbc33a8730944b0a7c37e4a2381960b42510c64f004d287e18287268fa31dbc3e847cd90f61f3250ec7690e3527e632989f88ed31da43f047cf865a1f3a50dc25706860b2a50cc52b0de21cd250bc55d142b1a4c39f4a138762175a508c731141f273c41a4a0d93fe1e92505c217006928262fb86f6940f0a7c37d4a058ae6280e21a873094030aac37d49ff910a1f7a4fec541095d27ee4e7873293f3195401347ab907e1eaa4fbc6090ded27d633685d08f5f21f43d749f38c1a274221dc73508761cca4f8c4f709dd27be01680bd0f0a1ec643f87b093db124c21c873093d70c1414c83648f9f095c143476b8f9e0d4c3b587fa93d3093c14f828693cf0b5c38d49e58ed61f3a4f1c553080a13d24f0c659004d277e33f87409107221444149dd89821bda4d3c9a7111d276e26186f693b3101c27a49d7860e009a4eac24f05360a224e9c9cf1019274615686fc939f224444749cd8aaa12d23e2c8790f8909be15286f884cf099c367826e8fcf0ae43b8c7710fcd272e15286fa902b17c437b476d8eda20524e4c6430e49271e1d28493087617324e2c82310f622524e1c2ab0df127061d885da937f1bcc23c8533074a124a4dec24f053e0a224ddc24905ba09a24dcc891108926de2138026936b132437d49a5883a26924d9c5bf0b7a10a43288026936316fc2de8429072526be22789aa935b06142fd85da90ab220444888549357086c01a49a98dd60b9c3a68718934f22443e449a5883e1c8a0dfc1bf0599268e1a38345006926862d086e8933f1a1439f484b90ce212a4b8c9710009267606584ee9337168c37449998b8216ec3028176932f122c4cac4890019264e288802693230bfc325498f85fe0bf4013498d84ba262e12f800c9313188431381f5130f107c01349858802009a4c1c7850ec7007c3b187789303197c2e7497f8eba00124bec5a9080e18924bdc005003e1d7443e87768c97192c324802685df094417782ca92f31b944b4497785ce1c624bac3b1095925ce37985cc87530ea4201838692e300b43b0887f0f0925be3c2802c8ed31da4443496d890a121c006496b80fa12c24b4c18b0bb5) (q (ReplayFast.packedGroup 6 0x22925fbc463097e15b25fac9cb11fd2fce2fb89288903120400243a786de0e9a5f8c4630cc21aba5f7c07d095d2fb60be817b12e113e623f84810b2219b412485e710fa17340be817b073e00145f0875f0f0e0ca415d82db05b21ddc27c8beb88ba15b25f4c5bf0b7607cc0bb4a5794ae11c25f3c22d06a52f9603e828697c708b44134be1890211fc05b897097bf2574231891a97bb17c42ff8bbd08c6255a0a5c14b125d2f464958a7912592ea62ce86430c3e1c8c39289a51799052e498892312822e645e888d517b625045cc8249029612dc5ea8ba5124a24a449584791771052e492814b124d21ee1c4815f1491052e1248bdb12822e6423c814b17722ea448d826f0dee2424265832105aa28645e2887a97b7167432187230e4a16ec2138bcd81ea146a5d4c47904920e842498a7f104a1e3c5e6858f1026226432687310b7619742e383890d7611541e4414b92822e640a5878f11321cd4190826f11fd052e49486f9051e11e41248493092a0e545d9865d0e62225444d87e10f161dbc1ba826f11fe0c8416a835515c209ac5c3812b029600dc5d44bd98df20aa42664bd18c062f545e84bd7953e2afa5eac927097224425e8cbd112492f4e4e2873097a311e430185ff17922f342498bcf874224425e6c78f11321cc45e5c66312592f262f88928978f28645c38bc58ede226a5e1c3a115892f062ff85bc977f08b41488352977b17c4301891897772254449889b0fc21f643b787b384d60aec5c3835501a600e407d80bd00b21e543d94bb98b2219b43f788930e612ede22783ba976b06440064bb38b3617c42eb4bb18b3616ea5d7c44108e12eb61948327081d2eae37d82a5055222825d4c6190f3a01ca5d3c7950ef52e962fc86f69747192c5d0c9d70e492e7e4988b9d8de2248a5cdc2a90df12e66386871312912e5e15986fa972b1c8c39383090c951e7e3cf8786972726941c38429084e1c8a5c8c1350eca1efa5c7c927124a14944914941971e2e444a0853512692e46293852b12652e3e4a9893f0a4a2522221c443089a0fa24c4c1cd1311116e230845b081d2e3608a813e9717085410c815c95bf063c2ef49f58c7e187a4c1c0330892189c0f481ce91231c1c38188f4910b04cc2b8487f889a0f0a43ec5910dde260a43dc8c7129a22b44848133052e0d5243cc96112ca256c43bc65f0c2921d608d80cc90e7118c00883cc90e3114434f886f805e158a436c5ab04a61ba2433c7070e0223ea42ec11f0109210e2d285d6907f0204143481982a22062419c5f90df920b620383869057180c37e41e98c3e07a4313482782660a5c1ad481983ca05da403c74b15bd1fce37789f4803f1fcc00f402d906600b23ccc8330f311df642e877c8ecb21743b2480190ba201a002c87900091e7e43c879e8f2b21e43ca477590f21dd22ccc87f0b311f5643f87d48f2721fc3c947d390fa1f4a3cdc87d0f351e2e43d878a8fdf221443741e1910a07823f4c88510591f6644287e88f1322443c44041912201023dcc8911055038640080e08f6f20043f747ad90021eb23c7c83f104d10f6433843c8ddb21dc37646e190ea1b823c5c8710dc11e2643686e08f0321cc37045999086166221ec819087907863ec81e0821b1ee408640e18f6e0382020c78f008100b63c5802c8efb1e24016401f8f02007a3bdc77b003d1d963be801e800b1d940024a9d8de22a7259ac6f31669271e37989c690ab122c42a4b6f8dd62dba176c6eb05d92c5e3aa8b1696f316745bc4adf8de22b7a096c29302590c4e386831293eb16444fa4b2984b22ca25a9c2b516a52c4e1518b1295431bac5504a558b4e29524ddc6eb137526b62d389ac93531c044d44ae58c062a123e0c41b15c91d762c98595000a059c3ae887d0f812e262ce86450b792e1e099829306a92e1607a8521004a0c625c1c4050c3d1af635e84450d892e0620285a30d16187a5bfc99709d92166433885896fb05e41ca85da96f709a43f0c87b0fc1215e29a89248f0b221442b477981c60d92175c70105da19c4016878510fe1de417586330c62007a5bcc6450c3e106c2dd4b7782360b2a049c055012518fe31f8641004d2dd60e282c88f071e0c0164b738a961d0a545c3a115152dc61e683cf06de0e2a176c50505da1c6a175c7190e2e0bb41758503003d2dbe02b82ed04d52db606f826a8eff007c419877e96d714d423c849296d31c0c5b3c62b0e312d9627d892496c71af421286c2953b1d242318a9d15bd2d8610f81b090cb2194433883a902321ec40883cc96bf131437d4b3196621aba5aeca79146a29a25adc6050df92d664b686e88c331864002480590f220125abc15902ae0b225aac88f0d612d4e00b84cb01552d463828b4f89f61c5a5a6c6290d892d2e3368730969307341644b478c5624aa564c25f15912d1624186e89687043c071813e966b2cd42e64b4185422a6a59fc60b0df12a6e30286f8908b2a6c4224b3d86d20d8c076813e967718345424b398c1a1bf259bc47912492cd636e849696671ac4598c719165f220c4304a21872216ea4c4c2d10592039c4c446518ca22882405c87d10152cb60c582849657256c3788936965306441464b2789da07d407389a5004d2c9629f873494db169c5364b2395a61cca590c5150a2e009a58fc5290ae610c42494b1d804600941874b1b8552) (ReplayFast.packedGroup 6 0x10e6176876916dd10ce297853104920b74219888711021f843b889cf04d60aec15c873300aa27ba219c52f0a62092416e8aa10e32140c1f787630efe25bc42d84330e66225444987e10fb2307415d44338ce619ac31c43ef84921f9a1ebc24905ba08c42958a19112a224c3f0882311062eec1358aa105da0f5c2818ba700b108c645284cf184e248c2918b5f0e6a1ecc47f4003800622f2092c88b107a15ba009c50317d5000e15b814b10ce000c14a828f064223fc4528b5f1246004c039c4b71755004e295832111fe0c9c194831b04920b7438a82b70026221c440888b0fc2208c4e7883d0e62049428185050462059413683d700b21e443cd878300e610e424c43d7806e11f424a42318ec608c44b740138a560c8447f832706520b7455082ed0e32140c31482eb0ec61e743de8c1b12de04d44118013113220f42b98b1f086211f403984988027004c39842eb8c6e023e496802d8bfe09ba001c003064200b425d84bf085900b625b83211755004e17583d68007133c001801305ba09243f0826b00aa2dbc570816117761f34193832908662224440888b10b21dc44e7883d07de1cc40168c1d0eee0af43e98c250f0500b63988321064e0ca412482dd0a0630042b7856d005a25bc047845b08ba1f1c3ed885318462e8a1f7c3270652092416e852f0e5e1e1c4b780050ec62e8c1f786310b2e1852219c2dd04921f84135805516de2eec5708321064e0ca455087190a0630743bb877f12f61e0c42d852f08660af43db889b0e620bac334863888671f845b785030eee1e0c29787d302c2024c0de878b05d6184c23d83730e62225c21e8457085b23fc491891101b70a9457240138fc20b74124826b099e10b4445883d0026141406d8c290add004e216888b107a22044e787710fc22eec19083270652004c118c52f180210cc2818b910ae5004e16e87e115c20584124826b17761f343be802d0f0e25bc3cb87bf0f8e1f6c42987750ec62e8c02c81350a0600ec2ba878b08b611742c88231002617aa216c2dd0fc22b840b0824904d62eec190832706522a8417687190a0630743bb87630eca1f4c3de8797026a016401d87830f1614bc04982bd0fda1edc41e889b1409024e30881bc8007133c3f58887112a30843f187dd0fca27943d585991542140c16e871905da133c049873105ba1c643148321064e0ca426782eb00060f5e47f892b054a0f5a001c32706521df44b787b500050f5e32e842d144e19a4494892d0b4617dc2eb86bb0c3e1bfc20c83d708e1024e1938329049214bc29585690efa25bc3da87a10ec6076c15e80bd182a024a2ccc8871542140c16e871905da1eea001caa10a060b7438c82ed064e0ca4124876305d605940ed81dd057a02f401f800100061e242cc85c70b92067a3ddc321099e23fc45287bb16be248a614c5230a56309e4528c19124530864438c20984b19c40de4c238cda08c42f5c5eb0302068a610c8950fd62a8428182ed064e0ca412482dd15c22eec60e81610ec61dfc15e896f0fae14bc0de82eb0e6125ee5708bbb02c225ea3ddc52b0fd60c84193832904921eec60d87631776076c3ee82bd103e02f460fc47d007a125260ec249177609ac3b280390f6a02f260dc89510721ef460d896e8f77225441c87b50f5e1df43dd852f183710cc09a85728fcf2eec0ed87e70fb9306624184c517dd28be425878093db14f44f644358a7a28bc51341258ade1cc42b68125086a0d941b4878303da1eec18b80d1026930062978c008297052c46a4c178e4e1c9432c89928297052c4934c15807a01d2609c59d0b7930460ab81ce981f154c606c3350069302e2658bf29813131458d4c0784b2096c0064c05877200d2601c3890b813006219856c97f7130c5d24bf98cc6241a5f9c6030ded2f462898a4496bf0acc5af4bbb85b20594570419d8d5e06743594baf89962e925d4c2d502560d520a5c14b0e1a24c25d1c7b10faa06f415e803901792e662ce86470b812a0e00883ce8d83166c2f785bc8297052c360892e8f67226c3b788930fb222543f0824906420b543d946c19262092426788bd1506148c298852f0a56248c2418b270a22264c5fd8a470cb223fc19082d517321b0439987f90fee1f843ec826b05760ae401c80d513df08144f74b9985aa092444a889311361f843ec876f04d60aec1a98b8706aa00e4069822100b21e543c346c18e4a0b4c4eb81ed11fe0c841a98b870e6608b4452865d125a13144fb86c1175e12b2593c7270e462c9c2774a838492133c52388ff06420b541488bbb0e691e665ca85110a262e8a27cc64b0e49052e46a814b124d066633c85d6829724c40a588bd125e2e640cc84f917321cc432e8735064223fc1378799175224aa3ccc60f0cda2fcc5e84199833213e629389248333249444c883d033213e447f892b17b62e545fc85ff0c0613dc37d892d122212dc54144f991361dbc44987d9112a1f84124832105aa0a445c382bb15c209ac15c8353016602e40b08165044206f43eb879900b106660cc8bf5098613e25dcc295114913e61248bf5096e23fc48884f917722ffa27cc899107a224c3ec8895109213e45ffc92917fb17c41374bf9854a23fa0ccc89b0ede225442487e106420b541488b8706a62b840ce822d033221f45fc86f70be217fc4ab4bfb851e0a5437d8bf9898a))) (q (ReplayFast.packedGroup 6 0x2cc44388810fc21dc44e789bb17760ae415d87bf0e66058408283ec81671c3405c80de81171c3429c843b146a037a039c92d0076159404584c90982131c5dc84b706421c344528923122214d42f4801100e6221c44488810f4e1f8456a8aaf139e04da045c32117e900ee16e870d049200ec25b84c90982131c496808b0e6a225444987e11046220c3ec8aa10e320b7c15c82bb0c6a18ac5dc824905ba03643bf87d70ef626ec1358161007206f40148c1d000a134c4918bcb1221022e5dc84150e1a022c44089cf0e62024e3318bff11fd022e38682dd0e3218ac31a82df1542067c0454091812e1eb4414408b8e1a2294488877b175a17a400888050cd2116439889d316e100ee16e870d049224b401d8735112a224c44b88830fb22abc550871905be0ae415d86350c56022c3f0824905ba09ac4dd816101b21f342b287650efe1d8c3cb87d7103606f4014802b0cd6088c1008c1d01661bdc2f086b503460044232403b925a00ec045c415052a2eaa01dc32706520b7438682490076221c44087e10ee21ee44e789bb04d62eec3988a7902c219a44b787d5037a0af406a80390ec62e8c30c84ff17c2052a01dc70d05ba1c64315863515420b7c20a8327049215940cf8bad0eca1dec3bf86690f2e1f143eb8731112a224c44b87cd0fc2208c3ec89bb04d6024c0b0803b000a016423f83f306e61e2c1ba8593087a060435386ab0346024404584970859067e19383290e1a092422e80d90fc61f744f28771139e0af439886690d4a1a8c1f78161029a067a05cc53b0a720b74386824915420b7c26884ff0a020aec3b187b712de226c3df40b3817202cc02c4205917a1c3412480030e5e30a44f78963121a0c8416a8291040927be29182b7125a27ec26084c7148a27bc4914a458a1a1c8c3938b1d03ea0c3c07380ed09e2162421f847293f724b452288150e1a23fc4948321184e198c4fd87f493df1c34124853f0a7a14d4481832105aa0a4461387f90fee1fd43f087d9139e2b841358bbb05761efc399816101aa27ba614c92f139613044918535148e2492522c28f0df51cbe3978a44979f13e428b8726948b24b447f841585221052397c003125a24bc1848a450e5e272c55ac4c112451cbe44a8bfd1092208c1848a5304de272c2f084b70e5e24a42c88bcf14cd1cbe48d872f156a2552522c70d17fa2912529c4c7139529163988a790cc625524f0c4c717e520be5298517148908161028c268f7f1c34193866b0e651df632b89e08e5f0c245238942892316443f7430993920c24529445f8b3614c220ac70d0642309c5e28734826f0f5c0088bbb0e1a14fc29e84150e6619ac3be896f0f7e20bc09b845f0922025a20ac72f175a117c3578415150508163fc87f70fea1f843ec89cf17762b8415d82050571309e16a8be6984b12e41d08c238b9a1b742494c21852e080a1d3c4bf074d307e16f82e10eee140c31a871685c31414170871a98370e2c402877a85bf0b7c31b871898070a5c099835882f716540bd85ce98032a442ba4beb824a2a825e5c39909252efe05684f4974f057c6014a8f87322a3a0fec1fd03451ed63f0826a872f132c41540938efe1f5c16e824901250dce193832905ba092414a882f16de26ec135837304621dec0b0805508b200141cb87b4840b10ec3998161020a08141f6c96f0cc20fb25c8c46311752db62de85c10c060e4a58fc76915412b4e6138924940b1da413540939376024c5024a278cea0e7c5698a26951f11ec2494a5d95422a442b64a0d89f62a82502c2bd02c206f24f7c661174625ba419c4cb106525d603e84c5151d214e2618974905f0a541eb8bbb0ec51fb619087eb85aa2efa3f3c3210e69171e2e384ec8fa718f42dd47cb8b821f1e40c86248217042c15d47bd89161eee12d86e88bd713f42f547b58ec61ddc4b7875f0cd20fcc21e47b386421e8616a8b868f3b12e42318abf01ba15ca3c8c45f0c5a1aba3bac2590c2716ac37445eb8166135a2e4c5e91505171e08d84f2826b04d43be87be8b3315cc209856e8b2f1f643fb43a780220f341d383ce88bb092422e45318be6284a297c6430e55117616d8b6c8873116c2b94433882e1d8a1f7c96f07db1f540de43d784920b6c52e4003800623520edc2df0e32076c15c437386520c9c4b7420386420b5c09983548007000c498414b87da1352001c003124d00ee3ec803a8007000c15b814b10ce080c49282eb89f6149c5508a350e69080e190892511fe13ec2938aa11102273c398826f0be217fc5e589288007000c498410b820200f405e4107820e03f404b4103821614a44b740938206307201dc03900760af43f782030125000e001892681bf092416e8aa10e32105c1f7823101b2037c15d826b0fc21faa039c24905ba2a8438c841700e608c406e80df16de283404c42318a0e1d94417407382ca2eec0ee87cb0349000e0a58003117a0adc43384cf04920b741188291052a23fc4528b5f124614ac50c889511261f8441188830fb22a8417687190576140c17587770eca1dec3d7879700e6307c02c80bd04da04040b08499092a0dcc0024231899e09241eb84b708ba286439a8231087210ca22ec7b317e90f5e267824905ba0f5c21c84330e6a225444987b30f4e1f8444187d911fe2a8415d82a50a06307437c810101f6025c30180111221) (q (ReplayFast.packedGroup 6 0x12e420a494999ea259c382894899eb1c04385894699e7189430f8215039d33c610981ce89f31444289839909f1311e623872299df1934510837298cf212c44b884d0f1e198c37884b90e9e14ac633841499db14ac5544ac395861262675c44706fe1022674c401004e143c06084ee99cf17ec2ec49c18bfa2702672c0810519338e0b58b8a99c300240424cdf8d2a1d1a666c1171999337631588de99af048466b42e985d208ac1a94cdb88e6160a66cc4c10959335e2a1803499ab31cc51aca350fcd334e152828499a310742054ccf80421482666c0490199332e5b289269993221c56a83c8998f10fc20c8474998b1c3c5178a8c9987061c1424cc181e20c6265fc2a705a2055c0ca4cbd823e32aa65dc349196932e62ae8cb78d1e1cfa65ac6910e8132ce10d869a996308340d74caf823a26ba656c34b15e132ae10c8034993f020c2574c1f8e0e307a01dc72d00750bae3a582ea98df098463743f98b520fe2533c74f193d20fe3778a668d33096c41f469781ca009a28ec69700661a6228cc5190046147260fc755183d28e63ab8a38984b1bcc612403b84c200ea0edc70703b50bae38382ea98df1cb40014c658cbe31ba611c6f318450fe61fc8c6493db1bc44f64c218ea63082101c7590405327e3788c9e98fb1d5c63e453f8de214fa3f3c70d0fcd1c7e375871e93030a444c042e18e0e0b8216fc70705bd1ece3a987b28bd71c4c2f5498388a2260a533c59114cd32563838c9498bb178c1f94ad18cda2b425d4c6f117512eae3788baa8d471d343514adf8b4e2b7a355c5ab18b90a8615086aa8447095c1114c1582023052608c211182132162238c84985f05446174a41948200d25f0c04917c132a617a8726994f001c0b78b14994b0dec1c94ca384ba1ba2650c52709f615b20d2c011052e069264fc52b14f1327612b83430509326e127807d053a0a2264cc24f162a31b40038a44992f17fc4e14bf18bd22fc256ec74b15b91f1638382dd0f89325637582dd0e31324e2f886fc99230bec39549cd89062732647c1830509323619987409917001c0a78b14991307740ef835a837b093c0de4c8789062b62642c37f0779320e23c853508292cd61d08b349903001c0664c7f85521bf2207c225081d31f631b822b0d6131ee2f886f898f301ac4f44c7789121ba229fc0710a7e12524f6c81f139e27b24cec48b133931d62f487f180220a5c3f84a3d871228f2639c70705ae1c62638c40709d925a62fa896898df178c2c88c5298db09dc0218b1487070e0c1de4c6b8ad60d6a051c0a300d12a8e0998aa298d3032c2794c678db21cc2632c645071e187c227838698c70cb463180e505dd318e14c8274948b0a24522828695a31bbc5684c6181e62944004806298bf165c15c4c5d839a189262bc27704e603c462b4c5b84a209cc17bc2f705f2009a62cc2530b4209dc13985bd0b7e03c42148c5783ea009a611c9b9103e308a62ac7571665314e25e8bc298a316842e04c4f885603d4013448188fe1202626cc490a2e2c844fc8c4b85fa1c92624c7270e460bfc4fc4c478c960c3439343f18d961b2431683f10c2906260c485d8988b00d42af8c43867a1d0a0ffc59f0b42003207fc733087603fc0ff896e988317642eb83ad176930fe026885c987b1b9c1428289023a0212032c04700c930ee46988e111ae178c1d08ac50cbe237a61cc277008e2c52207c22b081d30de07a80e9059930d638585350e6130ce20d8408848307b41204c3181ce0332617c1e5039d30b618280ef0e4d30ae077813e985314fc19287388e3f0b9c38f4c2787220f9260ec60917752ffe2638ba4963f2c7c4dd4bf58b461a343534be1822e02125e5c53514f12eee26386f69773155c257497392e606525d6c20b06d125ce10c8972975711e429a849497531c2c29a8734974711e4292849496df13b4555c4510c3d2a9e34785590e8d03fe07e80ff0e690a8e151807d0f9d296e1518084948b085c0ca4a398dd608b41738b3293f7220c3fb49ef8e0612424e9c22d136f118c35a498185c60594134497783960b424b9c2110c4120a60e5834505a11f8e173874d06a51f562fd86fc8dff182437f47c58dd6281438c47bf8ce21e0a3dbc21103a11eb615989b48f2f083c11f4765863e2ea229ec525157d022e29e808a8e5f15143a1442d8a4a10b2355c187066a0a2a353c1cb0c411a963868aaa8d471c0455c45398a9e267a232c4c114010fce1d0859107e511762ec85df0bf20eea22cc591158905160a2813d0af6044c3a1443d822a0502216c75b157d10563798a5a87e7197c4b943ef8c8e191401343ed8dd625da1e1ca2907990e761d183a512e10e66185830d004d0dd6392872306160c344db43738e4a1c8c2de80f514710ca618d82ca84030ddc1e141bb8596079c168414d840205340dd432782e616f2118c1150279088e1a182c8840b191c322827304ee03c401341d9883a009a0ccc5a3033106f614f828483472114358419f8b4a06062d3800c829711ec1cc8496826f0bb436d8b6e820b0154126826a81bf16444c040b982be26ea01dc03b1179024e0a481d90379022e3348073873a2a9a01dc205000600ec496807301160a4438685650172224c049873281730b74386824911061f64550871905be02e415d863501670364118408b85ba1c3412485650116) (ReplayFast.packedGroup 6 0x243a2cbcd69125623ac47f8931122224b4491892907422c8c6c24217842e0c6c2a08d711b2e30244de84f3015a165a6dfcdb51af20d3401987c101522dfa6dec8f50c5623da6ddc9610c5625926bccd791b7315646564db7920223f44838c5d121536d601887c11b0536ce12482d50575165e2cb892f1b6324c446a8cff11d5165e6b88d9b0b2e36be4b386ef12b1165e36a89310dde165c46e4d798b7216bc054834b1b5a12242458dab1af213c26d6c6e909de13b40278dab86f200326d4c24f04ed308661087e69b4f0ddc1dd4da5809202126d1c99709e6032c0064da189e60b0c3744b9d973a364a6cfcd9f0e1a1c2447a4d9f91f61c444b04d7f808a35fa6cecd9d12c624343ad89509b3b24b43ab88fe9b37224447c871112bd36663a489309b2f00bc0198d810946158a6cac9311b22364e00188ea9b231bbc4944b818046009418a4a2b92ce258c3a8890c8b2f23cc5c085971455360613f86fa98432f1461040a98152002c6c085a10b72268c6c880350192048427887c1080207341c986210be6180434f4d9184ba085c6c7c1c702b936361a380349b171d246b64d75867e00d26b8cd71125d35ae6b58d749b0302a43018d809b13219c38688f89b0f086c10986209aeb35d44b34d858c5633526b3cd671259360600583930b4216e4011841b1b02360e090811909e1360600380351416033410984f30dce05726bfc0e5019935ee6b485e10bfe18146b78d711af61bac00188e911f623b447988f511e223dc1d08c67107d35ee46e88d711b6239447088d318ce02aa422c2491455074e62e8845162d02ae46e88d711be317446940a9801616842dc81d307f62db2033c0a9015603ac0334b81929623cc48388dd0f4222aa2e9c92b0b2224a20e9c5b90b42174c01980310016001c6bd825917022db40118025019a13c429185530a86114430f81d302ba05e439186030bfe17846b78d7110ce35a4498892b157a24a26bec29904e52e0612c85b90b4200cc0058b810be606441c9815d004a074a6bdc5b90b42174c018800b000e35dc6bcc0cd00462db26bbc55909e135d6380870912bd174e2ff85d29adf247c6b7896297930ab413949178b4e1ba22e9c3430016168430183930ba6106c2a985430d56328c23b87230a46180c30285f10bc2245c58d84b70dea11645e4891f1adf259c49e895f12a225646338c5c9793178430185f108b235bc5e4445988b224ea5e4cd6b0be2097418d89231ad22f244988735112a208c24a806b051111664b2895712ba35d43368458979335ac301831b0bc205e44988735112a208c2498bc907422af448d4d7392ca255c55e895c922f35cc6b889169ae7247c4b1893d12be256463288b0922f359418d8d6b124635a46b98735112a226c411876f092635d419689290742245c47e88bb1a32228a6bac957074224726b9c92112ca25844ad8c6511652cae3778b2a9ae335bc4b2874b129d35be3a4875512a535b64b2874d121535ae380870312c135a649186f316551756355851d08a5174e6b485b90b420d0c12e800b0726175420d86ab09e2147416285d302b935a62d0825d1689359e3ab87551209359649188a50976249a2eac5b90b4209740058393083610842788453058a0efc2ea815c9ac70fb447f4d6185fe009a6afc3dd08420e4a4fac027080227d26aec11d022e0b42638c48918e1356e3c2884687071b8c2cd84b1095e11341c14109825215bc08480968cdf05f433785ce8cab0c2c32a87249ab309540064d578dca09da6aac59b0bea354e0b589b0947b2abc40986af147a0f226a8c59b19cd344e2cd8d129a9f18ac51c4d4d8236095c1688b7703ce07426a5c9fb0fd5352644483ec9a8f1a1c3a049798bfa0eb44bc4d458a9e1cfa685c34b00fe0a32349c6931a15350e1db800c9a830b9c1aa4d3f867e0d0401a49698b3625a269ec01116e134ee2c6854908e534e619682ca9a6f114409089aa981b0cdc6064d358d1a1a2c01a4d338d861aec0f7823c9a63101c6794d2f85ae18ac62ac22d18a934b6076813c80eb00dc03a4d2b860604fa694c6ad06b5349e34787469a4b07ac11f4d2382de09da674c54719d128465088570930b0954129800c8f7f082c11f46858ce61efa219cb090e821a1401a430180c209d20eec3030602009a07fc4ef09da031c4c240dd85ce1d3438087f9110e22543f1835513522ae40ee80ff01ba10ca0f4c6e30c4e07a46084d218916003268fc2a9054e00625bac2fd16e90a6e14d824f18ad08c62c682310b0523be388870f11dd060e61e8183001928363ac8a0c9a331d6c68c4d1d82d616fa55ec66d157a21f268dc6450be22ecc2ec8ceb02ae189a68cc22d18051e36393878d0e45345e2ec8bb70bb507260e480349a2b1a543a042f185e60bc40134d138be62902688c7270e460bfc3be4d0f865a0a12686c2c90596071406380269a170ebc2ee4d0988f2149420a40af8ef602bc3c3410585260412683c6eb00aa09aa682c5230e85340e30c876304962602680c74119560a32214c173064e16fc2148c5696471b2c36386c90cc6178c5914cff8dd600ea67ec5870b16108c2394cfb81ea0c52101c20313f631ca1f1c5f907ca0f8c2658018995f0a242ed8caf0bb133e659786ae939b112c24184f5139a13b467bc0e919992dde0908b7688af0e7c22b83cc99eb)))) (q (q (ReplayFast.packedGroup 6 0x2a42f08d21155a14740d9818d1ae106ce28e8d6b090635a460786e708ee2d9c70a89311ade248c6df89290d2e174c2ea80c9059613c416882d30a4606cc30b84588d2f246c4ae8ced129917562ea82d308ee120c70a8d6f126236fc37386e30ba61a5c29184e908b20b440d986168bab1b9c37182cb16ae13a42ea8bdc96cf1b9c371818d9b4237740c64aad8bfe16e437386e31715185e381862b0c2e2d9a514caad1452257a5c5c7430e8215645c5869a9b9f0b9c5b3469789e21754064818c87bf0734168409b8136180c528409b814209440548a0707be16bc5a285b90d2e133437a8277013627a234bca070b720284054869718d2094437a84c91629063601a818d17b93686064854709e1363e6b58a2b12ce256c4b288cd121e25846dd865f045a2cca5eecd8f00692ef62ad803495331aac006469f8c3e37a434f469784a2106c17b85b905922a5c31180cb0d2e070c6d54a5b9c020212437c03310dd064e0c98284946f010c52240a18142180c528872291f722dc47988fb11ee233c47388f50cc6353a4a5cde916de2a62050c6030be217fc2dc85af126e02a45b68a511b42028213cc6051b9d028621080250046180c6c28a510b7216bc567827901421ba42ff85f10a3a180c241848b1af60efc6ee8d5914b502863018d85159e18142ff85b90b5e0aac13b8d7f0916018c51b80a106d208fc104820b02ba265a13cc023159e17fc5158b8104f21ba460785ff0be218142418dce84f32b3c6e38279091635fa49bc5f11be123765de894b126e23745ee84b914b937c605485af0b7217fc3018b6d14a236140118acf0dd21d0c3a0855b0ab237cc6f8869a9c3324a470bc6f3124538565ea8922959f1b9c27985c7159d28d651a89e69c27219c38d4e1190ce1c6c6d688fb119e1a8c4734e0f8e3636b447888cf161e239a556c959127a258c4a88aad123d37de6d68df7119d2c4638d8717162218ac47b89e712153836241854109d92fe638687e717f21cc2705c24f1bc72f9464c49078e6a378c33689069c1318ac3584e0791ea21f44794e05891637ea701c0490019337666e88e0920f23cc19089069c03047c08b84f09ab3151c70084f094cb299435288f91ab223c2700c10f0b112dbe2028b6e955710145554bf997f2242a6f5c24f179136866c283931b42187c3128de90046001c6f580310d3d37fe202854309d9296e3738de514b637ea6fec4ef09e615643e04dfb806a37d40064df9914a22f45f188fe857b1c1c15e4df785ce239a3bcc0e70ef137d6373818d051933d64948923124e33d44884df38dce2e2c4cb4df19b0a37be6f480349bdb00d456f800c9bd703340e4845109e137a630f82150c49070634881c10c410af616e82bc8087010c0064d898b5607243104a65921e24044828d8914c935fe2768d7f09e5379e49c894d1bc628626f2c285001a063401a4d7f823635fa6f1c8f50642242266bccd7125936fe6df86630cc225526dfc9570cda2572054c0a91b7e37861be8ddf89122b626eec54308a5376627a80e90a4136e60e286249b632634374462384a2188a140cd87038a188431284050d3d085e32f8a38815302a421385af0b720a046c38b6d001636c410b4d6d89ba187c228869e9ab3201c476473d89ba1cf430f42178912085a436c6e910da356210bc009080e085a140c5b90b5e02a42138d6d09b604846df8377071a36e41408dd90a86143c2868577006a009c109820d03ee281c19a83109bb317c4090856300660d345658a471af50a062f885ff1b3e048426d852309ee0c6c2a98541006a0a0426283351bb2376e6ed8ddd129e1d444824ddd8e9e1d4c4854ddb92a625943ad890e9bb3374c49887351baf226441e8911124e24b46eacbf71149374e6c889309ba3143c0134db99b7235b26deca691b7a1c5a6b6c0a91b7e00242448379042d28ae6b68a2a9b9f35a46e6c8eb126200ec46a4dcb926237266c88da49b8b24444968923126224a41d08b229543273c4958dc5126129a655088e114d2237a6e3c27904e60a740314dc595a224a26e1c0f301ea09e26e0c0ab11c1257e4af891f127a256462e89629b7f16e42d780a9084e2db26dac92d124e1d6c47f4da9853a36a26d6c2dd05ae2342162c2c512a21d4c48642c58e9a1d2c4824217842e13d2140c4b105021ba210bc0e902320332054c603015236b410b8d85058902a66d68217015231c44ce800c8c470bdc13c42c59a6e187c31186e3058a13ca6d6c2170b5e361c0548dad1b6304844c180349b5b085c2d780a918e2180c6d0cd850726009467942178152085c2d786031b0a31a400684891b412b5e12b8ad6834708b43ab865f0c56068a634c48b18d1085e39182169b4b303c6b880031b6223e26cbc92b1af32d9c4964cd78e9224ba607c92f0dd6235210bc217066a35e46da85b9015217c43028603032a36146cb8c0f1b4a335c6bd4da5854a26f464c8da901362c6a6cbc5f10c0a065415286030b7216bc2788d7f1b52365c6bd89cb0992369414486e71b59365e2418dac91c7238c47c4d8b91f2259c471c03b11c5361620d837907251eee479866311ed165e66684f0842f36d42d780a91af20d3401989970f82085c39584f301ce1eec06642179b7e148c6da8d79069a00cc3e080a9132e0c6c2ff85f10c0a180c10b892f0b2e35b66b68d8b0eae) (q (ReplayFast.packedGroup 6 0x9d25aac21305951e26124878894ef13b453b84f086cf0bc419783669697097c3744b498e122d2a59ac259191d16ae2d5800c8cfb0bc468645ab8b56090c33e80349037002c2d48d308cfb19f46c446ab88021aaa270c6e309c236e22b8c81b0ae126262d5825d13112b0e3558aad08020bc22c6c25f0b1929c600f8763103a29c255fc675074a1732538c96f08ce29c22b8c96f08ce04ac2b84ab184ae2a5e6868b751ac120b62d4882c821f043c545c0e3027928de0358096875702041d5800c94533034143429b85362e046f5452f945205d44c9852e945307c4321859d02de0e642008cf2931700c42a38ae692a713d407483ee926f01bc1ce48fb85ae315246ec077001921d612785c104ee167c2d08a36840b16dc102427b80c209ea438c5930b990f6625a83d9095d10463b3881d08211e5e02a8bec88d3055c4b942b985ba092415c41fd82fa07f2208c3cb079a104423445b5849e120c565859f0b4216c451b8d56807f16d401f477185e21a9e12b8d38870f0e1c006467b8ab2267a161c2c3080613d2311cc9102ea264a0eac251019607544ce4615891213bc27680c707fa009a2c6c0cb133a06ec16584f5087a03d420e852087530ea400644dd8cfa1a9a21ec50b1ba10b0664284b48487101433d861e83ef19b456241d7804a333a0eac4f5083a0bdc0dcca97059e084c0e840a98be200fa050c489006a032427a409b9896264a01fc03f01521d0c04d81d70a1a0b04050803f09120ddc289837909ea333425a85ff0012033401885af09ee075434f89311b7e06e4493852b1245075e16080a106f2122401f809b084e02a40eb872f1bb1075e04d8427007e16e416080a109120de41c685ff0c0a002c00485af015213d40748ccd019a009c2908031005e043c34f819503ae07dc67e86f506ca07b41b441f7848607dc4de831086db1b9c27181ba860f249c2318910858316e42d7809b084e377c5b6424585ee09446e341bf8c4609440f28b54807f06fc054809b007e1cbc21385ff0c0a09141838db4815f1bcc05742458a42367401080ef01ea16320dfc03f013617fc0df81d59ae20c1c6ed41bf8a1a15dc4e58a2a807f180c01f85570aa615542a085ff0136137c26e84db0a4613dc05485af0be218145a480350d3e00740ea89930a260c1c0df843d1b3e25d46e989311bae17520fcc9271baa24420eac25715960912055c2f1059900fe2ff809b0a4613dc05480ab0e5e00fc4c987250e820bf40f3865d126e25f416081b98c061784491892d125624a448886f31516213441e8abf124d0346558883a815f2a2c1d08ac2814b095c165403f8136109c05480ab0e5e148407a80ef01e60084068855b0ab217fc26e84db0a4613dc1c485e10b5e16e42f886050c062d245b6858d1c2a091c1b6803503f237a451481d51b362b2c60788d5014a383c4758887111223745578859125623fc3a0865d1c32164416e892d0f1618ac30b86af18fa00fc30a81b9085e103400280ae83ab30dc10a87408157026c0ea850d132602ac1be800b10de17fc29184270b7217c430286031ad235b44988dbf0ee2367c0eb8731112a208c523824303ee0e646e686cd19e91dc604d81d513260bf460b40ab8136137c05480aa83ab17fc04d84dd09b6109c05485af0be2180c0ea887110de187c1c98bdd1af502ae05080ab131606ea0eac6030c0a17c42d785ff0136137426d8523084e17842bb854307261a7c4988d6b18ce22544248bdd1396281c0ea42c18ab2156c68a8034837f0bf40df42bd849e371a055c25d03860b4204dc09b001212241bc837d057a02ac27642bd8e5613cc2e386e9058230c2055c5ff01360de41be89550152254c15e80aa8b1b0d9c3cb8740857b15642ad803503f212246fe800910ea038c06880ad0e5e0de46bf855506fa0e242f0838d0be22d2470a824714522b2c2c68d67014b17842f88c0f11d638545148605003a366c46a82dd11f60aa4052806b0e8219746bc8887111222044118849155e1dc449588ff108a0af418f81b51b92247449d8b3512ad372631586af1472116c4614d799b36365a47dce151452303c47588d505ba24ac47d8d73911a1dbc5c5c9271bf224b247dcd9b1af116361528b8a8157254c2ff809b06f20df44aa80a91bde00cc01780ab0ac616e42f88605048a0a7c70542458be224c43028dc8815737bc019837d06f212240058009071a0e3c23980ab0b1a28aa055c03308e618142a085230bc217c44988d9b18ce2254424895f0b1a02aa0eac95f1ad2366c6078dc1007623ea055c52318ce22544248d690a3a13cc43a802103aa091410e81791ae6381c5658cff0155163627988751716038c37a858c9bdf36dc6bd8de18aa6155c01a4d7b801618142f88195071a06f46bd4db78a8634862a3803499db197c4954cd39b6e2422633cd690ba92f761be8ad897171de443a49539bc2026a162c2c512ce254c3ac890e96df09443744b6784ae334a483c9cf1262241c3984b5585ee0b224aac4890b8e2dbc6f7409b813602842d78ad8929b25544b0891b127225344ae8dbf18ce28b25a4c5af0dd10b1e31282c70dd12ab612e8b4887bf09741ef45d59b7e1cc222cc0c905a106ce53c866116a9063622684510bbd026e24580a10c06361454c87230dc616e45b68421090617c430183bf1b0a17fc37380a10136) (ReplayFast.packedGroup 6 0x36140ba816f19e5042e08582c51ad209e460788eb1606000a42cc59d0c7a16ec2de8d8502e205ac679481d8fa221aa408cacb0916122400687db82de26c2085c2791736042a233cd85083b37a461786248217248c0858911074223ac47f82d7124e1d6470a82791b322294266892d0dfa0c1c2f182a7117a37e400888110ff1042e13c841d0fb6042c265846682170b14498892310ce249c47588ff0642286444c883d0a563594452829f049e018c099810b13e215ba3edc8eb181e10741628d6904f2000c3ed84cb1b491f6e16288670f8b249c49188ff1262235445283210f662f1450c441d883a23aa2c9c2af072d10766cc82790b260a7c1278397194e042c031841d0b2b1674565459391fe0b5c49186f31b3224b449387071b3a303c46a82490fb620ac15482a71aca22946fc87c50ff21fdc23b87e10f16220c08285930b2a1d7c60f47db92461bcc6cc84b7099622943e2847713fa235460788ff05ae367449585d31af21e2444047c59ac2235447f8293124e04cc1248c0f05ae24b43838d9d1256174c6bd8d790c56197c30b81b7036a1fdc41b88890f8a1d9442c80571aae116c2ba441d89de13d40eb841d0a4233ec32d80f304ea1b9412a8dab0b751ed615a839688cf0abc37e42c1853e1be2059c1db01660aea08cc483098600d408c811d058213d2117c7b501b9042e022827504ee2e046de402b803e20743bf87db0eee1ebc6b48931058a23fc491852b0fce226c3b78899107a224c3ec889510460c8425b810b078a132c61088a5032e04cc2b9835708ce00ac117410b9246244467a83a10dbe042c24c466d858a19b2031c24f0916122461e8dd51629011602280e500c5369615a86fc984324bc49888bd1246229461088fe9aef09e41374a658856299267bc2790df1299621186c487b31d2c498427984f229942ff8b990a1a0f625cccdc9182e1d0c39f8b270e461224321877d1b8e32cc0738d7687b3180c2ff8a6507b209e460b8605007e1d0c39f865d0bc2264c39081f1173231442e08cb3132e163c372844b19ee2914154892d1252248c3798e15122222f44918307114a0e8400883c29b331d0c4cf8cac94cb09e4532850d14d6372439186430efa356607380ed15ce13c421f858894cb09e43028603007e23a42418a650dea305c59389930e4207c462885c10dca167c69ccb23001934c63b78df89647020452248e9948e17fc6ed86050c0617846b48875125a24a44988e150cc62c8c47688b711d223c447383a10a56118c1168d239846217c35a4b239c2a000c48889230d9a1c3455483a10a562c8c190890497a3305c6e4839890eb181401f829f0b6a122c244800d049e05bc6538d2310ea01843be4a7794d614345e889d7134a10946ac8a7698ab1bbc33188eb11aa249c47f8ad30d4a2f143d942399326144c28882a713ae08e462a836b066e04fa697c6a11262249c3a78dcc968f24c4493875311fd1e362868a6b0e460e6420f84251ab234c232ac65513261e322dac605053e16b45654279925217fc13c86050b6a24bc521873f0cba303c2f0892d13fa366c6978b47116e239c6a788f4968f178447dcb4711f534be46788b511be34bc46849fd9bd61d0a13cc5b504f2181430185ff13fa24c43778da484f324bc2ff85b5181e24b46cc8278945f28bc51643d989060f624e6c9cd0e8632ec65c8afa956f258c33189668b6336fc32f89608b5b16c42d688748b6b24bc30286030bfe0a7c12785b51a7237c44da8c99194e265c55b4df1925a074e4958911124e074c4914d39849e00fc2ce8205159621d454ec48b091234e21e1c3c30b9925360358a448d2f366c4988d711c2a24b434b89110c5636fc4938a9d12451a5e6b4894d12721b7434b425384a6329a6f7c8491046249c491852b184926ae2ce803f053e093c56582050916122469c85c087b31d0c4e6873f07b232e44d54deb8e7e379e348868f15f533e667c871691f71c1c45e88fb11fd377e4938755125930862958c209bb3132458d4dd7897a22926eac14f001928c637783a11461374e1278c0d1bc929962418dd3095d19b66f3866d14c927f6260848313fa374e2568c8519ed3746495866d1261273639f89cd0e85372632b85110e452b466bf8ad0939b27346594cf789da33dc27a471d85ae29ec597871c937326e43fa4dc78896102a618c50d0e7e35fc6e3848b14d61d0c6188dc91965371e39f850d1b8d372622584f09b8f13b42258cb30e85033601880090806033427a4dbd83e2039c0134387889e112c1c34d7f806200bc34d4b838d1e2e0a6bdc7851106366c6ab8dbc939b113c4e64d5789ee24b4494892b09da18ac6ab4d618b3a1ba4603897d98e2075c4a941e583ca25f24a9c40718e2254c40d4d5787d621da081c5930b2a18641ce81030925323e2ce8c8e9a7305bc00648778b2221da698c023085629da686c347199f00342c6c48b0b19090e2ce82429923107427a42b98e0e0ae2647c621185e17023c4c7110f1110ce1a18432958f19ec56343d98aaa047408c84f507b20b02633c345131200324aac5a9080e2552568c33d0ab61d12416c48910591ffe3ff8ad09323192c28989910e4d31564c9823906c530de191845a8307120c0c14bdd8906093c5f78c9b17ca154c2ab8a0a89f313e462341838912122c0c1415d839a0572075c0eb01da))) (q (ReplayFast.packedGroup 6 0xe842f187e5117a08b45cd803f1a46197432f874112560d243218c8e8fcb0ad454d478b91fe0b544938d65114a04cc3c588bd1bf217943fd87fd155e20f42b784f70e4618a43218ced14f51e2e153847d0c2f133437d447d8c1a2c0a224c449005511ee31e8d8688930f04025892e87af2c14001404b8bfe012a1e0c8eb08921564383824908f6359c375852311fe24b4491892707ae10e42ce8c0b060e38541e0891114ba0e842f184f714fe11dc37487bd04b200344aa882d0c520e246648c728873249c47f855b0ab2098437585231aca22940998beb09ee16743de885d08fa003421c8955060e18a42b98a9118e511f601a8259195a37d437444398c0600341c68035195a2fa40c382a705150f5e49688ff04c236b46b386eb0e2a35e40e9892b110e222c446865f0fc220f43b78617036e06d460589271aca2294149813307ae1d9421c447b88f623aa224c715058a1c1c12486eb0a46133c47f89311246249c51a87e7177e0c8427b84170a0a2254449878b11061f6423b847d108a076c056877709e61ebc22480bd01f2158a23dc5230bfe1bdc59184b70bfe1be4147870704921bac491847b1736249c47f82611b5a1bac4528133160a2fac3f288bd0a0a140c595897a88f711ec1d18a7e8fcb249c47f82611b5a1c1c3f289ff0fc220f43fb88870ae60d6c6b18455043e2d32591c8ff0eb2249a081c6dd02051c76383871c8473143411c43a58de60e92031c48300c516be0038b228b5b16bc2d64bf18eae304a55ec12117e11c263848abc8c03180467747ed8ea21fb22d8c6a10b612c4612d8d0a8cef096c67242f985f219da109c6890e7e15142d1854f0e82048450585df006a084c3138d87083e33aa081c6d1020528be3798a2e8e3b1d5c38e4acd8b4e346a554c591198928c63788aa88b6b2b342da4891897228c221ac8911621080e3a5820281171bc404543a5874a10d2513c6ef144d2c8e12d8b228b5b166c2d64c1f8532374a609c7031b9d06e612881b8946b1d3451a4bf1805e353255ec6ef15792f763a78bf0977f1d3466a42798dde09e255fc6f1157d0ea64cb83a8837f00940df4b99891238125b0c00b1aa919be2c8866e945b1bcc51642e98eae0ba25a4c74b19412cae1268d06964f1bc46144ac7853a2f72537c6ef169127363488c6691e7154462145b18b8a16c2422c70710891e662d38a6e8f1b168467147218972342233bc24f18c5192e3968b2a894f129c61f44f986f230ca233c1f5189d05fe3b1877712de05fc3af430f8c86304a0bfc66702fe173a13cc3230cee1ce2121c63d048500ae015830f09f224a44e6802b061e1e6413c864b0e42376c23388f3125a123c2678c548c971e64286878d14d61c8c58e864b01ce03b437b84f10b12131c202847288cf00ac1878ac704f2167432185bb08ce16f2563cac7005613e41874ac791e61c84015830f139a302c3cc8ddb11d61e6438687c48a5f1674321852f0b792a8e0b5800c93fb1b8c24489b093b7346445a48f38e4224c2257cd65124e248c47f88a5125614ac5518a668757130c25783ab095923b626286fc861f1c846cf89cd005609e44fe826f05822e6c37c86f71bb60a9c4ed8723164e1c9c373848b090607d458e830f1ad2039c498892d15ce00c4019834d010a0a343e2817911e623c447688b711ea14ac2f28abc93b7376c6cf85110a26264c60b877d03e20dcc2e1859f14a2130c4ed4a7786421ffa4fec50d0f1a29ac39181f514ee2c746ac830e93c734bc49649db8f8a23aa4e6c02b04f2012e37b8c170c9a012c391859f132607c40f68af31abe1b12471cb471b2511c636286bd08e11c8613c86f9053e27f401582791736290c5638c3111d636d439f87431966112c18d892711fe2354452892b0f42305c6e48b990e221fdc39087d906e636cc3718bbe809737243268372805709e401589dd00950f664b38daf11c5012e67b82a5009504661ec8926809733dc14f892f023200ac13c86f7098a276c67b828f0906012c34341198056273413c89db10b233dc147802b0dee131408c892f0d0f24c4162892911d6249c47f88a5125636b419081330ffd046639f87430cf61a1c08c49db805609e44ed497d92fa179c2f188c892fb24742f288ba86af23ac494892711fe2294498892b1ba21bbc16b83210d4a04cc3ff889b052e1dbc45e835702e62d82025c59d12fa1ba44d88153001a120c027804b13c60ef425a4bbb883e16ea5c0c16f18b1241e33185e31bdd00ae6bb802b125d216642c8b1490cf13246d2402b84f20b04475802b1ad209e44338a2b11aa24c45818cfe8fbf132463f402b91fe00ac13c86f910ce0a9c37b84c70e5e1cfc10d834b0fbe303c483873f0cba233c47b89fd11ea22dc6cd8d4e920f1cfc6f3865d120d2a2e2c48a8b09e1241e47d892c90cf00ac13c886717762e6c58286f90dee0a3c25b8923125223fc6b488eb181e36b44834b158b3a18f42dd85bd0f8f36143e349079262244446a88a5117a0c8406e83a10bce00443f08ad5109220fc1e58ae112560e240af859d0b7d219e397867b195919b6371848b0912354c006402b805624ba085c31b0fd500ae49482790582042a009c2c51ad2219c70a8927124623fc498891105ae0c84295866d1462241c44986cd0dbe220441a87d905c2004c0ed802a93e3167431e85bb0b7a) (q (ReplayFast.packedGroup 6 0xa9c0c140158862126447f892f05ce212441189270eb630944888015117a29ec435876f181637e224cc92f0c5218ac2e840159092208c4938c25122210c449782e70eb6089c24c8015026214142b7883711061c7c5f886290ba324ac2ce865517061b4225cc6970069126642488230de608ac31b8b330dae1b6421cc5cf0fa61252218cc1705db37244c74015802a18d40cd4227896e359415a882a83371d6c23085030d5e2cbc38f4015832e24443d387630ee6005412b834318160a9c4528287052604cc51b41038de6235447f8927125a012c4978b2307ae24c4380852b0206221c44a86a31352201c27b86291ba225542ce84390f7a0032081c92d07ae040c32e8dd10b3a18f430f8621039a05362458ad88207212441187e1124e24b41eb89310a56012c497870105ce1bcc15b84cf100e224c44c889b11061e1441e876f0d4626a41768503093222f4148814d0bce244460588a51aca04cc5958827170e15cc644822103360c945388103086217420a6c849104614ac612814d1222089c605882711491266496804b125e0f5c49888071126220c351850309ee1c0417689a90bfe065c3c587f30ec6126442884b90bd91fce3148633125616744aa87bd154616f224cc1971092208c29586f30ec61dfc428885b0bda18e41d087f309321f4e0bc806b0e791e2e496804b125e0f5c49888071126220c35185030e020bb44d487851092208c29582b7099e3094488814d0c6624ac2ce83f7854e302c0c18ad8829b1dfc00f87d710b6205c31c85910e1220fc55f814d07460fda097c12f0add1cf612b8a748e771ce418d8257054e2dd454b83e1166a264c2008da28dbb2b6c357865f118d026e04d87228da300d41a386968cab195412f80cb10511a5e06483df005e156c686867b880e028232ac691039627342d484070c4d194e1ef800c8c1b31242888513131e27e4392447b84be2ddc0dd8cc100a5112612b8287197e0a3221cc7350e620c6c32e898887c316a463b41cd880e073400643d7961219ec5de8b091b1a1d0a14dc02b0a8e150c14d43c18556272c1278c0d050a15ec5d6803485370aac01a8237139630342bd8368822b23ac46a8bd1125200ac2a28523022a0a6c1e0835714560a7c12186dd124624b448885d3146226ac3ef8dd687830a6c01585451ad2148c1ab8a2b17f22254424829f0486248c49683c112210c9e3028326879318144e843578bfe0b0214dc02b0a8a24c2121c4c710550456383870d12cd02ce2ce87d28027005c009892911aa04540168a470166270a08aca47005615642ad811514020aac01a892f125a0cec3a08691041e074c1b48363099634aa08ac449005502ce2f0860313561a5c6b740139252004c47540a782660492009c02b0a46005c47f892311aa1bcc059886f168e24c43f3889500261954496890712222c64474829f049e302c0de89e9170206540b98c6c802723fc498802b0a46248c3798b470fce2254009892d120e244402dc6030581004e5a389230de6249c01584cf0bfe004c2ce89f10c7a090c2dd85bd064e158c1c8838d02de05d4610811f022a003401382af0996016c05340138bfe1a844978b4712461bcc493829f0dfa004c1cb8c2106ae05cc1f0829b15e502ce01585590ab600d41a481bd04321d0204fc59d053e16544d58811072e018a00bc02b002e02cc04f88ea838314343218722813f151404f8a4704c2070204fc09f0a1a1c8c32185d2813f15146b485650a46027a059c929016623aa1e0c663078102ce01580170a8a148c0598a471ad2012c47f8923126224b438683210cc61cec44a889b10921dbc3f688bd08fa24441e0c5e3145902ce01580170a8a148c13080b3038324c449781c10e92023a0e0cc0f1ad200b45a08dcc816735a42b2809f899e0984607824911fe24c449782d50e9a1c3451a8321177e1f9c20b889311061f6405940178056027c4948017148e23ac36b86d10382005c1e08d710a46249c498892d0cc61cc4449888310b90f06130865307ad005e0e086dd0da21b2c36b826111d623fc4918927168e24c400187c50642005c4488910838315642ad81c10ba6297401a41c18ab6156436e858f0dae148c47585d3006a1a4423d892d1b6a10e40e0892f0c860f020e0c03508f636d449686911246098460583071c2a244467a83a10bc6208441288831026358c1e48629071236240e089988873148c3c58439125d11ee23d8d46813f027c49443c18e821cf4391409f80560f0404f8d690c1a148c475892d124e24c4386874f0cc61cc44498883148e21764f1885d0ac5278e496874f0e1a0984607892f05ba32546cb86290b3a2aaa42ec9310a4624b433188eb0e1a249c3a787311126220c090811f148e249c49689310e9e23ac3868261181e24bc4f182dd1c2632541538d97050e13dc3148955180d027e2ac855b054a0ce44e580350e8232ac107828505160da412d809f10b9297619d8cb492f7180c137460d8c1a11246b4460d8c1a23aa37fc4cb0dfd1836130865308920f5e607892f02320f5a224c5590ab600d419d8d468783385c4758449078200aa00bc4cb002e18342218563023e04545a943c18a46098447f892d1b6a0f04498870d06422fe43e288951136241c3b789110fd61f9626582a9167222f21e0c3c1125e248c47f85230f16302c1838e151222) (ReplayFast.packedGroup 6 0xfde2dd872b071e263a0b8c51313261df40b885bc87af181437b43a383ea0c621acc07d147d0cce12b8c1905522f942a98d3e85ef264404d422b94160a220dfc00f0b3a321a007c00f1245004e502871a801f003c016800f002606fc115833315a21d0c3a0855919560a9464e422b837e003c52380131ae224a45a08927125a24ac45e89310bca14ac3848179065a2d9a0dfc013037e003a0e9c1d304550b9606383ee8457265c11541d38c8a1aaa0dfc59d065a095c15283e10f7a0a140068b5715860bcc1f7407f82e62f2202ec34100fe27a2007c01300ba0f5c007415d8c9e2882082c2ad1535018e01180210cb5003e009800f00ba0414128829f068632744f480630b3e16840ff8043019606fc3db82d080c7003c009805d053e04145e88ad900c6302c494892d03a624ba082cbd10209027e2ce825102de057202ec00f013e01741ac41d584a20bdc62d827502ea01140dc407788360b9202ec5ff0026094414f8b810dfa2b5c371859f00ba133403b817302ea16cc00c8a4517c207fc0dc81d505ee21fc23783e480ef316c327839115e501762ff829f17022b5c2cf825100ba05cc03b8a4480bb17fc14f8b811b5201740064359813e003c5e882c10c0635bc49681d31251027e04f800e85cb0e3c2138da280c30abc030422b8b3a19142008de90d3e252c6b683f909ea032c54c42278c0a0ab4214406184a20bdc62d827502ea018401342258b3a190c31180a98b8202a42de400f801e248a0cdc5e3136d03860708e14830713dc1a9835905a615ac519872a820b04144d18559196d041632a810482fb06ec0e84137858a012c6ed412d85ce2f8a07cc46301f1040e12b828481f3103c35a40bf8de60e8c43840b3874221ca03bc07703fd015e2ff80b2802b156c1a38742801f004c494892711fe2354081875b001e1fe441c8863110e225400a865f0cca198c49589310b3a10c407c892f0e3e02fc49385030a0a0b9c3ad805707ee22f4148822d18d62b6a02bc9270eb63854488830714c6103c095852d0ae5005647f892702061d6c02b88bd0bca08b435a83071816005207cc4310931005649388ff0eb622f411686b508c229ec46a84cf114a37e400a82e305ca0b9c0cd893080af249c3ad86f311aa015c4988431181e24bc1738bf1125603e432a85e312221ed44528b870636041655384b881f310c424c89270eb6005445286af0f6a0c1a02bc80700ae24ba00ac13311aa0a4c3ad8431181e24bc24c871f17e231f46a086b10d5e1414495831b044a116c32a8aa701f200d2007c0131252040c46a87e11046003c32f892b0b3a10c46078015017f17942f188bd07ee244200ac0131252198c4988431093224bc32f892b0b3a199c00a80bf17aa03866058d64817f23fc45e822d05220b9c493875b12521bcc05f8c0b1222298c430886b01c2220c3b7871f0ad20d6a070ccf508ee2b6205fc8ff117a08b414882e70eb622946fc87f70ff6220c557871f0e3204dc35b86d90db6159c24a898100e2116a00ac0130c0a24a432f892b0b3a17443da866d15b1003e0098929020623fc00a8931120e244405f800f125224c42f288bd120e24441138013124e24a437989310bca22f402b889b0ede226441e8907122214ac46a80e10f6a2292070c75b052604cc2b986ad06b60d6417182e501a30c9461b40578a561d6c533873b1255003e009892902061f8400a8931120e244405f87150c06249c2958849104623fc3ad86f311aa133c00788bd052208b40bd8057181622946b280d10d961b342e785cd0a7e12540be893681a3249c29588ff0eb6229409980e105c60344172819a81a31184068859881c304141ad87f5139e308c59382790739015e1168a7b0366217c49589cf0b3a190c39c85bb06360e44558400f802624a408180151262241c48880bf124e14ac42488230de623543da8d65001e1b2c3668438801f23fc49388a502660a4c6b281970e2a14ac42487e10f4e1d6c37984cf001e03840c1819b05ca04b402b810500d6099c3ae897f0e79066e47f89270eb61dfc00f885b106218ec284860f095d060e3ad862d0b3208ac49540e18c5e3224495819b0fe9003e47f8927114a04cc1498d65120e244430187e10f4e1d6c07082e500ae17b41338099043e057c0078a5e81c31c54493852b11fe1d6c37984cf114a04cc0c180e105c6007c41885090ade12bc115c8350337273c39d40e1924e23fc3ad852b114a04cc0c182930bda08ac070418388c2166443286ae81c3249c47f875b099e007c4188257054e14240c18a03095d02fe49888ff124e1d6c46a892f05ce201c44d876f181611f46fc401591fe249c081875b11aa0adc2678431181e24bc24c80150a5214b405f85e50bc622f448887b5044e2294149813301c21ab40cd85050a06103a0cdcc010e3d0386173875b06b61fdc3fd8883155e1c7c2b386b2817f249c296852905ce21243f0875b017e229407088bd052208b453d85ed10c215a4441871e81c3249c3ad86050f6a38540e98911060e16741d08a2d147a1b5c6a440bf83360b9c3ad829302662cac2f68225081e25bc282813700ae1ec444680bf01c117b63588ac106b5005621888ff125e0b9c493875b002a17942f188bd1222089c3da88a5052604cc2f6888b111a20f43b78d290ae517b62f288bd17e224ac2ce85d195b2))))) (q (q (q (ReplayFast.packedGroup 6 0xda4081820b006900fe007803f087a008428784df09b615dc12b8b1b140e1bec0dd806904fe014c0df403f82a2003c01085470a86070c0df803f18d20b046c285b4807f003c01085430a8e03fc0a880ab095e35ac2918a2b1ad224c42ea88951092257c6698893110637044d48629007e095c37480770b3e1bd40df8c69081610640118230807f00fc37c41c3894e34fc5cc4077801e008425782570a860fe4374859f00ee102c63481be80ef00940bb80770b8500fe01f81c30dc612242458c3d1baa17020e1c25707f21ba4522859f17c200d4279833f066606be20581bb046905466ec800e81ff0bb439340ab8b3a003c010854304ae2b643de83e109d20ac204ec1f3130e16ea010c021065a003c0a88021065a0084055851d133a095c15281bf013a040c3e78489001a055c6ae40ab801e008405580ff080a074c15086e7035e19f207fcc71133a2a6417284f08157074c2ce850f087a0fbc0e282811b7213940554061887a03fa010c00f004210f4285825700c21b8c24484e3132e070c0b682cf08ce2db2030c23b0636003c010850b09ee026c1638d6b145635a41fc8ad90b1e167c00680cb09ea0fac03081d5048a256c49f892112ca25844b38dbb10f2356c62e42459b7e1cca0eac895112621244418cd312be2ae46e04061853e01840ea423b801e00840a8c43d013616341b681be80430b1c197823b001e026c515899d063637144cb8489077e1b9c371851d1ad635a469f8021018e13ac15f8ddd08d60e4c013816d03e60af45b685e10c0a18a40a8890f1b1e259c17388e482a336fc3998895112621244418cd312be26a46e04021933a026c2788d85087e0fec0a88021038605b41678b6d048a0e8a0a8c0270cb617042c4815101da0b3a11dc32f058e147411d809d89120efc373899d001e027406384eb132a0cc46ee846b004e0e4c0e1816d059207d462843318dce37946fd82a917c10276373899d001e13c41688997038e055c01a8449020610fc042809d0b110cbe1fc84ef018e13b44ce823b001e003420183fd08e6162409e84c90b0506fe1fc81bf15b10b1e007809b0b3a0b1c287843d07de13846dc828107f2101c66742c7933a31c415082c7018e13ac1f78a98858f31c44ce84f1080a0ac669f8652854331c44ce82c683e716fc0f985ba8477003c04d807884730734064858d0ca5073601780310cf501e6064802f04ae0d0422482d1037616341658079087a185452d800d039a055c4c581bd046b008c18c409b8a1a29ac04d8ca905fe263c21289a50b12160c6d084c90279003e007804b0aaa00ac0adc3430e85012e0258239001e2d7c0ad802b0aae154c15282348473012c523800f02b600ac2ab855309060a9411c85af1b96307c2cf8aca84730a945ad84a3054200d211ac035046e0cd459e40f19ba224a2051c25f019600d4029833301e2028a115c42b0cb506be198832f0069061e1588b3e82b7012c196818704ae0a940078be50206120c56c815b032a082c10882d116860da20c3c00f00960a943e78083065a1a6412b8be50906159c21c8b35006a003420183b309ea13b406382390a42108c213842b08a620b428e823b0c161b12079c07d055208ac5f24081846a061c0d7404b81e6012c00780810056155c2a98431049e0a7c2ff8b810dfa128c52244318c1627442518528826f182c282404b801e0204015855701e604dc2ff804b181e10c42968d948b331374493452d8a0a24bc34388ff114a0a4c46a44318bfe167442c80570c7a1ef41c685aa810303cc04089f7001d0fe62d08ca286672d5416742c783fe328c00641558d8a1aec107823c8103003c2968081090609443748333053e16bc64c8155037d02064988431058e03cc30682c50a5a003c12b8c871252249c47f892b114a22f449788d5052e04cc17387ff063607fc065808107f21122163c0f3058e003a2b4c25d0c25159e15384391bc114b658280f289bb244425f88a4858f120c2ce80570c7a361426e82c71bc213d21f3c3e907ce108423a4505856a23b2079c00f01e60f6e2618bf281e703cc0158523001e159c262852d001e12bc1ed80f3090616546ed85048acf12bc1ed80f31bb6281c282cc0f097324c449486ef1b990f6e079800f0a0a12e42b484c307b6159c49889270b320a3c41545999bb623fc494892b114a2354475813305aa29da2b5c9db113d1426192845a87b7130c241807d055223b428483db096115a6282800f01e600ac2918569098a14b22b4c4b9003a1414079802b0a46003c284852c8acf0a7c43a86fc8a5b24c447f89271bb624b4494892b114a0c1c4888133097e1002284cac700fa0aa42d780668973003c28484c309711426153800f01e600ac2ab855307ae1314251801b0c0a1422294c9d5141627a2284c035030e32c41454505801e03cc01585530b3a190c5a287bd0d3e0964281c407001912e61538b38881f0aa4476438392fa255c46285e9123106fe2cf800c81e7095c0078383098a06fc2418c870b3e168400680cb0102014c2578a45053e103c0798068895f0a9c54d449989ea33442774383801e1bdc64386030b3e16841c1847d81020032230c045059510e612b833f198510c6199800e881f032c241899d18d2154c251840b00a6008c03444018ae6283c53743f98196120c1998081067e014c16580f100d1) (q (ReplayFast.packedGroup 6 0xcbe49388ff11aa1e8445243198b1e1fba18bca1515f61d0a17bcafd125906de16a82490e220c740db8c5f0fd50bb60c58d50845318bc11486b085d3169c0c281be81f31e4407c42e58b3611720c4c5a30bf606220fac36306d20bc40ee81f501da0c5a16fc30712590b3e491892d12220fcc49442cd83161a4a163c6071a390b0e2cd86e8857f0b7c4fd82e882db16840b685bc857b1df4013872b03e216f204ec59b044a1f042dd806301390ace4b188cb14f62432158c37f10850a861dd85d684bf0d2468a423b84b2245a100c20107cd08e61a48746846f0a4444e423584b22682119c95707062b6c46242178e06085a10dc5591429004e3758012816712ec2f280b283131a340c44211877600fa0eac9b117d205dc012839283a3062c1538caf1659073647388f7116e23d447c8d4f119d072e112837f007d07162fd8b02833317c401540cb8d1a189a00ac021002a032a0c6c2af1065032e01080cb0ab200ac01a815d8d2a2c1a0a0c0eb0281032e015802100ee028650a803480ef0d1466f4053942a268a010c02b0b36008401580a100ee17dc02985470aae2b643738a090df22ddc15982f102ba1332029c02b004201dc2fb815700a6295401a4053814200ac03b85f70042055c01f80cb0ac60edc0e9818d00a60032065c1571a421a0c11b8a4b16c615f41b340c78e022a5439840a58e9206ca050c021005601dc2fb81570142295401a8121023e2ca2050c02b004201dc2fb81570c1a265c5b780a10cf205344fa80c70196151c05240cb83a6032c01a40a18056008403b8abd0bee055c0e980a1001a00d4029c09b00a502862fb8157001200d40cc8683019202843614157889a11442eb407780ee00840158ad90dce122424184e915ae0714017812105a20f7c0ab869d08b9071601a81c705a2074c10d85f907762b7a0ccc5631a8600fa052c1210332003420385c7170a02920ccc11f024211ea0c6c563180a00fa0bec17d05a1032e34681cb0c4e014c28140c9841e082c2ec40a18af21bda04dc211042a176203bc0210056063456c8191132d0086015859b005617c456b802b05020082030c23512590086010802b013617dc03080770016295401a80c90932120c37b84c7077629b203bc0210056026c2fb8061132e032c006807703aa0714050837f033107162fb82330146292a0ccc1990056026c2fb803f0192095c1a082ca833300ac04d85f7132e008403080cb03aa003403b81ed08ce028c36240618bee19e40cc814d00c201dc24181cc829b0714320862081370084015809b15ae002c0a684830be209140e6c6f7098e0eea0a6c14d15ad026e0158021039a026c69f81d083af0f442c241d1847208ea0e6c02b0be2008404d802b132e01840e681d30c8e097a0e6c997039a2d2c00640cb8196075c4ce40218042166c015414d84ba245c0154021804200ac0e881910be206fa010c02103a2265c0a686e9058600320ebcc9110a9074e01f8a0b135e17620e8cd3f004106ee10d869c80430084306858d005617dc0cf81bb0d0206fc2eb83b5176906ee01585f704de183401585f703a2097452a81d3006a19e406481bb05960b440ab81d7004603d457341d7837a0c620e8c60d0b1a00ac2fb81d7001a12240ea81d106fe028427a8683018e1764290820b0856108c35f41d589da13bc06481d5007d075e2c6825f0c7e0034063899713b1074630681d7005617dc2ed85d7001a1a0c655848903a203245b78b8505990a6e1d783e2850306440df425f84722fd401a42458bb6175c10c869c847726243468034846b198449541d38bb2063c0ab8459006903fe495892d0cc224c201fc5db1956175a010c02b0b36321c01585f10b3603fc2c6803f037e074c0c88020807f00ac07f81d3181616342f8859b007e310401782390d3907561bf800c83a700ac0d7c5f117b220520b8c59b0776074c4d840ff805617c42cd81af006200cc0df822503aa0ebc689844502e203fc1f1899d072200844c78b5682e3166c0b8818516fd07562cd80ff03a9089622584470bad07564ce84ed091237544fe41bf8bb2113c2ed41af805606bc17b85f10b3606fc4c981f306da0e346d841bf8386031c3be85bb0e560e444c741af805617c42cd81af046a075411281be846b00ac2cd80ff81fe264a0eac59b133a070c063877d0b7a16ec1fb8da703a737542ed41c389e22b9c20d8bba837f190c18787c70b7506be01585f10b362d840b8899d001a185432c83f6822b0abc4da402b801e04542a2802b06861cba0a8c60b10cd045600780170a8200ac241854107f20eac241854119b2321427a80cb03fe321a081c5e514f503fe1b68ad8802f005c4f0800e804300841d4405384be288a010c38d0019005e007802100a6005c08a829b11a9014e010802d00a502ae5f082d0814715fc37b407985ce235203bc43d0c2901a60058be880a700842ff800f189a376425782c10dee1be458a80530a86151c2bb8035067e01dc0df80691592028a03bc4a7173101a612b8ad9037e167c06581af18d1014e0078021095e37642ff8c4d00f2014c019846d1a66112c545850b0a1e10f432886c503d62bcc4d9837d0725014e0078021189a01e46ec8d75007f16340df8085173100860078021002e00ac08a85430a8e0f0446a4021801e00fc01085430a8e272c19682a50af6) (ReplayFast.packedGroup 6 0xdf61e883ad08ea11145d9431f86f6280a12ac00d00be0cf2128c25104aa36ac679431581662d644914301855e0c0213bc59d0c7a2f020fdc1e7181e0a7c0fd827284630d941b5820d047d07ee1278c0e83cf00940cdc59d0c86272439180f5004e07c40f38b6c828b235447f83210d4a226c3b787ed0fca0cba07dc9d3111e1a92069c5fb0a09009601280d301f604d63248723134a109c18f40fb8c0a1262069c0250c9206e4011837503b21c8a04fc00b070a33ca02ec60307810096322859d004a0e4430185ba804b303c2ce8645064e22f4497805d00562494494802500461b3436586c70d9224442f3837d171217042ff841b071e24b40a2892707e60b7c6ef809f1262198c2938731144e284444a8893112e226442487e9155e20f42e784d713a6066c5fb81fb01a603ec09a409f9252167419388bd00561894234886d0dce08c4157827304ee011c006848d013e111c18a42319222229426e850f051e0aac1e688fe828b0174607859d0c8a0c9c1be8b890bfe24b42e08421084e0e3c20d891100460ffc498811509c237a430f8231028a1a3c2c4857d8aa200d21ffc929117a179c4978c0f0056249436586c70d92198c3a4857b124626141ff8733112a21242e78179053e326c64c43ff981e0c6c14f8de286fb303c0b7859d0c8a0c9c02e837d0cba25cc1ff861e8af71b2c3638a2d150230d21bec57d0bfe24b4607816f00ba16743228327122224bc4b9837d07ff0ffc00682550af61ba21bec16f02be24a42ce8327117a179c01589250d961b1c20e8de90c3e2dbc4b68923145a2134427884b0f1e1f4444b8721124e0df4498874918690df6347837d022a1fc4452457d981e05bc322859d0b760e3c006825500ba0c9c37489730af701344de405d8b4615ec60786450be216ec2de841b071e05bc0068b79083a37a4345805d006910c621888388af717c424c4579860e15ca19ac3350dc115de27c844b0c4115d655680e707bd01a60df85db1a2e369c034444f800e29b4620844f0d390b0e4b682c28adb17f4581433f867e25da1a6c03100660d322b3c22d0bd22b6c31484888ac72f5c39045618a4a15121cccc4707322f3a2adc6631869097612e8aa5122d155650b85548ab3285c4d185558e86345457a4545922224944938923083238542168a9f082914c63ad846308f514b641e8bf68a53208c20c8cf48a4324c4493892505be2d22258c29f170205cc08e824f148a2894042849f15950476127829f148a00bc08e8195037912b626286f504a617c41278c99148a16e424f85b481d703ac09f435d86ba34b210ec035031e0724346821c807f12c401f84ac8a3b22cc4548467114d143e3738c388a1b2194359450b8a4e249a1f1c3e3124d0e1e6a185d7070e091225dcd430bbe282c0908aec88731324504441388262b6a096c93d126610e445388d7117e1c1458789fb025904964a2893b11c222bc4a789630976149409984fb0e0a049455c44438dfa347c22141e383c608fa14ec29d17c90de61bc85828a072ea44e28baa859b0d241a582cd0069114e608862683170bb4229818b12d226bc08e8289076e301a274c21b09d2188430f8cf1004a33aa274c21b0c8a191c6758cf10c4d081e39882070e691396231875509f633e2271c479145d13864798a5d09bf00d42a78cb689b70bf43be851705fe1c9a0fbc53503ed12862f489e5102629f45be83ca8933167432187230b76109c1b940a38d72028a248cced12590cf614f827485f7208c67a41b984a20bec392872713921df432c80e91b8605bc0dc433b85560eac1828a1f067a20bc19d433d860a0eac155827b8efa16dc13d433b86760d943a180ef17190cee19e833b18560dac0f7823e891306945d38a8288f704cc25f857488e70c2c392446b8cbe040a199c70f09210c7e321859d0f9504363998bc50fc502de38980b7024e0c7c29b807106660432233c6f1175614d45e9445d88f21c2c29a8a3085170a9419c828a8853093c214403f8956047c01f4141855e093c4ba8be50226050222cc3b1150e14c4222824488a725a41db818b0bea166c0df82ed0cee003412c8b290f1a293a1fdc5830b160de6077813c83cf119c07a85a90b82109c1bc802703ce1892059c3fb0165111e52e8cb918890f3611685e308c600440998575107220ec3e68ad5155e29f41e685cb03350a8651a88fe844b0ac40c08225054110e649a893d09f624ca218cad5150510ae49884258436106659b8922881717dc1604403913220f42b788ff026622921fec07d00cd0fee406881f0e410fde0c589c0825f13f409743f3999624ba17ec7250e460bf4590422f85ce08ba1f2c5fb0df10f8e16f856c87c3089420543d1875a0e341f243c1804e1df451043bf8ac2086c2b143bb928a253c5d1893a863b088418e8c02876b166c2f985ba875f1114228858a841f0ecc2dd8033041e0ebc35d43b38b761af436283af87ba295a1d5c3050e490ea63928723073314541cc42e58b3617c40df82e482b3056437386e5037e1764346861b0b8e00d20ecc59d07de17040ba816f03b233ca0f2c1e510350e8e10d8553094209121bfc1750b7908e6348823886fb00d447988fe86db0d243a1421b86da00ac10d825f00690db62ad8ae886cf17ec5394345925a23ec49743358f1e125a199c7d91b650cc62cd85ef0bad))) (q (ReplayFast.packedGroup 6 0x42c04a809700aa09940948bed0341042e36786c900d630543e788eb05760b6c16c801e820f07f40838766820324a425788bd013e24b42f280250056249449581011262278448889cb125212dc0fd84c1109a248c3c78c82820324a425788bd013e24b42f2802512561b34363882f181e0aac5008465048612dc0fd8923122221341d0878f092e0ce463c403d895e22f404f892d11fe08b449485e5004a1244015892b0d8e06940858db5007a303c49783f3053e18ac704871d10c623ac4248c9d02f2037a01ec09f11fe06940858db5124e24a425788bd125a1794012892b0d8e00f460488a500320404431886910d6212441e876f151a37e468c839505a60c6c3938d050e8613dc0fc855d0986180c1f34101925a08b42f284910d6a0f6c16f403d8216249c25788bd013e24b449485e5004a124401589250d9a1b2c4918525042623ac0f3831b007a281c16084b7158a0e843018910807b00ac49289271246149449484af117a027c49685e5004a124449586cf0d9a1b2c36386c911aa038416a81b70fd62b143fc87f7104621243ec849502f60aec080803d0739079e0f3874284270d0c0ad81e78e8235fc0eec451077d042e04f892d095e37640858757125e0774128821303cd09466ec829f05820ea42db8c988427248c25788bd114a0a5c494809f125a179401284910056249449586cd0d961b1c36488d513c2244400882cf074231946eb80b70a66211c426884f07861e143b6878f0fa20f2c24b8a7d00de1aa443b837117d907765b981b38982152c1a586fb0e7e09fc4d784b2821724a425788bd013e24b42f28025125606cc235886310d621243b781fb140e1bdc60788d50c06136c16788eb02162dca0d9cdd9114a24a425788bd013e24b42f28025092224ac36686cb0c5218ac49784db07521c9447588d513c224440d985230a96314c49141b3925224b42f2892b0e7e1d0c1b68d7f0d360c6c1ae83af0fd626e40fd41a5895e22f404f892d11fe08b449485e5004a1244015892512561b1c4988751034a218c44a846b1c1229e43528629125e149c10941a5813e24b447f89310ea212bc45e822d1252179401284910056249449586c70f9a212406f866f02f207740d284b703f6249c2938a790366225c44c889b0c5e2abc41e876f04a2274c452825598162442128c5270ea204cc200812f0a1234620fdc4c709820b3a0d2c09f125a23fc3a884af117a08b449485e5004a124449586c7140e1bdc58d88d50c06229448881a504c607ec3fd87f5155e273c23589d30d4a18a4109c92705fa23aa0fdc92d11fe1d4445e8b8b0fda079e26d88ea83bb24a425788bd013e24b42f28025092224ac607892f037a382418d8aa110bd027e04f81758bfe1bda04fc02b124a24a40ba84c1124e2bfc4988527013e212c44b81e6813f05d42608927005624940ee8aff1262149c25788bd013e244426288a5002224a42f384b7004a24ac41f887d073e0e6c0bc81e7112a226444d87a7107a1dbc01688ff168e0a5c0998097013215bc035803709ee26f45f68c4911aa1d9447541e7804a24c44958a6f005a2d1a0bac6cb004a24ac0158925096e248c25788bd1252027c48885e70d9a0e840fb893102ea13342ff8b9a83bb0d5c60741758d4214e457c80350aa20bda04fc4b70d4212bc01589251252009449584c70996130c30489270032248c29282c104de303c326809f12621c8c57c82f70e4a180407a859f0a3621fc2378c26813f249c45288ff0266303c32686c90e5a1d4c20087c508aa23ac6258154810b24440128929092224b4015892512561b1c2bd89230982249c16f8527156501fe2938400804b079c607810503ce303c01280478be20b02012c1e7181e093c2ce80470dd201fc0f38c0f004a32944b6816f18a20a7c62b404780fe24a4015892503ce303c012804703ba23fc2ce8923053e2b2c5528a45023a0134006808506f6045402b892707e61584496407f8c061be40f3829f181d011e0fd807f13c2011a03fc1fb03ce0454607404783ce303c12781e7181e01fc45e8251125a2294488859d125e011c00a8b6f124a027c498874904e2057c0b7896d1246375c22e89290be20c7c2f48c0f0fe21f244e7829f175209d418d8460813f079c607859d16de01fc0fd821309c223fc12a88a5117a24a42f48c0f0d9a1b1c0af816f0fe225b43e48923103e0e846eb8497053e2532023c1e7181e01fc0fd859d11d60c04498821b04261ba414f82c1140e326413a85b7098205d4023809f09190c060fd8251125a24440f38c0f00fe22f4452830102be09c2180c92f0e92303c18085f1062a0c7e4e188fe862b1d242f48297045a0b5c190876b0fe10c062f486c7005624a449286630af6248c23288ff0fe2269c352427183ce303c12ac29f04e509460f38c0f004a015c2ff827707261be41bd8271140507ee0f3859d181e00940fd817502de0c0431e805704a2095418f839284ab079c607802503f605d4013859d02de0c0431e805704a20e3412a430183ce303c127802503ce303c0fd8175004e05bc0b98301114a0e3c30185f106290e3e0f38c0f004a07ec0ba8027060222940b78173053e09d402f838f062a324c266896d13350c5645e892d1222249c2ce802b12520c54492438f83ce303c0b7800d02e600642ce802506fa12c21c2c96d16dd) (q (ReplayFast.packedGroup 6 0x11b421f88ff004a28ac1ec8e1111122abc0d3861f0c5208cc4968cf915b6198c46641a7804a28ac1ec8e11110e1f3403185c102be069c455895712321fc446241a79456009449685b1039a33e458f8cdc83370ef4220803107f504be0da81b30906066c0d381b5063604bc0138929195a0d0c080855d012a1cfc314865d095e0e0c47f8db5125a07ac081886b0ede23ac0f6856a8207040c5c886dc83db1e843f5889c83d7236c46188f114f62b043f541e19b0212ca097c1b51616120c4b684850336069c0da8929195a0d0c080855d025e1cfc0f5865d095e07820f5c5e102f625f20f0c025068a07320ecc70509c9071e47088b5113e236c1e688d2836b121c24287430abe15742538dfa834f155450b8cac834313044e5419b93961274521406d9396009c25780fb0bc217c437186e712da01b40cd86290cb21df432b81a1034a13dc6ed8929004a24c43778d111b9906964948ddb124e2444452892d0b62118c3578869107a11ec47f41a1804e2c8439380ed1a76161a0cdc6e3090a066c39187250a2a2c840f88b6c80db05bc036419b89061b8c07d84af0df60a942f885e1004e24a46ed892700ff137448888a511fe01fc0bfc027125901fe09985b108c605fc46088cd00fe231a0bfc463045a02d443187cd15aa122207dc4af00d301a407d417b8b42354a0bcc52714dd059648786f1120102563928b1d0129055645b8249116905162858924826b0094471412f91de23d43898942804f17fc326812f0df21c8c39280f503da0d7c013842708462bcc0d38154825f19342ff86c50dee1c8c392857f14ca03d4238802707ba07c4579403f898617e41d8885308a200fa095ccfd004603bc66d4129849e0a1c4f5811101d5042e12b87bf0509041e1828728820332e465d8aea81f704d40cd40f98986180c54383b108be11141f340df8bd203ea069c00b0b421f6a036c06d061a1df41ba85c081471d44352409f8b5a2b2a04ac723179a1c92036c7250e4e1df42db8dc280bf017c185830d0efa2c8439140698372190c62389c906ea03d40ec405f8e4a1c9c32c8b208083017c006403d8cb20dfa012c03d004a24b4020840b181d010601e8025125a17dc137803d004a24b40208b050b3617dc32685bd0b762ffc4ee840b00d206440ea817706ee07c40f583310e52028c3624041807a00944968761141217dc2cd864d0766083c2de81eb034e08f2012c03d0d4201040368931004a36d412f83170117153c2be402580da24c410d8925008223fc01e86c90116027c46a86f7096e00944ee8bfb0ab21554262892712220c1c475831b114a0cbc09987f70ffa1f6441e8db30ae61344298402580da24c404f8c0f007a166c045821b004a025426d80bf02b6055c55e83be817f2a941fc409591d6025402088ff013e235416a892300da24c4607808b0dee12dc01e859b04362494350802512561b340cb822d036e2e6c12f88a5062e02dc2918157006a15441a5811f124e13345c58b2902661fdc3fe8be90fd220f41c885eb0ae60dcc22d8629036a05940f0409f8582022e2f8803c810b1d0439f81211a8a2bc2036c03d0be200f404589dd124e01b444c883d008223fc012859b010a034c452809f07ee244204fc1330b361d4439686a1078a12fc231853116c215cc27b896d0a46149c4928b4509de13b40278d85070d0216042803d011601b444d876f0082009404f40b58bd2274a04fc40f117a166c4ee892711fe1d4439686a1114a37e468c82d306360c8447581b915b2095c164896d090a20640e3844f1361022e042806d11361dbc02088ff0582235404584db11d61fb404ac4af1179022e491806d112a208c36686c7124e14ac045839501c2124a045c2c1008223fc03688951046022c04a88bd0d8e009449586610ea200f40a288eb002a0214493859b11361dbc39686a117660914222829b071a0e444c6898f0dd2302c24688a500a20ca468c40959246249c295803d0d9a1b1c3da8d6509260e544b4408b9246249c295803d00da226441e8897155e2254411804111fe1d44012892b0cc21b3436386c912223854183808b0f3a124c2b98395025603e42f489691179021601e8047181d01b602088ff0ea200944958661007a1b1c3528a7911d6005449285350a4e248c49385f113b901065fe803d804a027c01e8101008201b44988bf309860ce40f3406d854a2b940128929013e124449584af117a24b408089270e9e1794363802b124a149c53c8897155e08a4491802512561b1c3a7852714f2225442486cb157e02fc449878507e2226441e88230d9a1b244e58c0b096e2294233812f0a7e01bc0bf4041925200ac49284af013e24b40128491007a04044938307054a244445e85e512561b1c37c86fb096e041c54680df0cde05ec1678395073e0e6c0bc8b5f0b5e12b445281ff181e235400882950082200c036809500d60a2c14489310dce09643a7800d010a2e4c3148ba0812b0a5404b809502521e5a036c7a50f521e1440983f116e1010636786cd0f061d7c094806d00aa02d404b80410f45041e04f84af125200ac492892d004a124401e8101124e0c1c15286fb096e244445e85e512561b2c3638847109a213c42487d90f0a1eac3b6878f0fa2218c1f88721162e248c5af88a500222a0c1e1845716e20dbc401880910021e6c3768295020e) (ReplayFast.packedGroup 6 0x2d4417d88868197190c00580c900fa18f431489cb0202032c605892f070624b46ce802501c2039e49a8933117e244c4808b51045a039a070c383125a367447f892707e6038407cc8c111b22454116871f01cf2cbc53140e1804a14945a88529110d032e064810101c218f432189cb1b3a002c1f9807d0c52006406580f9024a24a4073812d1206228448288b9016623f2096c10f038e1c7c1738d72824b002c0808139024a04b209ccaa5046904b630180c900fa191c31e859d17d20804019868f1306073c3a3862709d2331c1f441258c060404064807d001618f42ce8343017e2fa410084431a4d03e66ce81251215039e4b18959128e232c4a8891f016622c2065c93b126a04b448040c9813632ec1a584de81371d0c3a08691011501f6127829f040a1be2025c36b00fa0d92005c21b0016012c023800280f71ef43ba800c8007190c497801511d618a410d86430c7a002c6b8807b0006221a03dcc9511a9000e03d88a511aa222455787e1043618f4012800b0136190c6b88003125a1674015862900f617c43de8019117a2e7c14a848301f226ec11d82df001a067432e819081370054005802b00f6167432385f10272062401a8815013613342418b450aae254c603409b8ada00aa03dc02b175e039c01586430c7a002c00a86470b3a17c403d813903a600d404d80c90196087420381d4827310143458453037d01ee10d807b1262248c0128d710de2373207bc9671b161bc449e40c5808209d2005c647087a0fbc2ce800b0012122c06284ef1bfe15042a3802b0be22ffc10840c1862203da005c647087a1674005800d18e2101c6db802b0be2026c065400b8016191c21e801507de1674060802b0be2056437484eb033e1a2c0f481be8017191c21e83ef0b3a063c241802b0be2069427884050c36089455d8bb30016131c0a78035149204e40eb41a58a8e150c273819f806a0724065418f8c8e10f427984ef1bfe33a430d8541006a00ac005c00b031e0b920cdc0350d16290203ec20d1a49019e03e82a9003a16bc0a08066830b32741a187430e8215442a78caa830317c45cd416d943a09a206ec0dd05ce2dea079c2a900fa03cc3738a3b12d903ce15484c517de25ac1dc816d0242060437280f282db1a640b64181898a25ac1dc8bef024203cc4d7825904b612ea0bdc30306c105b66a184ab1651055e09081d2819b0ad4066407b8906131403d8bb881cf0ad41f2802a819b13243ea403f807e284a027c4c70035008607385110a26264c013802b043600842f8859b0cb216ec0b689970dd2055c4cb821b009e0ddc0668244809f265c1f0800d009e13d20abc157048a0ddc60341718be200f2073c0e70552066437c416b843624c20a9c2a70fa9039e073802b0b361ef2097c12f1259039e52380e6825f1d3c49340e78056067c097821b004217c4073877d159e0af439585bd0dd22a7458e40e7805617c40cf812f01ce0a04013802b025e039c005819f02d6006401185f102f611d40b88b45150e054c4d84171825e00ac07385f1033e296c0b881c30182074c5944171825e009c015819f01ce002c0bd85f102e2086c437844e82f700ac2f88e0d17fe05c20b5c0270056086c0b580e7932e13cc0738c1682d717c4005817b02d60ba40c289ad058e339c1ea869d019206aa097c723004e00ac10d841f0be204bc158818107c106461db8842825f112c34e8dc7005e067c0e5412b8256086c00a8d9e80a7014c3a1412b825e04ac4a1412f8e1e24aa095c70f1249012612b834302b61d042288d7f0d36340410a822305a20bfc02480ce814f01fc4b686e70552029c1ac801c814f131424382a907f901fe0368927025e24c44b68483014e137403f806d0dce24b43a7812b0cba01843318929032213dc5ca83f283232494385814508ee1b8c1f188370fd213541f58acd0c3d04ae492870b125a1d3c0a284dd02560f8c41a89cf0e621cdc377831b12520a940c88284825713dc1f987270e46195c4eb407f91aa120c097806d014e04ac0cd84af00fd066e498894909ba376c1f988ff028a24bc1f18a91157101fe09580a700da04bc6ed8483090a1b8c07d819b136217842f88929034e0694314807e834f13dc4988d110dde04d20cdc12f014e01b46ed812b1222121c242896d0dc6057c6ea819b0bc20e0c2ed8abb037e12a40dd8b28833724c447f892d114a018445e80b5103a1fc2095c06d124d029e036812f090604ac493802711aa0b141f9894909ba23fc4528931028a24bc0538ab88257272c24f8187004e01b40978025126224bc13782a50f9e17dc6c881191b2501b626089cb13ba18142ff80e90a921534260812f033601b4095419b81d215242a684a7094a121c242896d1bda34dc594412b825e28ac2538487090a03bc69f8dfa81d3130409780e913ba066c0958d3f077207820cdc5f712da130459484a901061e6407a813d875e11141bc412b8bee13041a680f5022633f2087c10f114208dc44f410f821e0a5414988b8821f234414b88b481d3130437d82a70dee12140cd84b30106078407485ff01eb33f4095813c81d3130409786e701d2160c2c3846d021e34b439382cb145603be01284b881d3130437d828f0dee04bc24184850dce1b8c52880e9027a162c211806d0a3d03a627b85e10a2e03bc07480f51292162c1d782cb08aa)))) (q (q (ReplayFast.packedGroup 6 0x120c0198553077212d46368d250192074c22584f1008a3334181809a81930a9400a817b0be202742cb40ab898202ac49340b98b46093c5a240ab898224c46658483001e130c2628171015613142608ccb001e120c0b888bd09862444205892d0bd20b7c3a5870109ee1c54012859b0b2a17c41d1892b013a018431584f116620114169809a815722f445289310e96332c00a88eb001e1c04488802511aa0b7414a859b0be201ec49580ab125a0b7c03085e90c562cc2055c025005a23fc3d982030ff218a43f080b90d81012e182804b04e502861488221064619cc086409b849e0cf2042c92b033a22f2040c0e5000d00de6ec803713960324040854b006e1bdc30186fb02ea0a7c07481e119b203d422083fa810304b409e80370dee181430185e1102a05d410d8081121623f448189011212228445c865f074211e43798011097a2b141e1852308aa0fec0178d7f0696045a040c13d025600dc37b86050c061bec10d8085117e22ec460829f010205540c24085924604f409580370dee180c2f0881502ea086c0df8085123a197c04d891f09b6017c0ae88ea8137067450388d2810b028409e81bf025600dc37b86050c06178440a8175043615940558425034607945038037102a05d444f8c65010a148c04d874283cb06fc0958565043600dc0ba88150dee178430186050156068c32f826102b9068e01b8175043625144b1805f030a092447040ab874202ac0d18a0711c1068e0d18c5c8157092437580ab128a0676315819c81571bcc23c8aa913de02aa0dfc12b006e1bdc30186fb0436250c48d829f0102237c4758249030b00dc37b85e1010a009432e84e2827b00dc40a85d2825b00dc40a892881430204475409b806e32cc6bf8dd90259022e3ab8d4b02b102061a1818502b61d045b982a90aa2020201bc09b006e0d241a5808b0141026e2608923095e00dc1a4808b027a1cfc32e8027019204ac04d88eb098e086c128838302bb00944948911124a174c46a824909c504f601b8349069600d404580c90672026c26384af133e0e0c09e40ab8706255c4a288af123a257446486f3037d026e1a1803680a724a449589110bc60b3a01bc4c10992026c01b80530e8207a43a18d7f0103022c2a7821504ae02ac6804037956a02040f280370136130426384c90e821d0c045854f04321d0c29186a10e8235fc32e86f311d604ac396842b004a12dc10d81bd095e0e0c0ae81eb0492340403584a7092a1ba418c882083d7009412381eb115a22a4451859109c507ae4958c651221057646f8591187502060f28928806f24b404d892b006e277c494403791d62ad404d812b0e5a13042158025098e12dc10d85650de61644040815d051e0a7c15288ff11aa09243c482d50fba09ac49280370bce244201bc025122216443798781109619bc370878f138e1fbc1d08415037e0cd429b803715c505762ff86f88103131c264801b03d622f4305808102b907ae15388bc83d32c240ae41e59a2a0576045874280a7014c0ae808a82cb1cb44688165007506264478188837f004442381be83c3153464f41d796122c0457741d58de22daa0e9c79908fa0a0c2d285de839f0a943e741cd849e28a208bc08b0e89002617c8299065a1f3c17780078012045c00340099c06045c004418b8a760c9439a4171854e062a03dc00b00f607942de40c5981617c40b8824f053e10a402e8b810032008c186837d018901ee2d1807a83970e241e740d1845a04cc3a7886910d620f43b78573104e346417180d0839317e4241803e838f0a5c008859b13ca128443d8c74837f19bc0df4067898a019a0e1c15f18e907063a48190837f12f41d084790de6203c4108497137e01c420840a9883a02a20ddc4c30bf228920dac3251649060e3ad818281bb1bac06e41b38dd608ba033c0f300cd040e3ad81028093086c024416d8dd605b20d5c59103ed04e63ad8138834f36d45c541a5804e0cea0cfc757057d06762f2821683231bbc2ad418f8de22f2a05ac75b016906263788c34802f086c00b41598dd62fc20a7c257067d050e127829c819f070401040c392f2301a006c0c300190136026800c801300240674007800e033a09ec025125223ac248834482730a5c1e6412d827a1cfa092c033005e0efc11c410b895e014207cc98d1405039e2f18c2481c712f422e40e18e622fe43dd405181ce190c31e8cd7004a039c321800b00a2252403e864707de191431e86290b3a03844b18daf12b2251c4658ab707b2179456c80e30566217c4e78c350e6624f418d857512d9038e152832d0ee20bc4071810b06c1038603e88d501c2302c0738643001601444a4807d0c8a18f4314892d125203bc45e86630bca28e447f82a50ee21f3c5728be081c300940738643001601444a4807d0c8e0fbc322863d0c520e0c496892901de249445e89110cc628e40ec88ff124e0a9409d80e081cf014449840e185e208c2065c0251b9903060ea837b17d101966ef892e80a3190c00580c90a3201f41f7859d019603846058603098609bc09c8be9071a003412d86e900ca01440268cbb032a0a34588834302860302070c1010196032403e800b0c8e1914321863d0c52133415480e114ba0ce411f81f481c324b41c180251b3a0384073893c81c33674496838311fe249c1f9892f01f21cb421580250a4a) (q (ReplayFast.packedGroup 6 0x3ba074c17f125d039e26d892e80bf24bc02f88ff01c3005417a802880bf23fc0d0892f13c223ac47f805f006e291c184802704de248c2f885e1006224c4386815c80bf0aac50080271682017c2c0813b0efa041a06cc18b040e25ba06bcaa50ee900be017834702f902a600580a881030b4c16b809b11d60d0c50d808113d1034649389230a561494498821b12490146008831d0f3e0142014c2a50f9e0cb401486a68193032450340cf84a60e12061cc0b098a0f5c03340bd82e6181415681ad0362082c1208a60814712bc01380028133212441180e680f7013407c40738de21d3438080a100f61a140398782812f0d0c57c8433023e046c2244093806e009c19c8a4313961d040f38af7094608641454075874206aa028c133052e025c03a80988097009c14f8051018606a4025408d980e34e2045c50d0ae5021609988850ade103421780d680f718cc318877680d32f6c302806880bf0c14118805f08e5019610481e280bf0dac0f78230806b1a242d185d701d200d202ec2571a1d014612783051af900a63bc8006803f005c0b5801712621c1c16e80290d4200dc44186eb0e2a019401b801e8053023c01b892711fe220c5068924803f1c541f9871a802f005c47f82a518f6005c13082b711fe00b4396892d0e922d040774017910626a401486a10dd609243ec83210e9a076c3518417108a03644ff80170efe216c31c86291376057c36082b90c221f0c0a48167032e007c4188d9111061a8c3ec8321108a03644d484170e9a1c1c375824918de1fbc2b284d30a0d005e14888bd11061a8c4d4862900520a4c14787150c1622940a888ed0f6a0fcc00b896905da03941bb8bb68053220c35187d90642211406c89a9082e0ae437582490e9a076c4ff82dd00a200e43bf877b0eee1f0c3eb87950f5e00a4570829300b100a60a481670d460364190874d125a05643f580930fea00a433589cf017a134418940518dd609ac136829102921dfc3e18166807f028c4d38c74807b0094496892b173e2d72006c97b0007180c02d8003001a167401f8051005600f201fc03f076229b44b640198c06014401e400d8046000c02d8c0b0032017446a892f125a23fc04289288007302c02d810f004628ac0128931000604ac0068015125e2354491892d11fe0b9c49589250c56017c0c7400d9262018451588eb01ee24b40b283211b5a043437888d7117e022c49c400380b6180c2ce800d00560054001807b076a265c53683d31749003602d8023145600345cf80ca801b008c4a4859d1816016c515860315b2095c552803d17d218a408583ef071a0034026814f03360d0416882cb0c3a0b4c0768bb302460e542918b9f0832043c012892d11fe24bc45e8923114a08b438c8887111a208c3b78493093602341ad405f804a224c4418719125d00f62ce803c80bb180c2cd84588083215c491403d8b7a16ec40c8391071a044a011c3db1262180c011803d00ba018409589e112f62d1c4a08c0b1aca0104493810f083224b447f892b117a235449188a5124a2e7c53c822d026602ac27e88991136034441e876f0ae62f8c0c182e3186d01762ce830f0c8620642dd85770c4901064a08927173e35942018730807b008c0128931148e033c0158015168e166c0e48b9c8047180c0dc80230a5e0082011c931037223ac38685930c060f14019806100461b942cd859f0b42270c02f8b47144a0a7c52284b7098601ac0218419128235a428e827501c20b4c44a889b10461dbc24a83bb149a24045f188be8047180c01e805d061a2984301803d00ba008c2c9801902de010402f837d049e289414f811d148a130c67040418c0600f40b7805d061a010404d40338b3a0c3c321841d0b7613e41c8838d006630bc08941178512322c522409782660a5c04b41138c4218942258408821b1d4419086a50076226c45a876f17cd03fe0c486b481eb01c4037897081870aac182836306d6044c616813e80ef0b3415380c316590116019802f077e01da01ac73f02ae1d02018c0ff0062011432e873f0e820d2409086f9006a09f422685dc81d718ac5a740e9889a1cfa06bc4bf0ec615c2055c6f1036a271429f409d864a049c6a0409181222eaa041c1050349012e127812900960cdc075406389f62b74293852d111501162f88031892224a2007c21b0156131425b802b0b3607240108d71025605c4022800f0062221c4448ad5155e035c041892c801f0324260800f0e2a17c42cd83a3001e166c2f8801501ca02740f98063045603a42788be9199a2ca46c18c8081d3011c00740e58be22ec206bc389125a035c48888bd08c617a45ee8a831165035e4638bdf1236172445640838c5218ac4638bdf123622b42f880110bd2072c2dd4031802a23ac260800f0e2a009426284c30e361c5c1698629010610d45348031013612b42cd8c610b75020e00a84830982003c2d180828193249426288a5125a12dc26184c5098202ac022891101921c544a4848f1262118c0128527169220e441b883515aa220c3f489cf0e361c5c0ef863501ae1b4c23f88bd0e6217a41c586630cd2200c40583a681af135c26a80d706e2306a064c8a505be24b445e85210bd210c2041c4c1001e066403d40458982249a018c2a5008a00c404181cc808b093c152800f01d6011460681930069011612782a5002a) (ReplayFast.packedGroup 6 0x17419680150002002406b84af04ae2f840a782d1032a266c3b0804d00ca3384088836880130004257801504ae004c47f82a50546036c004807f15b2266c04640138002095c009802f053e37642ce80ce805f0d3c46a803901e62fec036899a80270d3c011892f005a00bc4988001095e22f400a8925004a0fcc0a2803b11aa0a443518881111a273c3dc876f002601140af8277125900ee011892f005a00bc00084af002a095c14f803b0816281c26280e5093e280a01dc0c9125d00b6011892f002a12bc01b803b06860fcc47f8b23005a24b4021888d0ede00f4247804511aa02ec04081a6808b2c8c47f892705ce030c6fc403d802a008c497803707e600ec47f8b230086221c4118001068612bc20c80d101ae049401e819519ea06f400c4043924a1c140128ab90e36020446a403d804624bc01b80d11246005420c802d125a00ec47f892707e6249438284af1102222c44687b9107a1dbc26b842d015a244450d8baf01d900b61a18042800312bc011892f117a005412b8001006e00ec1a183f311fe2c8c016803d125a010e4ef805e807b00dc06880150832249c49589250e0a009431580eb1112220455787b908d6135c49480ad008a03dc0be402d806e00ec59188ff124e24ac25788bd002a2494382802503ae24b4018862b01d6222455780b508d624445fd8928800312bc011892f117a0054492870504ae24c4000802f005a0d3c01e84c10092000c02140499412281c05588d4808724444958025125a01846ec862b0bd208b44528a7b14722ccc43188d505a61f3414f81c304e500f6498892f1256249401283f3124e051402486ef125203cc5fd88a51222010c01e4049926224ac0128b5d125a010c5fd84c30c1203c45128079018d010e493834f0e0a00940338599114a04cc549856f05ce20d446a89cf081605e4494402d804624bc000802f1262005449288ff03420a8c06d88a5124e24ac0128911005a00f6496862b00c500be498874d0232068447f40019262008c497892b095e00544928257056e10644918001005e1d343a488ff125a09bc4e58a530bc217dc25b891100ea24a2017c2b704ae00542578023000224bc5cf89231262010449588bd007a2354004802f11fe0034496822d122218ac2f480a4807b0adc00a8925095e008c49784191262010412b8001007a2e7c491892b0e0a010c496862b031e2254449884911060fb447f800d17fa014a021c015124a008c4978501095e22f438282b7183a376448888a51bae004414a80430122119c2818bab0ce619c407e88210656220c03983ec80870054492892f0a0213fc25788bd004a01ac03780710086073c47f40438e0a01cc1f6888711021f8441189cf13da2a3c68180d8807b2e7c4918931125622f43828025007a00b460e8dd9122222946eb8297005e235405086a3110e220441189cf0f7227b454784950026058407a402f9bb230744888dd71256102c14f82c101ca24a407885e100d602ba000c92f173e24c40208419125622f4492802507e6249c08c803d005a000446a829f081624a40788179018e225416988230bfe2e0404d8cf5023a291402186ff19c100b601688fe80032d7438286a305ce0a4444080c7139e1ee4338800109ae135400980d901620fd40b0861880471c5401089270092028c0bf80270e2a0084018812b002a095c05f8023068600ba011c923002a1c540108b8f004e03846da84af1262029c6b480230e6224a44888099112900be3a0815b005e077207bc01504b903b616981a681c7038c5d440a38e2a008400a8068809303ec05185590091028e07087150042030c01384af002a029c05185991252344427b80e991fe22f44968927122204e4452408d8ad216a404640e78dde1c141738ab9018e2a4c44086750262273c00083510e69029e12b81b9004e166c2f886e903a2008c05380bf01810126013804881cb093c08b402f823600ba06ac1c70ff5004e3858ab90ed20b9c0b68b1f04ce1b7c36a824b09ae135406380d5086e004a05dc8d50286248a042c63508250166061864a807302ac01040018e0203643c987b10d46222c41e88810f72221c3f08735064a081c17386eb0026000412580bb04d609a426c805902c60212009c6a311021ee43808735064a081c17380d90f0e1ec424084d70072004c12680ba81c727140ea40ab805624a447f84af124a02ac2ff892d1bb2038a055c8bd124a00dc49888ff0e9a1c042b287df114a038c496817513ba307425b89230832010448880ab074a320c1d085e7002220943c78899102609e420840e3914a22f401b89310dde1d3413086a1033a0034065892b1222095c0718a0300da248a014c037126212dc2608c831245001e152832d00520a1c14282f3000e0f7c0a781948173131c01b89f313ee0032054c75913cd025e31581d880bf025c0ad400f801e2052005c02b0b36005400540398072035405d403f817200aa00cc21b0031002e00580a91b0a039201dcc8d054a056c02e87cf08a232f2010c92f13c2017c073803b01d2244446a803712621d4447583210e1a37640138399006200844928a07053e093c25b84c1020a094c63d8a451ad23264035815f0a06147401f88be8077039c02f892f004e24b401b893111d6009c3a8802501da2e7c257803a81db00dc498875104c2009c4ee84af0be2))) (q (q (ReplayFast.packedGroup 6 0x24b400a8923171e095449486f300562494012801300060e842f1856315520fcc034892a802b002400a400b8012000c6da800111d600340098017001624c200bc011001a12bc0098005005624940008009125a10644758249004a23fc4918929114a22f416a86f317c602cc3fb8911066600644954011800606bc0068013000600044758baf0022249410d8931168e002e47f8923114a0b540054011899e17e400088eb001a092401280090026000c5d78d65002213dc1f988ff124613f44968db5171e229416a8133016e002c4988077006a1c8c45e8df9006224ac314822d0ff2022c0db87e11302116a008c003175e359426785f9001a0024009800111d624b46da88ff12462e3c45282d50266002c2b78931108201dc698400d800a2352005c70d06422f1a004c00900161d84013892f0026086c49284fb055219fc00b400b80020014001800b026a000c5a389310012009c4978005000223ac46a88ff173e007c19080f30fee0cba005c9310012002c37881711245002e0018b471262009c497800111d61c1c002801311aa23fc00f83210fee224c17587b30fce28642918ad2801305d4013892f11fe004c001800511aa2c8c01583f3000223ac0128929124a0024498800b114a04cc6fb8707096e2a4c2918d98801700044758027125e007c410802b02ea13142658419171e33d2004c527003500160098003000223ac006800b055e001401386ff125e2c8c012802b07e624a448888ff13ce249444388230e42248c09b8008800b002c1578397000a00c4005892d001a000c01589291222174c2f18a891222385420c8923171e2f0a005c011161a002a00dc6ef14690046005805b003602f2005c05b001a000c503801109990016006802b0016000c00e8023004e24bc1f9801712522c340024023803a0a7c006800b0006008c37d81010999008e01589250026000c00088eb12622d1c29384dd0e2623fc49488a5125a0c8437781330af2283c39a401d853e0034015800b003a00043018032803b0094001800111d624bc1f98b2311fe0b5c4f3888d0ede005c59d8a850c12069a00bc02500062c8c00088eb11fe279c445883d002622940998d6501a215ba005c2af072e002c10d800d0006005c013892d1512311c27b892911fe2e3c2a24017804a0004475821b124a00340098003125e0fcc591892911fe24444f3888710461c8449184c507920012005c00d0026000c00088eb1262164c02c800b004a2494293801d0b3a003403e83271262000c02c8593168e004c00088eb004e24b44948663002d007649783f30541003600685f1049e06ec06982c2802f24b447f891101be22f2006c9230026000c00088eb004a00344928017125e0fcc20588ff125a36d416b80a91116223441e876f0a7a24440c681c5034d005e24780030302009c2f8859b0dee0314266400d8302086c205829f091e000c1b3800d0c2d004e0018926800f086c49480090706000c0338007020200c400b8629124e040c5608012802f000c00080948027004c47f80170006019c46a800111d60b546fc4017801200560018db480270074001814100230a7c37d82c101ca127c04f40099252009c4978005891e000c00088eb004a23fc4938b23117a00ac4888b650bce279c443888b111a1e9c56a883d0ede019c4528599052e004422b810900a1000e001800911fd000e01b8931000223ac47f83210006001446a82ad07ca00dc498802b125224941e484b70982131c49189110742038a002c00311fe00e400280cd11490016010800111d600dc49880170fee17ec16b8321010e0a4c1a9821f02a6013c52c4003800223ac01b8931004223fc45e801311aa00e400b87f70fda24b400184391149000e010800111d623fc45e801311aa00dc49880170fee1fb44968c1d12220c8416b829106a608841aa88931042092401c8707013a000c5cf8923087603740d984bd0f0e058402a808902960012009c021117a000447588ff05ae00dc4988321004a098400980b912220454452829700220054496822d033e17a418a83530ff21fdc3fd87cd11062abc53e89e716d202140a3892b02d2002c3e189250a021dfa00ac021002613040244013917a23fc00982971bb22292009c021124622f400088eb11fe0b5c01b8931064237644528013081624b4006822d12220d4c6eb85f101a9004e01088ff1bb20a7c4918037173e0004475893106421c5401580e5124a010420c806b0a06004c25b8048801300dc010874d1261001e2cc83f301d224a2001c5f713b9000600a8025056e008c497802d126200240208b9f000e0d3c3a6802f000624a400088d505ce02ac01d83f30cc6031a000c003005e0054000800901ae12bc14f811d01ca338403d403b925e24a43a6834f0082249401280ab07e6249c6b280e6800700b400380150002002406b84af04ae266c2d18003081619e40a6817704ed000e1a78c7b053e000c01d402f830200ba01dc5f1018100be154802d1262008c00380150002002406b8b9f1246010420c84af124a095c522806b11ba16a4374837b00ae004e497892912621d341a788bd0e0a24b411681910cc61794001889501fe119c4888823078e126a003c015000212bc12b88ff000e0054000800901ae23fc15287cf0026237412b85a90dd20e045898d351765004e47f82a50f9e) (ReplayFast.packedGroup 4 0x24942908063107220dc31586370c6a2b54441892b05c216743bd824f044e201445e85e91a79002e0158009000a002c01f800e8017002400180050556001c1e284cd192500260028047000a00840018465124600dc4988a011386001c0158929124a00a441188950bfe07044964005800a31ec1528002800b00ac0028009000612dc00383c5172e1372002c0090aca23540058929000600144978027168201a4049892d00120004498874f01dd001646a800700060004475801f10c20014223892b162e023a002c00111d6007c41b8565000e0f1400189310a421bbc0c38004801700044758249125200944928007078a10644918e15171e105437988210666007c4958069125d00260048927125200dc49884c10dde002c0ba892c8017008401b89310006000435087491682032a004c92711aa24a449280371262248c00088eb0042007c41080070006320c3d68dd6800f24444bd8002800b1d2c3758c6e8007002c00480050026000c00088eb000e003446a8db511fe24a416a80f302e22fec45284dd1bf222f448882df0ff21fec3e68ad5155e166c2b3400d801224b2003c4af000a171400480030002001c5a380ee800f00341e285c50016001400488ff000e24b2006c00b07b62442005c00900060004475800d0492004401584190016)) (q (ReplayFast.packedGroup 2 0x248c0158929124a0fcc2b1400b8006001415589c3060a09ec1d540018006001464b8009124e00940028007078a000c49680011262086c4928a01138613342f08447006224ac04b8083125d0006004800500060004497804b13850006004812f0e5a001c1e282df125a22944938599004a001400088eb0016) (ReplayFast.packedGroup 1 0x18005192e00044968009001624bc6ef8009124e000400180050556001c5448c7b01a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831831 : (runProg 6 (evenMask 217) (s1831831,get4 s1831831 0) p1831831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h60 h91 h106 h114 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have good : Claims4 f s1831831 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1122 7),Z1886,(R u114 Z2685 114)⟩,⟨⟨(R u91 Z516 91),Z3873,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1360 91),(R u57 Z2083 57),Z2838⟩,⟨⟨(R u7 Z697 7),Z4092,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1518,Z2339,(R u57 Z3106 57)⟩,⟨(R (R Z924 u3 3) u27 27),(R u65 Z1681 65),Z2474,Z3380⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3718,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1168,(R u70 Z1944 70),(R Z2748 u125 125)⟩,⟨⟨Z566,Z4019,Z566,Z566⟩,(R u91 Z1406 91),Z2201,Z2859⟩,⟨⟨(R u71 Z732 71),Z4112,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,(R Z2381 u106 106),Z3204⟩,⟨Z975,Z1754,(R u121 (R u114 Z2523 114) 121),Z3427⟩⟩,⟨⟨⟨Z391,Z3764,Z391,Z391⟩,(R Z1213 u72 72),(R u71 Z1991 71),Z2783⟩,⟨⟨Z610,Z4039,Z610,Z610⟩,Z1460,(R u124 Z2255 124),(R Z2909 u128 128)⟩,⟨⟨(R Z789 u72 72),Z4132,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u91 Z1572 91),Z2409,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z1034,(R Z1797 u67 67),(R (R u114 Z2592 114) u122 122),Z3488⟩⟩,⟨⟨⟨Z459,Z3827,Z459,Z459⟩,Z1269,Z2025,Z2808⟩,⟨⟨Z656,Z4059,Z656,Z656⟩,Z1491,Z2307,(R u57 Z2929 57)⟩,⟨⟨Z847,Z4161,Z847,Z847⟩,Z1634,Z2430,Z3319⟩,⟨Z1079,Z1840,Z2647,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1139 71),(R Z1900 u69 69),(R u124 Z2690 124)⟩,⟨⟨Z528,Z3877,Z528,Z528⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2107 121),Z2843⟩,⟨⟨(R u7 Z704 7),Z4097,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1523,(R Z2354 u42 42),(R u57 Z3116 57)⟩,⟨Z931,Z1693,(R Z2485 u128 128),Z3386⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3724,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1176,(R u70 Z1950 70),Z2753⟩,⟨⟨Z577,Z4023,Z577,Z577⟩,(R u124 (R u91 Z1411 91) 124),Z2211,Z2873⟩,⟨⟨Z746,(R (R Z4117 u42 42) u106 106),Z746,Z746⟩,Z1550,Z2387,(R (R Z3208 u125 125) u128 128)⟩,⟨Z990,Z1773,(R u121 Z2531 121),Z3436⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3787,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),(R u71 Z1999 71),Z2787⟩,⟨⟨Z622,Z4044,Z622,Z622⟩,(R Z1476 u125 125),(R u124 Z2268 124),(R u57 Z2915 57)⟩,⟨⟨(R u1 Z798 1),Z4139,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1578 91),Z2413,Z3266⟩,⟨Z1043,Z1820,Z2607,Z3508⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3831,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1291,(R Z2035 u8 8),Z2814⟩,⟨⟨(R u70 Z668 70),Z4078,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1496,Z2315,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R (R Z870 u2 2) u50 50),(R Z1638 u128 128),Z2439,Z3333⟩,⟨(R u70 Z1093 70),Z1850,Z2666,Z3591⟩⟩⟩,⟨⟨⟨⟨Z161,Z3654,Z161,Z161⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2707⟩,⟨⟨Z542,Z3881,Z542,Z542⟩,Z1386,Z2188,Z2847⟩,⟨⟨(R u71 Z717 71),(R (R Z4102 u42 42) u106 106),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1529,Z2363,(R u57 Z3123 57)⟩,⟨(R u91 Z939 91),(R u114 Z1731 114),(R u57 Z2499 57),Z3412⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1187 u8 8),(R u7 Z1965 7),Z2761⟩,⟨⟨Z587,Z4030,Z587,Z587⟩,(R u124 Z1419 124),(R Z2220 u123 123),Z2881⟩,⟨⟨Z755,(R (R Z4122 u42 42) u106 106),Z755,Z755⟩,Z1563,Z2392,Z3232⟩,⟨Z1003,Z1780,(R u114 Z2571 114),Z3443⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3794,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1249 121),(R u71 Z2004 71),(R u114 Z2792 114)⟩,⟨⟨Z633,Z4050,Z633,Z633⟩,(R Z1480 u125 125),Z2280,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z824 65),Z4145,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1593,Z2418,Z3273⟩,⟨(R Z1053 u69 69),Z1826,Z2620,Z3515⟩⟩,⟨⟨⟨Z481,Z3837,Z481,Z481⟩,Z1297,(R Z2059 u72 72),Z2820⟩,⟨⟨(R u70 Z676 70),Z4082,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1509,(R Z2326 u125 125),(R u57 Z3011 57)⟩,⟨(R u114 Z884 114),(R u1 Z1647 1),Z2459,Z3341⟩,⟨(R u70 Z1100 70),Z1860,(R u124 (R u114 Z2675 114) 124),Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3684,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1155 71),(R u70 Z1935 70),Z2726⟩,⟨⟨Z553,Z3885,Z553,Z553⟩,(R u91 Z1402 91),Z2195,Z2854⟩,⟨⟨(R u71 Z726 71),Z4107,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1533,(R Z2376 u106 106),Z3180⟩,⟨Z952,Z1748,(R Z2511 u50 50),Z3418⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3760,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1200,(R u7 Z1977 7),(R Z2776 u50 50)⟩,⟨⟨Z599,Z4035,Z599,Z599⟩,Z1450,Z2228,Z2891⟩,⟨⟨Z769,Z4127,Z769,Z769⟩,(R u91 Z1567 91),Z2396,Z3236⟩,⟨Z1022,Z1789,(R u114 Z2583 114),Z3462⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3806,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u121 (R u91 Z1257 91) 121),Z2017,(R u114 Z2797 114)⟩,⟨⟨(R u6 Z642 6),Z4054,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1486,Z2300,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z832 65),Z4156,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1612,Z2422,Z3280⟩,⟨(R u6 Z1063 6),Z1833,(R Z2642 u123 123),Z3528⟩⟩,⟨⟨⟨(R u91 Z506 91),Z3854,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1320 u122 122),(R u57 Z2076 57),Z2833⟩,⟨⟨Z686,Z4088,Z686,Z686⟩,Z1513,Z2331,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z898,(R u65 Z1673 65),Z2466,Z3373⟩,⟨Z1110,Z1879,(R u124 Z2681 124),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1124 7),Z1889,(R u124 (R u114 Z2687 114) 124)⟩,⟨⟨(R u91 Z519 91),Z3874,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1365 91),(R u121 Z2102 121),Z2839⟩,⟨⟨(R u7 Z700 7),Z4093,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1519,Z2343,(R u57 Z3110 57)⟩,⟨(R u91 Z926 91),(R u65 Z1682 65),(R Z2482 u128 128),Z3382⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3719,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1170,(R u70 Z1946 70),(R Z2750 u125 125)⟩,⟨⟨Z569,Z4020,Z569,Z569⟩,(R u91 Z1407 91),Z2203,Z2860⟩,⟨⟨Z735,(R (R Z4113 u42 42) u106 106),Z735,Z735⟩,Z1543,Z2382,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z976,Z1760,(R u121 Z2525 121),Z3432⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3767,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1214 u72 72),(R u71 Z1993 71),(R u114 Z2784 114)⟩,⟨⟨Z612,Z4040,Z612,Z612⟩,Z1466,(R u124 Z2257 124),(R Z2910 u128 128)⟩,⟨⟨(R Z790 u72 72),Z4135,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u91 Z1573 91),Z2410,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z1035,(R Z1798 u67 67),(R (R u114 Z2593 114) u122 122),Z3495⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3828,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1287,Z2028,Z2811⟩,⟨⟨(R u70 Z661 70),Z4061,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1492,Z2309,(R u121 Z2942 121)⟩,⟨⟨Z850,Z4163,Z850,Z850⟩,(R Z1635 u128 128),Z2433,Z3320⟩,⟨(R u70 Z1086 70),Z1846,Z2653,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1142 71),(R Z1901 u69 69),(R u124 Z2691 124)⟩,⟨⟨Z529,Z3878,Z529,Z529⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2109 121),Z2844⟩,⟨⟨(R u7 Z706 7),Z4098,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1525,Z2357,(R u57 Z3117 57)⟩,⟨(R u91 Z933 91),(R (R (R Z1718 u2 2) u42 42) u50 50),(R Z2486 u128 128),Z3388⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3733,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1178,(R u70 Z1951 70),Z2755⟩,⟨⟨Z578,Z4026,Z578,Z578⟩,(R u124 Z1414 124),Z2214,Z2875⟩,⟨⟨Z749,(R (R Z4118 u42 42) u106 106),Z749,Z749⟩,(R Z1555 u27 27),Z2388,(R (R Z3209 u122 122) u125 125)⟩,⟨Z1000,Z1774,(R u121 Z2532 121),Z3437⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3789,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1225 57),(R u71 Z2000 71),Z2788⟩,⟨⟨Z625,Z4046,Z625,Z625⟩,(R Z1477 u125 125),(R u124 Z2269 124),(R u57 Z2916 57)⟩,⟨⟨(R u1 Z802 1),Z4141,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1579 91),Z2414,Z3267⟩,⟨Z1045,Z1823,Z2613,Z3509⟩⟩,⟨⟨⟨Z474,Z3832,Z474,Z474⟩,Z1292,Z2039,Z2815⟩,⟨⟨(R u70 Z670 70),(R (R Z4079 u42 42) u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,Z2320,(R u57 Z2953 57)⟩,⟨(R u114 Z875 114),(R Z1639 u128 128),Z2450,Z3335⟩,⟨(R u70 Z1095 70),Z1852,(R (R Z2668 u50 50) u60 60),Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3656,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1150 71),(R u6 Z1920 6),Z2710⟩,⟨⟨Z550,Z3882,Z550,Z550⟩,Z1387,Z2191,Z2849⟩,⟨⟨(R u71 Z720 71),Z4103,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1530,Z2365,(R u57 Z3124 57)⟩,⟨(R u91 Z942 91),(R (R Z1741 u66 66) u106 106),(R u57 Z2502 57),Z3413⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3756,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1193,(R u7 Z1967 7),Z2762⟩,⟨⟨Z590,Z4031,Z590,Z590⟩,(R u124 Z1420 124),(R Z2221 u123 123),Z2883⟩,⟨⟨Z758,Z4123,Z758,Z758⟩,Z1564,Z2393,Z3233⟩,⟨Z1004,Z1783,(R u114 Z2577 114),Z3445⟩⟩,⟨⟨⟨Z417,Z3799,Z417,Z417⟩,(R u121 Z1251 121),Z2005,Z2793⟩,⟨⟨(R u6 Z635 6),Z4051,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1481,Z2283,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z826 65),Z4146,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1609,Z2419,Z3274⟩,⟨(R Z1054 u69 69),Z1827,Z2627,Z3517⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z3839,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R Z1317 u122 122),(R Z2060 u72 72),Z2821⟩,⟨⟨(R u70 Z677 70),Z4084,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1510,(R Z2327 u125 125),(R u57 Z3013 57)⟩,⟨(R u114 Z886 114),(R u1 Z1655 1),Z2460,Z3352⟩,⟨(R u70 Z1102 70),Z1863,(R u114 Z2676 114),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3690,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1156 71),(R u70 Z1938 70),Z2729⟩,⟨⟨Z557,Z3886,Z557,Z557⟩,(R u91 Z1403 91),Z2196,Z2855⟩,⟨⟨(R u71 Z727 71),Z4108,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,(R Z2377 u106 106),Z3181⟩,⟨Z958,Z1749,(R u121 (R u114 Z2516 114) 121),Z3422⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3761,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1207,(R u7 Z1978 7),(R Z2778 u50 50)⟩,⟨⟨(R Z601 u5 5),Z4036,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1451,Z2230,(R Z2906 u128 128)⟩,⟨⟨Z781,Z4128,Z781,Z781⟩,Z1569,Z2398,Z3237⟩,⟨(R Z1025 u5 5),(R Z1794 u67 67),(R (R u114 Z2588 114) u122 122),Z3469⟩⟩,⟨⟨⟨Z448,Z3816,Z448,Z448⟩,(R u121 (R u91 Z1258 91) 121),Z2019,Z2803⟩,⟨⟨(R u6 Z644 6),Z4055,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1487,Z2303,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z834 65),Z4157,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1613,Z2424,Z3284⟩,⟨(R u6 Z1067 6),Z1835,(R Z2644 u123 123),Z3550⟩⟩,⟨⟨⟨Z507,Z3861,Z507,Z507⟩,(R Z1321 u122 122),(R u57 Z2078 57),Z2835⟩,⟨⟨(R u7 Z688 7),Z4089,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1514,Z2332,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z902,(R u65 Z1675 65),Z2468,Z3375⟩,⟨(R u7 Z1116 7),Z1880,(R u124 Z2682 124),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3635,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1126 7),Z1892,(R u124 (R u114 Z2688 114) 124)⟩,⟨⟨(R Z522 u67 67),Z3875,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2104 121),Z2840⟩,⟨⟨(R u7 Z701 7),Z4094,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1520,Z2345,(R u57 Z3111 57)⟩,⟨Z928,(R u65 Z1684 65),Z2483,Z3384⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3721,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1172,(R u70 Z1947 70),(R Z2751 u125 125)⟩,⟨⟨Z574,(R (R Z4021 u42 42) u106 106),Z574,Z574⟩,(R u124 (R u91 Z1408 91) 124),Z2207,Z2863⟩,⟨⟨Z739,(R (R Z4114 u42 42) u106 106),Z739,Z739⟩,Z1544,Z2383,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z977,Z1763,(R u121 Z2528 121),Z3433⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3784,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1215 u72 72),(R u71 Z1994 71),(R u114 Z2785 114)⟩,⟨⟨Z613,Z4042,Z613,Z613⟩,Z1468,(R u124 Z2259 124),(R Z2911 u128 128)⟩,⟨⟨(R Z791 u72 72),Z4136,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1575,Z2411,(R (R Z3262 u123 123) u128 128)⟩,⟨Z1039,Z1799,Z2594,Z3501⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z3829,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,Z1289,(R Z2033 u8 8),Z2812⟩,⟨⟨(R u70 Z664 70),Z4062,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1493,Z2311,(R u121 Z2943 121)⟩,⟨⟨Z856,Z4164,Z856,Z856⟩,(R Z1636 u128 128),Z2435,Z3321⟩,⟨(R u70 Z1089 70),Z1848,Z2654,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3652,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1144 71),(R u6 Z1909 6),(R u124 Z2693 124)⟩,⟨⟨Z534,Z3879,Z534,Z534⟩,(R (R u91 Z1374 91) u123 123),(R Z2112 u106 106),Z2845⟩,⟨⟨Z709,Z4100,Z709,Z709⟩,Z1526,Z2358,(R u57 Z3118 57)⟩,⟨(R u91 Z935 91),(R u114 Z1722 114),(R Z2487 u128 128),Z3390⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3735,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1181,Z1958,Z2756⟩,⟨⟨Z580,Z4027,Z580,Z580⟩,(R u124 Z1416 124),(R Z2217 u123 123),Z2878⟩,⟨⟨Z751,(R (R Z4119 u42 42) u106 106),Z751,Z751⟩,(R u91 Z1561 91),Z2389,Z3211⟩,⟨Z1001,Z1775,(R u114 Z2568 114),Z3439⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3791,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1226 57),(R u71 Z2002 71),(R u114 Z2790 114)⟩,⟨⟨(R Z627 u69 69),Z4047,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),(R Z2271 u106 106),(R u57 Z2917 57)⟩,⟨⟨(R u1 Z804 1),Z4142,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1584,Z2415,Z3268⟩,⟨Z1048,Z1824,Z2615,Z3510⟩⟩,⟨⟨⟨Z475,Z3833,Z475,Z475⟩,Z1294,Z2045,Z2817⟩,⟨⟨(R u70 Z673 70),Z4080,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,(R Z2323 u125 125),(R (R (R Z2972 u42 42) u50 50) u60 60)⟩,⟨(R u114 Z878 114),Z1640,Z2456,Z3337⟩,⟨(R u70 Z1097 70),Z1857,(R (R Z2673 u50 50) u60 60),Z3595⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3658,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2721⟩,⟨⟨Z551,Z3883,Z551,Z551⟩,Z1389,Z2193,Z2850⟩,⟨⟨(R u71 Z721 71),Z4104,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,Z2369,Z3158⟩,⟨(R Z947 u67 67),Z1746,(R u57 Z2503 57),Z3415⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3758,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1196,(R u7 Z1968 7),Z2767⟩,⟨⟨Z593,Z4032,Z593,Z593⟩,(R u124 Z1421 124),(R Z2222 u123 123),Z2884⟩,⟨⟨(R Z760 u8 8),Z4124,(R Z760 u8 8),(R Z760 u8 8)⟩,(R u91 Z1565 91),Z2394,Z3234⟩,⟨Z1013,Z1784,(R u114 Z2579 114),Z3446⟩⟩,⟨⟨⟨Z424,Z3801,Z424,Z424⟩,(R u121 Z1252 121),Z2011,Z2794⟩,⟨⟨(R u6 Z638 6),(R (R Z4052 u42 42) u106 106),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1482,Z2297,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z828 65),Z4153,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1610,Z2420,Z3278⟩,⟨(R Z1055 u69 69),Z1829,Z2630,Z3519⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u27 27),Z3840,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R Z1318 u122 122),(R Z2061 u72 72),Z2823⟩,⟨⟨(R u70 Z679 70),Z4085,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1511,(R Z2328 u125 125),(R u124 Z3098 124)⟩,⟨(R u114 Z889 114),(R u1 Z1656 1),Z2461,Z3353⟩,⟨(R u70 Z1103 70),Z1869,(R u114 Z2677 114),Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3696,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1158,(R u70 Z1940 70),Z2730⟩,⟨⟨Z559,Z4015,Z559,Z559⟩,(R u91 Z1404 91),Z2197,Z2856⟩,⟨⟨(R u71 Z729 71),Z4109,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1536,(R Z2378 u106 106),Z3182⟩,⟨Z964,Z1751,(R u121 (R u114 Z2519 114) 121),Z3424⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3762,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1210 u72 72),Z1979,(R u114 Z2780 114)⟩,⟨⟨(R Z602 u5 5),(R (R Z4037 u42 42) u106 106),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1453,Z2232,(R Z2907 u128 128)⟩,⟨⟨(R Z786 u72 72),Z4130,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1570,Z2399,Z3257⟩,⟨(R Z1027 u5 5),(R Z1795 u67 67),(R (R u114 Z2589 114) u122 122),Z3470⟩⟩,⟨⟨⟨Z450,Z3823,Z450,Z450⟩,(R u121 Z1260 121),Z2022,Z2806⟩,⟨⟨(R u6 Z648 6),Z4057,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1488,Z2304,(R u57 Z2926 57)⟩,⟨⟨Z840,Z4158,Z840,Z840⟩,Z1616,Z2425,Z3317⟩,⟨(R u6 Z1073 6),Z1836,(R Z2645 u123 123),Z3563⟩⟩,⟨⟨⟨(R u91 Z510 91),Z3866,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1353 91),(R u57 Z2080 57),Z2836⟩,⟨⟨(R u7 Z694 7),Z4090,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,Z2333,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z905,(R u65 Z1676 65),Z2470,Z3376⟩,⟨(R u7 Z1118 7),Z1883,Z2683,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1130 7),Z1895,(R u114 Z2689 114)⟩,⟨⟨Z527,Z3876,Z527,Z527⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2106 121),Z2841⟩,⟨⟨(R u7 Z703 7),Z4096,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1522,(R Z2351 u42 42),(R u57 Z3112 57)⟩,⟨(R u91 Z929 91),Z1687,(R Z2484 u128 128),Z3385⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3722,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1174,(R u70 Z1949 70),(R Z2752 u125 125)⟩,⟨⟨Z576,Z4022,Z576,Z576⟩,(R u124 (R u91 Z1410 91) 124),Z2209,Z2871⟩,⟨⟨Z745,(R (R Z4115 u42 42) u106 106),Z745,Z745⟩,Z1549,Z2385,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z988,(R Z1772 u3 3),(R u121 Z2529 121),Z3434⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3786,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1216,(R u71 Z1997 71),(R u114 Z2786 114)⟩,⟨⟨Z616,Z4043,Z616,Z616⟩,Z1471,(R u124 Z2266 124),(R u57 Z2914 57)⟩,⟨⟨(R u1 Z795 1),Z4138,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,Z2412,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1041,Z1804,Z2595,Z3505⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3830,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1290,(R Z2034 u8 8),Z2813⟩,⟨⟨(R u70 Z667 70),Z4077,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1494,Z2313,(R u121 Z2944 121)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4167,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,(R Z1637 u128 128),Z2437,Z3328⟩,⟨(R u70 Z1091 70),Z1849,Z2657,Z3589⟩⟩⟩,⟨⟨⟨⟨Z141,Z3653,Z141,Z141⟩,(R u71 Z1146 71),(R u6 Z1915 6),Z2700⟩,⟨⟨Z538,Z3880,Z538,Z538⟩,Z1375,Z2170,Z2846⟩,⟨⟨(R u71 Z714 71),Z4101,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1528,Z2359,(R u57 Z3122 57)⟩,⟨Z937,(R u114 Z1725 114),Z2488,Z3401⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1186 u8 8),(R u7 Z1962 7),Z2757⟩,⟨⟨Z583,Z4028,Z583,Z583⟩,(R u124 Z1417 124),(R Z2219 u123 123),Z2880⟩,⟨⟨Z752,(R (R Z4121 u42 42) u106 106),Z752,Z752⟩,Z1562,Z2390,Z3231⟩,⟨Z1002,Z1778,(R u114 Z2570 114),Z3441⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3792,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z2003 71),(R u114 Z2791 114)⟩,⟨⟨(R Z628 u69 69),Z4049,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1479 u125 125),Z2276,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z821 65),Z4143,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,Z2416,Z3272⟩,⟨(R Z1051 u69 69),Z1825,Z2616,Z3512⟩⟩,⟨⟨⟨Z478,Z3835,Z478,Z478⟩,Z1295,Z2049,Z2819⟩,⟨⟨(R u70 Z674 70),Z4081,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1508,(R Z2325 u125 125),(R u57 Z3010 57)⟩,⟨(R u114 Z880 114),(R u1 Z1644 1),Z2458,Z3339⟩,⟨(R u70 Z1099 70),Z1858,(R u114 Z2674 114),Z3596⟩⟩⟩,⟨⟨⟨⟨Z187,Z3670,Z187,Z187⟩,(R u71 Z1153 71),(R u6 Z1925 6),Z2722⟩,⟨⟨Z552,Z3884,Z552,Z552⟩,Z1392,Z2194,Z2853⟩,⟨⟨(R u71 Z723 71),Z4105,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,Z2371,Z3179⟩,⟨Z951,Z1747,(R u57 Z2505 57),Z3417⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3759,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1198,(R u7 Z1974 7),Z2768⟩,⟨⟨Z596,Z4034,Z596,Z596⟩,Z1428,Z2223,Z2885⟩,⟨⟨(R Z763 u8 8),Z4126,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u91 Z1566 91),Z2395,Z3235⟩,⟨Z1019,Z1786,(R u114 Z2580 114),Z3458⟩⟩,⟨⟨⟨Z433,Z3803,Z433,Z433⟩,(R u121 (R u91 Z1255 91) 121),Z2016,(R u114 Z2796 114)⟩,⟨⟨(R u6 Z641 6),Z4053,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1485,Z2299,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z830 65),Z4154,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1611,Z2421,Z3279⟩,⟨(R Z1056 u69 69),Z1830,(R Z2641 u123 123),Z3524⟩⟩,⟨⟨⟨(R u91 Z503 91),Z3847,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1319 u122 122),Z2064,Z2824⟩,⟨⟨Z682,Z4086,Z682,Z682⟩,Z1512,Z2329,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R Z892 u66 66),(R u65 Z1670 65),Z2462,Z3372⟩,⟨Z1105,(R Z1874 u5 5),(R u124 Z2678 124),Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3716,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1163,(R u70 Z1941 70),(R Z2747 u125 125)⟩,⟨⟨Z560,Z4016,Z560,Z560⟩,(R u124 (R u91 Z1405 91) 124),Z2200,Z2857⟩,⟨⟨(R u71 Z730 71),Z4111,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1537,(R Z2380 u106 106),Z3184⟩,⟨Z973,Z1752,(R u121 (R u114 Z2522 114) 121),Z3425⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3763,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1212 u72 72),(R u71 Z1988 71),Z2782⟩,⟨⟨(R Z606 u5 5),Z4038,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1457,Z2241,Z2908⟩,⟨⟨(R Z787 u72 72),Z4131,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u91 Z1571 91),Z2401,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z1032,(R Z1796 u67 67),(R (R u114 Z2591 114) u122 122),Z3472⟩⟩,⟨⟨⟨Z453,Z3826,Z453,Z453⟩,(R u121 Z1261 121),Z2023,Z2807⟩,⟨⟨(R u6 Z651 6),Z4058,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1490,Z2306,(R u57 Z2928 57)⟩,⟨⟨Z845,Z4160,Z845,Z845⟩,Z1624,Z2427,Z3318⟩,⟨(R u6 Z1077 6),Z1839,(R Z2646 u123 123),Z3564⟩⟩,⟨⟨⟨(R u91 Z512 91),Z3868,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1354 91),(R u57 Z2081 57),Z2837⟩,⟨⟨(R u7 Z695 7),(R (R Z4091 u42 42) u106 106),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1517,Z2337,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z911,(R u65 Z1679 65),Z2472,Z3378⟩,⟨(R u7 Z1120 7),Z1884,(R u124 (R u114 Z2684 114) 124),Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831831 ok1831831)
