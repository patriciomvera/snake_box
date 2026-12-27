import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2476676 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 544999333566283832) (lf 548869) (lf 548869)) (node (lf 97318121824421) (lf 14362083414) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744801) (lf 1144036915261587614)) (node (node (lf 663569) (lf 141303956250817) (lf 663569) (lf 663569)) (lf 12819226791) (lf 14027366537) (lf 1071984270166999206)) (node (node (lf 101715094446217) (lf 16644087928) (lf 101715094446217) (lf 101715094446217)) (lf 828762948696850582) (lf 16040714439) (lf 68726792478765)) (node (node (lf 725166411895472272) (lf 16912621692) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557187757) (lf 66526963769369) (lf 9372026984762097385646))) (node (node (node (lf 565253) (lf 8523833403) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 15301640288) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235326147) (lf 15369789635)) (node (node (lf 7748434236364146507923) (lf 3244301) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833321) (lf 12175256455500821782594) (lf 136904835916005)) (node (node (lf 120409073885339) (lf 12886007872) (lf 120409073885339) (lf 120409073885339)) (lf 12416639129) (lf 5839151123) (lf 139104396091621)) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 121510733439131) (lf 141303419347177))) (node (node (node (lf 6198790635083801870468) (lf 140754468831452) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 837765199746654370) (lf 138553901154406) (lf 837765199746654370) (lf 837765199746654370)) (lf 1679557) (lf 4280131071041755185188)) (node (node (lf 47832447000599) (lf 3342701) (lf 47832447000599) (lf 47832447000599)) (lf 12282388643) (lf 6241755211) (lf 136905372803241)) (node (node (lf 14832345243) (lf 16644104312) (lf 14832345243) (lf 14832345243)) (lf 136902151184537) (lf 14832836805) (lf 62129856929871)) (node (node (lf 56627600613411) (lf 117659958689846) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 14832853197) (lf 1007735))) (node (node (node (lf 385041) (lf 141304358756543) (lf 385041) (lf 385041)) (lf 12684992677) (lf 127007486173379) (lf 1892455)) (node (node (lf 7896026205551489900678) (lf 12483338298) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103366039732372) (lf 1695823) (lf 131407411962027)) (node (node (lf 10671579287) (lf 14362484822) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 4353854987594686316566) (lf 132507192090831)) (node (node (lf 127005875364007) (lf 128655343566906) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588751548574) (lf 69825364451415) (lf 8121147495)))) (node (node (node (node (lf 1335429) (lf 140754200363224) (lf 1335429) (lf 1335429)) (node (lf 101716705222823) (lf 131955757547606) (lf 101716705222823) (lf 101716705222823)) (lf 141300197630113) (lf 436900847076180000)) (node (node (lf 1712273) (lf 1157564758855909568) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 15638143185) (lf 1908841)) (node (node (lf 7969822186296669536392) (lf 17046741118) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558569) (lf 62128917192783) (lf 68726792429645)) (node (node (lf 1335331) (lf 100065759117336) (lf 1335331) (lf 1335331)) (lf 12685107357) (lf 16711885015) (lf 508967238281003056))) (node (node (node (lf 1613957) (lf 2072701) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034107016) (lf 16643981408) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161633475) (lf 15504007331)) (node (node (lf 10268876947) (lf 3211535) (lf 10268876947) (lf 10268876947)) (lf 8855234388183685070992) (lf 120410282221763) (lf 16175145191)) (node (node (lf 120409073868947) (lf 14630838362) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184567) (lf 1794259) (lf 139104396091565)) (node (node (lf 11342749859) (lf 117659019165736) (lf 11342749859) (lf 11342749859)) (lf 69823350956091) (lf 999920078253867210) (lf 141303419314353))) (node (node (node (lf 9887797121271134814212) (lf 1153060608667254972) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 138554169589866) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 130307497681093)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (lf 12416606373) (lf 7315628109) (lf 1925227)) (node (node (lf 12684861589) (lf 17046757502) (lf 12684861589) (lf 12684861589)) (lf 4501284810151336230954) (lf 120960776290500) (lf 62129856897071)) (node (node (lf 56628540137507) (lf 126456051843126) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117047) (lf 139103053766813) (lf 1007699))) (node (node (node (lf 1433745) (lf 140754602934462) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 14027382981) (lf 4353927054535982366758)) (node (node (lf 31338296188951) (lf 14630821978) (lf 31338296188951) (lf 31338296188951)) (lf 4353710855362368126998) (lf 5302214727) (lf 1071986469458690218)) (node (node (lf 14966579351) (lf 1187936) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 119311441649815) (lf 132507192058031)) (node (node (lf 8486322024707362447494) (lf 139650460008506) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1581121) (lf 69825364418591) (lf 8523800663)))) (node (node (node (node (lf 1597575) (lf 1153058409375531192) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 14630518874) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595480224) (lf 1859683)) (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 1044949476048404616) (lf 66528037642343)) (node (node (lf 50031738724379) (lf 10201653272) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136297) (lf 14027448525) (lf 139104396091627)) (node (node (lf 12013838499) (lf 119856968712216) (lf 12013838499) (lf 12013838499)) (lf 12953559213) (lf 1777817) (lf 508966138500743216))) (node (node (node (lf 581639) (lf 563017031415988284) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 128658162139236) (lf 129204361732267) (lf 129204361732267)) (lf 55530505150531) (lf 1876069)) (node (node (lf 10537345173) (lf 3350935) (lf 10537345173) (lf 10537345173)) (lf 3959873587) (lf 129206509461699) (lf 15638257833)) (node (node (lf 981886983818403986) (lf 15301927012) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953526441) (lf 14430134467) (lf 9298240007368016167084)) (node (node (lf 15369281699) (lf 126455112319016) (lf 15369281699) (lf 15369281699)) (lf 69823350956079) (lf 999919527894007962) (lf 9445818464107209818288))) (node (node (node (lf 1286277) (lf 572024230805094494) (lf 1286277) (lf 1286277)) (node (lf 7315365933) (lf 139654083887216) (lf 7315365933) (lf 7315365933)) (lf 12027736546106338197510) (lf 130307766132901)) (node (node (lf 118209782161559) (lf 1187973) (lf 118209782161559) (lf 118209782161559)) (lf 12685090981) (lf 15906480331) (lf 4501501009324950700074)) (node (node (lf 1302559) (lf 11275477032) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 120960373522580) (lf 61030076833871)) (node (node (lf 100616656707747) (lf 138550679928886) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 1826911) (lf 1859795))) (node (node (node (lf 1695879) (lf 141304359002353) (lf 1695879) (lf 1695879)) (lf 7449600047) (lf 14564335815) (lf 131407277777095)) (node (node (lf 3246879172297385738248) (lf 15301910628) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 105015777091751) (lf 14027448523) (lf 1941613)) (node (node (lf 35736342749209) (lf 15436226662) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311931) (lf 999917878962176150) (lf 131407411994831)) (node (node (lf 31338833174565) (lf 125357211287616) (lf 31338833174565) (lf 31338833174565)) (lf 292766964886405152) (lf 140202699612367) (lf 7986667575)))) (node (node (node (node (lf 873787397950718084) (lf 8389615707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222793) (lf 131956025983066) (lf 101716705222793) (lf 101716705222793)) (lf 5033746499) (lf 7181492323)) (node (node (lf 12013723795) (lf 3350935) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 1663051) (lf 62129454227497)) (node (node (lf 102815008792731) (lf 12214919222) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023577) (lf 1080978823360118928) (lf 130307900350669)) (node (node (lf 15235080355) (lf 128653061865496) (lf 15235080355) (lf 15235080355)) (lf 139101174472861) (lf 52233044189259) (lf 141303419363561))) (node (node (node (lf 1630343) (lf 141304224653533) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 139653278580836) (lf 102816082649251) (lf 102816082649251)) (lf 15369543875) (lf 4280131071041755430948)) (node (node (lf 1237015) (lf 3342663) (lf 1237015) (lf 1237015)) (lf 1532083) (lf 1053955576194228418) (lf 16712016101)) (node (node (lf 6241624093) (lf 15704580202) (lf 6241624093) (lf 6241624093)) (lf 16711622825) (lf 14564352149) (lf 9298240007367613317292)) (node (node (lf 15369347237) (lf 138549740404776) (lf 15369347237) (lf 15369347237)) (lf 69823216705567) (lf 68725718605901) (lf 1007733))) (node (node (node (lf 1679517) (lf 572022031244836926) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 14430101703) (lf 1062977070778040484)) (node (node (lf 118209782210711) (lf 11275378728) (lf 118209782210711) (lf 118209782210711)) (lf 846777896962130068) (lf 14832738501) (lf 130307900334283)) (node (node (lf 10805829787) (lf 12483436602) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 4353854988144777773126) (lf 69826438291535)) (node (node (lf 127005875314855) (lf 119859250413626) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833775) (lf 53332690001951) (lf 8389599349))) (node (node (node (lf 927837191354318982) (lf 141304358904001) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 14564253833) (lf 131407143526567)) (node (node (lf 119307280507029) (lf 15704563818) (lf 119307280507029) (lf 119307280507029)) (lf 105015642841239) (lf 13893198023) (lf 68726792478821)) (node (node (lf 53330676293661) (lf 16107315312) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311901) (lf 1777753) (lf 140203773452495)) (node (node (lf 3837138962656239321096) (lf 136352327729216) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 141300197744829) (lf 1144036915530088654) (lf 545000433883349048))))) (node (node (node (node (node (lf 548899) (lf 141303956185305) (lf 548899) (lf 548899)) (node (lf 101716168335525) (lf 125358687682646) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728441) (lf 53332690051105)) (node (node (lf 1187977) (lf 1157564759124410608) (lf 1187977) (lf 1187977)) (lf 16040452263) (lf 15638143173) (lf 1044962122311188646)) (node (node (lf 6789122479188201341064) (lf 16912449541) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 16040845519) (lf 68727060930661)) (node (node (lf 864779649745649808) (lf 17046683665) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187741) (lf 1777879) (lf 9372022478413690945710))) (node (node (node (lf 1122437) (lf 8255266907) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 15435874400) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 15369789603)) (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 113813212455107) (lf 15638257893)) (node (node (lf 102815008776339) (lf 14362001415) (lf 102815008776339) (lf 102815008776339)) (lf 16711622839) (lf 6107586627) (lf 132507057823949)) (node (node (lf 55528088969251) (lf 100066832859176) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244535) (lf 121510733373595) (lf 141303419347153))) (node (node (node (lf 237585) (lf 140754468831420) (lf 237585) (lf 237585)) (node (lf 1053937981860438178) (lf 139653412798566) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15369609413) (lf 130307766132963)) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (lf 12282388627) (lf 5436448837) (lf 16175145129)) (node (node (lf 10805813397) (lf 16912449543) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 14832836757) (lf 62129856929839)) (node (node (lf 30239724216359) (lf 119858981978166) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117051) (lf 16980353243) (lf 974947))) (node (node (node (lf 647185) (lf 140203773386943) (lf 647185) (lf 647185)) (lf 15906218149) (lf 127008023044291) (lf 4353927054535982596166)) (node (node (lf 7896026205551422750854) (lf 12885991488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103366442385556) (lf 5436465223) (lf 131407411765419)) (node (node (lf 12819095707) (lf 14630469649) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 119311441748119) (lf 132507192090799)) (node (node (lf 6715398561535624495238) (lf 131953878499386) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751483038) (lf 52232909938719) (lf 8121147479)))) (node (node (node (node (lf 1597573) (lf 140754200363192) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 136353804124246) (lf 101716168335497) (lf 101716168335497)) (lf 7121298999747529801888) (lf 436900847076114464)) (node (node (lf 1204243) (lf 1157563659344281792) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 15638143113) (lf 62129454243941)) (node (node (lf 7969822190145161576584) (lf 1105937) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558553) (lf 62128917192781) (lf 68726792429613)) (node (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 16980091067) (lf 14564384921) (lf 4169459615997977296944))) (node (node (node (lf 73735) (lf 68727329366077) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 16912449632) (lf 1400875) (lf 1400875)) (lf 15235375299) (lf 15772442819)) (node (node (lf 10537312403) (lf 3326223) (lf 10537312403) (lf 10537312403)) (lf 8855301943827497320592) (lf 129206375243971) (lf 132506789404841)) (node (node (lf 837756402579759250) (lf 786439) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 1728707) (lf 139104127590605)) (node (node (lf 125905424130211) (lf 119858042454056) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211759) (lf 999920078253867162) (lf 9445818464107210014928))) (node (node (node (lf 1286289) (lf 2089087) (lf 1286289) (lf 1286289)) (node (lf 4094009387) (lf 139653681234026) (lf 4094009387) (lf 4094009387)) (lf 56630687883331) (lf 130307497681061)) (node (node (lf 118207768879251) (lf 1105925) (lf 118207768879251) (lf 118207768879251)) (lf 12416606357) (lf 14027432139) (lf 61030211084331)) (node (node (lf 14832345237) (lf 10200743953) (lf 14832345237) (lf 14832345237)) (lf 4501284810151336230938) (lf 990910679371776148) (lf 69826572574799)) (node (node (lf 56628540203047) (lf 128655075131446) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117039) (lf 16980353229) (lf 1007667))) (node (node (node (lf 1695889) (lf 1153061708313116862) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 14564253893) (lf 4353927053985891008550)) (node (node (lf 48930482233367) (lf 786437) (lf 48930482233367) (lf 48930482233367)) (lf 4353683833214512447510) (lf 6375989319) (lf 1071986469458493610)) (node (node (lf 14966841503) (lf 15301640209) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 122609976631447) (lf 140203907735759)) (node (node (lf 8486322024707295297670) (lf 117660629778496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292768064666533936) (lf 122610245099727) (lf 8523800631)))) (node (node (node (node (lf 1335443) (lf 1153058409375531192) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 125358956118106) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933327044768) (lf 6913040483)) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (lf 97318524526761) (lf 1044953874094915720) (lf 62129454243881)) (node (node (lf 50031738740763) (lf 11274616839) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136281) (lf 132505178595533) (lf 132507057873101)) (node (node (lf 15235063971) (lf 10201333784) (lf 15235063971) (lf 15235063971)) (lf 12953559197) (lf 16711884953) (lf 132507192107241))) (node (node (node (lf 1122439) (lf 563017030879117372) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 131956697071716) (lf 102815948431523) (lf 102815948431523)) (lf 1459208065340948484) (lf 59930430971941)) (node (node (lf 10537345173) (lf 3227973) (lf 10537345173) (lf 10537345173)) (lf 3691405347) (lf 129207314800843) (lf 136905372803301)) (node (node (lf 981886983952621714) (lf 15435874311) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953526425) (lf 14430134419) (lf 8855504637150434525356)) (node (node (lf 11611218085) (lf 128654135607336) (lf 11611218085) (lf 11611218085)) (lf 69823350956063) (lf 1810525) (lf 9445818464106941382832))) (node (node (node (lf 1417349) (lf 572024230805094462) (lf 1417349) (lf 1417349)) (node (lf 11879686315) (lf 138555109113976) (lf 11879686315) (lf 11879686315)) (lf 13893165251) (lf 128108474179749)) (node (node (lf 100615985488019) (lf 10200743941) (lf 100615985488019) (lf 100615985488019)) (lf 12685090965) (lf 14027432133) (lf 131407546245347)) (node (node (lf 4228128799) (lf 12214255633) (lf 4228128799) (lf 4228128799)) (lf 103916399648939) (lf 120960776175764) (lf 61030076833839)) (node (node (lf 127004935774371) (lf 139650191573046) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866551) (lf 53332690034775) (lf 1859763))) (node (node (node (lf 1433759) (lf 141304359002305) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 15638077639) (lf 131407277777063)) (node (node (lf 3246879176145877778440) (lf 15435874309) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 105015777091735) (lf 14027448519) (lf 62129722712165)) (node (node (lf 53330676293663) (lf 15704342545) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 972895731106496662) (lf 131407411994799)) (node (node (lf 31339370061863) (lf 126456722931776) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421881) (lf 140202699612319) (lf 2039929)))) (node (node (node (node (lf 1089541) (lf 8389615675) (lf 1089541) (lf 1089541)) (node (lf 128105521225897) (lf 136354072559706) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 6913024035)) (node (node (lf 14161207443) (lf 3178761) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 58829979623499) (lf 66527500738601)) (node (node (lf 120407194837147) (lf 12482723847) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 1728595) (lf 130307900350637)) (node (node (lf 12013887651) (lf 131951596797976) (lf 12013887651) (lf 12013887651)) (lf 16980091053) (lf 122610379350219) (lf 132507192074417))) (node (node (node (lf 1122313) (lf 141304224653501) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 128658296356966) (lf 129204361715875) (lf 129204361715875)) (lf 13758931139) (lf 3984965149814424109092)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (lf 1466531) (lf 1053962173398221003) (lf 136904835899561)) (node (node (lf 10805813403) (lf 16107044871) (lf 10805813403) (lf 10805813403)) (lf 16711622809) (lf 14832787653) (lf 1957999)) (node (node (lf 8412490009117514285188) (lf 139649252048936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 68725718605853) (lf 958563))) (node (node (node (lf 1679533) (lf 4686022498755334094910) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 15503843527) (lf 1044961022799544484)) (node (node (lf 6715326495144419672198) (lf 12214255621) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366442500260) (lf 15906480325) (lf 130307900334251)) (node (node (lf 10805829783) (lf 12885426193) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 4353854988144777773078) (lf 69826438291503)) (node (node (lf 100617059360931) (lf 12483035194) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833759) (lf 69825498701903) (lf 8121131109))) (node (node (node (lf 139273) (lf 141304224751857) (lf 139273) (lf 139273)) (lf 11745452199) (lf 15637995657) (lf 127008828350631)) (node (node (lf 101715094462601) (lf 16107044869) (lf 101715094462601) (lf 101715094462601)) (lf 105015642742935) (lf 14966972619) (lf 59930565189709)) (node (node (lf 53330676293657) (lf 16643981329) (lf 53330676293657) (lf 53330676293657)) (lf 11658630518499585654812) (lf 66526963769431) (lf 140203773452463)) (node (node (lf 3837174991453258285064) (lf 138551351017536) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691389105) (lf 1004422578034032798) (lf 545000433883217976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303956185273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 92919941079177) (lf 126458199326806) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728433) (lf 53332690018385)) (node (node (lf 1319057) (lf 1157564759124410560) (lf 1319057) (lf 1319057)) (lf 16040583343) (lf 14564237449) (lf 1071984270166769830)) (node (node (lf 7969714099905612644488) (lf 16912523388) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855784546461073558) (lf 8781650092566125297862) (lf 68727060930637)) (node (node (lf 864779649745617040) (lf 17046839422) (lf 864779649745617040) (lf 864779649745617040)) (lf 139101174472891) (lf 16711885015) (lf 1974385))) (node (node (node (lf 1220741) (lf 8255266875) (lf 1220741) (lf 1220741)) (node (lf 8560118005452542083208) (lf 15704342624) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161600707) (lf 15772475619)) (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 120410416455883) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 14362402902) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 6107586579) (lf 132507057823917)) (node (node (lf 55528357437477) (lf 102265856147496) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244527) (lf 122610245001371) (lf 141303419347121))) (node (node (node (lf 368657) (lf 140754468700348) (lf 368657) (lf 368657)) (node (lf 1053944579064430763) (lf 131957099724906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1876165) (lf 128108474425541)) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (lf 12550824099) (lf 6241787981) (lf 16712016041)) (node (node (lf 12684894365) (lf 16912539772) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433495704) (lf 14564237461) (lf 69826572574823)) (node (node (lf 56628003282983) (lf 12214599734) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 14832853149) (lf 974899))) (node (node (node (lf 9961593105864873607174) (lf 140754603065566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906349229) (lf 127008023109831) (lf 4353927054535982596134)) (node (node (lf 1253401) (lf 14362386518) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 6376005711) (lf 129207851638955)) (node (node (lf 14966579355) (lf 14630920282) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 122610110881991) (lf 140203907735783)) (node (node (lf 8486285992611741450374) (lf 136351925076026) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588483047582) (lf 69825364451359) (lf 8121147447)))) (node (node (node (node (lf 1204359) (lf 140754200232120) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 138552827412566) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545776) (lf 436900846807679008)) (node (node (lf 3422740499) (lf 3162371) (lf 3422740499) (lf 3422740499)) (lf 35737416605737) (lf 1044953874766020804) (lf 66527500755045)) (node (node (lf 7969822190145161560200) (lf 1187975) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023607) (lf 12396644407632502292496) (lf 110016824881924623227781164)) (node (node (lf 11208532131) (lf 105563317338136) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 136903762043033) (lf 508967238280806448))) (node (node (node (lf 188423) (lf 563017031416119388) (lf 188423) (lf 188423)) (node (lf 96218878664867) (lf 17046683744) (lf 96218878664867) (lf 96218878664867)) (lf 8338874188302428700867) (lf 15772442787)) (node (node (lf 10537312403) (lf 3162407) (lf 10537312403) (lf 10537312403)) (lf 8855301943827497287824) (lf 129207314784459) (lf 16712016103)) (node (node (lf 981871590655615122) (lf 1106016) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 1728659) (lf 139104127590573)) (node (node (lf 11611185315) (lf 11275075624) (lf 11611185315) (lf 11611185315)) (lf 35738356211743) (lf 999920078253801626) (lf 9445818464107210014896))) (node (node (node (lf 1417361) (lf 69826975227967) (lf 1417361) (lf 1417361)) (node (lf 4094042157) (lf 136355548954736) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 125909316706469)) (node (node (lf 100615985504407) (lf 1106053) (lf 100615985504407) (lf 100615985504407)) (lf 12685041813) (lf 13758980293) (lf 61030076604459)) (node (node (lf 14832607389) (lf 10201735192) (lf 14832607389) (lf 14832607389)) (lf 4501284809600976371738) (lf 120960776290452) (lf 69826572574767)) (node (node (lf 88858040197222780681601030) (lf 131953610063926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117023) (lf 16980353181) (lf 679987))) (node (node (node (lf 1302663) (lf 140203706269886) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 15637995717) (lf 128108608643271)) (node (node (lf 48932092846103) (lf 1089632) (lf 48932092846103) (lf 48932092846103)) (lf 4353710855362368028694) (lf 7449731143) (lf 1062978719843958954)) (node (node (lf 8191210140627843104918) (lf 15302008932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026797) (lf 122609976533143) (lf 140203907735727)) (node (node (lf 1384489) (lf 119859653066816) (lf 1384489) (lf 1384489)) (lf 292768064666533920) (lf 140202699612375) (lf 7986798679)))) (node (node (node (node (lf 1597587) (lf 8523849851) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 126458467762266) (lf 101716168319113) (lf 101716168319113)) (lf 9445602263833815416992) (lf 7181475939)) (node (node (lf 14161191059) (lf 3227907) (lf 14161191059) (lf 14161191059)) (lf 106114751783085) (lf 1044953874766020744) (lf 66527500754985)) (node (node (lf 50031738707987) (lf 11275395112) (lf 50031738707987) (lf 50031738707987)) (lf 35737953443865) (lf 16174948559) (lf 132507057873069)) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (lf 16980123837) (lf 16711884953) (lf 141303419363565))) (node (node (node (lf 1237127) (lf 4612235521360850026556) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 136354743648356) (lf 129204227498147) (lf 129204227498147)) (lf 13758931139) (lf 64328745918501)) (node (node (lf 1253525) (lf 3162439) (lf 1253525) (lf 1253525)) (lf 3691405331) (lf 129207314768067) (lf 16175145189)) (node (node (lf 1286173) (lf 15436144742) (lf 1286173) (lf 1286173)) (lf 16711688377) (lf 14698569923) (lf 9298240007368015970476)) (node (node (lf 125905692598437) (lf 131952670539816) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 68725987057755) (lf 9445818463007429755056))) (node (node (node (lf 1679493) (lf 572024230804963390) (lf 1679493) (lf 1679493)) (node (lf 11611234469) (lf 139654620758136) (lf 11611234469) (lf 11611234469)) (lf 14430036163) (lf 130307497435301)) (node (node (lf 118208171532435) (lf 10201636888) (lf 118208171532435) (lf 118208171532435)) (lf 12416491669) (lf 14832771277) (lf 131407546245323)) (node (node (lf 6375612447) (lf 12215001142) (lf 6375612447) (lf 6375612447)) (lf 103916399648923) (lf 1761367) (lf 69826438324303)) (node (node (lf 100617059377319) (lf 105565599039546) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 69825498701915) (lf 1728691))) (node (node (node (lf 1695903) (lf 141304358969585) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 14027382921) (lf 128108608413863)) (node (node (lf 84122774184073) (lf 15436128358) (lf 84122774184073) (lf 84122774184073)) (lf 101717107859607) (lf 14966989007) (lf 68727060930667)) (node (node (lf 35736342732825) (lf 15704662122) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 999917878962077846) (lf 140203773485263)) (node (node (lf 57727649128487) (lf 128655746220096) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421873) (lf 140202699579599) (lf 66527500640313)))) (node (node (node (node (lf 73733) (lf 8523833451) (lf 73733) (lf 73733)) (node (lf 128105521160329) (lf 138553095848026) (lf 128105521160329) (lf 128105521160329)) (lf 13624713411) (lf 15504023779)) (node (node (lf 12013756563) (lf 3178765) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 58829979639883) (lf 66528037642281)) (node (node (lf 102814874558611) (lf 12483354682) (lf 102814874558611) (lf 102814874558611)) (lf 12953526455) (lf 6107619411) (lf 139104127639757)) (node (node (lf 15235113123) (lf 136349643374616) (lf 15235113123) (lf 15235113123)) (lf 16980091037) (lf 122610379350171) (lf 141303419363537))) (node (node (node (lf 9739988966106397196292) (lf 141304224522429) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 131956831289446) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 4280113054993776934948)) (node (node (lf 30238650343447) (lf 3178833) (lf 30238650343447) (lf 30238650343447)) (lf 1466515) (lf 1053962173398212802) (lf 15638241449)) (node (node (lf 10537361557) (lf 16107233392) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 14832787605) (lf 62129856929895)) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 68725987057741) (lf 958547))) (node (node (node (lf 918828892453732484) (lf 141304358887647) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685025453) (lf 15503909063) (lf 1062975421309026468)) (node (node (lf 7895918115861830975622) (lf 12214902838) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366442500244) (lf 15906611405) (lf 130307900137643)) (node (node (lf 12819112095) (lf 12886089792) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 4353827965996922093590) (lf 132507192090855)) (node (node (lf 127005338427555) (lf 125356808634426) (lf 127005338427555) (lf 127005338427555)) (lf 7084410014100092207262) (lf 69825498701855) (lf 8389566565))) (node (node (node (lf 270353) (lf 141304224751809) (lf 270353) (lf 270353)) (lf 12819226795) (lf 14564335813) (lf 131407143297191)) (node (node (lf 88520954912905) (lf 16107217008) (lf 88520954912905) (lf 88520954912905)) (lf 855785096552530086) (lf 16040714443) (lf 59930565189677)) (node (node (lf 106113677910169) (lf 16644186232) (lf 106113677910169) (lf 106113677910169)) (lf 11658900734477227884572) (lf 53332287348761) (lf 8855513644349823500462)) (node (node (lf 3837174995301750325256) (lf 139650862661696) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744825) (lf 1144036915530088606) (lf 4464643554372395663416))))) (node (node (node (node (node (lf 1204357) (lf 141303956054201) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 128657222615126) (lf 128104447402149) (lf 128104447402149)) (lf 141300197695665) (lf 436900847076180048)) (node (node (lf 1450129) (lf 1157564759124345024) (lf 1450129) (lf 1450129)) (lf 8781505959783715651750) (lf 15637979273) (lf 1071983720075411622)) (node (node (lf 7969822190145161576596) (lf 17046683653) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 1712209) (lf 68727060930605)) (node (node (lf 864779649611399312) (lf 92369177608216) (lf 864779649611399312) (lf 864779649611399312)) (lf 12685107373) (lf 14564384921) (lf 508967238281003088))) (node (node (node (lf 1351813) (lf 8255135803) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 16107044960) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235342531) (lf 15504007363)) (node (node (lf 10268876947) (lf 3162383) (lf 10268876947) (lf 10268876947)) (lf 7084346957107568115856) (lf 129206509478091) (lf 136905372803303)) (node (node (lf 120409073901723) (lf 14630469639) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 1761491) (lf 139104396091597)) (node (node (lf 95119098552483) (lf 105564391079976) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 120410684874907) (lf 141303419314385))) (node (node (node (lf 630801) (lf 139104060407996) (lf 630801) (lf 630801)) (node (lf 1053944579064422562) (lf 136355146301546) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15369609413) (lf 128108474425509)) (node (node (lf 87421443301523) (lf 3187075) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 7315529805) (lf 9150666052579048063144)) (node (node (lf 14832378013) (lf 17046683655) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 14832672917) (lf 62129856897103)) (node (node (lf 56628540153895) (lf 125356540198966) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 139103053766861) (lf 1007715))) (node (node (node (lf 1302673) (lf 140754603065534) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 8486466157489704943750) (lf 4353900032388126785574)) (node (node (lf 18143619768329) (lf 14630469637) (lf 18143619768329) (lf 18143619768329)) (lf 4353710855362368127014) (lf 7449747535) (lf 1071986469458690250)) (node (node (lf 12819095703) (lf 786449) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 122610110881943) (lf 132507192058063)) (node (node (lf 8486322021408760414342) (lf 138550948364346) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371806279240076607646) (lf 69825364418639) (lf 8523800679)))) (node (node (node (node (lf 1335431) (lf 136904768684216) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 139652339056726) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545760) (lf 436899747296051232)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 972891882010476680) (lf 57731273498665)) (node (node (lf 1269787) (lf 10200743943) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 12396716465226540220432) (lf 132507057873125)) (node (node (lf 11476967587) (lf 117657945423896) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 2040025) (lf 508967238012370992))) (node (node (node (lf 319495) (lf 563017031416119356) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 126459138850916) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 8634112179769926238370)) (node (node (lf 1220755) (lf 3277117) (lf 1220755) (lf 1220755)) (lf 1466419) (lf 120410416439491) (lf 136904835915945)) (node (node (lf 981886983952629915) (lf 15301640199) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297241) (lf 14698602707) (lf 9298240007368016167116)) (node (node (lf 125905692565667) (lf 125355600674856) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956087) (lf 990912328639266970) (lf 8892402629997261095088))) (node (node (node (lf 1679505) (lf 69826438225983) (lf 1679505) (lf 1679505)) (node (lf 7315267629) (lf 138554572243056) (lf 7315267629) (lf 7315267629)) (lf 12027664488512300269574) (lf 130307766132933)) (node (node (lf 118208171548823) (lf 1089553) (lf 118208171548823) (lf 118208171548823)) (lf 12013838485) (lf 14832738507) (lf 4501501009324950700106)) (node (node (lf 8117414157133615939732) (lf 11274616849) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 118761350267028) (lf 69826438324327)) (node (node (lf 96218610196643) (lf 136351656640566) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309487) (lf 1135028616763637916) (lf 4501537042519412064306))) (node (node (node (lf 1433735) (lf 141304359002361) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 13356277897) (lf 128108608643239)) (node (node (lf 3246879176145877778452) (lf 15301640197) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 105015777091763) (lf 7449862223) (lf 1071985919098699946)) (node (node (lf 1318945) (lf 15435874321) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 999917878962176198) (lf 140203773485287)) (node (node (lf 26940786663461) (lf 12885688384) (lf 26940786663461) (lf 26940786663461)) (lf 292768064398032928) (lf 122610245099679) (lf 7986798647)))) (node (node (node (node (lf 1597603) (lf 8389615723) (lf 1597603) (lf 1597603)) (node (lf 128105521160357) (lf 128657491050586) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 6778806339)) (node (node (lf 10403111059) (lf 3326211) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 1044953874766004360) (lf 66528037642341)) (node (node (lf 87421711769747) (lf 12214255623) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023593) (lf 16174948557) (lf 139104127639781)) (node (node (lf 12013854883) (lf 126454038577176) (lf 12013854883) (lf 12013854883)) (lf 139101174472877) (lf 1794139) (lf 132507192107217))) (node (node (node (lf 1368199) (lf 563013732344234044) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 138553766936676) (lf 129205167038635) (lf 129205167038635)) (lf 1614019) (lf 4280131071041755430980)) (node (node (lf 1286293) (lf 3211591) (lf 1286293) (lf 1286293)) (lf 1499315) (lf 981897982156300482) (lf 132506789388457)) (node (node (lf 4093911069) (lf 15704342535) (lf 4093911069) (lf 4093911069)) (lf 12416524441) (lf 14698569875) (lf 9298226494919463764140)) (node (node (lf 15369314469) (lf 136350717116456) (lf 15369314469) (lf 15369314469)) (lf 69823216705583) (lf 53332555816989) (lf 974965))) (node (node (node (lf 1417373) (lf 572024230268092478) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 139654889193596) (lf 12684992683) (lf 12684992683)) (lf 15503777987) (lf 1062977070778040516)) (node (node (lf 118209782145171) (lf 11274616837) (lf 118209782145171) (lf 118209782145171)) (lf 12684927125) (lf 15906513101) (lf 131407546245291)) (node (node (lf 6375858207) (lf 12482723857) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 52232775721031) (lf 69826438324271)) (node (node (lf 127005338443943) (lf 117660227125306) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 69825498701911) (lf 15168323762))) (node (node (node (lf 1695919) (lf 141304358969537) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 15638143175) (lf 131407143526599)) (node (node (lf 101715094462613) (lf 15704342533) (lf 101715094462613) (lf 101715094462613)) (lf 105015642841255) (lf 16040730831) (lf 62129722712109)) (node (node (lf 53328528777241) (lf 16107044881) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311917) (lf 999917328870719638) (lf 140203773485231)) (node (node (lf 3837174995301750325284) (lf 131954281152576) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421857) (lf 140202699579551) (lf 545000433883349080)))) (node (node (node (node (lf 303109) (lf 8523833435) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 139652607492186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161584323) (lf 15772459235)) (node (node (lf 14161240211) (lf 3195149) (lf 14161240211) (lf 14161240211)) (lf 106114751766697) (lf 58829979607107) (lf 132506789404901)) (node (node (lf 120407060603027) (lf 12885426183) (lf 120407060603027) (lf 120407060603027)) (lf 12416639145) (lf 5839151171) (lf 139104127639725)) (node (node (lf 8338730055520019054755) (lf 138548666662936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401632412) (lf 121510733439179) (lf 132507191877809))) (node (node (node (lf 11342651529) (lf 139104127525053) (lf 11342651529) (lf 11342651529)) (node (lf 129205167022243) (lf 136354877866086) (lf 129205167022243) (lf 129205167022243)) (lf 15369543875) (lf 4280131069392286416932)) (node (node (lf 47830836387863) (lf 3342673) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 1679437) (lf 16712081641)) (node (node (lf 12684861595) (lf 16643981319) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 14161584277) (lf 69826572574827)) (node (node (lf 30239321546787) (lf 105565330604086) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 68725987057693) (lf 958515))) (node (node (node (lf 253969) (lf 141304358887615) (lf 253969) (lf 253969)) (lf 15906250925) (lf 118211393151171) (lf 1062977070777794724)) (node (node (lf 7896026202252887867526) (lf 12482723845) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101167016476820) (lf 8707854109071898132676) (lf 131407411962059)) (node (node (lf 14966595743) (lf 14362001425) (lf 14966595743) (lf 14966595743)) (lf 102816351084699) (lf 4353854988144777674774) (lf 140203907735787)) (node (node (lf 127005875298467) (lf 126456320278586) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751548590) (lf 52232909938767) (lf 8523817079))) (node (node (node (lf 401425) (lf 141304224686273) (lf 401425) (lf 401425)) (lf 16040452267) (lf 15638077637) (lf 1071984270166999238)) (node (node (lf 119307817394325) (lf 16643981317) (lf 119307817394325) (lf 119307817394325)) (lf 855785096552530070) (lf 14966972615) (lf 68726792478797)) (node (node (lf 106113677893785) (lf 16912449553) (lf 106113677893785) (lf 106113677893785)) (lf 12953559227) (lf 66526426882073) (lf 9372026984762365821102)) (node (node (lf 3837174995301750308872) (lf 119861129461846) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744817) (lf 1144036915530023070) (lf 545000433077911608))))))
set_option maxRecDepth 524288 in
private def p2476676 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x13743734ad995962b5c1af8ad915de2b5c565823712d223b40a08af18b96017256bcaf515962b6456b85b11422207c516881914562bc457b883910c92bde57a8ad915ae16c4508881f145a206451587b90dce210c312887310e221bc4368a2313de289c51483d3138a0c345434af5925a25a456c8ad70b62284440f8a2d11520f5c5794af195e2211c36b886c95e30d64577c84715db1b6c3eb4ad795b22b2c11e823f046e2b5c508881f103228b45158aef15e22bb457a886110892bd656c8af385720d8a578c6d710ba210a577c7d30db6210c430836295db1b9c41c886715d70d643eb4ad792d224b447685af15d228b440a8a2b15ae172402e4ad9959608f411f8969125a23b41ab8ad9145a0e2c515881914222b342d88ae98be617c403c4ae78c4a1f5a572c75f10cd2b8e2e5884095b32b2c1ab823f046e25a449688ed102a207c5158a11071e017456bc5c70b5e2b3629b853500312b2e4b488ed15962b343e887d306ce2b5c56c8a2d102a207c5158a11071e0e342d78adb8b8e017256ccad715962b343e9836706d21f444b4892d11da0f5c1ea88a900f21bac5708a2b103228442f885b095af2b2c56687d306ce0da44b4892d11da2b3c51683d707aa01e425384b315ad2b365658969125a23b45668a2d15c622a43778ad906ce0d9416282c715b6006256cc92d12d22b345168ae311521bbc3748acb11da2b8456c8a2b10322844259807907aa2b441b44ae3959a28b45658969125a23b41eb836506d21f5416282c700322b643768ae11456206450885f30b612b861c78ab095b325a447684b509562b5e508881914560e3c1c6805c959b2b2c4b4892d11da205440f8a2b14222b3425a8acf06ce2b4616282c700312b3e40a8a2b071e2b3a566c6ed15620e3c2e483670faa16ba565c969125a23b4565813f15a2049c0948ac515aa22a45168815159e28ac5588acc95ab1ba4377826509a20172568cad5159725a449688ed159604a404b82c7013e04740918a1106c2207c40c8a2d14560f541e18ab100f227bc56684f909f615dc4218a01156f21c44378ab6959725a449688ed158a2b44093812115960064162836115ae1ba43778ab1096628ac03c881515b12b465688a2911da24b456287c11422207c40c8a2d14562b8400c82c506c22b5c1e983c30dd227144f787110e2e0c345714ae195c223b44968ac505720d8456b8adb0ddd2b8e5138a8314412b86508881f145a0f5c56ec2b906c12b46476892d158a2b84162835b00322b2c5088add103e20640b28a2d15a228aa565c969125a23b40938121158e12d455886ef145620545654ae191da24b4562896906c2058c56b86e90dde134456d801915ba0484259805d00f2098c56fc281033d2b76508812d103e20640a08a2d145621bc4224adb92d224b425a84b1142201e440f8ad987aa28b256bc16312d224b4476828500f21dd427e8a2d159a205440f8a2b142204845584ad594222064569c38b14552b464378868959f25a44768815103e28ac508838d095a0172566c969125a23b437686eb0c5618b400c81290246284440f8acb945a22a63bb877500f1227e45488938092224c44f4ac98e7a1992446c88d00092b1e31584b50dd92b16315862d00312b0e0028049111a231c44e4ac18d2e18e255dc81d145a1f040908129024e25a449688ed157601e42f885a9095e13f4252801900ba0b14119872d0e520d845108a2707a60f0c4e289ef157a28a455fc86f10c92aee40e8a2d0f8204844b488ed07aa2aec268805d04b21cb439483611442289c15f8845138a21cc43789ef14522af61868a829577207451685a90bda28044228ab990e621c443789ef156f289c538ca7114512ad65388a00956714a43e08969125a23b455984b309f612bc2528a250b56205c40e8825145628b44ed81290242006402e82c5071a2114423887110de1cb41318a27145228845308a82956714a44b488ed0b5e16a42f88503145a208440e881513b6289451581211562211c1ab86ea95631c7c38e805c955f12cc2f885a8955b0ae41bf836295571a443fb4aa98fa62a12553c7eb076a214a552c45d0add2a8e3f686629543114c54fc4af08592a760328891119222a254dc8a900c92a6618687f8952f0ac43e74a95884210743734a938fca1fdc3fd8691061a27da548c32b0215200640087b70ffd2a3e2248666951b14c429980189517074c3414a8981a215ca543c6910fc21fe2542c1d90d052a0e3ed8a818d2e1fe253fc0af0a9d29e60d882bd059e006421f854e94e324b447687e314e21f4453c852b0a5a006453f87f90d2e1a7451089ad035629f253fc7e30fb628840d88a7d0ffe15e42bf8993088a02d432e88390aa529f63448a7b888a196a53cc92d11da0c1c18b8319135a264c3ea852b0a5a02d400c8a7383520b7a538c7e314f20c1c1868317063227144d68993056e1f5c5398a7b0fee1f6c5388a2094f715e405a854d107a0b7253cca790d121a5c34e8a73144229b44d64a798fc61fe43ff87db144215e42bf899314ef111453ac0b50a9d29ce3488697144618745104a71836e29be05a82de94db1114535c1b70cb529a64df8a67862e268a532c57914c711142a44a61860e0b6a52fca5d146a28fc3458a4c94bb297451786911465297634686971479296e501857b14412966095800700b9) (ReplayFast.packedGroup 6 0x78a62bc04d009e022439b87b4872f0e5c395872d18ad317647a88f118b7187432d4c59872e1ca43938c5795b6017462ac39910890e5e4208843072e2b6a629c585141d31462b884710aed313e0ad816708212b6e2e48ada989b0f2c3b6886a98971dac28a87b298930f244344c47872a0b72622c45b0cfd310e3e8854e98830c5c4004b638b0e2d8a61fc3170ff130f6354868098770e8c1f64c39903e215261bc2a5081930d621c865a9867063416d4c3183a20c02617c82110a930b634487f698571d9c33f4c298d121fe2613c579100130960ef830098471f8c3fc4c218ba6182260fc7650d0130761da8b8c9837098402e4c198d361fe260bc3af10a5305634e87f898270cec4054c118b2a2032607c58d101d30361d782e698171d7c55a4c098d72203a600c7eb1801301e1d78b8c980b0cec4074c0386762032600c3af10a92ffe0db86b70cb12ff61d4885497f71ca45fcc39b10852fc61ce839b17e12fde30f87d697eb1f7c3fb44e789ca139a5f9c54705c12e161988b8496ab0cc45aa4bf18e4e01725f7c69110012fb615c837f05b52fae19882a5081522ae18987e50ff52266032889911552fa61d08b8c97cf0e8442a4be5825216c25eac7e717a92f8e191880e97c31f9c42a4bdf8716211a5eec72300b92f6e34a87f897b30e544224bd78fbe21525eac75910a12f4e3a2885097a305ac14083e2979f0a441f74bcd8bae21625e5c4450cad2f263f187f697431c9c5d04bc787922d625e2c7451787184c33146418c26199a31dc63b0f7619025e0c6c510152e061de8b80977f07643404bbd857e0f4c1b14bbb8bea2ee63bc8864976f117433f4bb583b22d2a5d9c28100f12ec62da8608975f1a9c4044bad8892198a5d5c32310192ea61b883ec89cf139c4284ba7803202bc0504ba5866a20325d1c5d110a12e86394805c973f1d144294b9d86d60fb25cdc6bf101119ae3a7866a97330ac41734b978ba221525cac6c5168d2e4e3f28b88972305ac1f24b8f90aa13bc4294b8d8bae1fa442a4b8b894610b25c4c7d90ff52e1e2018362970b0a942094b8387160d8a5c0c2bf05fd2dfe3f187fa96fb0b5c32e4b7b8bc221525bcc44700b92dde15b832305fd2dd61b8883096e717ac25985b096e310ec2a44b6f8e5a01725b6c6af067e202a5b5c76510cd2da62c2880e96cf16144064b65866a202a5b1c5270ae52d862c4880896bf0f0c5564b5d8baa21525adc5d10ae12d6615b831d05fd2d5e0db82da96ab0a9420a4b53896a16c25a8c2a5044d2d3e3b28864969b0e5c02e4b4b856e0c7c1804b4990fa20325a3c339101d2d163ed863c968717b42bb4b418b6a20c259fc2c30582006259ec87d16770ca44054b3990fa2cde194880c966b11745944b33888a125a598c71710852cbe2c78808965b0cd4440880a965711743414b298a4e160c2b94b278eca1eca592c39508292c8e15b832306012c864398b1f872a210a58ec4d900b92c6e30986389633111c2a282e107262c5e1c8805c960f133c5834b158a4e2c4e2c285709623196c32c84db0e4a0172565c50115952c3e3bd850100f12c3611f86ee9617185437986d096031d743774ae98fbe214a569c6150df21b3a565c28500f12ad643a8864956718a400c4a7189a2096402e48a9915228944118817142228ac5658ad314e22acc4548a251046284440b8a2b103a28b45658ad3108a21c4513886f145221cc55a89ee94e322a45128817145620745168a7115962b4c4228871144e21bc514887313de208c50885ab156b14bc55a4abb8c422c02559cabb108d29c64548a25102e28ac40e8a2d12d2208c5088ab3125a2ba41ea886710e2289c437887313de17b45388a0096131cf45114ab39152289440e8a2d1566205c5158acb10ba2bfe1c5884495fb071c3324ab3959622a4512881d145a205c5158823142225a44968ab310be2bf427e85ad06a22112559cacb115228944118a1115662bfa583c4d110812c163ea83550b552bfe5698afe960714a42d54ad39152289440b8ad29603188c00c4aff915228944118a1112d224b457f836106c609fc093807895ff2b2c4548a25102e28ac4118a110faa211c55d85aa95fb0f5c1ea8078959722a451288171456208c2e18a10957318a43eb4ab78c461f5a54ec76b10e22192546ca9d000922a655c8a2d159622a45468ab714012a3637186e5047a08fc4b4892d11da2a34567807909f212c427d857700322be604c87d6959f0f5c2fb886c959b14b43eb4ab995f228ac4548acb047a08fc11b8969125a23b440f8acf142212d425984ad159a006403c805d02520b1c2e48afa956f2be45158acb11521b8c11e8969125a2ae41e183d713de01e427d8ab710c92ae656588a915f228ac3718ab910cd2be64548acb047a08fc11b8969125a23b440a8819145a284425a84b3095a2b3400c807900ba2be409482c707ae05341b14afb86c605ac2d54af991522b2c11e823f12d224b44768815103228b450884b515d2006457bc1290b5522a6565823f125a23b4454852b0a5a006257ac0c105d12b660e382e695af03042ad48a9959608f411b8969125a23b456b88a9145a205440f8a2b1422049c094812100f22b14558805d0dce171c28185a891532b5c565823d046e25a449688ed15b228ac40c8a11024e04a40908ae911522b1402e85a915df)) (q (ReplayFast.packedGroup 6 0x358453c8019083a19725d3c04b009e17b42e78527121a23445d3861f0fae0af415d8d610032108c5944ba78bda149c0358067009e012c25d8d61174e04bc1c58d5f10c2210a6b0c527121a23443e982bd0576006421f865d085a159453c4ba7921a23443eb8ab70c422e9a6afc069009a0ae41b08ab704853536293806900ce2434026804b11a20adc3eb8ab70c3e18841218019015e035c050812f07a60e2c1b04d47810a020c183830d063225544a680d11a87161c0854ca98096013c2f685cf0112021c4388ca90f6a35346a38d430d7e25f43ed86b512d935760688b629a8725746a186891aa31b0c61f89509953012c02785ed0b9e35444be8ca90fc225c46aac6a9164d32a6025804f0bda173c4388d010de21c844b68d5112fa32a43ed8969011202140418d4712ba3554643894d1ab7042c086856d0a8e123a643c581190d32a63ed8cad19513556183804b009e17b42e7872112da35444be87db1aaa2c9c6acc9711aaf1a343fc4d55860e25f43ed8c289aa702d41a24d518096013c2f685cf10e2353e2c28b9a9a9b21c404480870f621d944b887ef0fc225544be8d4b8b0a2eaa6a4cd170fad351e02785ed0096173c4388089010e02146a38d3d0f62219c41f83a107920f0c20a895512b2352435489709a930ac418386c315b225426a3c5ed0096013c2e78871010e021443183950821351637083689a871afc4be4d418b1a300a69fc95912aa0afc1b14d3d8112021c3d988390f5d34ee044808710f634e635387b29a6f25d4678c81d19e134d63a287e7103a2142699c6f10c6d34c622e89709a5f25c4696c089010634ae22e86ad0b121252694c6890d721b144b689510c262bf2693c29107d5349660089549a47184c3e74d21810a020c06883270215347e3a2873f12e225d468ec6250dcd2c960438085060e0c34592895c9a37253468cc0d10215345e00980150c5d34560bd86089a27109c2108490956724344688627156534460428083060e0c64085894c9a1f1ecc3da87650e4225c4686c68d12d9341e3448089010e02141ca841508220cc443189510f66341a56bc7f115ad342e14881fc9a1311242474d078d3a25e2682c0670096027c0964d03901a0fcc034806707162eac1ee4d018112021c3af87110f6133fe148878899fb25d440e8089010e013c026887b10a21cdc39d87ae99f71be431c4cf98d7e25e267bc1930fad33d639d866299e7021c041832d18e133c639f885099df170c2d44ced8c2a337e379863899b31cec4324ca7994e16444a64ca7995a15e466c8ca719be332a674c3391015338e3ee882c99bf26043ee89750c2a32a44c286390fbe1f74344869b0d1a25444b887fb191b021c041830706263232654c9750c2a18c431c86890d2e1a346544ca7994e15e466f8ce912fa338c439887112ba25e418c8ceb8d2e2002671cca719c533a64378ce299cf077c3434ce583be1a0a66fcca719be338e2a1884499c31a242484ac18fb62b0266fc985194e18c42bc804f009a337c3998543108d3366653857912ea1bc437c86f3130225e466b898519b2337e43d887f12fa25743ed87df190d337625c85b099b3329c37889750df2210c4c04cd790e2210a653c9750af2163c4be8cd90df2260416b82d319ae329a66dc871108133662c7897d195a1f6c4ba861505ae0b4c66b8638994f1f6c1ca895d0632329c3fe4cd7810e020c344869b0452254266ac62f0fad334e1d48b8c99a31a2431c4ccf8e9e198a666c5d710a122363ee888c995b32b4665c58f12f9332615882e8998f0c8c15b82da998b16244b04cc38fb632e63f08cbe995b15e4656895d0fb606846538cb912e232fe34687f699731f6c65c87fd060e0c3418b8cbf12a932e63ed808701061a2434d8cb912a1329e31887df0fc226144b88cc110021a2434b8ca699831f944aa87e112e20c1c18b8cbf92a2021c04181d9043d32ee1d083b508220e144ac4cb58e9e1992656c1a1196a258465d89510d3632b43ef87e5130a25545e380d1129a32f618d88009977021c0418cbb0fc21f944b8895503b20c9410f4cbb8fb6021c04187f70d1232e61148cb7860e1fea65ac7db010e020c3f18cad12a21fdc3448c91045132ce39d8664995b1f6c34d87f6911b205c656451f8a3e223241ac6f9106932c6042808300ce243405a82df02060af415b80e2995f10bc2a84cad8df220ba655c2bb057a0062654c971194f32744bc4ca5904a2a5a651c7db0c2a1bcc464c6970c6d22464648890994305ec1f8489f913e019264fc4490ab932760448087009e01343b28b270e6e1eba64dc0c105d5326640e874f075e2ba20b9c173075a0fba64bc7e10ff92c9e044808710e22c9a64ac6b10cfd227644e8048990b17442ea8c8499270dac4184c91860e2dfa647c3c30821323611381d912a9322e3588c8986362542643c3190ff532162d48964911f0e841b0488d911e2232641c69712f132061e4841298ff1bd44164b738a5e2dca63ec3a910ad31ee37c863698f3063417a82de95c721fc63b8b4d0e4e2b8a63bc845108617345d04c75902a20c204cc09901b531ce1928c7183b2089a5a6c399169931be26b84d30cad31b60ee868298d71da4634c1dd0d01319e19282fc98cb1e1422e8a5e98c72c1c25b4c6190ca21a41e68aca985711946154c5f802e118c33f86830ed2) (ReplayFast.packedGroup 6 0x15e46bc896c94ef32044c087d9192225e45d385b300d6013c5ba895914ee20b441886f10e061bd41b5896d12ea0ae430f8d1b1ae21b9c25b852b0fad35c615c88630fae34145794d1b8a521f5a53bc5b3190226043ec8b7512b218d44b087e3192225e40428083009a234440c89650a5216744b48c87129a164453b883706d602d415c810d0a9e0b841b38337088a063c0dd4a778b221c0c53b896c992332044c08ba70c6a258468d887510f225a44be895d0af632444aa8d6d861a2e4a5bac81b16e932466408ba71a3621d44be887912d218d44b0806700d617ec294857b10ba21846b689810fb232426b6c9810fb225744b087e3190e25344c087d912c215ec0448087121a013c02688d11aa22dfc3d7831712a20adc65882ff0fae06dc0648ac50e6d346e6408981174e18d44b085d10b6635c44ae8d1b12aa35b44be8d870d6625b43ee8d7b06d60c8c5d582b70a860b726b6c9810112021c3ec8d7d0ebe25d440b8d6d0fb235426bec7d90112021c3d98d518d121f8c6a84d1b8b6618d44b08ba7190235c44ae89810ba202240438d1b12fa35f46bf87b29afb26043af8d7f130225d440b87d91af9346e6c1873b0eca346c4b88d8512a21b046c34d858fe2071c6c28d87901215e42c9894d1a2a25a26c2c6890cc9360e04480871b031afc3d94d719302022404380851ae2104c20a886307860dac3d889590de2206c4194d7f8d121fc43ec87f906221b0c4a84d71860e0cd41998d709af702240438831106e205c3788d7592ea1d7c3d84d7192fa25346b1c7d91a6f15fc5bf4d1b8eca1d7c4b8861912e9320631a806b00ce170c2fd4ba78c6a01ac03386008c6b346c6ba863516ce25f231acd751a3634dc4aa8ba70c6a32044c089850ba216cc3ec8d691af635c42c3895d1ac625a26bacd1b1a6e2e9c31a8c81130226142e885b3060e35d44be85831af735fc4bc8a831af625b26bfc7d9185220546bec089010e35b26bdc7d90112020c3fc8d798d122cca6bac955102a16144048d751af225b26bbc703105903de033890d01ee023c06d4d758fba2054043808510aa30041d0895d1926104268dcd3712aa18d44c28c81130220545d385d10b6601ac03385ff0b36346c4be85851aee1f744b68d7b1aea203a6bdc985102a35e635986a11ab625e26bac3351ae935de4c28981102a35dc44089791af2201419f895500d22434428885519e21cec3a283b512ea25c44ac86250d022c340f14d79930a260440a880f105a25e403580690de21c0c37a896d12ea1a8430f87810dcd35ce3448d73101d35de4aa8985102a35d6600895c9ae7220419f897912a21a4c6974d1b8c6a25a469b8955174e32044c087f30fb222146b48d1b17121fe42bc8581129a0cf44a88d6f8112020c344869b092e11144b64d1b9a6e25546b48635190226045d38b890b02346c4a64d69810a020c1838313129a161c6b3c0b5021934de31a89851902260440a8ba70a4e17442d98089010e01ac034890d11a234dc4be87d91ace25e46b783071a8e25746b88d690fee1a24418882d06d61bc43d782b705ba1f5c0578ab3158a1e0a6b8c815010e02145f384129adf359c4bc86351902260469b897d0fb2261440a8ba70b6602240438b890ff21a246b48d6d8f6a35ae378882c9ad315e469b897d0c6a320444289691a4216044a64d678c6a32044c08985102a2e9c2e88d671ab72f4c4b84d378c6a26146408981174e149c2e8890d11a21614191880f101a1afc4bc8887056e1f5c6ad83f916ee035c5628d369ab71a2448688d105ba0b6c05781a10c8e2b144b689750fba33b26a6ccf10e8a25d45738970974f18d44c287df0fce2e9a6a5c80f0652221a654c32f0215320603580670b8617fa31ac04f009617b42e7863519022554654897d0fc2359c4b84ca990de352a640c7e50fde2e9e697897c8c6b32a4025804f0bda173c4b48635174e25f42c18d4d1902255468d894d0b020c4c3fd4d1b8b06022404280831ab532060428083190225746438d1a9903021c04288731901359e2c185270112020c48688d108ba2cd424780d7086e00645598d6185821f5a6a6c3071a9a35826b2c73d0c32198a6b1cc871299358665489790096013c2f685cf174e25f404480830b06125c2228a8312d935361838ca90096013c2f685cf0c6a2e9c614897c974f21bc2c28809174e341e3628950974f21bc2c2880912d234b45d386b912d92e9e5d3897099eb071c0fb4cb3857e0d825d3c61310de2024344880d12f2300c1918ba5129a25544ae817b038e0a445d38cb310cd2e9e4378ba512ba203418383a107dd1ffe2248cf48c6b32a44bc804b009e17b42e789690ffe25f44378585101a202418386890d7225b419c8c0306462e944a8894d12aa25740bd8d2f0522071c0fb83ef0c6a0e843c4873b10cd1ffe025804f0bda173c4b48087010a1fcc3ed896d1a9a25545d38873072a10541998d07164a25342c087fe974f17b4025804f0b9e3534654852700d601a4033890d11a22e9c41c883f0e2e12ec6b087d305720af415d83dd0032219c21f877d08c610b26b0c90d11a21f5c55b86210c9600646afc0af05c12e9e2f6804b009e173c6a68527010e020c034890d11a22e9c2b38d5f0fae2adc30e862103d6006405780cb0a9e19143268223068a0b7a6afc527121a23443e982bd0576))) (q (q (ReplayFast.packedGroup 6 0x259440f8db310a934be576897d12e2374c4b489651a5e2614576897d0fc229e44b6868d0fb6374c4b486350ff21fdc6c8857b12c134be3f0881f0baa2144694c089010e1cec3a787b10e2225d2681c38b07b932ee34687db0ff12bb66e9896914f2332c31a8d2f15da2614434880910ca32ec3c98d03108532ee4328869101a32ec39d897110122eac4aa8d258fde34a265dc97907420134027876f0e66210c1b583f31a7e2572576cdd312d225942ea881f1a5e29e46658aed12f232ec5d789710fce214265dc089010e1cec3d88d3b0e2225c43a7897495db25942ea881f15da2574406832912aa1fac42a8087010a32ea682c51d1a452bb64b285d5103e2bb41b58d051a4934fe18383ed07d605ec148894d06862542682c80d060e0cbc196894d12a205ec5f0c29107e12bb63c289650baa207c026804f10861ccc5f083a1075e0ea469f895512b2341415f8aed06c12f866a68be112e1353635688089a5f374c53c896d199618d4437887b130a25e46a689610a4e15bc2248d2f0d161f9c5e24d4d9ba625a4437898510fa257443d8979107a353268fc73b1a3d35363f489650baa207c5c68c0710a20ea469f895512b2341415f8d4c9873175461c4dd38096013c2e74dd1905a022404386f10df21ebc3ae89749b9f074c3404a798096013c53c85ce9b9b1a245994dcb87f20b6a6e4c73b10a5371e1d082fc9b8b0ae45fb4dc38d421a026e0c7d916e936fe35c8b329b771d144bc4dab8646203c16e82db0a7a365e32387d69a7f0e841d783a91a7d34c604480830d121a44698849494f336ac6cb883914f225f466589650c6a022404188d1121a25a4222848f089236ec4b08dbd8a3a174c2bd85589b77111429384550ae2153c04780190c462adc0c8865c9b5729e44be8dab199618d43ef87e50fc61f844c2895512c225c4436861d0a4e15c417c87d69b670e84033804b075e0ea44aa8959057e0d8c0968d05012e15c26cbca7912fa36ac66589650c6a365c4bc8db3166702240418b329b2f02240438d969b6736cc35189709b6725a443289850e8a1f846d8c81f1b5929e66d589650c6a36cc4bc8db112ea208c53c86a112e21cf44b48dbd10ca36ea6dec86f1b7726146dcc7e71b5929e66d58db112ea36cc4bc8ccb12ca2344486880910de20e44c289690baa36e429d8dbb0c3a29e432c4dbb9a6a25c26dcc0890106125a6d8c069009a01ac02787170c3e1ba437384b7002e10a45d382409b5736ac6dc8ccb0112020c034806b1b621c5c3be84450d46125a6dcc06900d6187c30e877c9b6336c44b884451b6f1a8c32b4db180d636ac03486610efa332c044808311a22434222865d091e36c46db842514f329e43eb4db791a2243403584670032149c6dac2bd0fad36c6035804f002e063c25b86ec9b571cec4b28dab0ebe1d744c289711b6225a26d9c7210112021c43d86b30f6936c62ea87e71b5f207c4284dab8e421cec4b28089010e25d44118dab0d3e1d943da898510f625f44b487df1b5b17544284dab8e420224043806900d61e0c43886b50f6936a6293856e9b4f18740db86a50cb536961d4885290b70e8442d4da38d3e195a6cfc3c910d5332e4b285911b3e332a6d0c72119ad343e04480870d12343a6cfc94d0a8225a42bc858312c214742e987e30112020c2ac844909221a243fb88010fb60c6c4b686bd12a1367628e855a9b370adc3eb4d998e9e21426cbc7210f6136561da88549b271f6c31c4d919ad2351c4aa8d8f12b9323618d8c8d12a1363e4398c489b1b14742e9855a94ef013c0258a770b9d34364b08abb8a4e2a9253bc529174e14a44b4898114ee0f4c4aa83c312ba217c31a808901062aec55a897d0fca0c343ec87fb0ff215e42bd868912c215bc22e849712e211146864abb8fa614a44c086350b662434468897915762b1430f812912da16c43ee87030dca0d9c1b58836957714a431a85b300d6013c55d8d8b802a04a466e4abb921a23446c58abb12d9362e4ba86f5102e338a6c3c529174f0ae43eb4a7794ee18d4027804b174e21c42e785291b0e36263af886c9b0f2b74034804d048606740cd87d698ff205c63f4ba794ee18d40348067009a012c43682b906c20d8c5d3812d1a0a004c6c387d6974f16840948ba70fad360e3ea84b5158e0d7c2d84a77857220f431a806b009e012c2e7852914ee21d443687d7174e005409485b106d21b8c25c4ba780d601a448688d115662b143be4a77907a0dfc4c0836b12fa222c31a85b310da1f643af8975102e20c231ac5b30ba218d44b08a7712fa2e9c4ae8d7f129a25a42be8d829b0f1b841214d858b662dd26bfc085010635fa6c1c085010618240bd894d1aff163c19d8d669af7068431c4d718a3a2b5a648c58f1805320635c8808974f2e9c53b897d0c6a25842e8887718e6255464087bd174a15e42c98ad7129932065d38a7712fa32044c085b319220f0c4ac881b10620dac19a8d8299232e9c53b897d10ee021c0428335082531ce43b8087010a0f24194841294ef32444bc8c81130218d44b087d914ee25746bd8d7f129a1f8c04380831ae21fdc189831b0d121a444aa8c7312a1360e04380850816218420a4d7f94ee25740428083016a0ccc6bec591021935ee04280830af215fc6bcc94d016a0ccc0864c7398e625c26b8c7e30112020c5bf8a830ff2) (ReplayFast.packedGroup 6 0x2c1c02e4e4188b61a0a1f0c16702d62c521efc3e100e60f7a2f4c5e910a933963148ce49c7f0f445654e3d84fe090a578c5cd15e1085610b8215092d38ee20183f905f932ee3f08cba9c730f1c06682fe9c6f1fbc30c87ce9c6b27841b889f49c6700a432d4d03872a340a718c6190cc938be1588e2d87460b9a715c6c119d138a61588e278fde2b62712c7ef0cc52ece01b8bb29c471db41ea88669c430a6c3b687b29c3f0094014854e9c3b1acc32f4e1b8a5e16aa70cc5270b0a153270bc4d5108138561ed85f710d1384e4a080789c23059c2bb4e0f8a3a1f3a706c6130c2a28ea652c7f11949229e46388a69c17107425c4e098b1e286a703c02502922e825f8c8f117e138162e98dfe9a1b00940148550978b2f1453b897d12da1f6c17b897d0fc634326e8c86d10ca0f0c4454d0d9a1a25a25e2c9711ba22614576896d14ee25f431a8089010e01a403386890d2e1a6c4bc89510eca32743d9886d0c4a21e434081d9178937466e889689c071f6c3fb4dd195da29dc4be897112da1f6c17b87e30b6615ec3fb8981102a25f43ed86890d2e37444bc4e0187a60c1253bca790b8629da6ffc7ed0ab129de2c78a7695a321d44044a7794ee25e417b8ad10aaa36ae35f8d509753205c5d44d73902a333267ec81510592a8e148879094ef260431a8ad112e22a8c67e8745130a29dc4ac806910ee019c39d886d07ba2574025804d073e163c2d98b750fba0adc6d5896c95470bdc56889711302163c6b985551bf636fc4b686130e062a8c6848dfd885e18da551cad112e2184c17b858f0aaa2a8c6fdc6891aa1342604480831a1137e634586369be30adc16e4cfd8e761d14432898495a329e42e18ad0995723444868caa95a336fc4b486ad19fa189453c82f70c6a234448689810a521f5c6fc8ad1167e25644aa881b0b1e203c6f88c1d130937e6312804d009e12d42d88dd506be360c58087389be329e467e86250a521f5c31a806900ce1dbc432886d14ee21dc17783dc9b7f163c6df4def86be1f5a67ec6ad0b1e25d417b8a791be2260440b88091bde14a467e4df78afa345267ec96910ea26142eb87e9110225745c68c0719fa0ea44aa861d12b237d615f87d69bdf25d42c78df1130225e437a881705ee16cc6f78a7710ee25644ae8df386e220ca6f7cdef12d137c617b8969101221bc43d8def930a25e46f6c5d70e7e20743f488509bd31cf43674cc582f60fb2562c821154d0bde53c85c3158a0bdc662897c9bcf21dc4064ba98df220b2562ca7912d20bdc4be863512c214bc2b88ac500d2019c486806b009e35fc4a680db0132025c5d489850fae379c2d886df10da219443b8bc594ee0f725d4c52f0ae2025c4aa806b009e2ea41d083b51bd225625d4c52f0ae2025c2b7895513022f145d48deb91022e925d4c955109601a4033806b009e25741f2817b061637a45d489589bd3362c1b487d71bcb1b942d84bc58fd6260440a885312f214bc3a28dd912e2118c6654ac59302258417b897d14f214bc31a85b30b0a2c542b780d7178a37944c28a7912c214bc31a82f712fa15bc033804b11a22434035804f17560adc53b87d702562b142138cdc9bcb212c2c283231aef203440786bf110d2f162c28c7306522614406880f102a22044bc8bc50f6e1f9c6bb8970978b16145e28d738fba37925e2c5850652203444089791ae631cc4c28815101e35dc4bc844912e22f146f2cdbf12d935de3508d7712d90bde4b0863505ee26143ef8aed13021f646f28de90fee378c4b88abb8b062aea6f4ca790a5e18d42bc857101a225342c089689bcb25544c08d691bd20bdc4c287d90fbe18d46f287fa9bd325c44aa82f7130a26043ec87df1ad2378c3fc4d47815e0b72593ccc312e10bde53c85c313021f6453c8b2712f214bc31a896905ee351a6f3c015012e337217bcb2712f21a246f189710eca0bdc3128bb685ef327430e82f69bc71a344b685831b990bde17b8c9c9a8f378c3f287e112aa25c43b2886d079225746a388011bcb15e455d4de38fee1fe42bc85811ad215c46f0c94d01a2255217bca790a5e1f5c31a806900ce1d9434f886d10ca1a0443c8a7705ee0f72593c583164d356e3ec8d5a9bbf20744294ddd8dca0d9a6edc6e506d137663a2873f12e218944ba4dd7836e087a6eac0670096374e04e812a967f23444868b3e9b6718746cd4d918ede21926adc5791a7b1f843fb4b2794f214bc31a8d3115da2604593857101a2253469e89710fc21f644b48d3f8b021fda69ec63514f214bc5524ccb91a2243465587d6964f25543f28aed13021f646988d690ff12bb62e18a7994f225b44b48aed12fa1f6c59389790d2e332c4b08d2f8fc634362bd87f6999718d46658d0d157625c2686c6351996259453c896d1ba625a4576897d164e25e468689851b221f6c5434d0d8d2e1f6c40f87df0baa356c55d89610af62fd2593cccb0c6a34bc6868aed12fa25a453c896d0fb61f8c2bd8c2d164d2d3e4388b4e964f2bb44be8dd312d225942e987e31a5e34f4593873b1b5e2612697cccb1a5e34fc6a8c089010624340358495092e10dc2334d3f9ba634bc69e873b15da25f44b887e114f225b4309868d199618d42938bad0add34be4b88d2f15da25f43f08a7912da1f6c6e989691996259431a883d10e221fc4c2895d0baa34fc6a889609a7f)) (q (ReplayFast.packedGroup 6 0x285a7a6cf3d1ca23cdc3f389c89e970ea41da89be9ca3215479b8e509e833d047a4ca4b0df228e27a3cf37139a3d1667889ca9e8705940954f4194963ce451c4f3f994e25b263dce0d18f53cf64ea8c0113793cee46788c71e73185431b4f0d9e1a291437c8a329c67009c7194f378fd6365279ac5030f023cce03986009e63009c01282de9e5f18b42fec2bb0fad17e62fe80750bf13cb6038806d0c013cae40d881513d13ca62958f278c561f5a792c16901b93c8e3e4855a9e4311042474f1f886e123a775cef51dd53c760b480e29e37189c33f4b099612289278cc6990d3a28d278bc2bb0fae064c16d4f1585ba0b8c15d81ba9e270ac40df82ea9e233c3c4d1830b130d3c3e18a830913113c3637a870314613c2e294854d0a9202dc705812b0b5d3c26510858113293c1e51085b514253c164c880c113853bd677a8a010afe264a781c62b0c5a0062780ceff0b9e152277fc54f0296152277ec2bd15993b8603580670bf518d631a85c11dc13bee06b82fe9df3206440d89d89def094c3744ef58af616044c74ef3921a15ec48c4ef1916216d44864eef883a10ec7724edf80260af476f4eed8d0211dc3434eeb9452282c2be899c9dd3009c01282e29dcf00e401b86869dcb1b9c49c873898471a746114ee38d1626c2770c59b0b8a24e402e4edf815e3b7616f82dd04c206ea62fc58f15b31ab4407494987460c241f549458c3e14a421f8941896a10b249ec58f181124e637382590ddd24d63f7892c926305ec18a83f0925b0ac41d1830915b124a62be8ad6924b069458d49218c4e317a335c7e70cd524763ec8e58803323f400c491991ca249248ac8e31241244646e8918920b2414496490d91da24a2485c901123923a64848914919f23e448848cd91aa2432465c8f51215231e47888ca918b236446348c391c22312458c8e9118501e64688078915b234445848a5919e22b2019c0230065006e00d88a48083008c020401d80f600ac00e4079919a01e2008c01100f1003e0078078801b003403c4019927a0062492c9250031248649080189233246400c492d928a0062494c92d003124764a08018922b252400c491192720062486c9110031242e49a8018919724c400c48c7922a0062462c91d0031230e49480189163243400c48ad92160062037c06f003101b60368018807300e400c4037806e0062019c03300312296465801880e301c400c4035806a0062024c8b1009100164588004912f230c44b4895918a2252451c8c711590126452804891432284024489791460122002c8970009225644a80049db71a444bc88fd0d121a544da81b7088a196c3e88621127a188c00c80af0aa21f4c170814d0cbe099426e805c961b18b45864ed98fd21fda58cc02916313b5e3818ce298bf004462f4d49813a35226c5c5371b15318601c8c6098b321fc62c43bb8fd60eea750c61f1d4135ce3f48d7297e31c845f84dab8b1e36aa63cc2c118f131f64108c7c98af021c62b4c1d90423072335c6190cd539663ef87f890230d0c4084e498d16396271fc0391c7d38e61608e489a1f0c9c71c4b8385722e0a636c8711a1d313643c8c4c98d718a46354b0f8c5231b2580c039161d14363128b00839b00bc0e6444f8062113a228c03108a110ce0108432807b0204286401d803a00f2287c0810a1d2b4e40b8ad29dab1ae45b44ed3866a2fb272ec3311cb934064388d0099e71abc6794099806a0262233c03908cd146604485188553021c15442a7810e0a9a156c087055906160428184808300cc0204187810a061a0c0c08503012b2e01c8aca81b700d406d40dd806a0372070c03501c1037e01a80de83d300dc0f441e3806e078a071c03501c50aae04382aa830702140c141e7806e079a0f5c03703d5079601b81e48377009c0dd4e61810a3982705c4cd1c153b460d481b304853b3e2bf8ad69d9b0afc72b4ecb896616a2764c6970fed3b1e25986ec9d8b0e844294ec388ca1a1a760c1b300b93afe38888429d7b140c27a87b29d771eb427b87b49d7316044004eb7896618943b886e69d6b12cc2824eb3902a2ba2758c81510a53abe01f810c9d5b17844284eab8dba16ba754c13b081d3a9e2c087fa9d4b10e42164ea38886197a750c7190dce133432b4e9f82ca0d8a74ec7130e2a017274dc6f10f11229e11b836080cb229c0324e99894e1b9a74bc25904853a56283860c87770eec749c5dd10a93a4628e85589d1f1bd44174e8d8baa33c2745c6bb101d3a2640a882e912322440024e878b6a31fa459c8c511653a1611e83609d070e144214e818e761e22408c6c50b2a204273fc03f020539f60cb819506c139ee3e9861f0c46090c1b04e79903239de2da882c9ceb16544074e7384aa0d820e4c7ef0392186c3324e718baa3662737c23f06c139b622a85729cd71b144074e698872195a733c4550add39962f6886c9cc714bc3eb4e6182b204ec0c04e5f8d8a2da272ec1b717d9396e221865697bb0da41b0813f15a91cc63928bdc8e5f1cbc02d87309a93027c6a448b5918e22d230bc6390c76185c2194e598c261f9c3a286649caf076417e4e558d3233fa729caa710a639461d489be9c9f393c3f587f1141d393e4e087e913a539363f187e51381392e52187e9140939260ef83049c8f016402b87329c8b14a42e188451c872c0c2d48265027e) (q (ReplayFast.packedGroup 6 0x2c7260dc843108219640a68c1aa1fb04842d750fb8836119a87cc36304ae0da287bcaf306ce09f474b50f5836e1962879c2910d3a1e3a86ac6110fa2435431b50f18fae024c162803882eb0de40ba83f0a1df0c8c1908eeaa1db0f4c1b048a99152209c4ed4ff5836e1c6c38c82db05be052402e4dc7903622a44ed48b992d2003c006890c89d70f6c06e44c3837a371a20bc6251fe900f6309868b0fce1d1401e866284db0c8c17e403d902a1d143f3885109d600c4429826d02ae1a2c30987030fba43143c38065113222f445c863709d6105c261844f0bae00f2136c26d1c9143ae630856ea1d30ccc5f650e78bea43963bc886ca1c7058406d4b798a9a153c0a68b78962f3e1c58b50e1807e124a564c61915913d8e3e98f62a1bf110485450dd801e004401a50db8eba1a0286cc44514c6154c3ea810101ea0bfa86bc0250052154a86ac42f0a91368e2238da2a1a70a8c20850d185461ec2867c697135d43363818790a1971d1486250c990423cdc4e350c790a233c43a28a3aa18b020403f878e96df1cac5b750c399e2291a860c5270a9942fe30c8ccea17b00c4016855ca0d7187483550bb90422ff44fb50b993e62aec4f550b78a4e298a85ac6a7101d1c1e18a90608e0b1c1c1ba889d0b7a1c1441643758b7e0dd4418506d858241b2383c3730e0e20ba859c73b1d6542c618a817b07dd42be0e38b988c37186c0e08664a15b0ea466243b98d460ee2621c58f0d721114621865aa1571114854c5270b061522853c5870a99429629485c30a99428e29485c314c542862ca8c08a13f13342d7509d8d72196284dc5270a523cf284cc4450a9d425e2c7880ea12b3f6c4af4f8b81023e2a849c6a1101d4246084908f8216050c0c14c2f875230ba846c6ad176d422e1978ad8a11322dc2274ad98b2a2b62654c0d10b1a32a2552c5891549421e2798518a10b112421650839fb6267a840c58f14c541fe27c84b8a0e341c42d4507d888a1ad483dc70f0cad3fb629b8feca0f3291c30a8a34a0ef02e41745075858241ce31687d6a0e305942d744c58c1a1314304506f83c21a1a836c1db05f941ae3518bb6a0d31c5c42350678e2e1972832c08100fa183a831c52f1fad249638589249f8b0ac47e250618752417282fc0ad029d41761b88cc4a0b715ec5075059888a316a82bc5270a9d41560a3810ca0a7184c347863ca0a30044006904f801e2312826c00f1215412e35a8658a0931c0c58d50478e9e28fa822c58512be410e2eb8fb4a083111432f503f81a2042281ec4450aa140ee2bd8b7ea07310fc2a44bd5837a39222f3c5e717a93fee2e18841108a14a47fd8e42a06f1cec5625035908a210c3968adaa067187432c50318d522eda817c74f144940b6513873f144940ae30f8658a0530654120502785d2215405c8b5aa04b27f41d189d2a0470b0416188e8a043034480fc58b08ba15ca135c1df08ca40320ffc07b00fe07fa0fbc26b04de07da80ec58b0ae1406e3a289f2a03328cc39f8a30a02f27d439f89f6a02b162424b50138c5a08d437450118182261a807c15f08214036008800d006d402e30f871b0cb9402630e869f0cb1401e6788978a00b28c4801ccf114653fee1cc8b4d160e136c2d78ffb0aa140062c7880c9c87211472188409f633e9c2e385c91f613ffe55888429ffb13ec7054e458b86211442082650a5234347228ff90292017458385af1ff702447a14ff98a52170c7fbc58f0a993fd63ae867e9fe71cfc5624ff193de24d44e24fef94461d145134fed85861f5a7f5c74515893fa605c80ee9fcf174405c8b14912b149444a4fe58b9a2ac27f1c5851a993f860688b349fbf25bc499889e9fbb05ec0794fdb8a4e3f662c38fd781a215c27eacabb166a2edc28181690bfd3f4e06882fe9fa30a444984fcf838e32d27e6c9d3126a27f2640c58519013f2e3d58fc98a0e181a7e3c6b9165d3f161da82e89f871874350867e9d4b14ac75243b98c3a2f2a1dbc3b9076e227a7e0c7d305fd3efe480897d1f66291a7dec6a710153eee197880c822b04545614fa38b263e8a7dcc9d10652317a7dbc58f1a993ed6040807d0c193ece7d385cd0b963ec65588faf969a210a7d6c32f18213eae5108a030ba6284a4b2c9650022003400788b09f5320844138a1e9f4f2104422839915613e9616081e49f470d044064451960e10b426d84d91081001601884e908a2001445c4fa1940e1dbc5024f9f9ca23e76410881f13b13e6e4108e509e7b3cf47cd8a110bc228027cdc5d50bae27fa79eca2d141e174c50f4e519ca23cf27ccc2310dd53e5e51485b514353e562fa85f700213e4e27a84ff09293e467ac84270ae53e3e4d3869913ed3e3611f8bdc9f17142c284889e9f1311f424187ae9f0f02dc1c982dc9f0b03042af4f839f06268c18d89889f070c4c18889869f03272c37c89c69eff1fdc3ef87e513a53df60b2812c9ef728b42da8a1e9ef301ac03385fe9eef28e434d89ba9eeb057c0c04f738e6201747b8c4470cb93dbe13f8283033d3db60ee86869ed728d44468a469ed308fc74e86e89ecf3a743734f6580ee13ec7b1c6ef127209027b0c6a90cfd3d7e40d881713c13d7627f84fb08593d6e03680710bf53d6601c80350ae53d5e0b480e09eab05ec3054f5389fe119a7a8c819102e285a65ac6190fce32d27a7ca250b6a) (ReplayFast.packedGroup 6 0x2412741c7d90ff12c7e029802900aa009c8ab8ee891c3237403c877711f2002c00380090ef6232c3b68055079609fc02988f10c5e1ccc58f915111c23a0c485515180f21dec005877700ee002431791510a52149c2fd515185de1f5a58fc2ef0a361f5a52cc7ef0622305203cc8dd00a6002403c876b0a06140427e87790eea07ac1218a59163e002c0048007119623e439d805300aa4484895915122bb455c39a515b878645661c28360a2af0bbc012802722ab0e54170515385de0c1c79851518fde186401480230016002400380270cbe1a248a58905108621a41fa83f3043e2bf4462514b8c320bbc0128027102e452c480914d866a0b7a8a5c7ef0fb21f3a895c00b0012001c158914b0786230a890c7ef11f218640058009000e21cc43b885f120a242c8a587d9102e1f3a58fc8f90016002400380190f7a146c58f8873120a448463f4b1f80a2001c58f50eb878621a2774c7350cb938de458851d11c9296603c877511f200243bc800b000e232c3b584fd0a02140c46e805300a20154478873314b2240443b88e1163f21a487583c30255238643b800b0012001c43483c311c20ac44128e370fba2c7c4824a5980f21dd447c800b0012001c3b5801911e21bcc3bc88cb00aa014c39988dd048613f42818a5922563a0e8a688dd00160024003914b1dd2205c41289051d06230a8a5c2ef00160024003914aa29b0bbc0058009000e21cc48288171dd2452e15888c322770dfc1b0512b8fb6002c00480070f92146c4348873120a449e41691218016002400385b30b523bc252cc0790eea015402987790016002447888f9000e232c27e85010a06237446880510786217c4708a590562209477490eb8a3623440058009000e16c4458851d123243ac88fc5770b0e036a774c7db1c6d3696183821e9a1b15e464b42ef80160024003912b00160024003912712161f941778da498c321cc630413787de04dc1f5435386a60902177c2ef001600240038307227624541ca8ee885df002c0048007120a446c40d82ef00160024003912712161f64686882c87ef07541e2830285df002c004800705de00643e98029004e4482177c00b0012001c893890b229a0bbc1fb911f120a21fc471914b22761fea8a7c91107520afc461513b80160024003912712160c34895511f9052453c1fb82ef229a002c0048007224e242c442914b22761fdc183911ea2971f5401480252295453e0058009000e449c48582ef10f2238c15b88dd061a0fdc6d24e33847a1ba2686c7d50f2f16cc68643f780160024003912712161f9489542ef80160024003912712160fdc3cb8e330fbe1f94484891105de219a075c16f01720094011857901d6041446a4e3387ee0c1c6d2c7d5005200946d2479787ee0c1c0058009000e449c48587d5005200943cb89090fbe36968a5913a9aaf20846d2479787ee0c1c8a6800b0012001c893890b0fa600a4013876511961f843cb865d1aae23c23cbc00b000e00243b288cb224e242c3f0914d0fa61e4c3cb8e3311e21a343fe8029004615e424b514d80160024003912712161f4c01480270fb21f6c48288f10e4219728a5c5790a9d451e3ae9030a277002c0048007224e242c3e987fb10021f6c3448e3311e1447e0058009000e449c48587d30046009c3448e3311e21a6c88f512982d605941b24ca580a20094011912e87ef014c02882b9056e3ba41fb890922520e7c65287d5005200940058009000e15442e188b10baa23b2894c3f700160024003912712160adc46e87e51dd21f540118027072a24143ec8e1f0af21fec7bf83110d12447e46c82a5045138962d98830994b002c0048007224e242c46e87e5223d0fde652800b0012001c893890b056e2374774836b00a2009401183f71c4a17d42fb88ed00f21db443383cb11c644541868cc511aa040c2b3913a9c4b0fdc15b88dd00160024003912712161f543e9886910ca1cec3b2876d0ed61d7c465807911f2059c30c85710aee112423b8e3311e21a3471243f7994a002c0048007224e242c15b88dd0fca0abc012802311ca0fdc43488650eda1dac03c83cd02ba059c4718103061a2bd446643f791ca329415b88dd1dd201440128023000e3c74894914711aa040c88a83f710ce45263b6876b00f1451e0058009000e449c48587e5055e030418982e8a2531744472800b0012001c893890b004a008c2f9815f1de622c40819128994b0adc46e82b911c23ba40058009000e449c48583a107460ed448a8909072a219c43489050eca1db43b5875f0fb2232c03c88f90bee17cc30c88e5116214746524feb8d5e3fac46551458cfe450e341876903c545063f782e6a04f1fac813513f803244f614890b0a27701440128023021a04240678182a27308941148275055544de0e387ef0cc944d614887450f1144ce1488948a263163c2a7512f821a04240ad8182a25b124c8438496a2570adc48851299ae22332893c7d50b1e387a892c87710d1448e3818018a2431bc4381865d11e1447e7cd88e0a23b13ec2d7511b8572230a88cc30b222f1fc457a511582be060a889c5d71f3544463ec831b16fd443e3858377106d443638d871900b9442e19d9109816a0b72883c05900ae1cda882c7ed0ab9440e35f8496a20310942798466889b112c2268a8ca1ff0e6c1ce805c963b210c420839b073a))))) (q (q (q (ReplayFast.packedGroup 6 0xb741708339037523b60038035006e2c8c48888ad15620e7438880190e3e1c5c036806f006623a444783e5122a0aac1d788ed11e20b7416d813d03762e0c1138feb118523c600c833b06722334462829121622432476c0070e22006438b871f115a2ac4447891511d20e7403780710faa0ae447688c3059623c44228adb121a22c463185d51ec61cec63e48f19072201c2a648ed800e23a43ea8035006e2c8c48883af0e22006438f806f07d20aac4568ab1073a1c5c01988ed1072243447880b1059e233410f913d118923c6003803700663c5411388030a9923b61ce88451016052c3628f14911f001c1ce88e900da00dc01a806f111e242c591833510fa21140a3814b081e0b7415c83e6911f231c3ed8697000e1f7c3fb888f11cb15e477987d51eb123563128686911f39641838f869027001c03788cf1d2e223c6ef41f7838a07dc33241a3834a068c5614051864a0ef47664025864a0c0a011c0c101dd002e06c82fe80131b044094007804a15e40058009000e387c77988e500a2008c48040518af2002c00480071de6014448040238af2008c476857d11aa0cbc65242ef8c4a1dcc719402580460bbc8a9802511e2002c004800706460c7c8a451718ede219a8b7c87110cd45ae0b080dca2bb0584096514992162314890c69b1001419e06c8304a0af00f400c4f3183ca0a0c8ae4ea7881e102c3d488829c0b14742f0855a9a1b1a244004ca187a6219a5bdc81f16f53176438886897e31474702405180462cdc43e8050921321dc40548fd90fa202a177c2ef1e6123d62d485030dcd05563ba85f110d9054e0a9815510a9238e17d857691bb09dc15548d990da1e64434402985020792013c2910d261e22012c0291202008c1778025004e0c8c16f4079837a0c12014c00b0012001c03c88c522a6343401448d1903620ba014c029004a002c0048007100215e482b8ef28f2f21e41e4886680f3008c1778025004e0c7c16f40538c3e419a011c2ef11a200940058009000e009c46e9153004615e4029890b0fca01e447e879711e20b8447188d91d4e2fc489048e38016001c004879711e2014c48580230af2454c68688008f2f002c004800700a6242c3ed88dd0fca008c2bc91530ff501e60058009000e014c48580230af2454c62e880080a7454c03c88e305de00940058009000e009c16f82e106720cec1b588c5119a014c00c8291194223b2029c053121201e447188dd075e002c003800905de009401382df06762334170836b22a61e5a029c02305de009401382df100e01e447188dd00a6002c004800711ea0e841d188c310ce388c43491490ebe090c0b2836891eb002c003800905de009401382df06762334170836b22a601e44718797998a23b2011c8dd00461f943f787eb120223d4484879711fa21d45d74797804623743f28901000e002c00482ef004a009c16f8339118a0cec46688ed05c20dac03c8fd111c5008e00380090016237401182b1118645ac48287bf0f960bbc012802705c21e5c649516d8ba230028b5c2ef004a009c8b4c38b05c1008e03c88e311ba0bbc012800b0012001c01380230746230c170838b00a1008e8a9802281d721ec5d7402380f2238c17780250016002400380270046240416f82e111da0cec1b58cc51199008e46e82e905ce01e447182ef004a009c170836b07da0fac07580231001459e3af888aa2cb207c2ea8c00a2c7161c82b51618d561a028afc23d06d1457613d86e8a2b70a141f241f5847a0f541b44023851206f401180270d1207d411188d8a2af1cfc6ef515182b6038a86bc6af101d015613f836880a30144014802500aa153c86b85290b9d453644086bf1025452e0f18686a24f1d540324d0d8052009c34486951a193ba62bc8b888f2f002c00480070f2e3bc2753c029004e1adc32f4e378b8622be2948550912f225c4574c3790fe30da03cc0070012002c03c8ee89c3f149c70f48f9876a2386158911680f301e447647978a521e5a03cc079121223743f582ef004a002c0048007004e238416f890b060e0ccc3ec8ea7119901e61778025004e01e41f9c2df07e60b8203cc0070012002c8ab890500f2237471b890b0fca454c3ec912710f223e400c512b99260d8a893c07910cd38de43b886691f331743fc42d9818a156a03cc8dd00f20b640058009000e23e44858e371de61f940058009000e454c8ab91219712241271bc3cd0bee38dc434437b912e22bc1bd4e3785de009401382df08060b8262ec6890052009c34b869118b9343662d88f4963f17cc2d448f9879a002c004800710ee21a42e885f702d2057c47688e511f224a446648f9804a008c1a0810291c30bbc012802722990b6646e807911c2146c3de87c9079a01cc03a800b0012001c434887310f2241400c88f9119607ac16c48f9801601543b788f909721bd489348e18016002400385f30bee38da16cc7bd0016002400388771216296446c82ef004a008c013833105b2101410f407991ba01e403b876d04fe0f2c3bb877b11c22c7c00580070012232c00c91211216454c348851b0f7a343470f5121804a009c6214b1f91f2002c00380091196014c02a9121163e1f44434915d2256002c003800911960bbc4688029004e197c8a88901229624148ad8e1f1c8a16142fd51518d121fbc0058009000e454c7418ee9a2ae) (ReplayFast.packedGroup 6 0x3fea7adc0071ee53d660038fa69e5b001c7b44ee7800e3e32037c00700dd3ab60038f2c9d3b001c7b34635800e18d2036c00700d900d6003803480e3001c0384037800e00da652c0071eb100e6003803898fb001c7734c77800e3e42578c00715e11cc6003873097bb001c5ee4c59800e3a725d0c00718ed2d360038ba095c7001c5714397800e0e5a588c00716992c160038c5895b7001c56d4a71800e29c2570c00716210176003805c95ab001c56a4ab1800e2ac2476c00715c123960a6814106c920fe0038ead118e00dc01c87d311ca1a0c465883f0b1e242c2bc8cc291cb20fc2c7890b0d1223b441fc0071d5a231c41f8b050faa22b42a4842f1eb62e84558801911ca233c4228c7d1946242a63ec0070faa3d6448c87d310fa21bc48a88e9121a32942eb8c7d22353d6e3ea883f016e1532756c83f0faa3ab4840890a9d5b20fc58287210032454c3ea8a6311db15e44764cd7903e3ab2472c2650faa1ccc22082cd0aa120fe0038b05115a20e441f8c7700322394003890d160a20e4456883f18ee00642e1803500722ca47ad88b11232174c2e68fff119e208c03780710b1e3534465877d0fda2afc86388e8960b335c00c8b0511cb242c8a988e511d93b062c88104960b375c58289189baf001c3ea8ec0960b001c58285cd00da22b42e58dd703062454486807119ae14642e188b10b6600d401c80330ba640dc2c781051bee23327d7c57d0c11375e003887d1f5d2c1666b80190fa621044238395122a2c14458914f10de23a44868ca51bae45ee40f85d510ad453e4238cd70032242c8a7857922a623b28bbc4cd096d0d4e12b8352a2eb09741555153800e1f4c01b80390d121a448bd514f8faa0b342a64b05800e01b44238b0510820e5466b80190fa6453c437885d12163b9c47288cb0d2223b28a7c0070faa01b403888890c023b062c28f5899af001c0368035007201c44568ae3122a243466b8841108e336c43d836b11d2242c6eb8ec1160a18045b188cd198b0c646624b058faa16ac5829149827e04aa760c007115a2b8c48a88e91bae1f7c4868c391161375e1d7914e99af001c2e188b1115a243457182b9056e335c461891111d21fac2ea8f9a99af001c66b8cdb07362bc2476c801060e23b43fb87d9120a1e4c15b8915061a2442476c0070faa1f4c01b803500721f943ef87e10fc6244447488cb12320c0c34388630aed239600388e490271a7434b88c5036e231a3c9c007006e00d48ba9153000e45d48a4887311d221f46eb8019072a01b403789111026230c1f3879322ee45e476088eca06f151c2a1848e9d83211c4748ec1206e1ba2760c007121600640378071115a1f4c30f862505ba231c465878102961f6c3758a59099e3b04462517984aa0902652c007194945de0038dd7229221cc43e890b122223a440988c3072a01b403783e70f26211c8ba87df00320b8c8bc9176a2f71a0c4655179800e22b45788547016a402c46688c706262a0a8bbc8e9003223b67f988ce8f2745d48a4887311d221f448583950f260b6c0039175229221cc474887d1216375c1ca806f115a223c3c9826305ba23b446381b716de0aa40a1840a902745d48a4887311d221f4485890d1bae00641ca82b917da0b7400382b90fbe01b44568813108e052c8bc88cf22ee0e848bd8b8d10a6215448c87450baa232c45886251cc545ee40f85c3116145de00382b917060d848bb812ca2f3001c456873f19e2377c2ea83a111620d848bbc25515b5204e15c888f10261cfc4675175a292243443e890b1bae006418383310666231446691738d3a3ae28a4c0071bae0e54037914922e60cc4154825f108545ce00391491bae0e5403788ad17b2210c447825f09ba0aa402e8733029606dc17148ed8fb623b28a4c395229221128a9c2b706014526003839522a6105445691491ffe375c036884316de1374399826305c602d40c05153800e0e5445691491bae00641838335063a242c488884316de231c3f28a82a293001c456805715e22f627f5c395028e21126ebc39510fe375c39488429baf21fc1ca8dd71089387e0a184109baf001c4568af098c7051c0c04ac3828204b2480c3311bad23b600c86310d2e1cbc72c8007119e207439f8ae907421f7c01b8035060e0c0c48883b5075e230c48a82b9070a204a3c9c88f05720adc4618911076a2b0c3c9839d108a0ae446182b712220ed43e987df111e233c4808007006e1e8443f87950d02245464c88ca8f27001c44788cf103a1f7c4258037007201bc03888ed0fa60ae415b88c312220ed456185c9121a22c42ea8d9911961a1c34187930efd2b0e00387df119e22b45d08901a2ae0062476c007107e137445685cd16de2e8402e88c70032098c3ed869705b60c1c72c488f800e22b4558888f0b9a387a447c00715861c5c46388ed12161f6c4568ab1073a1c4400c803700722404422888f122a318c54388cb1fcb18943b786869d9b0c1c4004e1f800e22b4558839d11da242c56187170e220064422888f122a318c46388e90fbe2a0a631c30706320b7405888cc911f21cc4474ac3800e23b448588ad15620e7438880190e2e231c15b89110fca24044228c63111e2b0a652c73b0e8a3b9c4654c63856e24443f2887315872af448a4901800e22b47f248ed800e22b4558839d11da21bc2e6884491e3)) (q (ReplayFast.packedGroup 6 0x1f847745007860e0c6c4a88ddd836e1af41144c7b8af22e6c4be896d18f62c9e3128b2698f720a463d896d173625f43ec861112ea32b467d4c7b92da2e6c4be8089010e020c34486970d1a1a6c4bc897112a218946ee91e118ae1ebc33c822706622212599c06700d62ccc63d85830c013de63e9832505fd31ee5cd897d166626143ef85d118f625d48038c7b16660224043806900d63de44b6861d0d6a479c3c14f7998f625d45cd897d0fb220a4026804f0c621be439b90d51ab72e6c4be8089010e020c344868d0f5e125433b897098f718944b88b33130a187c4b6803d12f218ac31688ad173625f46fd89610fa202240438f790a921534048808f0b5e2ca436c86df08da1eba599c829009a013c59986f123c247948f387370c5a18ac36c88ad1ab647a48ef8c7aa3d31f44033806b0bf616bc048854c9ab72ccc41491e123ca25c48f38b9b12fa25b43468d5aa3cf022404186210d6a192424884970aca3d4a8f2c04d009e1cd430f8738a3c3013402786250c3a1cda6eec6250c3a3272599cb9b12fa2ccc6ee897923c21aa44b887e10d6a1f643e88089010e25a42a485510b223cfc4a6875f190e1ec443c895ca3c744444a64ddd8fa237742a44bc9979225828efc06900ce01ac2f689650b6a25a26eec579173625f43ec90a912c21f8c6ee896d0c3a2aac4b84ddd973625f485489610fc615e4698c7d91d9131ee315862d115a2e6c4be87d90fa61f44034806700d620b441b881910360dac4b28959025237742d74b33a3be31ec4bc8583085e2e6c4be87d90c2234c4642896d0c8a2cca63dd1df084210bc5cd897d0fb21f448f086890c8a25b42c1846d0d5215342b9808f115a18b463d8974a3bf2e6c4be896123be25b48f1897923c21aa44b889690af6330a8f1cb9b12fa10bc3ec86110d2e32128efc64523c225e430e897112c21f4453291dea3c3022404387af10ba1ed28efcb9b12fa1f8c3ec8aaa9737163c5cd51dd900e200c1144b9b94ee1f442a691dd0fa229dc2a484210a9a2e6c8ebc62d015e22b2642c7030c6d2e6e8ef896d23ae25e44b8868b0fa229dc2a4842f173625d4642898510de260469ac7dd18f532168eb897914ee321469a51df8fa229dc84051d78fa229dc2a48b9b0112021c034806b10ea475c4b6861d0c3e19143248782a3af1f4453b854d23ae47760578ab2a3af013c3e88a770a92108431886bf173621d443d854d0112021c034804d00d602bc456862d0e6e1e0e3c187ae9bb317fc2b84c858fa201a4033806b009e17448eb896112d215bc2b885d5190a109c4b284b90b5618b404b88ac9a070ebc42c4c858fa2321267cc1290b5d2e6e40486b9101a2e6c4bc8a771a06260442086f119f226146ec91dc9a0733e44c28b9b12f225b401e8d4d12e133e64048d0319f135d604480870de21be46ba4d0390121ae4681898112d220344b68703066a0ce419d895d12a2253414891dd0e76219c1d090b0991f021c0428c8ea3bb25b419a833912ba39544a84d038f0a20344048a7700d2019c026804f108a210432187330da6219c1918d02a3b739f40f14af981362be26fdd1d91bf54746043808303b20cac1134a79887e22b429680af0a9a429453c51cf821a042c04780e29bf71f8c8ed896d0fb637ec34491d09bf737ec8ed896d0fb625c43f187fb010a020c1838c8d239d476e6fd89710d462cca6fdcdfb23b315ec4b44dfba3ae15546fd87e319861fdc4b687bd1bfe111468451d78bae25a26fdc6611bf547563ed91d0a3a702d42a651d1810a020c3fc87f7060e15fc8e7cd671299473624a90fb092d472e21186e6a3931c6421e86e70a0210b28e3c3bd238e04f455651c7863a0b728e2c2a50f59470e1cc8ab0a3830cb440551bf87162b728dec6f30d9d46ee180802905fd46e63f38ddea36f08fc37651af85be0b6c0a491aea36b0ae416d91b3870e0e2402e51b18576188c16f82db0cb2196c0a484db235f099402e51ad8d2e3dfa56fc62d0daa098c56f8bdca3570b141638910a3531abc5a351a786720cec02051a5808212427bec369027e3df28d0c5272341468e311865ca34316142a4519f80ee09ec14086ef10da13442f684b6a33b13740a6805c912b148c44a519b857244228ccc45d166a40c43428f1b019618a401b5197871a210a8cac84510820e3c5a6519395620e7442251918d56463e0eb8680924b1f74492518d88ae1a0a8c5c873177646148c191898bee461e1e68868a30b21cc3bd83cb10cd2db643b8b6ca3072554007800d002224428c0c6210c4624428bfcabb166a05a406d517d90fe454e15287b4a29f1f6441886038c060fb26ebc2bb057a375a88ec9fb13ce38b44e8511b857a189415d8c7d056e0ae47b184d1083a108c33f868703c6369c35587388043008400f863aa21b1a0433f845703be00e2880c0af016e04b287fc529223a2c0a878c09b1e4943764a6800f0022003446650c78faa0bf4180816701b940de24b9101092540d64348f250609403664187f105ce0ba40e380c1132d320e5028e2913ad2c766368c82800f001c58e4b17800e2c5a7ffc00721fd3fee00390dc96df001c5b74ff5800e44327d9c0071ffd3ec60038fb29f4f001c7fa4c1b800e306a5bcc00716f13e4600390f09c87001c7214f8d800e40d27b9c0071f6109ae003826a9ed3001c8064f67800e) (q (ReplayFast.packedGroup 6 0x1f6c5e6873b0096329c64451fb92d216047f0894c994f1e0c344869b194d47de696897ca3eb0c8c5b44bcd979a1f7c3f387e912fa25c46968960a3e306ec16d4d818c2619925e6cbcd0752256402583a1057e1e0c3eb896900d2019c03591f512c2360429791f0a3eb25a4034806700d6175c6b988511302207c40e896512ea47fc11f91bea3e336b44b24dd58a5225925e6c969179a37540254e1b856e09b26c0c78300d2019c03588211b0137563c1806900ce01ac4298d571b03207c4ac89651ab314bc6fa4d3b92fa1f6c644c9690ff21fdc2bc857b191134a60c681ba99970c5c60c404b92aa1fac6ac89510612012c68f8971199634a268fc7eb0c261a3c57e4ccb809625541d787eb12d234b45e6404b999625c4033806900d625a44aa916512ca012c39d8aed10960fa41f287831b0234ec4bc873f12ea347c4108959237e0ae411f92009b0325543f58d5912a20c24694c97d18331f6c60c4d1f80ce01a4035896922ca25946038c0112c217446ea4ccb92aa1fac025873b1ab22544184874512f234a443d8d80809725541d783e9109602240438981102a012c68f8703199625e268fc04b130220546ac895112aa1fac1d783e91a3e25d46f7897910a6212c04480870e761d3c3d787b112e21a9c4424def8e7e395268fc06700d201ac4b48955130245944b2804b102a35644a886310f0637bc4bc803d178a395439d8d1f0dd212d48fb8c07180225842e88e1a9bdf25544c0804b102a0ebc1f4884b0112021c665cccb0f5e1ec435f88848097260440a89551ab2254418487eb075e18c4026804f0e721cdc665804b1b0347d44be404b92aa0ebc40a8ccb00ce01a43ee884b07d20f9404480871b02019c034806b12d21bc48b28965102a012c15d8def105d37562978dd49bdf0dac1b88e6f12b1332e3f58dc8809747fc3ca8ccb14ee1e0c0258015096a16a437785af1bde3d0a665c783199535664aa863112d21e0c0448087010601a4033804d00d6013c8f889791ab21cec8fd897d0d821ecc3d7887b0e6e0ce411391fd03d6446c8b2896524031f5c8ffc5370a6a22b28fec087010608a40c68226a3f7356439d91f112f225543f591f9861a47d28fbc067009647dc009823f025547de034804d115a04a412051f58fb625a43c187f90ff61a342bd8971206225826acd1f112f247d44be8955061a1f6c3f583af00d2019c4b4878300d62ba475988591bbe355c40f89810ba2175c4ba895912ca2bb438889610a5e16a42d584b5025222b411f86e90eba35628fad1f112f225543f583af14ee377c4298975102a260443d91f38e2221025e6cbcd12c147c64aa87eb23de2af44be51ef8b1e2e5257ac7eb15e9322e6458c8ca3db1f643fb51eb8dea33fa8f4c06b009e14a4296852b096e2c344564eef887e3bba8f3c2410f021ba28f2c31916fd478634e8950a3bf205442a51d9861a0bb27d2c2ff1f4a0c0a69cc089010e1d9469c51d78e762ba28eac19506d140f659183e4a00f14d43eb4f0b864a395a57bc53715ed37860d882e09bab1e0c2d587d7057237526d2c81b1ad30dc441744ef86ee0faa272c4e509de1e1a688c3af15e9333e25a85a8950b1a94542463f8c2a18fa653cbbf12a132261868d11063237844b04b338fb61fea593c87f17b12ace21384669203029c08147839666260457687d112021084593854d1566475c3c14b9b860a083417f4ab38fa22ccc4c08aed164e15345cd897d0fc21f8c4b889611566023c59a478392ea2c9c3c18b9b12fa25b40448083191225846538495089211744b8868d199e25e439e8bc2999f2c9c0448083092a11744b884490f0625b45cd897d0d1a2ccc4c086110112021c6678663130a1cec43887b2994f32244b087d1166626045768b270a9a2404210868908da2ca42b7808f156622b40c98199194e2c9c480842f173625f43c1896d0fb62ccc4c08aed0c22019c03586370de2211c66d85ff07163c2a653c78312da2e6c4be8087010625e43638da5150532263c1896d173625f45998981164e37ec4c28b1d23a92c9e3c18901173625f44b687db0af2120c2c1859112c225343f18e030d1a25c46468b7e94f342a42334901966626043c18aed0fa215444b68549194e2e6c4be8579164d1e0e59989810fa2188431188ad015e1e0c3228aed0aa11e0e53c8901173625f43c1880094f32e6c4be8623166626043e8857918f629e42a44901973625f43118621115a02bc30e87d3060e240416f894d036e3222636c0890106111424847838c3a25c430f8b3313022e6c4be8089010e01a4035869112f231b4390878296672ccc6b486610c3a2f126b4cb3305ee155403589711ad225b43108467173625f463d87e30fb202240418445185a12426b4cb9b12fa2ccc63d8cc29ab704a41b34c7ba3b20bda599cb9b12fa1f445998c7b12d2356c2bd858112c225345318abb1fb625b44b889551ad232ea6adcc7b173625f43ec8829207a25b4803868d0d2e25c44bc91e11ab5401e3e88c7b0a922e6c4be87d9207a25b4210842f200e184431b86f923ae25d281ecb9b12fa18744b887e11b9b37343fb500798f63ba63e8854c98f71f4463d86210c4622b4774894d015240f2480c087010a020c0348307020603244aa81eb06220c344a8890112b93ba663d8b9b12fa021c041900718f62e6c4be861d12e2) (ReplayFast.packedGroup 6 0x31ee4b485790af631ec4b080b52181315e05a82e0968714bc5a14bc98112253419b8cad17920c344aa82b717b202244a687f719861f8c4b8896103b203441804bc981122534656880096372c6c4be4b2583a20bf258dcb1b12f2012c4c28aed17b202244a68085178a21144ae8c5712a20cdc6568cc9164a25546608e7f01a22f22660c2d719821fda664c089129a32b46754cbf87463322647c3370b22323a656c337010a15e4647c0b51d5d315e5ec8089129a0c5c5438c89184625c43f289611fc2255258dcb1b12e2012c6aa89849637198458d4bd9811225343ed8d7f12f92cfe62b89789667012c4c287031aea25e207bc96900d2019c03585b51ba9022607b89710c26012c4c2896919da25e459f89810fba022469289810fba012c4c28d7519a2315a044cb3f1302012c4c2808912ba33b44bc887901ee25c43ee8d7518ae1a244b48bd91a0d18ce1bf8c8e8113012c4c280f712e233b44bc8b3f13021f740448cad0f0618cc59987d6995b25a4293852912c23b843f68c0b190e25f2599c2b91b4a2562319c0f712e233b44bc804b130a2cfc4c08d7510ea25f43f089690b0218cc6794a798ebe29de43c82f78786219a044cb3f130232b404487dd01ee25c44b482f714ee15f43f68cbf12f9022659f898112ea1be43ee8ced12f203dc4b886130c620224041806b166634e462b868914f218da69ccb3f13021f74676897901ee25c4025898512d2349643a897d1a03160465c4b1b809626144388aed10821bc468089711a4a32b42c7897d0fb61a3458d4d259a4a012c4c2887115da210437889710c2602240418ad1092e35444be842f1bc61f6c31b4d258c622bb402589851a022ccc43888410de225c43098089010601ac34486bf12fa1f6c58d8637195a29e62178a79091d342635f8ad098af012c4c286310112021c3d9875f18ad33b607b89710c262cfc4c087030d161f7431b842f209206843c287830112020c6768d2512ba222c68487d71a7225446bc86c5092d35e6043808323b934e615b82b912aa24d44ac4d0981ee25c43458b3f13021c0c3ee86130c6e33b43c28d25111634e40358d09084a119a684c0f712e21a2c59f89810e061f7482486130c6e33b43c28d25111634e44b0895d085e06843f68087010635e44a883390452087c40181bd1a12199a6bcc96902f602240418291062a35e440284909af31f5416d8d3d86d60fc269cca77085e4682692cced01ee25c459f89810d161f744b4804b130a21dc6834ced81ee25c459f89810d161f744b48ced1a0f25f42c08d3c99e71f743fb4ced81ee25c43098b3f13021c0c34587dd0c6e10bc0448083194e2544800832312aa1fbc0e3858f151e123a653c33917812f660d087dd010e021419a8ed311a310544ac836b11a12cfe025898515da2cfc4be8bc517b2257261dc46709212f664b4817b00962614576886f108a2f641b5838b12b231cc61d895498e7163c5d54bd990de0c1c405839512ba0c546834bc590e62f6259fc0f712e225a431fc581198503de3188661178a03dc31f8c7303be18c43c18b331dfa22b2599c52b086e33ca31fcced12fa255402589851a4a329c4b48581166503de02589850ede1e0c03480f7002e115c794867f11aa1ac415b81e281ef012c4c2876f0c7e18c43c1806900ce01ac02780f715ce149c8f485290a5a12dc2fd88ad0dde21944368195164e31cc772887307b903de1578b3f12aa329c69280f705d533b63188661178a012c4c287830112020c034804d009e1ab4676858f1012125c24a886f086e1ce469c876f0dd21a0481491e91f22153269cc04b130a1ab42c7880910de26043ee80890106125c2178ced12f225d430a8d3912a21a646424d398672317a679c5491e7e1542676c8751a71322e1e48c668c7f06f431f895518e731cc4be8c8b12d21e0c0258985164e25e46768c738f06012c4c28b2712f231cc67986ad12ba254434082910d321cec3b789751a5b1bcc3c4463f8096261431f8d2586160c3c189895d12a22db44be463f837a18fa653c7f10fca47dc4b0463f8f06012c4c28b2712f225a431f81a1194e33b6646897c994f1e0c0258985164e25e404480870106163c3568809092e1a04111886f085e1dbc4a8898112ea1a643ee87031e7118fe3c1804b130a2c9c4bc80890106329c4be858f0d5a202424b868110de10bc3b7898112ea1f74381863e994f1e0c0258985164e25e44b48c8d8b0233aa61ec6970fb633b2593c765187903de05c80c1166a2582025c0f712fa1f7c3ed804b12ba02140418b271302329c3fb8b8919861a241838971191a253405a8d7c994f25a404280830af216046bc4b27809625741ca884b010e02140348067164e0ccc884919b08160adc1f34b2792d203dc4be894d0b02012c4ae8aed0fbe1f6c5938ec912f103de53b804b12ba163c65389711a5a25e401e8745130221f459b89551a4a2d8470c91a1101a03dc2368b289a4b25c42c78d251aa134b64408d4f1b55329e2c7804b12ba25a404480831a5a317c356896106520d0424a85d70fd225544a684490afa3e12128c82110a5012e025825112c21e0c5e6c5271b352b363c187d684a315541288bcd0e76012c65382b70f061ab4566910c994f25c46d58dba84a325f43ed87df194e47f44b8424f849e09441f851fd8d1a3222653c97d0fbe)))) (q (q (ReplayFast.packedGroup 6 0x3a928e8c03f239d042e7b4810aa3931f9454c51bd8ed621928dcc0d500d946de0b380a0a3233f243d942198096086402051798b6633f28b5c0c700d944ce0ea8c66a22711246ff51118b662ea2887c1e10d012b4e24c8ad295bf012c25a84ad024204a402e8adf00dd43b640a8850a1c7133c25c50d982ce0f72860c5b10b52050409550bf93c61c0c4ee5049812e04aa814c04b10d23b84432500186163f861d1905c9fbf012c0068ffa9f37184c7cd4df98c2637e27cdc6630d1e1a2c4da4f9188de11d426f4f8589e2132c28c4f6d83aa0bf27b4c183030a050c01f81089ecb0cb41b4819503c93d1e0de8d809e7f0f647914f378bea1dd44324f238eee219a77dc2850ef93bbe025800f002200344824ee182ce2b2a764c03f04513a9601f82269ca70a0c0274dfb81b215c2027c04b009d378e37c8703140e1d7c5044ddd809617dc7ca800f001a460c01b803506091c1640d87049b330fa46cc4dd58fce35fa6bac62b1ae934461858d109a6b1b2469a4cb18d1632c26e6c7e7217d36fe1618efa9b77012c09e805c9b571c0c3c441a38fba321200fc01f0345368e3f18b88889b00c42264d998fd2444a6bfc81d1b3135f62c08d149af320847a34d7589464722688c7e91a2135be2c890d89aab10847774d518fe23c8a6a1c8f31fbd34ee1a38f9a9a4320847294d0d8fbe214265bc615237930363f58c0c99631f74824437590360dd2644c7dd221d31de3918da2883315fc888400588320012622c5031ec92ece3e88c76924b1a3c4924ba98fba2ea25bdc74f237126163b4919092fb1fa45bd49798fd238124b6c6291ed925a64108f3692c318b48db43f7864a0fda4aec2bf21d925563108ea492a309ec814435383360d4a4a6c18f22f1240604b90e2915b124c27984968f07012c007800d0022232a319c7031b49021e025800f001a004448a4085988a01aa041c09722d501ae025800d0022003c63e406981520282033c04b1765013e0078f68809b0cbc850404b92d218cc4be808712a2012c18b895c809718cc4be8969010e254418d894d060e012c4b68d21009a06c4658404d809e18cc4be8969010e25441888955056e0c1c025896d00d222b421c804d0d4607940338d0d1309019e319897d010e2544690896112d20c6c4a685911bf50136025896d0f06013432b404f8c6625f44b4808712a20c6c4a6831112aa0c1c042808301922402026cd3b0c6625f4043895100d6012c4b6804d009e322403386550e6a25e465b4d3b8c6625f44b4808712a20c444aa82b7060e012c4b68783009a013c16d8659072a32240338734810f25a4183804b12da021c0418ddc9a4318cc4be896906220c6c4aa894d0b16348269cc31d1a1b0f2417e4aed876a2e624bcc04b12da1e0c32b865b191206dc8f08978930305ec01149698c6601ac025896d0f0625a44c08d0d088a34e4576865b0faa0b3c2a84d0d8c6625f40358d0c92d334ec4aa863312fa1f945c4806b809625b44b4806a9a77012c4b68d3b0af225a44be8c7b864630224b4c9690b0231ec4a64d3b856e18cc69cc97d009625b422287830fae3bf429588ad0362343432d4d25858a1f5a683c5270fad33ce43f884299db17542da860699a31cf43c34cc9859e1f5a660c429096d32de4008307062e0c6c188895d129a25541ca82b72211019e025896d0de21c5c0334cad857e0f4c17e4cab8bae157a64ec2b701a20c841804c89809625b4378872100cf019c4c04c6d902a301a620c81b105930b61b89132963b10fc2a84067809625b4033806a81ef1aec5664067963a019c025896d036e32ac07b8971816a0cdc16f40f7809625b407b89710fc225a43ec894d0b0237344b4894d0b022c74655804b12da019c0db80f712e21f843ec8c2d0a8a32dc16f4c2d92d225342c0804b12da019c0db80f712e21f843ec8783185a196a58ec04b12da10fc0338783036e1af432d4b1b86620b6a566c59312eb0d0c40749598fb220b207bc067009625b42228da680cf012c4b6895100ce1a2407b89710c6625f46b78c6d08ba15e42c891e312c103de025896d0d2a01ae6df897c80cf18cc4be8b1b00ce01ac15b8acc80d71f6407b882c80cf012c4b6806900ce01ac40b8819103625d44b289590a520afc5fb4b1b8c6625f43ec895112aa1f9418887f891a3065c3eb4633809636fc4b6408990ee3e8a025c089129a35fc4be804b0fca25543f189610fc225c48fd88d11d9a02244a6897d00961f944aa87e312c2034404280831a85012e02589850c662c744398b1a97b315ec6c64897831e06ea1bec89706f92c763198b1d0f0a222c468897d17b202244a68c7b0fee02244a6804b130a1f943f1895512c22f260688bc6967f16442a64b1d92f2012c4c2863310f225745ec897d11a22c746444b33847e1ba258ecb1d00962614319887912ba23444be87e50fc21f8c4aa897112c247ec3558c40963b012c4c2863310f22574468897d0112253458e87e50fc21f8c4aa897112c247448fd8c40963b012c4c2863310f22c6e4ae8d3b11a318cc4be8089129a012c4c286310d121a3434b869b12e225e44a891d1193a21e43af895512ba1f948fc463392fa012c4c286330d121a5c58e8b3e8c6725f45ec8089129a012c4c28087010a2c6c4c08b33179218cc19988d0979302244a68c7b12ba2f24620cc4112a1) (ReplayFast.packedGroup 6 0xe2c0d8929d16de4a4a94fc36702c604b294ec7d5016e0b821c1c3830702017294cc6a301094a4e3e8865d088e14ec4238f91871e0e3402e4a7d8fa229f27bec7d100ba3dc65b78f709c7f21c48ca4b0185b6354c17044bda5261fcc293852d0a56246429487d50fa23df4344929b140a2c0472687fb0af2457434086831c7e140494c8a031506306450489a9130a1d740078a07097a06a40cf82331f220d8c08c805d0882145c24b803f1dd53e46293836b111a28341c78b4d15e2210402e8f910f3a110424b52999efa1a24293929b140a1f448ae852b1c7e2c0472692930a5a24643ea84450772196c0c781ab06c20da44d4813f182a1cc4504515d8a4e4a6c50286890a5a14ac48c87d1031a074c4d4869b14f6280a71fc3a10a4e2c047268f7d25362814344852913fe1f4434086830e762b2c1eb8a0f103e214a580c5271efa4a6c50286890a5a14ac48c87d103be33943408e3f1efa1a24293852d0a56246494d8a0519ca1f440ef86810a024a4c3f985290faa38e45808a0f0fbe1fec94c818f06c20da409f915ca533149c3ea87d11ede4a6294dc6890a4e14b429589190fa21a5434689a9140606ac53d4b018d12149c296852b12321f543e88e3903be33943408765160228240b0869706d2280c0c78a7a9efb4a4c3f985270a5a14ac48c85290faa1fe440087df0fc239345078a0507a638e40ef8f7d252a4a667ef80cd1dd54a563e8877910da13fc3434f7d87a608e48fd8f7d12b94a4e29392952526270294bc3bd05f94a5618385270a5a14ac48c87d5252a0c0417e90c7077a02d44f5926f062e26a294ac307031a07445f689a9062e27aa949c307061a0c4c4f5898f06fe466a948c3a912f94a3e4d88c8f132d4a3618482b3037e3032945c12d00ba058c1c6823306c14a2618387f8a50f0c1c16f52858ec21d8c00652838b2e3be45a0528181522cfa93fd27d135e1a54517527d8d1a1a6c4d851c3946e1a6c4dc404b8096470a8cec04b2339469e02591a6a35f012c8d751b5809646d28d2c04b234946560259194a363012c8d84c6180963182003c04b000d3ffe0258ffe9ff7012c7fd4b6f80962dba7fac04b1fe93ece0258fb29f63012c7d84fa780963e9a60dc04b18352de60258b789c87012c7214f8d80963e32722c04b1c893dce0258f7284d7012c1354f6780963d9a7adc04b1eb53d660258f589e5b012c7964ee780963b9a74ec04b1d39003e025800e801b012c0064011809600427cac04b1f292bc60258af08e63012c3984e3f809638fa5eec04b17b931660258c589c0f012c7034ba180962e825a6c04b16992b8e0258ae2872f012c1cb4b1180962c42582c04b16092b6e0258ada9633012c58c4b0180962c02538c04b14e12b860258ae08083012c0204acb80962b2a02ec04b00b92b560258ad49563012c55848ed809623b2561c36706c2058c5614bdb8fc22f6a93dc6a90ece49e622d8684a4ef012c027800d0022003c01c8684a4eb184c34686369a330cac68c52738e221baa938c04b0b8a170402e526f8faa14ac29682df035200d2936c0b5028a051c88487d50a9949ae18c857f100149a61909267816a2c5a67dc61519f5499609f812ca4c70cac7e952618c52189c485525f8c42188c485525d80963ffc421925b84c60b82826c04b00224132709c04b0be217cc7095259809649642fb85f50019496602585f70bea003c7ca890aa4af219c7298304a4ab012c5788734a4a71f44928c4db09ba1542927c04b036e43d432d84db235d493652883af13ed492e2b68f56a4931edc3dc8b9ea48f1fbc6b252458a66036a8d9c04b23652c5e025910905be2c5c921c261248305341cf523f84ca098c171523b81620ccc78a50518096219c4328bbb02d60f64828523780962ac4374511fa23e15ba827c04b0022413a770c04b06021a0c7708680972715e43ec8aab13e62e4c5028b7f063216444cb4b938af21f6455589f30f0a1fcc414923b148648dc4458b92a47b0c64400523b8af22aac3ef87fb0632162c4cb4b938af21f6455589f31ada27245c9886907b60f643c15237972615e43ec8aab13e635b44e487850fe620a42fb85ed0f062854511888b0b6a3cfc91b52398dea36925c9c5f50af21f6455589f31ada27247ed8b92a46f31fc51d4b938bea15e43ec8aab13e61e143f98829132e0c644458b9310d148d627e92338a5e16c45a185a9246305048244aab8fc22aaa5c9c7d9074215e45c98a87132e27244f983d313be4174511522fa45a149c2b8522d811e036a915c3d506c209fc4364e9f82d63a7a914c6890d361a7434a8a37149e290430e8765176d489e3e986831e360a0c0f152258b8216ba911c7c92443175c56b521fa43e295c40c8a1ea43f205440f8a1ca43b293c40a8a50a437280c90cc5d31af9485e0d08d92a42b1f2456b52138dda1b9c13f8240a423012c007800d0022230a907c6e70dd618b4906c27d04812f065e08f14a417012c2e385c91ffe3eca8c9c04b23262102904c04b10fa3dca903c04b088a298c32b865b1dfe1374131805ca40b175c5e94009867e2204004520389f2108c25b5201802e12c41214b2b8d622caa8ffc0d7060947f600a80dca3f71dec436504982c241228f4c16b23d147e634f8680a3ef1a8c34051e982c616aa8f1c12106cd478622c856ea3bb077c0384ea58d86)) (q (ReplayFast.packedGroup 6 0x3fea976c7e10fc6281497992ed0d124be4501861d25fb1a040f08084a5f30adc34d86971352282418f81d924f64be47ef52eda5da2d8c06e809b011e004c3f187e1140a4bcc15b92ff07b20bcc17d8fdf1b6613fc97e52ff96c61f8c4c792ff13d64bb406e809b012e023c3f08a0525e60adc9818a0d140217446be85b30b6a27fc2f885af0aa22b9c7055303931e0c644338db310e2280c5048c8d14014bfe5b187e30fc228144c782b70fe64bfa980c25b05514bb65b180dd011e004c3f187e125da281297fc3c91e1626a418d8ceaa5db4aac976845b1fbd4bb697982b725da187443682f305f64bf676e92ef8d621a12976d2f325560adc343929905ea076476e52eb8fe633ae775880096c70adc1908b6325d64bb467580cd25e64be47fd92ef00e2077c314845b0d0d4bee0d882dea5f3078497bc3d905f94bce3bc877b1fbd4bbe15b92ed0fc6189c9794ceba5da4bac5b18321056e0c0417f92d903c2077c1ed803700ce189c3bc8ceb25dd4bce25e87d6a11f222c4324ceb8fc62d8c9768321056e0c040f092eb03be00dc17f83db00ce11849788bc713d64b644d483170c4e1de484785791ec24a645048ceb1405423e5b192ed056e0c8496c8301037a078417f83db25d6077c01b806708c24bc43f18bc713d64bcc84752f5837246bc32e52f38fc626a418b86270ef2118433f868900763d846858a08a5e33e542988576a5db2d8c19082b70fc21f8c5028fd307b20f6c3c185f51fb54bae5b18321056e1f843f180130192029c5e3830105fe0f6c9768a05237614cc05092eb040a0b7a976c321056e032418082ff16c60f6c03383d9014e004c0ec877925da1f44977d2991db94bb605380c9056e0c8418081d900260adc6d98edca5d7040c09d818296c71f843ef87e3141e290c64e81df16c64bac01b4b638fbe1f8452187e3141e03442318b62a5d714cc81052e9948626ec6d38a38a5cf0f4c43652e58ec60a6c3d752e3857a0aec47452e184ea0aa2893c757224d4b7e1e68866a5bb388c433876b1fbd4b6e05882dca5b3076418052d78f521e8413352d587260e4402e52d39c3246840a484db00b94b4629492cf960616a409084ad00b94b363e886ef259724e44a852c98af612f2963c8811a9d24a628e8928a58b0cbc1968040a58716146d448a7871a229a960c6c50b1e4afe196880ea57b1f843f289c8a5770c7c15b91aea5734adc4c6830d13114ade18c8313137d4ad64cc831913e94ace412882313b12fd65d08bf5256134262c78d08a563210c42085cb1ffd4abe12b8244a5570f648fd52a58d5a23f2950c1731f154a6e0d5865aa52721f47d8515d8fba20ba863c7190d423f0c3409203032a1bba741c1a905b5378e422884117eb1c9c7ff4a8186d642b253ec44714e706c432e44bd8a4e2fd45078a81141a29cc48e8e83138214b4295891914fa2824344929b140a31ac3e8915d0d021d9c007875d140e1f7c3ec84bd13ae1f546f18a030df230646d289a913d60f1c6334de38a4e1f44344852b0a5a378c48c4e838a4e4a6c50287d122ba1a24340873b17ea283c25e8ac513ad378e2228c1f8362196a539c52714e627042968307150228343ec852913fe12f43ea8de3218e44241b58c1e9bc7149c53989c1060e14b429589190faa06340e882df135202d418d898e94fb149c5fa8a0f150228343ec8a7d1cb2149c7414bf58a4e2fd46f18a091d0729cc95089c094e70c1c293852d0a5624643ea83130622263c4d480b514e5378e5fa83072526149c5408a0d0fb212f4296852b123214a44ff87d50fa228049418e7906d6378c88482db079206a47c14bf5a526149c5408a0d0fb214a44ff84bd0a5a14ac48c87d11d0628245fa8a01250639e41b58de3079239343fc4de38de221e443488670a061db46f1800f1406057c0d884110f361962741ca7d0a4e2a0450692a11c9a3a0a950d2930a4e2a0450687d90a5227fc25e852d0a5624649508e7914014a863ea870314062804941836b063a06c416d4a7d8a4e14b429589190d2e1a7450189a9035629f2949c52713d62a0450684bd13ae0dc43ec852913fe307e9418a0097eb149c3e886892536457460f8a0496bb08ec0074a81a5421fcc29387d52526280c5ae8a090d2e4abc54089eb072a0b8405a853d178a283c7758bf495034abc293929314062d7450486970fe614b42958919254a2a043f08e4d140a077c40092b1016a431c16992aaa563149c3ea90ef05bd4a9629387d525492a0629392a12526280c5ae8a8114114abe293852d0a5624643ea81ad03522bc44d492af13d62f141ca8a0f25620c1c18d9109131d4ac6293929314062d74504869725423962957c5270a5a14ac48c81a9135206b4578929314062d7450486970fe60c5c54188011c9a15e49558fff05ae4ab62208552a557149c3ea8eeb21de44225aec5270a5227fc25e89d7104e2b8c4f58b5d0e4e2d342e68fff108a21c479e8a0f0fbe2ff25aec5270a5a14ac48c8b5d25532bc429e92a78faa06b41cd82e096bb149c57189eb0a5227fc25e89d7104e336c50787df07522d7450052a5860e0c6416f80b5131d4a4e293852d0a564a4c48c52a38ef6219a950c5270a5a14ac48c87db14064a4e0d88f7da5260e6c1ce8f7ca5271f54170929d0a7a2dbc42344bd8a4e14b42958919097a1f643ed8a0d1406) (q (ReplayFast.packedGroup 6 0x2d8c4d08e8f1ff626ec18d8a2d0b024c5c00881e10d061a8c96453178fbe1f8452186270fc6283c281903120d629446468a38a61f1f7c3f08a5d14861f8c59a8a0e9d1f1f7c5b18a5d261a4c3c3f08a4303b20bc466f93171d1e3c6c33f88e90c3a3b7a747c7df134228b42c08e8f13754c3e3ef8a5d261a337c98b83a10fc2290c3f18a0f16c6268415b86870d0a189c47480d7176a0c0418e89fd261e1aa4528531782d6140c1429313801a00444744cdf8fbe29743f18a0f0fc2290c989862903be4c3415b87c30f6e117467286870d461aa42818a3914a24c5471c81691fbe48a47b78a4b0342337a98ac50302d60a1400753138d121174672530f937644f4516530d94ba1f7c3f18a0f0fc22aec521530b81ae14cc2bb52f9878e019c15b831d078a3f7c18052ed801e3e52964cffb1eee2002932c5330a6223a2914c7730ee23f7a7d0c7670ed23f7a747c689197933ae3d987ab04be0a9a52ec2b70fc229741ed8ceb01b217dc5e383051d1e27cc33e886c9d1f29741ed8ceb01b22f1c2fb8b630fc21fcc7d09315056e0f6c06c82ff063e0c1c18285f710da19f44cb8e8f144519f62fb80d907b601cc71c867d25e215dc299806c9f4329741ed8ceb0bee317415b80d905fe0c7c3f087b71f4226c44dc8765159e39944d289ab06e24a0c4d64fa194ba33ac06c85f70fc23e842bc85710aea11749648a229f4329741ed8ceb0bee1f849328fa12452288a932ca5d07b633ac2fb82b701b20bfc18f830500e64b9c3b281e50332341a7d0ca5d07b633ac2fb87e11f4248a44ef4fa18fc2297403983db19d60adc06c830505fe0c7c9768fa124c94bb62978e650eca07940cc8d9aa4cb0f6c2fb8a1524531d944364fa199d629743db931707b617dc62e82b701b20bfc1839229100133ae52e83db16c61f843f187f3131e28147fd89a919d628347758fa1141248ce3b2916e9f430c6c98e4ceb94ba0f6c3f187e1140a3fec5b18fa113d62d640b48ceb23bb1d9443c886a99d71f8c4c789a906361fcc504869d19d5439625a92129f431f8c52e83db0fc228147fd89a916c6263c3f98fa121ca17442f98eeb140227fc0bd8bb09f431f8c3f08a050e761d947d08a090d3a47aa872ca5d20a30f6c4364ffb856e0c7c72b4f9588c61194006803894bb3fec1ec83d3074229745e38b630fc21f8c7ca8997140a27cc51189df0f060c6498685f5178e27cc5118997153a28f489e89b11696074422c92f10aee14cc4654f959ff60f4c1d08a5d178e2d8c3f18f95131e27ac5008bb5135244f4504905121ca2fd4506513f802200340078918a1cb0c6482e89d6a0a30c643f189d7074221845a7905d14193e567fd83d914ba3e5442f886120a2119497885770fa214cc8ee8686a0a349dc035866d0fa215da7caca5d178e3fec1ec83a116c643945a58f9510ca2b2c3bc876525e222e40068087209e003c89f90dc9f2b297415b8ffb21ca0c041838b4b178e0f641e983a116c6218c2fa8f9520a222e40069211010e003c86e913d20ba00645fa8904a1cb2eec0334ffb856e297417f831f060e0c145e38b630fc21f8c87285d12466265c50289f31362288c2fa85ed009e394c50a827b02f616043f087b710ce499452092ed1ff60d82932c58110e24992919c5d10fe6078402787790bea17c44c789a91dd627fc433923310e24c745045233940227ac50685b51af9439615b8a5d05fe0c7c1838305178e2d8c91981e121ca013a135c1e104d615da919c7e10fe6265c5118e8f24654bb698b89dea46721a4436888b0ed6394a747c581136231749324e8786de3e2a52ecb630fc21fcc97680d725f2265c5118581261e297474389f3063205ec747831f136248cc973930b24cb4c7451e52338ba2159c2b585ed142a3fec579812d027a05042a64ffb87162ec45204e8f81ae0adc17e8e8f0bea17b47ef827b06d249944ae4e8f856e0bf443492e72616394c141888b260e46fc1c582db031e3b440f24e8781ae0adc18e8aad06fe0bf473083611cfa102c13d8253006a3fec1218f95260d29763f092f9261e288c5b1899725da035c15b8a5d060e0c6418d82fd13e626c498c930514823fec2fa8e8f1d0e28f2747c879261621aa52ed30f25f24bb406b8b63056e1f8498989f3063a0bf452e8879261621ac2fa8fdf04ea10342098b578726060252ed2f90fc22d8c98989f3063a0adc4cb8a230b0228f4747880114ba1a745ab89b09d0f1edc4368e530a0213f4983923314763a1c50a4e8f8fc24be451e8b63261e4c4c4f9831d263229044cb8a230b020dac74789b1263b1a744004e8f8fc24be451e930f25da035c3db87c1260a3fec2fa93071d1d4c661ca8bc510e6318c20753138fc24be45118b63132e16040bd92ed01ae4c3c98c80b9147a0adc9898801063e4c6e34e89b0a6331f849858e65142a277c3db886710e2290498bc37125054c564458868a62728f407788010146297434e82df036e26c2987c7e125f22d8c4cb80b9056e0e841e482f3144627cc0bd83190b024c3c16e9311814603ba987c9f306322e72986d05d14814c2e3b6876b1ff53a3e7478a3aa6133f7c1ec8e5310d90aae113822504b60aaa983c77510d94c1615b831f1ed94be697680d725e64be497f868708ca15b49558fdea607111c2a452ff8c52189c01a52f9a5da035c17d81e121ce) (ReplayFast.packedGroup 6 0x13c424186a900ba478467bc847058a0e842a693c5054633dc13353c5910a1ec412d93c1278602d48da8eeb1d994f0e5238b7b147d4f0652a8a5720b64efe3e191eca77b18f451a5047a08e291a9ddca310e9e28ba9dbd0ff024214a49db84a509061b0c1e9805d078615346a981ad23694ee63ec8f7ea76f17c49c353b594aa28e49d9c7c31c054e9e15388850f614e6616293990a5243fc1a8812106ba1b1422093a700b94ec619c8e82a75f0ce416d53a799ee4e9a9d6ca57141a175c5155393a726280a9d5ca230bae28129d4ca511412175c51353a780ee099c76982aca74b294451e8cb51489392e3f38e4aa74738345188619145d4e8652b8a49196a29029cfc815102e292a9ccc2c52732188c68d539d8fda392a9cdca0b0bae28a29ccd0ff06a204841ae8529088201741628ab90d8e069c133821b23694e5e52d8a34a0b728b482d8a54a72b211c420838511114e4e2eb8a20a72306643eb538f8c5234929c6ca4f14a629246518a36a7174e2c3f887ef14094e2e4e087ed13914e263e189cf0fe2282a9c3c5290b514e1639e8daaa7070e3c02e5381897a298a82bd057118d4dfe15c86e90e2631648f1d1b323c54df60b3816106d14dee14083e4a6f3058404b80e2a6ef171470c53759b1a287a9b9c7c30d1a36029b8c6b51795333e29a8ccea6df06dc19882e2a6db1cf430c86910cc54dae0e287530cc94c4e0079312a6d31c0c6c9536785320f142095365854a1aac1135169857245a264bc7db192d4d8e29490ff1c1616ba3f2d2e305c11f862e185291f1a210438b8b6f027e052487f85af1c1615423e1c7e10fca1f0a96dc7610ec63f7a21ac4350922132c21652bd80ba4b5496d4e4d89b24b523efc76f10d91f0e72687df13a64af43e18abb0bea17dc8c153618fae0aec15e8038a6bf1f4c16f53258c3a074c992535d8c3a19fc34386a503c54d6695c8800a6af12f498fc58723a5467e2c3934b016a153426c8af11ffe462e0d982e2a2df15bc2b88465019e3f7a3e1c7e50fc21f7c4e98e4d257a1dec3e181d725dd1f0e3ef87e50fc2274c95e877b22de273472687c3137e462c4e8919f0e064d5a8cfc7e10fca1f7c4e98e4d257a1dec98f8e65138627143e189bf231627443db8e788f871f943f0931f0fbe274c95e877b10ce1f943f0916f07d21f7c4e98e4d257a1dec3f9888b0f86272c3129359107211747f2827b233e1bbc20e90a8a6b318943bd86e904f6117434347c38fbe1f943f089d3257a1dec72687c326af41ac4e347c38fca1f844d18317138a1f943f0916f139a1bcc34e8e4d0f861edc31b8c8d085e4d2c4c4535198fe272a9a6c7031cf14d2e05a9162a63f1f7c3f287e113a64af43bd916f139a39341d08281079626fc9a589a308ba1a1c3e89357263e27129a5c2810fbe1f943f089d3257a1dec9778e4c822b187435286808223044408a5349862e349a977c45d25dd4cae09f812ea63f44f44c480cb203d45be3ef87e50fc2274c72692bd0eca45bc4df88791776219c96f83cb230545be3ef87e50fc2274c95e87651c9a1edc9a49351263e17dc2fa85ed269e271403389c304f645bc4e8934b265639e29a5c5b50fc21f944e392bd0c4a4d6298fd3510fbe1f943f089d3257a1d9498f934b0c52078c140886ca6971f943f08e4d0fbe274c95e876520614cae37886e91f014c7e3f287e1257a1f7c4e9935d26a24d3472687650d56074c98f934b26ae4cac33f531fa6a21f8495e81d303ae1aac9ae934d1c9a013c7ca8c2b0fa24c7a9aed3510fc21f949a489c7257a39343ef89d30d36268c0eb935aa69f17dc9a7535b95762cd42fb85f51fbd46663549198a6b32ea44e553578c52189c48853518fca1f8495e87df13a61d949a893558d521a129a9c87117e94d463f08e4d08ba4af29a6c3e90fbe1f943f089d3257a1d947268307062e4ae44d186ab269a1a0434287d10fa618a499580a70196028416f82dd036604fc9a88b4f10da0d441cf53518bee15940c18106a69b1f843f2831713460fa495c87df13a6393495e81d703a64d343e887d30c4e19ec48880a7019602842bb8165269f17d4027534d8fc21f9418b89a3257a074c0eb86ab07d24ae472687df13a61d9433f8f95265617dc067853320394d2e29980d5184e15c29a4c7e11c9a4af43ef87e513a61d9483552998c3a4a629a3c2c3058220fa9a2c61d0d46481a9a1c165057e0da474f825704854d064d6869d144d47fe2fb85f523fe07849a087d305824cac343534183c20c14994856d12d947fe161800d03c247fa99fc03706094cf6160806ca677160c903533981a20c9c181516f8eda45ba8f0c58323c14cde2c18da8a66b0754182533387b20f6c008533183aa0c0a07cc55101f21522554c6b108ae2aa2997c01108be4bc293cc77924f14cb61ed80cd060545863b29160a657118c01c5329a0ce0c148ff92f325fe4c5c01a506787b6419a993cabb141d2a1630e8a84a64b1a943415323984e15ca990c0d9078e0c12976c465078e0f14976531f984e15ba98cc1d916554c5e2318686a61f0ef41b1530d966a337e06b92fe96c73b847854a5d9576160c27a8f1e8fc709dc3d847e18fc21f7c3f18a5d141e290c22e87df14ba1f8c5078cdf0fc2290c5b188e901ae2cd2964c14303013a3e3798e5496c74c343ef8a5d261e05a43f08a430c4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8427893db16862e5c32293e9071e10fc294940f15d6427ca418071120a23a440a94890d661a843c083590dd12bae294909f10c62bac374509f8a522c0c1ad8bf6871f41a41c6838f069e017426686ec86b30d645fb4eb3861a2f6a642d1b305c12e5e5a18529172e211c1c6838f06a2427c02e4b97990a503c5a18eb321aa520c29484f10742120c21b9495123223a43f48905102a2e5aa4ad48319493216a078b431d664354a4193db09e210bc1e9886110c617b42f89183152a11b40338fe50f06210446386130d123bbc3ee949512161afc642549592321fc4344944ca1ab3acca07852916864f6c278807707aa0f3ca4a848308da4a042a6922d16521802759d40f16864f6c2788ccf15ee4b44581806f118e01c401a8039046e0d4442384831dde15d448c90d511d21fa475986e90c4a1e0c01e80190d7e52648264eb391d201bc0388eef07421cec75950d589e24f6c5a18af7199e01bc038940f16060d444238eef0072120c9688237006e14a42d4842f0d123f943c18613293a1b7c43287dd0d12435431e870303424b5c00c549d999e01bca078071006e00e47f287830c261f7421786e90ebe321664280189d67526c759904ca9371afc3568780a92b0a1454a806e968711145a15489801a41343e19488a8b314bca2e4ecb8a6e3b2c006544582c601b429b85aa96875254a078529292e2d0c006944521fd2d0ea4a84f1281e2d0c2948483086e51747564b4389e24f6ca0794950a522abc008800d118e019c01c8fe50f063f7c5a1913f0fda525c43084832932242c4069459066a0f72a4cc011001a1a247798e02a92f14a4a2285aaa92b13c49ed8529050a2a540378483015e1532a49cc2f13f1524651a8a552833294ca0c8a3ea91f271c1898994a91b0a147cc920ea917110c02e5489972e23a2a43c7ef2865521657b94690b51520e00684fb19f314dc67c53db888a4f6aa40ce190b0a023c2b9547fa5aa357e15e8d5ea79b0adc9e6547d949227445208fcf137151ee3e1940714a951e64ef874513c5320e4e08c83135151de5138a23144a2714a1989aca8eb4b5417054738f861fe2a38d13d149d51be52586f514a151b667b93eaa8d70414179810ca88f295c3f38a40a87f01dc1ee53db89e20e84294940f287e4d8c094835106b6211ca3485a927b60efc1de83c3288e508c7565447a78e17442f5931323061fac42a53db8a5250fc2789363025251a42d48351108e0d6ca07842f0d124f6ca2383e500de108468d54478d120f54a178011288d513677993caa7b70f3c1e9852927b61f5c2108ead0b0a32929edd3c70ba20e8421793db0ba20e842f5904d0f865132a34ce0b083a01c2a33c7c50f860d2c4f25465856e0b7aa02ccf72809513e294944f0b59518e88b8a0ca8c30c7476e4b898f862e22a2fc881166d51762f58011001a3292a2dc5711b523f7c06b845f007151662a68b2323a6515e05780dca8ab02bc037545388da10dc59480d700dd51469b1944fa7be1532a26d3c927f5512e6178a38a89329243a78a40a88f3bbc46788c70df21f7479c5445a7be4f62a21c7dd0c6d510619b82dca87f4d8c0b193df0a524f62a1ecca51d5950ee0068018a8730c5c82754379dde50d646788c70df23ceaa19c1c7159150c615b8c46a85f17c42d4942d8a6a14dc03853dba84a4f6aa15d42b104220744f0542b93d220945254ca39472292c5288ca314a950963e1942514a950a63e18a3f0fce2952a13c1a1043d4f7e04893dea84b1fa4505542388421f5aa10cf5f13ce2094524541f8a6a14dc037541d80e601dca0585670c01506601e8a4ca80b4fac9e0540380b2016c1cf44f189e2503c0079405280613c4a07800f26c60d44090827704fa5062a0dd3e713a61fbc521541988820174a0bc1ad04cd50564028f16a8271f0c3ec93f6a823215452a540389e2503ca01800ea81f05ac0b18b02a81b0a444f8540b878a0bcca04c88710194fe678693f9146d501e3e187eb139d500ea0194058c5a4fa2a01c0730a52004c9b193df27b15006162828127ff08e40cf53fd87aa0f5c00753fba78e21547a053f994921bcc52753f7a5721fe255ec7c3147227f45288abd13a54fd65178b7b14613d067a08a56a78f4e7c9e353f39352332c4f553f19376332c4fe53efa7d64fb6795882113cd4fae42a885327521d149d553e9850a09f437453859376295c51c8a43149627f4528829127094f1e9e38a56a7cf1f9c3f589c8a7874f0c52a53e587b60f6400744f189e2120c03a8529002643fc9ef854ca7c70b049e680b727c306b402e53df827a04aa6b0c6231ac14f763e187f6a7b721549e053d989061532468c8d10d0d4f5e148873d27ab1bd43c44e4b8f86392c50553d38792423a9e8c52f0add4f3e5888846a79b4b549dbc31d05b54e762979399890611b42b74e4b8f861fb451f44f1a7321afc2784cf7a73a392c50744f1a1fe0d44423939907421a249db84f10ba217ac27d896127824f1c67b86ab1c9621529e5c7f727931f649e44cf7a1fe0d4442384f109f625843449399276e17ac9e093c709ea140c2e8835d0a520e8467b83bd1c9e21529e4c7db146d4f1e40a881d14914e9e1fe83fb0f6133de42380770d124e9c02d84830d5233da9e2c333221133ee3ee8cfa89e34e6487f8351276e04841ae85290d1216a425284b309fa) (ReplayFast.packedGroup 6 0x17b4a608acb10c953161ac83e7078617141eb818307a649c42a3848309b211b424394c1190a095413082b903660b741b3834526f23b0275ac5f10eea3ad2a60c5ed27a1321615c8c84a97f4fa411b94b18dd21bb42598780a7af4f5c52954a9a866273a9ebca47136e28fc52693d713f14fee39e8cfea7df166c37385030f014ed66b989d6a73b21dc5d244f18a6a13c28e7c31117b513c600a84b509e10f9e22283e6a1a30aec15e8ca4a13f052c0a682e09f470c7ca324df1857631f25a1c9d70182262a575d2d526dd2a561428864872f21cc1cb48d5864251921f9c2bd07e50f9e1ac8aeb11aa05ac2cd948d07ce2a54281801087cf2bac1ac88d50b3652340b592711d8e170c2a085470b8a2d0c26c85b3085e1a24243847f07ce37c430083e31d5a140c375894d28fd37c62e1816b10c617c431a800d1dde1844a5488c687cf05ac76386bf0d8637c430083e707c65224a304df182d6218443185f121a2427c1ee48d596862bac1ac846d085e120c243847f0a5217142a385c324e210dc9ce8df111aa4ed47d1807500e6059c0b1949b20264fba7d1c3df24e214a41f3828520264fec1a08fa30802473a9dac529276a059c0b1940b9e5e4fbe03693eb857a02829edca35147e184c5cb53b58b860e8434483e727d218443128b971c9e4ed49dcca37145628342bd8e02a76b393c79593b927d6416a46ad3db11aa1b1435693b5050a526c1f18ec70966522419480290b62412418053b59d6a404c9da92f907c54ed69f4948d00de502ca6248d5a92a5094441868911aa0a141f18ec7274e003475b84b30d8e16c414f8325209204247308eeb082a095c37686110fee2e5a9d3d4251216231ca6089049d8f08d4007862d1d8d2356a1283a10d123ad4a658067078a23540c1946b1dd64fbc9da4df1a4e2170c29486bf0d8637c49d38763297e0f9a9d3c3df24e214a480990d1274e100408694b127f7531c1f34df19be21d8c3b093fb078e003ca5bc2b728c14fee9fd93dba0ea4f6a6f8d01327b64fec86893a707f237c29edc16702c601b416180a0a73b0d64575843724e2170c2a3847f090e120c5a1846d085e1a249ce93db079a0f241e594cd0d5a52dc3ba800f296953369c494cb0eea003ca6454cb9d6a404ca64ceef001a242ca61c8c7298300647798d30a7b749c42e1852927b6530c36294c124e21714294901310ca2014a58818307ba0434a63d3e9291a01bc07094c58fa6168c05054c38b8614a4445886529830a141ee94bf82c616c4a5ec6df29773bf4a5ccf2f00d94f6e34483db07b24f6c35694b70eea4f94a5a54b79d6a404ca5aceef001a1e0c00c88c72967184c0d153db87b20f6c9e98d9b0eea1b7c9ed539d86b22bac23f848709062d0c23685b30ebe2a542e285470b8649c475a9013273a21e4868539d8ebe2ad43548e4b0d86427c9ce83dd21b20574082834529633b7c036539da92a1b0c35483a10d124fa4316806f1dbe0c1c9ce54af9482294c5ed89b8a94327745ba89f0a73b1fe44f289b7147e42bc4e7509f87420f6c1ec93e503063bbc006921111724134827808728d6206c4668371062e453c6be4b4395d60d64236939d02d6166c2f5948d1fbe2ca2575c3590a8e150484f8aeb02d62d0ca50860100ee0f8c1f38329166e0fe421b948905b952865a18aeb02d60d6484f85c30a82151c29484d908da17ac2b98fdf294250741ef84371bae0cd4a56d2d505b9528635f8b4386b2170ca1085b3085e2d0c9c6d49527f220b49c64b438d1210bc1d0909f06b2170c57585d1292a1aa45a153fb87c622143f1c2850fc52bae575835909b214a484f854729424b549fd94ab863a37c2a50d0d507c54fee86a83e6a297096c12e82e095d70d6429480771c162bac1ac847f08da14a42a0909f0ade49c42e1842f0d12121c8a586bf0d8a1ab49fd83df174a0f7c13b827d07f20ff413381ad1dbe01ba9fdccf728420e841e293eb2709452e140828500e61a249fd83df2296509434493c10742527c35490d1274e4f0c9fa8401239e3bac70153fba84a09dc1408285078a22143d8914b293d427e1ac85c324e214a42d9842f0d12427c0b5886110c617c4236806708fe452c9fd94a100220034777800f118e1afca54c1a30031528613e827707b20f2c3d8843727f2508436286ad294218bc0c9826706d6529e41994a593ce528e4e889fb148224d44dc54a18fae3bf415d806ea7f717c42f6886310c205aca4a93fb29333bbca1ac011001e0034a1a53fb84ee0f643d89389293d452e30886872745427e2948359213e005420e84f0a13f14a486a835924e2170c2a085470b8a10bc243846d08fe4f4484f93fb22961ab4a4c887710ca13f42d88d49025552661ee818328d652243eb862f1a2e066406e8b22a9130b041618070a2974f44344948907924e24a4c949f0c224e8c3bc86b12295527e9fc9495172e1fdc31b8a5aa93b28ac2bd8a0ca29723448a5549990f21dac868548987ba060c6cd946b29124f4c3bc84fd1a2e13c2a44d4950d121aa4a445495a79228d43ee8a52a913392c77587f7146a291c69a8a52a7f7435470593db801a13c286ac07502c6382c2d8509f86b2170c2e2852900ee01cc14283cb1c1616c409588651a921ab4354888a972f28d452981a314992d0ea1493fa95d70054278c5b1071f05040b1812a86b3)) (q (ReplayFast.packedGroup 6 0x51d23cdcbfd162e4a1483884ad090623343cd86e30a9a02dc05792d500ba505c03648cd962e4a148388483095a153405b80af11994a163619284a77b27944e7896914a93dfea4a8f7f27794a160cd9495162e085c34486a92852537c3b192850ec2394c96d800f118a242c3fc830706220c0c8c154df962e11b4241819b292e153475984b327d61804047c573011e32929f5c62d16ba1ba25fec19b162e537c2a392710d8611fc354942917fa53a4a5e94eb00da04942d8816927d553ae31682350dd953a644294e897fb2214a748763250a1d8400788e9120a245446288c3121624345fe93ed06e20c5c1d4914ea9d31ec4129825b04ba1ba43e982e0a9bf1b0ca6f54e582360494466c8cd00b9538e68f9182a9bf2c5ca6f94e3297a41c2a71cb170d52120c0cd844129ca1532a6fd4e3162e1aa4a6f873b0ec64a143b0800f209e1e0c8269183118e071c9b954df962e1aa40cd9429090611042a694df292d538e0cd8b170d5211b424186890882153415b8eb3267e538ca72873b0dc61b7ca7580af1d5a02dca74805ca9d70adc22084830d1216ac6dd809100da53a6a14949523a606b4775819f037a1fdc51a8d81147d539e4fe89eb13de4fb466654e5a8522dfca6fc5d129bd538e58b848308da066c15b933f0a9a3acc2598601292d2ff63b1931324222ff404354df816e02bc02e901311d224544618bfda7da2ff299fc5730fae035c31680349d6716a484e85ae83372c5c0cd875f24e2151c75986350b361f4c3758255256f095c1704eb3842e23620cdcb170ebe085c0cd887910cd2dfe2d594971b760244466d01300d9066e241933f0d862c5c354875f292a23343e986e90336153404988cb122a23144858eb31221233658b933f090611b4a6087d70c5a52542a691d3015e3bac466891912164adc5bf54d7a7be0b8299fc2b7042e2c5c46c848308da53043eb862d0a9a474c0578f25267d2c5e2948b16a8a31f5418282fd064243c29e0c2ff05fa00d40ed8fde962f2c5c2e1944309064e369b190a5213b05949ef4ec7a92a1fe258bd3c1292a427410b842f0d12120c243846d0d521b0ca148ec7271a1104a6b94510ff2474c05a8307162e3b7c08482bb00693b1e217844129be538ca728ec724d2474aa71d4e3063a4f0aa72c42f29ca3b1c76f8ead1e4a0c0c0c682df0a8e02dc7a19362a9cb17ac2f785731b7e3f7c8368ca4a9c750a4a70d4952511537ea4a842f1e81537682485aea71b535ca149495271a5142a6dc9e7076a27429e0d09d27821aa4361848709065254217868929ba510c2a38f412732536c1999151821a3b7c8a88108a9b75144a4a94daa9bb110421786891d8e4b5418e94430a8e0b72a6dceeb1efd535ea4a8f40a9a34f8ca67c0af0069526e4ee83a913e14f0684e86a90d864f04a4a946b2856526ca2153c18d5211042368483213a10bc34493d11c964f0476393c3288649a4a6254c993ce0ea44fd54c59dd64f2aa5fc74f1aad4f0e4f289f907524f0aa5ac9e1075227d2a28c9e5139e0ed49e1509d8a5242742e18cdaa13b120c23f909d0d86085c217868928a221e446c94990eda52be14e87b0a93317c42f9949529315176006812aa8a31aa4a2e85f3292a51aca109451293716cc5f2545da92a51aca2185b328b951ae52989b913a20c44a57545da92a50845f254438b52525ca1bc0751c15427610b86a911b217cc2f88d9b0f5318bc0ce800f03321db443387a9050d3b1ea4a948905820b0c037806d286d38d61d189f097cb52844188ba91c69194e42983e787ce1d1439f8a3a87cf28f43a78a44842f10dc10b4359866a0b7210bc2170ca642741ac84d9042e1afc1f3842f0d1211b429485c324e211fc35682371d8e52fc3e9862d17ca168c8d9836697cb1bac142949b0a062f940384ec787aa0f5c75a8ec7296950663099442a13b085ca0c86538c8a194c84e541986b2136410b83e70a52151c93886ad057232140d68cd4a80b09f413b8266842f10dc10b538d9f061fe25cbca35148e18545cb47e3846e1bb210bc44506b253142e184d90fc61b0c44192710a8e120c1f383a10d1211b424386b1280a0f041de8381053e50649c68237297e099c3e9821706ce10549bc810918c550661de94cea80b49c4a6b94290b8652542e2852907a20f3ca2e818328d63baca0287f7283228d2a02ceeb14aa27f450791e513414e369e394048fc71114a6283e729a20ef4a3d835924e20f041df87e30b8616cc21786c729b24e3475b8ec72991536655d8b350bd63f7aa68c44529a143560b590d4a9a30d641f394c50b66120c2e187e329a214a421786c7271a189417783e50fae0b1c162806ca71b4f1c9c654d7857246cc6428255035a0d9c093812900de0f92a68c529057e5344a6ac6450fad534615f83cf085e1a2423686c729a250943eb86110c4a527a3f1c4450fc5534e5bd93aa8fc70d64a6292710a8e120c1f384d90d1211b435494290fc60ef41c082b9190a533c9e28255035a3bac1b381291c07231c701890aa99f49c41c082b9190a4f1412a83670b3a24042ba47e386b21364354847f298a170c2a3848307ce1a2444287e3299d5346a2e83e502ce05ac2ba545d87a24f442f5800f28b9533ea1492710a520ae48d982dd190a09540d68367024e04a42ce83e5118e242ca2d90ef1c05532e63f8a52a98f) (q (ReplayFast.packedGroup 6 0x29044dc8a0d13f61fb4a9685472a5e24b44e8552d8a52502c2a68f2f015e241223fc46d090653043628529085e1a24a96847f0a8e54bc9c594b3147a28bc4f995378e0654d63ee8da4a96752cca99c9b513ee24b44e654b3a96654c64d789f1126a271aa97c2b7064651943eb81931db954b634489dd13be42fca0c447f8d8a11fc23684830a52502c2a68eb51e5e02bca6788c500de01b448a88cb16ee54ae49a9182aa531ae40344ff19fe226b2a93c7d50b5e41c46e95525925a273aa91ca2914aa2e345054c7586d631d2a90cb7513f1547e0668fdea7872c149e15347a68e1f5aa8ec7451aad546e420884716222222a8bc821185e406c42854b590aa545ca5a5519809e3f7c18155178e9e544258dd2d5163554262e88d799af254244f052498fb2293c52094db249154565288a55148626ec52c89d2aa27025c01a5025a04a27a2a88c9df075227caa86c1692a19543e9cd8a54aa1b05842d6550ba89a2142a84ccf113c5541e99e87d6a9cf29543ec8a56a76b539c6ab89e7276a276aa82c9e5158a273a47ac4b311e90a56118829504cd540e797806eaa0300d401b8024a9ff276c2eb89d6a037406c4fb54fd856e0c7c16d54fb827e374aa7bcad713312f864f98be1136153ce08d805ca9df003408f94cda99a0172034c44500d13aa609f8ea8a98b1f645ed4c8393ae27044f583a31905387e0a48e1e9f6b3ed44b35461881a104419e8e60a81b382c94285f110d54fbe6e987d6a7b727944db8a3f13f224d44e7520593ee0e8c4e651e7a81a26ba763c2b1139d25b6035896d18f92c5e7ff884680d32c5c0344eb79dd64d625cbc3451db901a6294806883370cc416f40a98dce09fc3764069972e066c3448eb70d62120c76393db285252448f3807500e617bc0b481650f02481475680a90fa601a4a6240a9a85252449f7854d01525312902c4410c5a404c9f7805d28525244a77854ca3cf066c5cb8eb70d62120c76393db085e1a248f38f350c0212cc37386110fa618b475692050a8e3aca902d429292248142e8854d0b3a4f2c050905b1dd64e5c06481a328c1479e0cd8b971d6e1ac476393db292250a4441949523cd5136a26874528c32734a29c96913c551364ef89691391479e35885eb20ae120c2368441042e1a248f3854d0b8a49c42cd859d046253ac376806f28a61f4c05080cb28c1479e2f5944d29e6479aa7ac1a7043d415e0069056a8c351843fc54f3815e06cc82b806f057653ca82bceef0f06003c82b9312a9e708c4a7a806ea3cf513402e80b3029202b40a191e6a89b18b404751e7a3ce01bca2682c1245a15caa26d33f2899479e00791e6a89b01bc9f5827908224fda9edcb971d6e1ac40cd846d1d8e17cc23f8eb5292a10bc34493db29ee1f4ca269271299a4e9aa26c689085e066c5cb8eb70d62120c763846d08fe3ad4a6093db29ee1f4c2208e4b0be61534a79809300ba5334007944ca9ef2e5c75b86b10d12120c763846d08fe3ad4a608e4b0be653dc9388d1b0b3618b4a7c800d289953e63bb8f98a9ef1a245cb8eb70d62120c236847f1d6a530476385f30882392ca4a854d29e601743fb8eeb25023bcc3168b5d034e003ca7ac1cf033d4e9e00693a6a9e7392ca77c0b329894e9e7778783001e231c00c870324e93b1e0cd8b971d6e1ac476394912852110423684830d122dfc2a392711b5253bc15d82bd274d48164f38a4f141a29045158a5710424812a77c1b31f4653baa78c1a7033d2dfe2d484b30a9a525c5bf949f80e61e02763c19b172e11fc2368483042e530476385c5293e49c2a77d49503660b7ca3a833727ed53b641b8831103642faa66c77704621ba2a4fceb510da1ddca4f862d0dbe16c4a2e94bd824a01b2a4fc86d0eee527a99ec2c32679527e3eb94bb056e5332763cb970b52120c220854d292e52f45bf4eb7972e066c10b86c7090611b4763949f1d6e1f7aa4fc6c70c4a505c77e93a69d6f189475b91710be621747f286e904f601aa763c6251d6e15bc59a85ef1fbe48a43748687046225425cbc529172d380e43692850b512e5e0cd9421292a10bc3448e031d8e120c7a08b9708da1f0c35893a307ce527c42885d127a153a60d982daa9c31a249e554df938e00f44e65499807a27daa30c3071eea4ae414c84129eff0f9c4284ec7885e1a2423684830d6253049d18e4b293d380e0cd842f090611b47018689172e1b1ca0b8f7f0f8615cc65280d701963b1a7bfcb970f863dfc9d3541785762ae2a05d44326c642742a6528589fa382a7bfd4e11dbd3b1e7c18ec69c07066c23684830d8e10bc34494c11c0617145cb87c3293e18443eb8f7f0ef61de4a4c8e0b0b62374c04e82bb00d93dfe5cb87c3293e18443eb88d1057a31f2701d44326c615342f993de97fb28e43ed8a548337066c58bc5c3108e23362208ffe8f3727541d789bc833714a4a4a8b17042e10bc344819b17fa1e6c26c854724e21b0c15192d5119a380c3cc8411189e0564a054e03a5aa5394809806d057a0284a3f9461278a03540d082551dd61ba43088f7e919b136496a86a924e20a8c3618b17042e23343cc8411081a0ccc63148cd89b24b54a1492710a8e1a2480988cd0966166c2d192850dd21f4c9cc9461278a3bac07080a11c054a1696a823104aa00343c182e3121623141838bda919b3e643758f63129a) (ReplayFast.packedGroup 6 0x4e6c7bf55f7a49228fc35a8a4d0e8a5784a8252498d7a49243ec95e528521a2451595f72bf3164453a55f7933e1604adf52498d7a49227d3c1b70c3e3e9c32e5249a4925794a1486890fee1fe418395e72bd157d60648034abd315e453a8eeaaa930adc32e82df0c42188caa452498d6a578492495e528521a2435e95e8abe7194438c91aeabe302c417155e98fee1fe42bc8f8314eb14a453a54b19e6257a40ed94b0abdf15dc23b8570abdb0c3c17555eb8c3e366a857c3b5062242baaecc529016e5762af4c1951e61579e15b852f1b36188431186472a924d7aaf2c64f00d1578e42a88511e761d1473955e19852190c6c355df87ce2ba2aeec38104b20d82861ca4d21862952aedc5b318fd4c3e15f930eaaeb55d452a55b9a4e22c0aa41d48315ed50beadc942eaba317c48de4c298d6a30a42e19394ab9b0f441e7800eab97170c42355ada7362142a1cc127001d356e1638d5a9d8b2f7c0dc8ada9ab314d46ac4c2998520ae42948bf69ab312d421686e70a0211fa614c6b528521a246148a5529ce0ae46ac86210c46191c47487f9060e02bc16f4d59a852295403486890cba06dca8a8d5920b61fda614d3c70d6a50a476295cb05720f9cae886470c4618843e895ad18520c1c5f691b500b656c4038806d00de245435e9438ab5b1f64ad989049d8b1ad49e394292b9601a432e81b103720ae435a8ec52b9a14dcad655cdab62242c93895ccabaf16cc4164ec587ce4f1ca148ec52bad57669388550ab630ae409495b115ed575e29481b103720ae4ae495d70fb249c42a889050b5616a42548dbaabaf06dc0d882b92b922a840dc92710b5616a4090812700ba12a446288cb00de00641218a5906c224441689518abab115421655d3a99e153aae8d25f1d8a5722ae7c5352b9b16ac2d4812109520172ae5c5d11efd572609495bd15ed2a865508070ab8f06f456455c586664af2826c00d209946ae15f91aa9c671d8c71955c3a7d23a12ae0c4b30ec21b9aabec3bf2af956fe3fb88010fb226e418d899eab670ae4294801302522bdc05795b10b8206e4642530ba61656caaded0f924e156ee13d8302ab7312bc03855b7895e0042adac5d7121956cead48576ab6316c426791b32b5f2bcc1b3827d048556b692f87d70cba14d40d8890aab570c5c5ed55a98c42188c01a55a7a72628e2ad2c5350022049c2d8550daa1a28e27a5cf4b2049568e4f089e913be275464c89bca1a7434c02e55a19352281450389c1038e38c2a90d52113c9567e3e18a3f0fde273aacec1b305bd55e664282b904aa55e2acdc6190ccd53c60e794f0ab331be44f85597807200d42ba559585460e0c1335593a836290c4dd8a4b2866274aac8c9b5147a27340e393a4ab1f293c3ee8a32ab1b0e0c1b2558b857243e2ac4c411100a102aac3c9db16ea27baabdd57b14a556165298a47175228d2ac1c23724e12c6e0d98b1aab0333dc7bf557f86c209cc206557d853a1042a6bd14929ad3dae7b58a52aaf7223451a4e359c6a2772a5ad4b510a155e68d98360aaef2154ab58cf11e7555d64e783af13f155ce4f88c01138d55c60ea828694d329a4ab7c30d0622269aab6c1e32aad01a621b80688f6313d428187b0aad727d460089caaad314d483888f501520042ab3c8751c450d7e1af86ec95cb21d45724ddb8fa616946ed4e6f858a39ba10bc2c5042d55960e78286aac726c43a789b2aac33754523555f84665572a57c76d10f252baaaec44100b9556e2d485ab099a048402e555993960ebc4fa555789fe140c3435555858a18a49ff81dd001d54ee1c68846a9ab08cc0cf524d949e1cfc52b4f3ba49a2732739c9f3075e272210bc23f06d101a6034821705723cec26c854724e246cc7398c849e77120c03485292a7653545ef82b9085e1a242a680af2aaa1a9c3eb8ab90032189446389050e061f7479d55558a52153403482172aa94fd64e389f1075e4fd2aaac0b729aa0ae422091b300ba0d843eb8233046e18baa9dc4832a75554e15c837f278955464f886f913e9553e2238c84aa7701a45ef8529042e1a242a680b7015e5354a4a82b9085e11048d9805d06c22bcc1198237045e049c48280712869535615c94d4987f28d44d78c3f13e154a652389f5199626ca9ffd3ff001d11fe37380a90f0101a6034847f0b86210440188471ffe13342948eb321495436a4d93f49fe33fc44ed447f80d21ab423f4f33aa1a037223fc0690d7e11fa756c0771e652bd61588af496ff14a4759854c88ff3ab422080690d8a54a423f833525aa3b7c5bf854724e20b8c0d694b380de01c4036905696ff120c294854d16fe54fa756c47f00d254a43628483110e2eac7e6954d0a5210bc344953b1d5a52caaa6ca41146e293c4dc89d10e8a347aa59cfcd2a76506c9d593a929663cd601e89dc9d5b17449cc4b7f8882120c294854d016e0174057846d08fe2dfc7568f2f011d3ab67568f352025552e0f082fcaa93533c8dd5547938e0ed49fa55458e8a19a2aa1c745182d5506a3e8a56aa7f14a475993631c1654f603a93deaa7754ec52b89fb13a24fb4600553ba8363cac7288fcc95eb0c3c57a553993ea272c51d893513653f364f48a431f9a26eaa96c5d11e9911fe034952d0d5a11faa96c06910de391223fc06909064e74a94821700d21afc294848308da1b14a60847f13ce)))) (q (q (ReplayFast.packedGroup 6 0x293c4fd951d13cd58e60a1814505b9399e73390d0ac63282401e8a0c83e358c458281f1145a14a4b1881f31472290c5fe8a552c7258ecb1ecd01134158ee2c891d2ac7307cc0f8942914aa1a2493893cb145a29542c0905b13424d2c05a83332c6f48fc03456358e2656b2b19c8450f42211a96bc233035a4b5aa6ac2c529a958c60f981f114722954a1486c327e158be1628366a01f05ac807562d84fa0d8ab15c22f06c147ce2e18ba123e621045a68e07027e4d8c45748b9802222e2b14cc590ec63e62a80c3310366087a6dfc325164a36fca804b2585822c92b13c337133957fe1b995fe83e31b0c0f85625856e0bf2b11c5bd0e1233f2b10c73b1aad4f0e38a93c2ac2358442d8561f8a521522b0ec38703660ae416d43738e160dcc744561b80e212e22a5c54b2c2715e49e555c18c5a5704b09800ea1cb005c31590e4ac271d8c9f547ff8c5612d421687ff1d39580e0d3823504cd57c631584b5127157264ef8b7513e556b62568960a36f0b1cae491b700194f4631584b52b8238ccad251e38572478c02e53c3870e0a8411b939b8366099a67dcfff108907c69cd8cfb0e522b6c38887a103e246549e1539b83e2294ca14939b2c0a33ee0f88a3f27a2291c3a7881d19f601a4a1485c3215256b29e8ccfb160a07c4a148cfb27a227e4b0b81f119f601a4b018fff162e210c56d8799046e404c5639612a7a301a4a8785c3215133ee0f8942914a633ec9cdc68927a2291c51f88152be24e6a9e8ca3f148e1d3c87644c3996a130c5bd52dbabde036496d93d09dcf18b41628ee69d4f0b1cae44cfb83e2294c0f98069146a28fc4db94292c0e57e467d89e52c3650a45298c2f13f24b5440a885512d20e844e782b7063a3e1c75382dd0302056c9f1807303ca0c0ab0dc5290ba2543c2c1960f0a9e02bcb0ccf2f2b2d33eeb0388152c120e8442a96072c1233ec39d87610ec6347c82683d1139d585e61789e4ac2b0f441e7904cac27356c485561192c204a4485455796ea27920f8c1f12c0a07c4b0385570b862c5a968d27125a1155e2ab81f300d250a434495f91e124f2ab07c62b096a5752b06c711162d155e0f885572c0b1c5462c93d9a4e214a4aec80b727b1155eb0289b10fb650a42ab5605a85207cc0f896070d1201a4b0287db0a5257e43fb87f90af257a41838f830a9e3b7c15b93e31e523292b05c581129558163ed960b2c0a26b2b05c7db2bf2332c3fb89ef0b022632b04c2b9236657f2b03c713095a145c22085c109bd581668095f9130d56d603e807f07dd33ee2e891b3057258146678af725a242a480995b519f5581693882372c0a1baa827c00d209d138e2718662ac0b168c1b356038e2212b428b85c709bd580628b84dea70757f44539382abff0dd41db48bd917a143aafec36306c2048483155fb8e160ddc7445529863a0adc22c845525f236fc9e049418c5625029e8c52f27a215c422c845501ae4facacb53bb902a176c2ee8a9b112616fc1bc8830a10707143ad8d80a0c708dc02e4cfb846e404c5638918987f00c4017866689df12b426f428d851a13ba0f8c1f3285230fc0f88a3113661a24a9487f9060e0c4418d89cb13320adcafc95fb2211225e12a8896987f07cca1493c90fb62c142e18bf5277627c43d08bdf1aae27720f8c1f3285207c44d88a2f0aaf1a2466587f913e60c4418d89c92bfa265a0f8c81d03e650a4344874f187e07c44288557160a269c3fc8319130e1fdc2bc85290b86474a2abc5d1279615e46e684490aae4f444d441f18e9e20743fc831706220c6c0f88b05137e263442885d10fee15e483189eb0bae27ba0f8cd7f2796174418d8cb51b9a07c42ab8cfb141a420ca3e4c3f83e650a434495ff160a30faaffc1f3135e1a2451b891d062e0c4418d89f1138e2654afec2b7278a57e4afdd2d509b601a2afbc3a115d157c63a78dcd10a211242e8858327a1578606b84550071577eaf487f6aa2b4be417f52bb80b64bd27c6d2bb280653f2614c3170632261a57ec3a12bbd07ce0f995e518521af47c681f32a2a57844e98a43149618645828a510e7a50a43448afd137530a630f87171852579e924865cab4702bc4575249abce568a7c6d5e503e6492438b861f0cba1ad47c683952b4706e456d90689f1b1c5c7c6826115b6568aaf3c2610e2e187c0d88fff095a484a924d24903e65454af0c2b7063a0e5416d865103722b6c423551583e65794a8a86b503e63e347ff85c72b47222442052498d6a0f9caf092492a093e364448f8ca4931ad4af081f32bca4924a8acb6f0e5a5762a84c3072be23e0a924c3e728525424423839524915426a1485c715b63ffc0dc8f8d0cba22243e887d30c42188ca3a82db0f26101c0488267048e01dc25c95090b614a264f18ac51399492669095a298470ea45bd41f38d7a545492495e10d6a539c52a942903e61a24944861f056e5794af99549037206c490984ad2bb201720f9c9bb14ae29445218689149651bc39e8cff13fa0c74af38a0f0e7a38c49ea81f31845545635e92490d6a539ca8a5249abca57dcafd9249056e0c7c7d354b18b6205047fa5249abee57ec30f92490d6a50a4af089e5056e28fc526874527da214c6ab83a113f20c74af994b105f957ee35e86b52492294cafb95e127da50a44db8a4d148e1bd451f87450d1233fc4fc831d2bce) (ReplayFast.packedGroup 6 0x1a243d080690f4e17cc70995c12c0e35fc75587ff29f201bc2cd95a28f4f07c414a8a471b120a544fc8a470f4207c403487a70ebe279451f967b24e213c4809890b0d8626dc75a892d139e0f6c1ec904cacf755a42778b0329ca4f7c45754c7857e4b7214ac1f1052a21e48f99495298e1f0c34493cb0ff23bd4b3cc3072c954b761e992dd24ad59de1318c84aceb003c00888c68f530ae40f888610be617c43d080690f4e14a43eb87a908560044ade84df1d5646cc1178adcab7b1674ade5673915e3b7416f81ad24e159c64f88a211406271c4c08994accb27ec51589d1141a26044cf4295acca47cc14a566fa8ba004466e566dab6e12e2b35c3d910cd591eb238a0caccf0f6c777429583e25994a639495052a1f0c34493cb0ff2599c77a830700d2136c05a923f0e6d531e29485ed11b259a42c194c6acd317b40b395eeaccb07c4b3285ed10e21e8403496678f861a249e595f91de959960f8852910e252543d080690f861a249e587f90af257a453a94c10a9e57bc95c845908aa23649f294ceacc70cf4209564987aa3b9c0375497a92e581629485ab27be154275ac52900d23ad425984770b6202442a755d98ebe2192ab4c62b096a55a26f2c7d1025237946ad52db9bb6236214ad605052935fe02b95d8852b01a40f882950ebe1f0c3448d7f10f234fc8f1d5e927953aae9ec805c9aff07c414a94950a5201a4afc87c30d124f2c9fb85791dea17b496d4d3f8bda219254cc3cd0be621aa4a0c53512810a56438920a83e7032c01a41f195320a54344942903e607c43638a2d1afe3aac51c8bfd14aa478c69f89a0aa031d246c082690f114de611b965d158e23a2755cd7f052a07cc51c8a430c26295454c81f10d8e1a241ca83310b86211c3788eab1b2535fe0f88a990fef22246bd4295953207cc0f894290b860a545178d7b0fee22241ca88471c8e28c42e185291afe2dec2e8937927250a5654c81f3052a170c0f894290fb628fc3fb8d7b11120e544238e47148e170c2948d7f16f61744a879379874216a48548a71237e510a6bdc5c30a522114420838b1ffe136c2688b3f9d6622ba3fbc5c3232622241ca9378852b07cca1486891af628d43fb942903e635ec5178a3503e21b1c54c82951462592459f803f2a024d5ab24d3931afd0a566bd81f3285228d434482950fef3c243fb4295953207cc0f886c7052a5922b30cab10b9223b4422565f8a5e16acaf780972291597611b8d5aacb7171c7c88842acb316a424c8cb6acaf2084428564f825201c259fc1f12c9e07cc59f8a992cae0994723805d09b6170c29492178b22152259fca99242e593cb2b8ab1029214a459f565783e2222490b884115315956130825d043d593e90b8a9903e2222442255059562211a90bc5c3153135ee54c81f303e21b1c3449217147e29343a2964f072a0cc42e188471af62fb4a7e95049af71bc46bd564f83e607c43639217147e29343a28a9928521a244fc96492c9e0e2c6ab89e4ac9f293452386f3147e35eca7e957516f535ee51f86131af55926444920aa42f2a640f981f10d8e50a43449649072a593c8f185c3108e391cb2a8331242e2fb416d82bd2a4e0aeca3490a8a42f1bc49d18689242d478e9d18395066200fca80884723c6594e05a82e2a6af15549ab550186620e542e38adb03660a7ca8093cd05b60aec0f5828104f6103441c8266ac9f2a64b2483950b864de64238ab10e3e4f62755c1a105b61f541ca82db05c60aec75551e38de2485a755c395108e1c74558871f1cfe02ac75984b50f2539fe0908eab23c50a561988395007e0a54423964f15620adc058817f029e043473f858b26f10a5690583950b8e2b6c41c81b3053e540414a93cd2c0607aab24ca9903e250a434496491112594cb2acef50fed594e2e18841108a3ffc26d95f8aca312942548466ac9f211ca2080b11561592654c81f10a5e222490585c30b0642a42a68845071654fab1ec519091d482e9059192ac6f24e49684a99953228b40f881f31472290ca4894952c7a2a640f981f129221b1ca148689066e58dc82d93caac6f14bc9a5963b016a58da680d23f24e12a660f881f3292234045198a2f146e1d1440a8a992726343254cc52f03e6340454c81f1292250a434493cb1c9a3c22680c1f103e65244a1486891a0259249e5964d007a58c42bd8a2aac9b288c2bd8a04ac9714a4b1d80b52bf258deb1b9270ac93289c50496478af64f2a680c1f1153207cca48949528523402b20ca2b0b02267aa26ca230b02265a680c52f0d1259046808e4d289a591ab21d61d24e1513601e96449c9b162c9a58e4d086e4342680ca3d243a289c680852f10a2554c72682b72899590634496412c865924b22ca232c8a265ab24c689007a591e515899f2c8b16049e55643947a289c680cd01133559062e8852f0b16399c726503f807a289a726d34b2c7639349e24b93847e067a54cc1f103e65244a4a86c728521a245c98a33145e28dc4f88745102a34349c9858327961fe454c8f09060e40fc4e34b938d12590451e8a4113e6288c9e587f917262a642c0857b060e27244cb903f14095906b218a2b13f61a249e587f9153215e42c0857b060e2744b20899eac8700f44fb8a27007a1a249e587f91a022a642bc857b060e266c4e69641ac6240fe05a803f207d58fe316819eaa3b)) (q (ReplayFast.packedGroup 6 0x1af49ac4d97836e3e8a4c0cadb0e5a17242e3839720a2584c432966f055a20f425789812912365aa21c5c32c094d66294829529764d6466e86df292d4d6624481f10d12510c3ed85c3292e58ecb2290511e124d62a21c295297612243e181f10d121b7ca2196112bbd591e502873d141159164398864ac2316acaf796112092597cb1bce47108d50fe03a943eac270f644365611acd23992257c075002a12bc09585b0abb304fc02e4f6790e63d9aa5dc529297554963449472a977549424486df0b5212b436a8b168dbf170c244448ba9761b7c2455597abde565c06a8fdeab2f583c01a95ee9ee721cc7b95525a84e1222a77c1b329f9509e29485c30b56525c66785a9023612b455894e4a5af500c25c50d18a0213f4216807099bb01d4039877c891716c4a7594bc8913122414a90d12a4a1df403992d72842122caf287c303e21a24b0285c119ba53bc25c8621284e28ac506857b2bf256faa13c7d9284d549696b8489091601d427e94efabca1f0c34485290b624f7c2a785790b2256fa868c48b091207c43bb87750c3e579429494ad21a252ec77750d18916579430f90d10d121f6427754ad8a5252b438d900b29c3095456354c3a4e252c60dc900aa1a314a4b07858321a2341aa56c4b5199e52c487247a98a521ea493895b9115e16a42568dba8f5306d4805448989161f0c14a81f10d1248d43d489d1149e29042448a490d7a50cc4dc44898916579430f89450912581296bc6bd09151e9e30f87a6a11f4faca77806e9f4f0cc47d347a983e20a5484787a9091614a43ec81f12bca1a2496b84ee9bd318646f454278b66509c93844ef8f86577a244c529128a298c581848908ee13ba4a2c5c524e23fd480582550dd113be08d8ff5128a13bca7252d79cca4b5caf747a983e221940f8848b2bca01d4b0292710b8a16cc14a888b00ee1ea44365427905a1bc49e9c1b90cb94b7625989388f531f641ff83f90f52508441686f1037226023d4cff50f5148d69e9886c9303402c32e898104cd1fe691a886889174b74515848b292a1f0c0f886890a52509ca5694c127961fe42c0857b133e393450654c190d20a14b3354ad8a5228ac3e191e12c8d509e96e8a2b09161f0c0f886891a7e591a3fcc7c30d121fe4b3c93f6a5bb07c414a848b10d2219491a8285292a1a2429494271df64b740b185b10daa01a48f154278a521dd427e942127f2575c2d45235850a14bcb3495ef159648d47ef53ef93ba0dc44f853b995aa095c1cf52dba94220b441890bf0e060dc44fb5123801a003c89188c6a3a30cc40d482e29deb0cc4a564c418e063102577c4ad15dd152e3be886c89170a5424594210a5247440f8854b149e290451b8a490e7a596451587c30d12591c66ec5c10b8a14a42c18cdc8a970a54245872f00d214a48e894950f861a2477a877d00e64b6c58193df0a954b6e9fc94212bad3376af794c12092115466e4ef5852a222c0f88ef5079a21b28f1c7c323c53bd614a848b27f2525ca108669a92a575a245d1d1052a1b1c3e181f10d12222c33493b903e20a5436391d111161a2496d848a963f0a7c205448b8cd214a43e1868910da1ddc96e8ef5199e2c0c58f8467024a046c7c284ad0daa1b8c036805d00d2069c14f82670806122c1079613091d122eb2a848b0a913bd6436877725ba49c42e0829f0a324f442bc8ef5067a00fc0be810d0816151c1328257091e2b1c23353d18f86538296ec7c30022003400794c2a5b7222c1e583cd07fe0ff4008800d0f06013c00788c700660064309942726d119a629486890b0657bc9cc94c12c1e112423d92d71cca1cec3bb8fdf019e03540b095970b6256e411a81a70daa0a7c13384032caa06f43e186692c894b5e1e596691fbd474614a92d70e5e01a403a86c703e21a24294888b25b6474443684fd0b5216c42e293eea3a301d444585290f86217c9e983fd080247849e5857923a23bd296dc52900ee01d468b92db10da13f486052db9a2e14a41ff83f91b120e3c93885b12b6e18bc0ce819304cd4b5e14a84b303e21dd403a8529155e16c42e28dd327be222c43683fd07f20b7214ac6b5052949a651f959f2a4947ce1eb8ea700d947b63928731024256e209dc159027651728cbc4cf0b6144463e1868923d938fe15b92689b132c0c457816327bd260631182468f53187c9f487a78dd2253432e429583e21e9c14a88711c7e2b6c3949196852b1e9c14a81f11b12384c3d488791c451ea614a81f10f4e3624709911107aa17b450585f30be20ae43d492dd130201a426d8737236658aa888d1110f42388a888c23d0eda0f5471992db0dd536260f88d8911b1260614a8a47145227e44e78a53146a444445795e92bf2028c361899d1e2226026c4c29503e21e9c1ea83d7209a3624ae84eb5896658da6c4c1f1052a1e9c5298a3507aa0f5c82687a10a523624523911115ee2c0c2d4942f02420d4425292d700b9362625993d12c211e9e0f887a7125b21c48f947a7852a07c43d38879125a23647098a978eda219a496c2950f4e07c41e683cb209a21e4ae847ff952e273a3d3c29503e21e9cacf8e4b0bda23641ed83d9209a14bc8f047a7852a279452989f906e228d4446829513ca07c4523875f0f4e5764433829503e2384c4fc8a3f07b2273c49686c3136d1e9e0f88295148e14a451f8a350c26) (q (ReplayFast.packedGroup 6 0x9b4af28a4120a228f435d89b10b5a14a44ef8aa713923ccc61689f29e6721dc19a88691b12170493881b91e652a9e35d83230c8e366a3d3c26d1482414424485ad13be28f451787dd0e06163c9ce94bc8b5b16b4244826d2bca288c35d90511482290c4ef881b0f4e0f9c6b98aa7140a27248d08323056e191c2e092f524e11e9e2d695e51afe41443d345ad84da290451787dd20a228f438184890a52277c40d85ad0b1e1cbc03495d70a9152f66d289f2a95b4e2cad054a7a3d6281aa4fc8650eea5302a4bc5070f0d50ee00688c6a8670a040f55419949e1d1452b541594661d1451c538580ea527a918c4dd0e7109b624486b904d9449631185fc8f4f57947fa87a684db1224362826c9f3701b4038806f2cdd3cce6f392d50a860b8a278d5a3057a02bcace927084db09b4294848920a2163c7999231271613c439780691afe57e42a4854f008216cc2e080af273a3e6c1b59125251250544348865287e3bea892c4af0a32123c55984230fae16c41c78dd319ba21b27cdd3f92842529a278c5290d123cbc278842f00d2110421b86f10e7209941318d5f120a506446344f18a523cbc2c795f90a92153c02085c1015e4a24278894110da112439d91251f364aeea9889dca51300e4038963c9e671224828826d0d1216b494483351e654a269c2950d07ce553401e92889e67122429490510b1e16b439780690a9e02bc2a485c12bf201046bf93a304da506c344880d110e4b5478b94b3095e146424784492b22198c6acc3e70e7a292a2d6d0510a5216b40348441086e1ce413282631abe3cbca5945ada0a212242c795f90a52153c057854924e23cbca59862b1e5213c425a8d5905960b342d8825f101a3984205888684db14a42448323056e09b4af286bb1afe191c95d927100ba4684ad185491006164c2d6839f05b606c48dd803509523cca2d6c529056e0c8c95d92710a92164cad191a11afe0174a1981b10cba13442d65433856e0c8c8dd943b01b9191e32386432a9109b615b8489064614a4828949724621f5ca19872f1a2e01a46bf94a90c5e06640c98b2304da51941ed80b501b952a615b87d7095e10ac9998f7316ed525e15b83230a5250cc39780690b1e4b04afc85490a9e2eac76f85c1110e4f8c8dd943b01ba54a4961543b856e01cc1e381e504d950ce29486c515a5509e49a89d0a7af003ca1d53c1aa72278296bd5c716451e9e30f865d1ab206e40d8921309661e9ca0f8db500dd1e9e3c087a6a4631224362852f09121624af7856f1cce3dcc22c845520521f5c43b8805241618b496b9414a417533c76e4f359e6a27a28f4ccff13f5454600696749e6b3cd44f1508fa7264322828c6bf0911399605a833b0b26454257ac3b515e9390e15b92f927812b4e1918f2f056e54bc3eb91bb0c56533a2d6cfad279a17042d68f330256058c5bb4669856e32d45bd81bd074209b2319c01501b5122e29485c31c85122624586bd052a12245268633148e19a452986f513ca209424595e5147e1a245698cdd1cca14bcaf794bb1ee716a491885b09ccb26dc5268a4714a61bd451f873d1c9658142e0927119fe27e40dc93cd29512b4e24489b7052a29343198a470cd228fc0f8868927ae2b4c73283c9139e567ca194ad3948e28fc5268e4b246a52a24c0c99d0f530304af6466989161af424582950c6657948f48489136e14a414a848b03e20e5c4fc863313ca5794934905113025812319c48b2bca187c31987172bcd18ce2948489091657940f88ad3199e2abc2d585a9095a18cc3bb904d024a046c334463383e22b4c2d484ad0b562abc66786330912122c30f908f1fea046c3d4904c95a7122caf294c28f530f2c4364669921601740d7900a8c6707c4244848b2bca18cc3ba8777209a187c3d494ad2a0e4f6a319c48b2bca1ea4244829503e248d49ed448b891228fc14a863315a6122c7b381f08c67122c0f88f730cd1122e2948489052a122c52689e5146a291c3798825147e525ca7d448b8a52122a2cfcadb0b3e1c7ca75448b8c661224a1381f10eee1dd48268a3f146a184c9058f2f175a20e42454bad999e52f42d5448b83e201a43ba87771e5e565c725904d0e7628fc3448adb175a122aa4bc5c30c652eb65d689408c6712244fc8a35052a27945268a53292a18caa13c489052a07c4a1394972c8a28fc569c52914a628d45268a470e7a54242d98ad30b5154265268a4729975254a6554978a520a5424489e5149a509c51a8a470de628fc412949729f752ec2d4549789120a5452689e5284e27e42e19496a97712646f45497946a291c3798a53292a3692a13d4270cd1423ea72908f209919a6294866895df2bbc7724b1f87960f348264669891228d414a8a4d14a61c0c4f294950d8e07c433485ab0b5212b46d289f925aa0cc4a4b8eab079a056458f4669891228d414a8a4d14a61c0c4f2881b0cd14d6639681af0cb91b7e56d883927a512262948489052a52ec9ac95e50dbe47a666e9442956f13f425c46df891207c49ac86df2bbe2adc8f45287915e35fc5b78b7d108d47a62d58a650d1221b48f493df250e53ec6e988470ca254244005533aa6628f2943c6890fae191c9438800956f577c24486df0b5607c4a5d935914ca16a434490512c2656dcb088ab70fae190c4239149012e3b348dd56119ba6522402c84b8abbf) (ReplayFast.packedGroup 6 0x269c7e789f4adb314bc2b78571084624042d856498b125922b6bc0d11861598613095c2acb75984b2d56d5907a3e442568cf8ada7019c18056d1806a00dc18056cf875e3ac2b66c14503013b467688896ad9728e4a0a8d72a85b12cca1685aead9306dc9d756bf94ae5124b5f46698d1e19a2715c8751c555b1e4fd8a4913721cf472a56c5935e521c51856c38d264feab60cd591ca95af65108a27144a16b44d6565da7ea28e2b1ac3e710b14dfe15c862d047e59749bf8761001e049c1b396352365379609487d11bca5af42d84d0390a2205468156bf948228dc52b89b91a3e2742063c0a7018e0282b2ec763047a4dfa681c9fb1a06274281ed5df001e4ff4b494d5b912e06ec1308d5a9cff0ae41c58e7f2cba229c01b806f00da00d481e4e7f95b62f7c38e8e7ead7b12b48d951f38be647cab5dc3a105d95ae63918e5aa303188c31091810032233c462948711955ade02c80570e695ad630f82b903622e4ab59c2b92b6204a47ab95af05a60282b58c05703722b82b57d1b300ba0484ad756ad8a2e1242b55c33b2d4d5aa635d8339249d5a9e15c91b3236a0b740dc80b100b93b1630f87171d8a5a9632e80690cb1380602780111fbe460c8d58e00ad47577c0aa9693010d0eae87c824285170eac14583ee9a07295c9d68d02ad4301344e9569f8d6641eab4ec5f32d370f5c434417782ee1822b4ccd171fd95a5e55187870e7a26cab2dd65b10815a561eb9692a87750ecb4991512bbf577c163812903e95a4e09382172d2150ee1ea93fd07ae0044a1d569180e617ccb4591f2ad1f0f541eb8086ad1b16544bac6c512e95a2e25a95a4abbf1ddc11e95df0c565a2625a86ee9ecb0afc17f8f6506095a1e42a885107421cec77350078c56401ab42c32f2d07165435f880ead0337545185631ac62280aa6fd4df13a159fe40d882114ad59f6a4c89f097a72f4c52647a9838e1ea258fc8792cfa57447098b1f152d59f643c88692ba22c7ab3dc3a92a45596693489b6a83f44644ce506dacb2291a3ffc7ff13c93c9e98282b705fe41b4905941f1e4d41ee30f907aaceb2204b3a56798d7e2cb2b3ac6bf167553dea7b89caacd321bc6484cd39042334ab33c9a7290e26fab2fc99515ae271ab2cc68b0de64feab2ad5eb15a54146828899ea84f27eca1389b8ac1f0f64b07533186564cc20a7c11f029d59263628808ac8b1bc43c8562994ae50644284f2387963c8a8a6c3410b2a4532b0fc9a12c232b5c4e9560f90ea2a5aaffc9cd126a26d2afdc86f1f5957be26b8518abdb2c7c434546d8fba57faa0ec3d92839502e294940aa74f4f249d35309909651b2945c0d926114a1e009928a8c8f191432346df8dbe4a1a9c6c5c3271951662f79458a3ff0f648ff534382d64d0a91dc3932475420e3f39082a90f1a4ca434c398f8630e28cfc337233d35663c28d58a5a746749694feb87123faa69fc76f1a7e18948b88bbb10ca17dc033868700d609f437793e909a2480aa05d40b0a91519e3e09466a86b1f64a1a53a780224e9a96bc7e725ad39fe73f805caaef212cabb51b7825246da9dac84b2769431e31490c6ab031fa45e946178042185aa8ec7e72a394a2601992889ebf212cac04be59ebe2f92945d28b0261191e30e86469c870c7472155018d165402adfc7c32b7d55fe1df957eab5f0ae4ad753f78f864fda9f9c7c327e54e369c695a0a7e31f0c9f8545b8a4e516a82bc01120ad47962bd91e4a3ff1dec8ff48d18c5223429a1c07326852b7e36e8adea4bb016c92e4ddd8bea377291dc057247546b63ed91aca1ef0ae487b51238022448a4a2c61f12891b7e36f87e086e71f741b955e78fba57ea550d42d1541420e3479082a32b17248ca559580b65652abcc05b2af154fe2a3953ea88b05aca2253cb8f864f2a9ffc2c527fd297622c8a5ca6d718649b5519f8a4e467a9b4c69726d1489e00b9226a44715f49114d318f8634c260ac7c3182936661a38d98990f1f0c6434e678faa399aaf0c0572c5139362938e4cabbf1ddcb244d598cc235629ecc05727b1575e29a960ea6171f4498554818a5a52029d8c2bb276136f63e18dbca5a7099496952818a5a4a02673c62919cd4d9e29391e0a3ef18748fb5275864a4d9a64bc68d192d495626e9254a44b14a491251c78fb649d27e2c7eb1f893fae15b91c698331f0c60c4ccb8f86332a200c4011fd53cb63168f2c8ffb1f0c3fe55c78f861fea541c7c315053d2e1a38f4aa6b3188c9ac55a18b86587aa18c31d28614bee15d92faa40301dc9004c778c3a31da9f6c84b27d943c62b590f0a2ef10748bb519d84ca4672764c33d1d91567603e807f07e140ae38b902a85572c940e883d9055509463a287e704a1565e9d48c2eab27290cac98693137556462688732aa9316242b895e10add54e61978e748a4306dca7e451f8a42147a8d8c1b1236152b65028a0913521a4ca5655318bae3752a86c0a705b954260549507929a1bb2a61c5951809428619d90a0a97b125424b90fb0a025286a1f886ca8c744644c952f58646202a88cc3a305624462828c30b07460ac4a314835944220d4512503f94562884511903f14593ccea508a36891331b44ea426d891209b42948e450b86200c2a68b030a9204f40348ab12a7d37bea9989e2954f35243d3c0150a6e2adc2d845ad8de637ba136c7a70912))))) (q (q (q (ReplayFast.packedGroup 6 0x3dccb6c8307297a2f3c4f38a4113f627443f78cbea97b187c90350bfa34e125a5e7c58523de3e1402090151cce10bc3eb8611179e42fc4d88a2f25771a640d150bfa5761a2c0d14bcf947a27343f78dee82ab05542c78d0104da13dc43a97650a52420422295d1240e17042a78075287e187cb8993df0f4e21b20aad1ef0b1e340413684f710ea21bcbb2852900822f3ca5e8f850b52170428c943f02a9340685f8a758b2614a48e980b5067634042c9833b14ea01a440750bf89ee21742f985f10bda174443a886f2eca14a4a9590bf0c3e18d484050bfa71642fc4f989d5131a27ac4df945523de269aa2ac2b10f5142fe85f87f98ff2279a85fc529217e5c8ca9a89d7137a262c4ee92110afa1f74060858f1e5e354441685b328a954d6b9196c7200254d44e350bfa0a242fc38197679442265480089c6ae472804b8fc9c528c6276ab63d53513295a763ee8a02aba314a42c79081088a481c2e08ab30a321232a95d76509ee21bc43a85ed0be254ac8f780410a52163c35c9081239a170428c552ba3de2f3a828c99b139a289c80089e2979f4fe47228bcf13e627dcb3389f49c8b4fe4b638a40979f4e2c6f793c1179e26c44ef8c2d13912f3e95d873d0fba39546d289a489ef329c27b47f9a0a2274227bc52909ee595427b85290ff241ccaef965b2d3a3424bb282b91e522fdc6488bcf10ce0554b51873b1dde0034827943b2246395400c4bcfabbe5a747228bcf10c9391639d87752e452f3e1d085f12d1e437400688b9209e3c440bd8bcf00311fe6bb287f909ee54ac72291a7182201023fccb610bda1fe4432552b90d2219c0aa85f30eee021c3c1904f2a564842722c52909ee3cbc7228d092eca50fc2c7880904da17cc43183dd04fa5744a2ac5490a9a3554a2a55d1a4e217042cd86350a321bac3e98ab3091e46741318bf2a06b2504ad1806e89ef5d94294903500ea01dc2f895d110d2219456584f709fa16a42d892712ece5c7c1ad835106ba1f5cbb5976d86725872bb5c48b0e5e0ab413381930c5e3244020858f1e3d5b1e52796c7146d5d9e81a85f12ed940d681a8d090efa219443385f30022003400788cf2ece1e0c008800d001e006439e97651af6163c7e388090d8a5c8abb3d7651fbe019c59183dca06b342481a540b932a271c4ee911914054fbe4cb8a0513be44644e4518197ca20cc3ee93eea06b40d4433852928161f5c2c7880d05964602a05c3d52ece3914b8a872f0b1e2024406918128160b4c16a940524e15d9e294976b0fae024c2c79180a06b324481a5181901214a4852854f2ede5d9a81ac5291af640d43eb858f1f8e2024406872f00d20b2c2a7503580e60a1472997711af621a42f687d3206a329c559852900824604397858f09a601a4247974d0a915dc6bb58efcaedf14a440495e50a9d5db61368b2eaed73f1c68b57698b1e2e92bb3c72f00d15d962c7939caec70f241948fa4a31f1dcc8c757619dc2395abafd72508465c9abaec7730ddd5d6e01c803700de5cbc34286250efd5d662d885a9028212bababc33b15b15d563bd806f2ea7115c78d5751ac72060aba7c3d523f55d3626a8518ae971de4230867eae9303ec020574787ca0eaaba2c07300da0b1c1d54c6b98d6003a681ce4f1a055d0e27f85030cfd0eae1d5836884f309e413a8680ae8309ec13f8680ae7f08dc38a86e8a033406451c4d8b8252362c57b573d86822b62b9dc4b30ee22c32b9cc4fd09f2339a8cbc23306cd362e8cb8d8aae6f14d429b972eae6b5c9c0338acb0d015cce142877eae631cfc40e8cb6ae5f00dc01c8682953f118454f572d80ee01d429a95b70b515cae22b9226a05b40b4516572995ee16a4a42803900663e1424857278d06394c33f572589fa13e433f572387ae0f549fe968f002245440068eef209e0064b90c7031ca920de9fc8836ae3f16c4094835b2e261f5a868c4fd2de616c4094971321a15c7627c848ca9335c244cf4c17982e5262368c6190da15c6e9e38a5713f6305c4e8571994ae28dc52789fb137216b452457178952137a79dcf3b23bd5266a4c89f2ae2b1884311806eae2718843118070ab333e04aac83af2b315c46153825304ba0d82b87caf7047208bcae7806eae1b187c11b8ff50dd95c2eb83865709a20172b18d63114095c264cb899b007a265279dce731e760ebcb84567dacfa27cab84c03d13e15c1e32d82630cad305e1f38c16ae0b274ca6f89c8ae0701cc03a968aae0306e417056d38b125b4cb708cad0082201480a569380ea2b3c1eb969319b9551eaa389dcadff18846cd56fd80b2015c39c56fb85061bba44fc8f7126e25cc44f56f991de24bc4b5889eadef137439a56d381a20cbcb698fd2aa330f8ca8c56f5853607541135427a84e279a925c52f05721f5c8398039025237942f7924b001a0284169962cade7188c692562dac5a0d9aad4c5710ade032c22a95a91a4a3292b6dc9f32db626fab78c0d91fbd41ce1629072adcf5bb47398854adb314bc2b785712db21164b7356ef84f60a041b056ed9baa55aa269c4950926134c28c56eb934a277468f89bc981f0cec607425187520942b74cb2300ce2ddab73c90121c716c487185aaadcb066418256e399e228c2b70c32d1cd53db615f83cf1ed95b7e51e8e8f13615b764e389cb0de62732b1ad6351ce658d46ea9558adb7) (ReplayFast.packedGroup 6 0xaec16682cf04ea09ec01b975504ce12a47554eb7ad5e17cc9c68eb7086e4d8c241846b00de2c3cb1b4eb78a52006c6bd979910c258ecb578f670bda3c944578eb31d6e0adc18287d703b610ac01b57998d12297cbaa97890bf93adeb1d8eb6af2f108c7a9579588ae10b2bc9c6110fad5e4636391a4ad5f17cc2f885ed2d5e5e3e452800d001e454400c8ef32f171f6cbc2c69727b95abe2f985f107aa0ae4bc291b327fa0d8411796aeaf0b006c2f685292c763bac15c9785292a1104ad1978b2f1b297c9ee578b8fae5e26313862900dd5e1e4458866af0b2f7c1ea85ed003614a4397963b05722f148df8b831dd6020c11c827b02520c1403787d72572189cbc1ca5f10015d660b1886ca56f15e49ee4f63a02614a403b84b32eb201c43758f63015e253495b5781999e16a42d584ad02363164a72577f8c3e5c1a077c77509662c34077553b8b861c7ca9d577d90e63ec2bbdc6eb04a61ebabbcc7831dde0064bbbc7d91555520e19082fea707217443085c30be614a4aef948320e6229441f87d72706376c38e86eb0b5e0d5c423472583721c9432f4b1f80362c7ab13c9cf24d24464b1389b6aedf14a42e185a90b560484bb783d3237d5dce1e99772a843170ca1085c124e217142d9852917ca20c4b5881b90c4618841b597759abe3e6abb9c2e5057e4b9c87c876d0ed6049c70041af8c4606bc32c5771ac0a3374a9a576f86ae29c4423576b90e6122aba5ca5f27955b1e6619150a7fb0b14007823927fa0d82b62ca41198628dab1bcd49229258dc7a156a38a8215c2b4bc12521c55a4e18395c6ad231dbc43287df0c4a006c93885c325ba574444583cd00d55a3e30e97251c16195cb5b970aad174ae4ae35667949e1a5c51b564f8c4e18a403651e9949e47a44dc56438a5216a403b80731c165812ae8c77b23f656a643283cb111554d66c4886ca8772f94529542f8be217cc035538f815e3c0a54fc627153e00429b5c2c5107d4a2e93885c10b861674117958d111546065d48a52a17f189cba54d178a521874b7986572e0e1f5c92a95cf058e5cba3fcd7250c5250ba105ca47146a1be4529409d83ae045200dc01b013a17b455d409d80361ab4294809d0c4a1dbc573867f0d02115c0cb8efd006d0276105801b18be1ab4bb2928b013a1de475a927905e221b204ed28b003614a42c793450d5a20244378d0927f2082c62f9765217e10bc21b953f21c64a8c2a685b326d6049404e800d02861f5c3bd92ab23f61844033868508de041468b91ef0ff227ec4f892bb134d1fe6a1091810ff14dae2c785290d5a505ca1d528b803614a42c786ad101234241058c5f0be217cc42e9277217e10dc945806f0c522ae40cb8680a517163c29486ad18be42fca9f854d0b3a2f8c77e87d301425d5c7ab50bf8b1e14a42a485c10a3242fa105c58f00361ab46848c5f0a524e3c945936b2e9e54ac03a877908b649e404292e71e36078c3e9972900e225d4105812901c2124c2a380a0aa5714a46c5943ba87610dca54c0330072134aa1dc5290a921704944851908ae12329b5d28b0a52006c9c7858f0d5a20242f885f310c2217493b9755058e04a4ade93630a914a8e7b984b921c60164824528b803614a4573876f0c4a41ccaef82c701de31f4452968aa1f7075c3425051a30644fc04390dd22324842781c2b9190a0e1c12a83669d6b1de4a504d6590ea3ef268bca4f20a227da680c6270fad2f3e3b28ab489ef0f64951415585822ae200dc529003605542f68b1523c255249f2928b1c35055600d84f710ea14a49608bcf15a605525f0d0fb09a52f3e2c78c090d72111496288ad2ba113ae041830482ab29d400d8529056e0c8c3eb8d1702aa066401b842b09d607542108d7f114a52a4b2185a8914b17c42f9801089d70794141802923763c94436415586460adc59184eb05f9006e27b887510de5d94294815500362f3c45285ed0b0a5b644ba95a91c89229627b886f02aa006c5e788752eca14a42c788a523de39125e7c5292bbe41cc68080ef1ddd006e0aa84f710ea006c2f68585162a5a4c5e78a752db12f3e29495df20e603bc7ef401b82aa13dc43a85290036163c452c6b9088a481cae885f12e2604a42d88f852e39006e0aa84f710ea5d94294801b13ee0a2c83996a301de5a3a145c9f313ea47bcb3340ef8a523ad200dc4f710de0554bb2887501de14a48398d012bbe4e2c15c8a7523de1f5c7948f11179e50ec7008783001a448c45c913f21ba413c78188a5003615f406081c71caa0bb43a482eb075a1f3415982b52a6903be53a93f90a520ae48f787d71e224dac07788f31266265c51189c9145e26c40bd82910d322f84145817302ea1e441bb8f8a81df3c449c5952b2d8a01042c7868b01de18bc2138f1f0a0e5a5a077c68b008206240c9964f135a261c4d489b302f615f406080ef1aca5a5c05184490a0e3c84642564f838e395458487490e7a23dc4b98999140e15f406082eb05da1f3415a83ad2a6b1134882552b93465b0c4e5536b9e224e8c9c58a3d12ee23ec4cd89cd141228cc52289b50182071c34782eb05da4dac33382b5075a0acc2264eb58be21dd42598eb50b6218acb274de5801a004401941438306050c0a3854c9a0301d4b484bcf8be23794038415594ea340413684f710ea21bcbb2852902aa161458a880f0172)) (q (ReplayFast.packedGroup 6 0x16ac45781271196016c1c3925f154259b2465c1271b76129426888cb14c306c48d148cbab9e2444482806f11960064b9487d90d7a296482748258b862dbc5ef42ad85720e5c00d85292f260ab45238a4d146a20942178a61292a294c6f88a5f03452986220801b145214a415c85c32ed616a4b1d955b13f2382c4ce976f2c6e47844e780a314163bac011482580360ab45238a35149a1bcc2948397104a52545298df1102e28fc63f85b329f5209600d95f9133a28a42e1976b215238dcbb789f9141657a4051974a855b14a415c9793072e006c15684370882298439793f900d2362c93885410a8e20947818c8514be04a40d081ad1b26231a6c5c441086e006c29485a9097213f46e84a61855a11048d9843705720e5c00d85290b862f7c2d4963b290a556c13184b909fa13e453091e111a23bacbc142ad857257e4789872f23e649c42e08a65055a362c094938e855b0ae41c3925f046606b4007836104ce46d464283c3055a08642a1821b1159362e15c91f324e20e1c92f8a6500363c4c1cb8d8b14be57e4294934123c2478a9a0c0111dde22e486e915100321604698525f87aa58aa8f9cf1300360e5c6c58a5f21a342a48f14f1380360e5c6c58a5f2bf2170cbb590a92ede4ae4af488009b170ae400d85292e9e2aec3eb95e90c52189c7898dd123e61de48a88d8b1dde34c400c4f138a52170c5ef85a92b461344b0d4ea79a2e111400d8529246a0afc1e987d721a21df475397149a4b00449444aa1888a14a4b898d251541345e22286a31a2d37c600d8a53149a14a4ba78dd10ef2413409395db0b5529961eb812721f1209600d85292e9e374494287790b6250e4a9544ef902e1b3a1cbc01b0a5213bc2228a65148e29346f889e5104a0e5c2d992710b8606e452986f51e26497c6af92bb86d620ca789cd9b2e0e273c35e86a3136e521c51f4397888a006c52389e5104a293429488af072e3acc529851f09321bd46f48a3e9be3006c5328e1309de111429492bb0572568c6f8402382f6008a532c4ef088a17cc2f885ed003614a453292710b861674af495f903723c4c3e99341015e00346af80a1233a3d5c32f83d9260a1a24adf53418c42188c30e97152ef14aee2ce85c124e20ae4781938f070e58b42a192ba9e273c4cb8352bb8be617c4452800f251111de23b89549a6b22e42bd913e94cb13bc22285f30be217b42948a63115e29942c88d7f2b460e5c69a8eb31f0a147cbcb8f1309225c2c31197151bc93c4e34486bd2b7d3b3e3de87d9141a267c76789d09a6b13bc29483970be61114ad185f105721f8469a837f1cba4ff46f888a51dde38043c1904f00321f6452c4df1ae2a1f5a69ac52909de0ae43f085ed14ca0e5c5318591088a568c79288af014617cc2f8801b111634d4549ceef1c021e0c3ec8a929a6b0ae41ea925725722e2495c96648fc318743eb43978bda14a45318591088a568c7928d7f0be617c41cb87e10dbe2dbc43087d30c461884b8a8bdf006e0c14828451f8d465a3a277c01b09de291c7098a4d146a18546f8842f0a3e49c42e18a530e5e068c03492bb14be26dc3bd81d703660a4caaa86848a3f37c47fe8441086e10bc00d84ef148e28d470985f30bda1744294963b26c63bac4ce934113ca54fc5bf846b090652ec5298d35292a294c5058a29149a25ec49f88ff0ef62344342928b03ae4e244e789b701820c3c56b8f130a3e1c12a5dcb171c8e1ccc6e996369be3006c2778a35148e37c42f98d7f2bf20604277801b133a17b4af48a47146a29343798e13141628a42f885292b46152445796af147e5c5c4f28eb3104a52eab8bc01b148e293451f873d14be22bc05185ed2bf2568c792899d1afe28d43798e1307aa0ae4bc6872f0f0e141cb8b836906c2169426f91b2ae2f08bc11c805d2e2e242abc6c2b90036384c1ea85ed141646fc5e2827b13f20c14ba5c17b139e008e1858022ad5f1dec9308eed0fae019c13a81e105720b2c16689cf13ca102cb49d11913f155562378222a68328d42f985f119f20484485805d27fa3e441308a532aaa34d652f8d349be316cc2e1918089df17cc2f885ed2f1e006c6f8885d1af6525443185f30be217b4294877b14be13bc21b84411ffa4d042d78eab28e64f2c1838eeb24ce0af415d8ef2a683352403782bb0fae064ca6b8eb7a3664ff2277c01b1be21dec52f885d1af652542f684ee9d570ae4ade4df18be617c42f68eab0b8637c4452800d2d2537c600d8eab0b8652542ce85c10bda14a475b8df100260af405780a125163d5c933830706660cdcae39473272e4d042bd93f2a5170f649828867296e222a6f8ceab0b863adc00d94950e5e49c46f884372a7e01a403782bb035a31a416f8a5f060e51ca6f8ceab0b86006ca4a859b0bda14a4af4978d2f124a2c6f887d6ad27003c8a88eef00323bcc6984c69af1231a2945d7892f293ade00d83d52516219a755c5f30be217b4bc785f30be217b400d85292c763aac15e95a3015e11049b1854d023e025c235848300ba58dc75b8eeb2e965254775868503ae3e0cae35637962e3ffc92d4eb787b22f1c44592569d575abc75b801b292a17b4294963b1dd617cc75584372a7e4d8c037914905765a4c16e4eab9d6e1cbc00d85ed0a5258ec77596af0a9222bc7598eab2e953d9e0ce87d69d5714a4bc487d71dda) (q (ReplayFast.packedGroup 6 0x49c21cbc197088203bc0d182ad029e0e5a447cab70e71053e00985290b862eb40a740ef832e0ab455381a3086e110444780ef0a3e1114217801b0a5252e49d3904c954f068c21b8441111e03bc222852900e6577c3bb806f27d60aec39c826504c6535c17085470b55223e00d85290b865dac58b8fff2c762ac444780b7057641d417082dd03520d12156c197088211140d1801b0a5217b42f885f3055a004c15e80af001a1ddc0a7928b154e4a047ab80a10b4a047c02e8f99156f09941318d5e954f49c42cd88d11f31053e05785c32efa2c5c7ff9281030a053c55842ad8be617c40cb8441086e111421781a300360ab45538ab7274e384a55bc1a3032e10dc2949502954f14a42e18b171e5e223a550d5df0bf9147e0d185292d221f7c312876f155e503c28f496d8d3626d228fc0672e6a11b434340ef8a5203bc28f47a7a9e656e2278d3ef13e50ab62f985f10c4a1dbc4b6942f18fa11b463441978346006c2948197055a16cc93885c10b865a44afc84f1002a0af4057854f0af2160c3d3826d2efe297c4688a9315421dd47b14aa18a32119cbc84a93a92a06cc6af836b279653b452948d1a33a496a3d3c5292bbe03bc8db44f1832e068c29484f10b06575cb0c44f18346065c15696910b8649c42d9801b2bd213c4136977f292a297c9ee8a4d13ca28d46208a528c6b28dc5e18a4089e3170c2e081a30036577c077903d2d2a13c45508783002245448268eef0a86184c00c9369034232122fec0ef2d2a003228fc07509664302278c1a301de40f4b4a8d24872f006c3bb95a910d90ab60cb81a30a522abc66785a90b5612b46bf95a30a9201742bc82ad072e52e4b0243978346006c29481272a76582415c904d07862b9c54942ad80e6577c09541978346006c2f685f10be60ab41cb819724e217042cd85190a3e57e4af485fd114a013c007800d00723f9427845fdabf2068c2cd851f24e217c42f6877729f218d48ce82630c4a18ac5598d5f09e1147e93885c50c3e25147fa900b0eee541a0cbc397055a17b40d1801b0a52065cb1d8d7f2b4657a44578eb3096a12b47c2979700ba52c4278c1a30036525452f979109e24f7470944f180de08c431682bb29e1102635e929a87e70f6499a4197834618943b7942f072e068c3b786250a5215244578ae71d66024c25a806f032e3bb21cbc2ad0be617c42f681a30036577c81e8e13114a013c777800d1de600e400c87d91fca2aac3c142ad834614a42e18e37055a3acc2568d7f15622c5a166c9e513f20b2e4e7941f14150ab69c1965a8347006c1cb82ad08122934165842f088a11041f98a352746297c27881a314a50b2e00d82ad0812291c5268397059637c4bb885b30b86532a165cd7f08120ab41cb801b0a520b2c15b87d724c23a9c2e195a28597006c1cb8abb0812282cafc899d055a27945238a4d139e17f4529851f292a576c00d89e52bf2267455d8a0b139e17f45298a4d0a5216a42d595a31b1222bc730926110d221b43eb888b0e760aec16682cb1216205c20584571b760a2414f93d50d12489a2fec01b2ed65a4a204c2ad072e006c2948409088a110427883f31b160fcc222844109e214a42fe85c50f4e4a1466e8aa7218117f622285290b5216acb218e03250a20946a483dd10ca51a48a483fd1e2d0fce222844109e2006c29483f3246a0adc94287d70b52171475343f38036111422084f12ba21cbc034953f086e14a43fc85c50a8217f47c285a3250a382c4688ce110da3ad493c9469092a0fcc10281e28bfb14a42d88ab7024a593c2fe806c956f14a42d890c128ba374c0098eb524f23bd40f147f98b52380c9428e0b21aa0f7443287f925aa0ff415e82dc89e354fc29485c30b5616a4a1b94ba88130ab41cb801b0a5235fc6e8851f081248d415b87d71d4e13c4b4c8cdd0b8243042158ab69d4f006c91a85292ba21de4313867921c64a8c182816328b9147e294851f1be309b46bf8529224a5dc493885c103725c1c32f8621233a5dd228fc51f0d461874892979511973bf4b974409881213c42e0801b14be37441568d7f072e14a43d38cdd154e43040958ce1223e478a3d3c01b0a522194436888b07fa0fe41e583cd1e2e59bc25780710c5e3bf2278c01b14be3744868440980363744a4a872f055a35fcafc83970a52574455d95e9119649c42e084f10ef259bc6f88391079a21a475385a311a21e9c12380df2b8e05b47c1840927353a9e2d881252c9e5e543eb82bb1f3537c600d8dd1072e2aecaf494952bf25a2a278c01b2ba235fc294886510da222c1e683fd07f22a7c78b8f9b09e23b7a465cdd1055a35fcafc8397003614a42d485ab2b4658146c488af0a923e14730964f10d21f5c44582bb05960b3440b8f9b081636ec22b829f1195374615683970a52170c2d59443104a14a42e1801b215257a4ad194432ed657e4b2786df0fae0adc95c95c70fb6502c4f84d8ba46a5a6466e92852181345e351861d2e0d338627c842321c5234600b84b9156e13e446848cb8af216449e5804119c1209666e9758902f0164254806d02550ab61cb801b0a520ab422295b31a2e35fc4128aa10b52232c24c8a47149a28fc52986f5102e37a2550c445057249c42e081b9070e299492f8aa1190a4ff400885432511232e1cb82ad088a35fc4128ea71a2e56cc15c85290b52) (ReplayFast.packedGroup 6 0xa8c6258c6907220ae41e18a6518c61042095c0ef018e008c43c8c492bf2104c6bf8c4d00360a5429485a90b5639840958a991b121d940c192d521a5060e28b84d12ca21ed424882a5008104aeafc80c710f231341e1837f024e2fac8ee886b082256dc020876b0f3e30ea011c0ef0036031c14a85290046171493885c10256111421b8547055a060c15b8d9b11a2452c0d18765250a1dac3178f7327ca5b920d1c0c70a52584c43687af21aa1454b37418381de008c095801b018e24b422294950b66068c07780230b8a49c42e0812b086e151c156801b018e24b42229495052a14a40c18765250a1db43b585b10276323ca10946a87bb589c4fc418381de008c2e292710b8204ac21b8547055a528407780230b8a49c42e0812b086e151c156801b018e0a54294818321aa21b20c1c529086e4a8c87185470b8249c42e281831ba659bc76088d1052e12043d742ad818e006c15c91b32ee632147818a6505ba06cc0d6812903060d1401980351d8104ae01192710b8a006c063829502561cc4549412b855a57e401185c124e21714077801b018e0a5429483dd1b3604ac3b2876d0ed659bc1ed88690f3a12bc55b8ab2895f12342488543008206cc7d1412b856e17042e280c70a52584c43683db2cde04acb4c80af24f22a9c17896728257171429484af0a2a57e42e09271218204ac7cd8ce10a3e06b424885431f4601021eec01b018e24b4a4a95f9004616cc07781a388263bac0d142adabf2008c93880ef0036031c14a892d2ee6104c15691ed15250ab6a4a8eeb0b66068eb459584804703bc00d80c7052a14a42d485ab00461114705807500ee068ca9f82ad1c0635241ee946922920adc6cd819305c10ab6a9f85290b5658ec2d48e0b23c2020c27c8077250a110422287f919ce2ed493c8e03056e0bc476e41a3803614a4b1d80ef0b52008c70591e11dd6031c4968445292a4a1422082b9290a556c97391b3035a0b8416d80a30559008e294963b01de16ac2d4801b018e0a5449695a31afe152445790a90af2028c0418d8b0eca1db43b580231b12068cb8586230c42205cb0d41a383460adc6cd8305085606643174023824e380486e80871172008c89f4d8b81de54d48548d7f2b4614a407785ab0b52006c06382950572049c6c5970b2e261f8431186212e2a2acc6f296ad2c35362e07792e7057222bc05185290a9215e48548d7f2c7616a400d80c7052a24b4a4a8d8b0a2a129427c849100ba46cc02094e9055b0c1cae382ac9b1714a42d581272c76006c43683d524ee43748a8904d117218fc3c14d2590f24a14705851518961eac1518736963f031c43c8c4d08821114217892d0a520e0c58f83c323ba21aca06876b0b5216c4938812705464544777943528c249f2634d1872cdd2a6606388790a522a64b0285c524e217041518c4b2cdd310628a87ae975b5a5cb374ab78b0637ea553c1d924f12a8667085b08f4f090c4ae451f8a2a5c72209c5832db1065e2c890e081df006c06382950be217cc077800d0eda065c7fe82bd015e2a9c9388413052e234443c87ac8827006c063829501de17c42f9800d032e1db47fe8aa71542104c2d984450bda24b43d3851e954f11049b18cf916fe047c02e8297156e3e223d3c0ef015e0af400d80c7125a065c2229495088217c42f9800d0eda17b42e882950a5258ec2d9927108260a5c46892670f5e0c1c28387a7272e2a9c8c08a46954f2f94a4e47a7a92a1e9a550c0c724e20a5c222876d07b25a640f08685050e11a4447c2590f5d1c96a3995c7272e1a34b2642958d520a52166d27f28e5065e07780c7032e1ad415e95a3015e49c44688a92832f031c2f885f301de00343b685ed0a520af4ad180af2bf249c42ce854f0142234414b8f572d321aa40f082cd08e21eba077c5f30be2031c496801b01de10bc2228437032e384c0278eef001e50d48a880390d1a0b343c1419781de110421b84450be617c42f680c7125a006c3b6806f05763adca9f87250b6617149388297035a08b44689475032e01a43d791151e3a1204760851f9dd6147a392c5f10be6110421b806f1d6e54fc15d8ffd088a17b4063892d003614a49b1963b1e4a053c7a1914916fe535c88382dd08fa06a4a57834481df17cc2f885ed018e006c6bf95e901de2294027800f0072379416682950922145c02e8725111d2a4e0dc865e911f17c42f9878300365b1c70942cd8eca4d52077cd7f018e03bcb8a873126e103be6bf85f32bf206042f68f25003657a42f885d1018e24b429482cd0b6649c42cd829701de0a54209888f10f20f2c1c88410911f525428f82b71b360f6417f83f315660c1c02084910a0e1e9eae386071451147ea4a968b2875104e1ea8eaa859b35fc2f995f90302031c45782cd10f20a741e5841305a61042166c8af2bf217b4792801b2bd2031c4968529059a3acc0d18d9b029e10ac03741a3a92a068a166c0a307aa0ae416682ff060a0b4c1cbc27b06c10b36a4a968b055b28a450589f9139e008c4ce41a3ad160b320cbc3d903b60a1a0a7c3d903b60b041824125865600fcb7a40efaf125e5459381dd00dd035614d9570818f068c00d8529032e111422082ad0a3e297c07782bd015e053c550826d111e0e5c5538075024a1e9c2d580c7014216cc2a080d517c23bac5498040954f003476587751ec6)))) (q (q (ReplayFast.packedGroup 6 0x15e4ad090a5099a10dca9f955b01224f3c9b582632bba0ff48da40f58aea07c407a84948fcb006c3f291ad14611f963f2864b003651ec3fb4b0fa72633c23fbc01b0a52170c8d68cf127263c4c55d8bef145d1f9600d91ad14711b7e00d88888c97174400d947b21861b7c3fb8b0f0c96293a36fc5d1003651ec7648b0f0fee006ca3d87e51a5e1ee42e88eed1efd192e2e18529072a1b7c42386210c9644946af87929a5f174400d947b1dda34bc3488cf1147534be69793dc9ddb187436fc5c30a520e5436f8847088e10fc7fe93630caa2dbca3f879320e2048415d94d68fcb170c58787f700360e543f288470c42188c3258d5f11d13b2e5558a429a5f15e485147e58b8614a400d83950dbe211c21f8ffd26c62dbc32a87e502423aca587c5d1003651ec86185d1003651ec5878a57149233c45274b0f8fee2c3c2e8801b1a5e29445228dd5147934be2e8801b28f634bcb718d2f14be006c2e8947b0fb633c44e58a3b14b226cc1988f189a5f170c00d8a4313a628e477b8bfd20b62aaa587c7f70a52170c7658a331a5e1a245878a331a5e1a6c4da801b14a2291440e85d11d5a3bb278ec3132c76266a776c01b28f635e442a83a106622fb476891be9a5f1f6c51389cd0b8634bc504947306264d5c4cd4d2f8fb634ba765c5d1003651ec77686971d952c3e2f7845d0b0653648548b0f214a10dc0474f13938e0c4cb1d89949ddb17443fb8f131dd93c662e1801b27ba15e4ad090a5271a4d8c9ca84db1b76098c5f64f13803651ec7a2801b28f63c4c1898d7919e2554c4cc4f13803651cc3dc87db20323432776c5c30036274c51c8bfd1dda3bde541831326ae2682776c01b20b64f72765d6e314711fde00d88890fee35ec52747f78ba2006ca3d87f71d93295c6788a488fef006c3fb4ec18616267275bc7151dee1eb275ac1b90cb13a9e00893d688273f7c02784129c431ddcb09406b8fbe0f640354e1f8d4a43d2709c3d310d1233e008800d001e233a701c9a7063626326fdc307171137c6b3393ca9bcb1dec4324dd38f86198a6e8c6950ff937060be9662952f0f2c54b4d8b8eda59aa095c12b1411362650089c528c627ba6a4ce55134919f633e90669a4b049c8714ce18ed6222a634c61d0d3e19fa625c58b0add30ee0e99160975b033c80e4b1f9fe2288a55bc6b10d012abe436916710d11fe63a487f8953306540f1406b8fbe1dbc31283db00d52a4e3e18a49149e1a4471841eb9d9206340f54a678eca21e44324a65814e365a4b6c3db26660034b68492d944622966618a2090d718a476e481784aa090a37bc1b7066e0b6a147c28f0dee1e223fcc1cb1b011e7e39d8cfe8e4b0adc392411583b20452392c0cd290517f671a89c68be717c4526896d146517c678c90cf136d17b634691c88bb318748fc451f93b627141d189ee85b3176416c44af8c4a2c9a240c30d14cd11f61b6889288272d2c82743dd8c4a1abc8c7438fa5aa1032156c9c11ada283214ac9fb061a27420d1cad7133906167c789f082571fc44e640ef874244f2063c30d1001008e35890fa8037031c011875f00360a540d185c524e231640778879030903be0d19271018e008c3af85c518b2404caf880ef2c0e14a4095806d29ca0af405780a1052f059c436412b855a031c011875f00360a540d192710b8a316414b85b3025624b4043904d1dde370490842ad818e008c3af801b052a068c93885c518b20a5c80995f1025603bcb0396950bfa0ab46f280390a8e150c24942978a2a12ccbbd41a3825603bc00d80c7052a008cb03875f125a14a455785ab2f0249dc8268eef0f061f64b1d8e61034621e43cb92d516aa460c8e7904e834714a401180ef018e1d7cbc0812b155e58ec86e801b209a24b477788b90306021a095c0ef0036031c14a80232c0e1d7c496852900e6577c62696130276068c2e2927118b204acaf895e1052e57043e9861f0b461ebc0379495071e02bc05080e124ce0c1c39289e507ba282a1c7c5830ade15c423495d2834703bc06380230ebe577c03996070a52333c2d593df2c0a15341c7811f2a05050e2c1854c827701cc03b87df0c4a5cd2077c01b018e0a54011875f0bda17c42f980ef10f204ec70988a5001a003c77981430b8a49c462c818585461eb20a1c0c7125a006c14a813b1dde1f643af8797230614a4b1d88ab21b904ee06388792c0e1d7c294829d079604ec3d985c51c3e22bc23e854c81df17cc2f8801b018e24b429480ef1c263f7c45c8eef001e021c6f2818321ba02d42c881430209060e3ec8c8681df008c06381830046577c2f6801b018e0a54b03875f125a14a4b1d8eeb01de3cfc09d80b71afe1534222847d08d652543d98e2104ea3f94b4593da81df17cc294963b030a006c2f68eeb0046031c14a96070ebe24b44308f2f0346111421b949500de0af40578efd0a9a11f41c780ef023e0dac2d780a10db23d5c9728f891e4e0a2418395c7145227e44ce8931136d0e3e62c805d052e3e220d1c5291e5e577c2f685512b4640d475997552f2d060e938859b2bc104ee62c805d052e1eb2095cc59299903be08f905e8047031c496801b0a520a540778023189a21e40958445086e110458f92d51a4a16a42d885c524e20a8c6258bad02760e3c208412b81de031c0118879189a006c14a85291afe57e409592710b82) (ReplayFast.packedGroup 6 0x27fc5098d3f1752285a5d7c6a701d62b442bc876510ea39e43788fca88e32ebc20bcc5f067624644d0801b13221d943538ad110ea19dc4ca80eb175239e44cc86f1082e11c43d54baf9232317c19186a7165a15f45d789fd137e006c3f880c11b1a27b25d7c57d01d6345248ccc5f064603ac33b86a7165a47c448c8baf18fa280c4f88c6d138d2466425833b06720c8c33085d1213617542eb8abb217227fc5ba89d705722e9c55c86250c4e24648e583872d6531f64258c5f06462ebc727881501d61a9c5968ba918f947ce15c8013015e14b48e5854f0a9a23c426c8db580ae173a63ec85510a23944ab583a10e760ae43128ee71e523bf463e4baf98be0c8c425858f175e20548d3833b0d4e149c6958abb08ba2cd48bf85150f3a1a140b4948100ce17fc7558db4a3e3317c19c8323102a03ac33b86a7165a409451051ed8c4a2e9a8e5cd5b1abd36d607586770d4e2cb44168be50de2105c312875d239636d223ec36f08f9478e52b85d5143947864f88d151329477693d8fde9bc7378c4cf51b78fba39e28d1d71f13dd378e4fd8de313a1465e3cd89fd13a6283c4d08f11222d3dee7bd8a56a303280450685b513fd03ae07591678646317a8a4c1671c35451627d8aca81d747bc0754de394ae4eb49118c0081d716cc3538de301d6006c6b2887515a20cec5b08579222a45144e289931422280428e8ad70ba22f3a8a2c01b0fe616d47045115933e42d651589d1143a428c50640eb8b66378c3538b2d0b1e42d419d80eb222a267c4fd89d1228a295c1d78a0d24462e3288ac5b30b1e03ac2da9149222945863ce8494a29714a4a34943d00da5214a27511581d61a9c596914b0a5215342a49161015e44546da943d290a54fa88ac627222945862949416a297287c4e189ff18da27b28a4c5b30b1e1a9c4908dd71c32149c0578ab9194903ae85a833b0d4e19dc07591459c3202bc8bf491585721f5c55c86271229450e1d791dea22b106c8a24de390f6378a886c5071a5536d635384170c4a3cbc6da8038a04b561c4168ba90de22894312875d05de1a0454c86e89b1336244ed500986ce0d840b1915a9f030e841b0879ba04a3d2c3cd4f499f022742690cf4914ad2b865098a1d0df2285a465c9c3075e27b233bc8cb18d21d94353867723620c8c30e81b120121e546a78e4f10121c8438793c70e761c8c570865b165a15146218c851a41232e465861d0d4e19dc0d8865b19d311ac40448cb8cee06c480487230e1e1c8435391b10646187457082bb165a21d44038795278e41ac84f8e4f016e310c2a68c852136394233bc61d0d4e232c00a9115221a33a446587950ced445646586a70872115c6d3911499d3232c30e86a725ea33a440591150836109462d82c90fad447e4c78a011a2a27aa88ac61d228631a2465c6a70c3a232a872c7eb1cd30ebc176490d8fd6214a33bc61d0d4e39a2075c0eb2ea619da075c0eb1456371c5f189c5101e2b44516833513de0ebc7278dc88cef03ac5158be3138a203c5688a2d066a27bc1d78e4f222a2024075880f066a27bc5a38be315a2469c19d8307223e1f44314890d015e153c8728e4f138a28ac51683af222a11a4220911f0c4a18a433b80390e6e02bcb3b9722a23f27144c98a01018228b41d78e4f0d0206f417651159b8e372233bc7d30c5219dc01c87af015e452cb9181bb1909439624a849308821e7433f86852e461f4c31481e323665bba871c6c1168d3996b4690a12c7602d419d85270aa6203c2438e64a1c3487cb144c8b83aa322a869d1b308824d2a868c585172940f67c8903d06c53486690879b10a5433e40e881f142d430e1629196a18353a402e50a381821fc42be8d8ca0cf06e402e505f8e424dc281ec2c726d540e626a87d1210105de2db8176a06b464c42383951111404e8ce92b0a017402c52785b5103218c4ac782b71926442a805d00b148a0adc19785d30c625a342ca8c0310de21f452889f7103e1fa4809501da21602d441e92ad1ffd404e42a8c2f10a20e844f1873b1dce229c1c591f0a017402c52895fb149e18c4ac786c927f239e2805c8230d92174c3f497571efd3fc64a896fa959705a42fd4a858c3a2efc54283c71595396e02e8b6f1cb53d0e28b8f430ece136c3d74f9b8fa61f542164f8f8b22038a0f5c33d007e07ac11340e381c60cf401f80b502113d8e22a84530bf717ec300c01b0c01038e72680e29eaf05fc7574f27949a28fc5648a4681c7038c15b8591067a02d4937854f1dea1364b1d40e38b220cf464780b524de05f42a7963b01c6136479341f1803607c27a2c2010d053d0e22d851109213c9e15e8ef49e3b4b548c5805c9e3358c45074f13835207441124ef788921902776c6f11b2536de30e8db6988702dc2c7844518863bfc0d8852b0a5a23a2764c3351f0d37c605b833b0b2649b40864d2f872a21f442142d98f9a0ad4159855d05b211325d0c2b905ba46d405b826300b91fde5d08795108d1f963ea90388dbf217442f816c8c0b187c7fa865d037206c490984cf00b9122ea7090e481eb006ca3d80f514ae292452793f92cce1cfc6f88cf1145618143c340f58a52192c00d85c30b523e142458a270dbe15e42c0857b2b4242944cd8a091c162aec27c80f48dbf28cc3ed85c30a52273478e95c68917192c3f285290b8616a42458b030dbe)) (q (ReplayFast.packedGroup 6 0x454445c803712090066019904d102622c4019904d0fb6003c008800d1026104c00c878327b9104e02793532625013e019904d0c86021c409800f002200342098905009e0c34ae387db118f00dc8a8404f8c86212c7ef8011001e013c0068911063e54648d583008c8700cc82688c31026190c019904d1186204cae348c590264f72461c033209a0044007800d0fb21e4c4824783806641340078011001a00e402786890d2e1a448a887830c3a1a0a45cc033209a204c20948b188263bba019c0331171105e40f84168067242c0078011001a00e401988b10f061ab446148b19216003c008800d007200cc45888c38b1e134a458c58f0022003c00686b90d8a413c33088b1003623142fd890b0032230c482886f157e21a4406877d07420c1c8c985cd1f623ecc043836b1a4d230e008800f001a231c4b28ef11032448c67148b1801e0034008890b00324c4c46187830e8a22c2461c6ad2eb522c6462913f26261fa42eb85fb10a20044007800d102a207c40e8821120a22c446788c30a52170ca9d92ce9a6b17444b44d0d87920c0a462c011001a003c462490b8022003c00688c5001e00440068039006622e435f9679010e242c8c1913f0bf6163c684849326260f942208d0d1162390c69a914a9c87170c6368eee9a6b14a4581854d2c124f7a686c8b92cf2021c6849313121645948c14ca58ba62b5a5d9c73b226d242e7ef804f164523162c2890a90272ecc68690dd10263a9c8a688c49767231468690dd067634345d990dc90271e144628579001e0044006803900663294409880509a5204e3c288c50af20044007800d1f8e353440994b31a6a23142bc939c9a6b34d486e88131dde1e1465288c51f8e0044007800d0af23534a5988c722463f7c01c8b29227e1e0c3f68ca7209e0c1c04396e92306071c0608e550e765aec4334d35994a0cec46248139a6a15e44628d4d0f060044007800d1f8e231c3098ca7209e3f7c01c8b29227e204c45c85fb0afa2afc86e873b1f5a44dc8c14d358af223146a68783194e413c008800f001a3f1c4638fdf00722ca489f93130e8a22e42be90dd1f5a538a652c785118a15e4008800f001a317c49e8ca5010e379c3c99056994b329486e8d0d801e004400680391fbe2ca445c857d227d32961f48bb38af20044007800d00663f7c8484b518f723432485c52719492316826800f0022003401c8fdf16523bca409c579001e0044006803900661a244858783102641343468b509027003c008800d00723f7c594800f00220034409890b0f06231c34788c5117244fcb46857d21b9204e2bc800f0022003401c86890066204a485c6890af2003c008800d007200cc02786851766242c40491610d120044006800f29512ece006804f001e3f7c00880390af21a2469a8bb30d052d468a88813888a124a209c7d91712190c20980868c874f7434483070022003c0068033009e190c3c18aab0d2a3a9c5a888c48c871a241838011001e0034019804f0c8623149b2822510260062321c011001e00341888e431221104e008800f001a2e246b683170826244201bc445007201b4038806f006622e401b86b50e42124c248858f0b06164428b8ae3209a44fc86e8087162e16cc2e1921912c900de038806f00da111401c8033006e172c9134037a2fe18743e8844523e620fc01c80710066298c2a88591006e14642488643162d00de01a806d00e201bc01980370e56211c3c98bdf22ea0b5c1699051043e46ea8bfc07100da01bc22291f3227e22e492d805900b61cac72d83b90d7a1ae43c1904f209a1e4c043831722fd496e038806d00de111401c8033244f146494484910af2163c2c886890d7a413486e8cbd209d47ce85485830b964a228bfc06d00e201bc2bd880117121a44482905f1d4d3afe02b8237246d378e43f8ebe8b3715242cd842c9a57221c7f14a7f9456378c4e8852723e629fc91386a71a5645fc2a65227937227ec4cf8a57075e51c451551f38672438ca044dd78ade15cc2f785eb12023f7c04c962c94ff28ac6f185850a4e47cc53f861f17ee375c302843f1dfd29fe2c2852713a2295c3f5971b0d6629fa8f9ca410b0a149cb5f9427057241cc79491f3120a02bc908c54f09b2386253fd2070c42188c2228a7f120947ce2c28527236641cc8f989049a5728ac6f18585101e267c2d989fb0672010455d8d2b0ba2141c7aa51f99bc628aa8bfc0af22fe006c5688585222945fe5968a2b22fe378e6f18a0ca3e30adc927511da23a279c15889d0a39715b40b49726a32f5d0cb9381690ae532a619d82b719523f4c0ae9750a21b06dc32a8041092d42e680f9031019e3e82679c3950e4233ca812c4bd0a993f2e1968e8a9b8f14ac21f85511ab7467432e4c7d8662587248cc4f52e5923a64b1801b13051f962eb85d313a6006c4e146058a4e3bf489287d7174e329421f86050fc911c64e489d328361d146d844178bc25602075cc5f06720c8c07586770d4e2cb420b8a211b8e409220bc91918be0cec19c8323060e19dc3538b2d082e17445e789fd1342274c238909b02f615f406085551e7a2ebc15c9311174e2ae4312862711d2356cad8805b19092ebe4e989e90562465a238c4170ba2246499344179232317c8d380eb0d4e2cb42388417175e27f4507817b221a182a5d7c47101d619dc00d8875175e) (q (ReplayFast.packedGroup 6 0x1894b97843708ae5e5441fc6d50cfd066e268979480971894358819b231e012c928883e83371f54296852b033606a4b97483f866248fc5758ef50e721d7488d404b866248fc0258af1188e47443ea82bd107e1fee21b8550807300e4388870f292a46ac4e9875d0c4a29544c292270ff5261601c87110e1e52548d589d30eba189452a89fd061a1fee52a95c72062416a01cc75d0d5600e43fd8a572356274c52a91c513fa1894818905b1ad91fee3ae86ab00721eb415087ab0c4a1ba437384cb00ba436c33f8951232a480a01cd1ab13a61aac3ae862514aa486443f871113fa1ba4373830d130a436c33f972503a6108c01c800d1cb63afc02d8951058e1f5c93287fa9d7f1aac90c87110c4a1d7437486e721b619fc0e989852e4a003472d81bd2356274c52a887f13fa0c343e1805d1d7e38bc4f44e5b884600e4312805900ae045c90189512e6e1724b6a85ab058e3a7a3fdd05b14aa1f0c72d8bfd0ff5489e1898f8f1341486652b88850eba18948d589d314aa3e3c81889a1141e0c4c6b151518eba016438987af099645428f9c11b0b5d46ae0ec86ab21b546263b487670019460e363974d092d45fe312876710f2364453c84fb2aae4b2c286517588b63d8286dc62521b5458600d89fea2a3189474e514b932a1a644c3513f94421a644d6512394261a644d550f7946e1a644dc50dd901e4b147c950af8bea17dc22e802300194246907886ca0af0ae4759505186423f4a827c0b700b9413673c89eea0371f64a3950098b02571a7efc18d03c53f5e938963a9ed30c7cb0e8af117bd3bce41088271de327f400d89ec954f0f641ed8aa700193bbe4a886ee9a3300fc7eb80d11a32057c7b44edf819e2cd2753c01b1d4e1ba4373920d00b6480a753c01b0e321c6c901920d0ddd190e2fb85f50c852cfe9388b3e9cff1e6c813427190a209c442a4e438af618226ecc6bd1795357e2f08dfe99f3274c4e08e4f19ad306e420865709b2306a5f0c9b3065a272a488c3db00192416b2f8a02918f50fc433850310d1231619a8b488f27136c2a4409787160ae4488887d10de21ec46280130f26198446389050a5a02bc04b82dd11e20c8c8d38805100e016c2a7938f02462f84671c07707c91e4e4638793012f2414462853312522444437887d05720e2c0578d5f0b0a43441f0952f112e0f941b38077012e37623c9c8c5122221ec437887d05720e2c3c98a0913d6283c50288c7140602bc77e82dd0c4a0ce450385ad135132a619182dc8f27231c3c94965874225f2463c8c512220ae41c5852d015e357c16e81b9100e2bc42a64793922221bc4948f3d118a21ec43e881305720e2c3c98905118e28b450f89a10a3a15f405782dd06465842494c8c5002a004c488886f10fa14a42e18af719f2568c73f8ffc920b231400982b907162e0c048957911e1231e79e801500260ae40578d5f05ba23c419c832300b6098c12a8f032012048c1f28077096e1bacb5e88c71bda28644cd89291399233e89e8994918f266450b8929139523164638bdf12220e2c4628b6f0e5602dc5d09169100e19542a948c5920a231c5ef891110f60ae41c589650b1e231402e8733016e08fc47848c59222204c26d84d72b42231402088cf100a125a598c0b7156125964888905118e2f7c43d886f10fa0ae41c591bf06ce058c4b282dd1742440426d8ac38b1e56824b2c2b906ce058c19191a7100a201c80483e526f601dcaf789150fa2149c34091cc922b15242a684db1b7524164638bdf0de2244443d886f10fa204c15c838b00b6015c38f82590e5a5db45d091bf06ce21643c98041064620144038127120214a4ad083e50fae01dcbc48be12836597458a85d12c6a29444dd96c11485231e488887b10de21f440982b90716170c5618af10b9a5db42e582550466010416d82e117e6231c19188070a7a24143eb8075084e58f2488c38b108a24542e18910922b0e2c421884509ba1e0c15c8013122a3ecc02e90f70122497248ac057029623c2488c38b1086211415c8ac304b22bc2409c38b1025242e86b9093112d241615c812d2c5a0f9457948c780e201bc036803290b30ae41c588c690af21643e0885690270cec8cd479390fa204c3c989ec919f0ae41c582db05ba3b7c44b80b7118f4a7c8df48c585720e2c19c93b129d20b745d080af016e1c7487b812d00e6058c12191be90270e2c2e1852917be204c19c8ba109b6163c2a4481390fa21ec0c2858f0b862f7c294887d10de27f41c590a52b4202bc05b84db122a2e8455883232db51e4e43e89ef10de27f42ea881f10fa21bc4fe879310f627dc15c8cf110a2215440989f520360e843eb96870d5a2e0c04f852b2e5d230e2c2845d0d5a2aec458cf9309a5204e4fb8cf110a227d4312901a8f271fac3f389bf22ce27ca3c1c2b90716210c4228b3116de1cb40a0909f036256ba2c6c86f066a34bc1ca8bc52cd216342078869028e3dd22c6c3cd0796318c20a825f055111ee43b8f231e6e462401940878fba4d3200ccc0f0b1a32a4068847b0ae9003e2ea8c2e801b00cc826881311620044007800d00321e4c04340198032413c019904d062e00648278033209a0044007800d1832231a321c033209a00648278413010e0c5c34a88131001104e4618019209e00cc8268695118900de3e190ae8033003c008800d0032) (ReplayFast.packedGroup 6 0x5606ac0801b278e025ca155581ab02556a6f2c86917723794ac3c3d70019556e7a8955b149156164378ca6ab03025c95950cfa19e292c4118a1eaae30a040f455438fde550aab6d67d13f55266a4c89a0a37b17d48de555b90462872aabc6f51ced4fbe2998b5d27dd55563ba8777001954ee9f2846519cd54d65108a250de6289aa95c62522e21dbc6c8816b0bf6231c62284ff19cd3c9617f82fd1e4a004c0f24fa5801a03341e38fa492db4f944b6552193fe2e34508487b8d7e21eaa8cc9eb2a0f27044d48a05126a275aa81ca0f0a3a287aa7dca03138e26546b88a12a9e717544b454f193da0ea44ec40a1814201b2a76c72915e1034e433816b10c900d60698034a5674acc4f08827142d53964e589f5144a459450b487b90f62cba94dc28304ea1eb2552c5890d5a117455285032535538e43b82f6a9c30ae41c5916906ce024409e8858a9b321a41e6800ca9af1ad4b5c54cd99e648ec5a644058f5e10143d54e8793661be44d743a7a83e219a1d2c73b1d610db61d283a706da3a1aa65c53d108d52ee15b93b6a9731c5ca1b8052a96727e4514916514a952b66cd8e210a665142a54c693226d522e14883eb862a0faa5e0c87d072a3d646978fb30e3e2f0289cc7b7185d385679b8f3f1c2a003270fc291075242c2114c61d067206dc70f822904be44e282ac0b120a944e60db9138a90728b44ed89c5205a2b12922c8b109a615bc2ba8075248952062319360a8ff591ca565471975637ba835c6a120d54a9619a92a4a8d3273456b8a08a8c71edc3dc949b10a95186851899ea8bb003c4f2544f854e1ebaa21c2bb057a01b2a1ed40f148d50e60589438a8770e8461c543986420b72a1bcbf3108d38b63df87b71c5950d63db8d56a0d71624835845d0ef2134aa17c0b912f1509e437942190d2219c66e941f8a0617eaa07c5d51ba947962ea860ca047419c16d42a9881e105413b82a89783052c19a8bc09f4317547a64bd1860e0faa163c2c700d903265e8902303b21aac18f8bb51ff6317c0b38ee114aa2ff47d092ff0d0a035c0648a0f1342479422d819aa3cb27f48f28a2c97a31aac0ec862723191d8e32685508ec31d843b1800c80330adc1978fd3193a2f4400c4787910e202a271c68b0e8e138c3c34ce380ea338a218c8910862224aa06c2b906cd502e3469472a8131f447ccc6e909fa1bb2761c7711d852c4e15c8f9916264f5e3128d069f330ae403b823d2c5a0d841e7828512024f5c17082dd27de16147cc53ef8fa214c4297924b8dd21bbc26884b69f3301dc15c90730fae15cc0dd92650c56492c02d84b71f314f5e15c962d047a0d841e7890107aa024429385851e522c54839943c96270ae458982db05ba225c1b0836702c64f5c0064b13a7aa0ae419193ef112e08fc17085330fae18ac03694cf01220d8ca04800d02d62c4aa04c07507ca17d479b88070ae14fbe1b0836726d2058c480800d0bea1dd479b88070ae215d43e884f90ddd4f5e048813d025a149c2c285eb15a648ba9eac2b91da60dfc44b836124c20d9c1de83bf001a2404293858508b215ca299c5330a6201b2782c86510ce388c0b5800c8abb15642ae85d31e094f3e1928b80a7631f449d3d1b305a64e6e2a684d90a9d457e1e7915ea71f164c1a0880ea71b3554af8927123414e0e1a08b48a6f701d403b83e2a6d7428c50f47f98fde1fe29b4c36706c2058c1f2536587ae0f5400653558bee0032056c0ad00d92bde6678af700d943868708a40a69b0adc46a82dd1dba06b41cf4563864646c40db9341056e46ec5f180dd0ac6366a9a0c2b7064646ec039816703ca386a99ac61d18b6196426d91aea64f58e40c04b538a6a2d4a989c23f2c5d104e1e683cb08251026296852b00da1f442228408a623115c972c43709194b3ea908a52a597266c2bf8a08a54700340ee8b5d0ee60a1a94fc62903ba3dbc340529b8ae6472c2b7528b8d4615e482c9344a51315344689254a50b196432b81b929154166296852b00da06c482c528193421cfc4cc478f8a0e1e3a93ed56d0019499613181ba9fcb5d0cb93406f8d4a01ba777c6250ede3bbc7f24e119c22284a41fc62509a2480c41f473984c61ce27a2ca3914421754509421384263d12930c3c106c1496e3b9800c840f19fc1038686a4a30f04006522780b2015c1c980b126de1ce290cc0731da1474652a8a0b12f2286a8cac9a10626274a29bc5370a6a01b288dc9cd1deb0c4c4cd438f9e120e3a708c697143134060b58e10871f523cae3406f8c3a493a025c331009601c426d84d109ba3404037839505b606a41c74b6590fa2d9275fc73f14992ade5098a17187a2862037c04b00e2136c26e8d011b4e0cc403781d3035218a40cf8e5b0e5e1b5c55b447988f21a1272dc6ab054a0882680c0af0a5a15421c7c06d0c4e14acbca419ba5f23fea037c19b00db01b4037419b809614ac680407186623e1c96a90c080971f4c15d82bd0d625cbc21b86b1057a0aec3e9972f0faa066c03886b10096369c39782a5057a0aec3e9972f0faa0cc496a84572f2a19fcbaf8795071d01c6358804b057a0aec3e9972f0faa0cc457184371b4e396c399826300e1396e3ea87d3033501c6399829f0442075c22b97950cfe5c943bf801b097501be038806f00190e3e20a815d071d26162f089688097012c15d87d5015e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x293c5208ff50e32040e52986912b7e02dc57540c78e2e1c3c52780ab14a629043488ff5293a040c063880106224382063c1030e2e02ac529949d0e1e293c5208691018d040e38b89d101561c3c38b810311161bc47fa962914563e4ca4f861f0166083c39d886707a60f6c2fd84fb188a1bbc0c788d4841f293c5298a410d22365c8f441038e2e02ac529949d141a58a450e8ff502fe0c9c059810314ae25e405c8591020d040e059817f079238840819307001a0334687816d0faa4cf40a08b1c820738841e483270c3e040c3ba84ff09f6255437794890fae0bf4296819500d9040e19385fb15963e949968d0f020608141078c352679388603b80730bf63882870d22713712a4601f8a909fe3287451585d314193e4ea2391e321c13c4628e8ca49dfb2144a8b94789d9300644cd4af9973e2852463ca191cf2289a321c6432d3600ca41bc8771e4621944348775079a00ca3c3ca2b13f605ec4cf471b90ee2cda327caf901bd0af6a34899a815702ac15d82bd00da1f547fa80b7087e44c2120cf11131a269c18789be815702ac38c861f2d52090432791b30e36158c30f81b12d6a3b9ca0081e88e371ddc3ba86d700660f5c1b0464f8482187cb5480ab0c9e57cc40283350e3258a430f87d7118e330438d856310ce2194377816b16b91c6e30f87770dae07a42b181b1033d193e32783350c3e5aa4850824101561c64387871b0f0e50fc2c780411a0e47323c3c70f0e3202ac120864f066a1c6c30f96a9214201043eb87871f8e201c7c9880710ba47342fb93ee8f0f187cb5490a10082090405587d710d24c1c43688070eee1b5c8e6910d03d2067c299464f8c3e5aa48508041048202ac3eb87190e1e46bc48491b10caa14cc38d8491084a119c7a9864e8e37146427a864fa87e4c1a2b1cefd2c5d090630f80ab0fae5aa438d8719064657cc8d791b1268246ec04d856300da5aac214824107b23fc4a564241848200cc3ba86ee81573fd438c861f0c9e0ae48d996ab0f0e0c8c66395f305ba02ac2b147878c3e193c38c91b30f0e3b24b0d8efd106d58be794806cac3737143274ec98572187c11f81b11cde50049b447878c9e0ae47648ff48c9f1c5cb14921f1fea1c6438780b71886193c764833525aa1f5415b82e32836195477f85851e7a542a327d6291fea1c5c387864f056e0c8caf987868c9f310c90f879b110e4c242c2852716c2193c77f52e393be28544f9800f14452c6600d96130e363fd42d985292c3635fc05b92e30caa2c642a656299fea11146bf40c7818e27ea7f6cfed20ea01b28c7d18f0109047e08f806c9e5759fc79589e6ac4f0c1c6b1561b8a5212d421f8b3eac33477c52a56139fea048438d852924e216bc25a9611858e2fdaaf1c5472e0249c2163c2c5058d021600687710109216602588468297052c57885c3015e095442c55979086543626e840f081a051c12f805c9ccb15542e98e6527514d7631289391ddd4c96992935ca9d70e540258842a8e31f4c1808199237502c60589430a81302d45e28333256248fc578534d816a50c290ec61d0d4a012c87a50e9998628ca805c52b0b962bc438f94eb046a502425b4fbb949e206490e8e6580362862619cdf100b920de295806c902702d446a40e38b6a33f200cc01914ea286200cc019068216546f38a5101c6204c4e69757147a30245a48a4f144e17544b48f3505720dfc91d8597106e225ca86837f281a49840964837a1d2514a409c01906821654bab804d14663eecb4682b7144e402c50480d1193a3f4c8dd83f918650066b468595269a00642d98e648033428400c88292b1e4d34409859506760ae48508829221202d4732836b23663b7426e84cf12c220da869c2b921a644229a6c04d14660cbc4098019105216545f1934d1412592c50c900b144d4d3615f832f0b2a41441e98d76902704acbab8def003220a4026958f0b2a278c5f1833b13ee2dd42d980b5269a154c2438df0803304acbab8a4f28e228246a08c0f102621bc4f1801914a2289c41095970ba217541368a18ab2f578c5285471949e15544fb812b1026278ca38886f2b2e2942a38d757102604ac2ca881128e123b6b03838d11da2bc44205607908a17347d952ff8786103a7fcc86f1011032e06592fe9b933fe433680cb0ae52ede3568dc9176d3f7618a8fdcac0b05acb9a412b8f8629340958a510fce1fa43f58a3d14122734356845d1652149c06b8ff9154904ae0958a3d0fda28243e18a4d0fde27342c48bab144e04ac51e87ed1412149c3e18a4d0fde27342c496e1003628643db886f149e581435c8e7915a64fe2b02c7c3149a04ac51e87ed14121fbc8fa89cc82571f0c5269605025616248d4412bac0a1f0c52692c1025558163e18a4d0b1e317cb0288c32e922cd2b02c7c3149a1ab45f1812aabd314a493885490a9a4d8c2208dbaabc302d489755df8b1e35da817ca23205e28b2aedd69d1419574e36295d2abaf28e43ee8a56ab6f3754adb8dccaba724a400d9097067e221c59755d18b0a2d84ae0c80f067e221aadbc5d108924b0a6a3c7d31a8e3fe2ad9d1890d091f964e287e513810d0e1a18ad8954b2a945db55b19c9e214a631c415081a057463155a993ba4e4c617553f8562409a7fcc6270c5201b278dc0591c8e2c5a561c4631e3524a656189292a7e3fe2ad1c5d70c19) (ReplayFast.packedGroup 6 0x6f428196472741216e69093f9149259a442d5665a7f2598cb28965b229a082c8e180d12cc959a6506807523122904a988a2a90b728349fc85151a424f1c183914d04161f0c52486f12c8e1eac520944903e22b842f08cb5037a216c1815665a7f234848a6820b292a3b66506949d1db1598e9fc96512cb6453410587c300360f245e38ae11a3a597e05c8a0d145652746c6565baca20c1c9fc965f1372596c4fd565faca20c1c9fc8e872cbe596c4f8565f9d0e594418393f90df227d4b2dc3172d06082a6f8c0b50b2637c48975651acb63a1cb2783152aa259447a4965b2c9e3a1c18d820b2cea4fe2b2dd6511e9226e44cf831b04164fe418a967513f55946b2889b9061e267ab28ce87061e593e4cc86f91329592e43c87650f5613d453356478d5214543d542f790f21d9417b5635ac6a05840095635aa260584096562f835a0b8286bcee105f917962f283b310a9353606c95289a971ab46a58d4c9fdb162422e924500820cfc86b4d498812481a1d6c6251fd9002600497571a9105c61d6817107dd3526b1a833513aa469cb1789bd001235244f1887b0cee279c4ee87dd01d535264c589db00121e146a488c313ad58d662f8008ac630c8c15b82fd1646059c8fe52bf86460adc0ef92beac5f459c004561b862a342a0aac2b702aa1f5ca96c62700d94afe17e8b2323e3059c06e50e39e5e01b281cc86f1f6d404e356852f154938aea2187d698f70ca449e4b438d722f2a004cb430012163c63d4dfd8ba2182a5a1c0091686163c49e84450d72469c6dcc497092613ccaf7851920722f2a5a1cd09168626944de89e900121acc4ef81c70b1e24f422291a72d3e124c4f0866b889219aa5a1c3391685352691189e90036428c4ec4b43927a002246fd1f11b2e46c416cc62100d9002616c80091c56002400d89d913ba278cb188ca705b3276c0048d0913c62774004801b13b258bc16c89df0012278c6a489dd00362764b0d8489ac0e404c8c942d9aeca00264ed92bf1bfa275c4ee8db910f650ac4ef89e90bae00244d282d90afa262cb2390e285b3277c4de89d713d2175c43d942b0fce420c16c914d21c50b660e389d711be255c4c58b43061e0b6417540098b1e26f44eb887b13ce002424452bf9b7259e46dc887b22f30c8caef50e39e9a27a26fec9dd1b7221eca1589e913be37f44de90e3134a1a3c0e386bf0b0a1f9c40488810c821124a9692c2a1c716148714dfd8b0a36e46fe86c1257d37f64ee8db910f6279c3ee89df13d2184c4d2868f1e6a278437c91791bfa46828bcc6f90fba45e279ac52715a536e64f489df13c63cd44f38db913b2277c3a2964b0a524b04b1a564b93b60b0c4ea89df137a5bac53a90d11316275c911d223180d36e64ed89e9103e277c4f187451b7135264ea89e10e7a27743798d48a70716549c15647868245342ca8f351692279aa8dd5092d49527e2ea87e71df94acea4f92b2a857279c795801b1df1232641088c913b540d618c8a8291933e749f685c30a5220844f1884b28561ee43f99647119238dc75984ad206a58a4bc289dca06b170ca8d48c98b86278ca1587c70f721fcc21790350de258a446489dcac8f170c3f985790b022dfc852898b095a02cc558951aac8707642968304a543510c1704175954605d4950563d8b122e5402086ad08ba2f8c922563595a624a2b18c86f2c36276ab17c86f2c37021c4f34b858d364f725abc2a510f20f245e39549170a056c5ab554987920c942064f7d9efa06c409845e9876617a2a85c08713c552b666189dc950b2a14785549f803650aaa44c32b0b163462a42c9c70d2e2732a3cc6270c52533aa34cff5250951560dc84432b89511e4378866a87319bc0ef942782621f5aa00c7ef28a94de615f96d2976f1fac5db42d98f8a0b6260bc815182d375e2978dd6a6d715f430644e38c26138a9aec87b284d166e29a859aa67f4f9ca85533da7ce5b9a997c01b26f14cb6057933e967f14a459f530798da4daa2c6c87b0b1920960b28824a417510c90552278ede4d7282bc7d520ad37ce40d8df2a4130b04b6b51e982465d12047c533011d402e29b94848b3f167c80551d9856e50e27ebc5291fad457e3f48cd68ff31a2c3fc4a9f8a6a2a7a886c5332a91360e6c182c6a0a30afc8af4d1d856e4142554c76f1a39167e2cf85368a5b2aa405742c3a41224a2098c52b058502be160813080db02bc036411d823a01b208bc11700d9048e091806c81af035c03640a5814a01b2053c0a700d904a6094806c8127024c036409f813e01b204ac09500d90b0e296806c812302440364131858601b204dc09b00d9022e045806c802b0054098412d802a04b2099c0150265037e00a80de8027004c09650e1802604ca06dc01301b5037600980dc9f4b0c6ca394a6593ca2dd4529426b856e149c82880d1193a0f6c1ec932f269e09ac89281e514ca01b27c9c4590b1615d258ec1ab0d7a08822fbc5750ae617dc2fa93ee841f2a1ca3986951369040e3e191d8818f1c5c08189fb0e1e02ac52980c7149e2904348820f0af2161c91e899e841f031c293820f1fe92bae7c98a2a8207031c38787170156293c5208ff50e32149c081820f888a3bfa081c5790b0e040a063c717141a02ac52980c7133e1c3c5278a410d22083c93589fa841f1c5c38780ab141a294c063899f0afe)) (q (ReplayFast.packedGroup 6 0x42c1058f0d1a12348462080e50536008c2ea8ae10ba2163cb6c40239052042c1058f0d0d7e0a746848d212b02008c0c1933c853720a4085820b1e1a3424620829d2aa23484b318c6d1e921afc0c1c58f17c5042e01188290fb22784414882b1a420a7478686c31882060c2bc85810af6593cb3184bd032e114c19b829b00e600fc75281cf03e6042a229cb9926ce2eb4006418383060a74414882b1a42006c5708c410b6a1f6422983d317c9114e14e9551105222e20c1cd63053a55444148c410306593c7868453117335b47a44453866e00fc36181251e260adc39288b905fe1454afa84530929358e62081830b22593a0c1c29d0306554264cc3372bc131ae1d98e929827162c2998d1890570a74aa8802318d649fc4158b89060e0c64b278591182520ae4158c6b0d1a1fcc64c8527272d32662bc802310561a34518927f0fe60a74784939719320cac68c4c99853a5544415882919323d22676c45525c931ae14e95510fb220a448e93dd060e0fd418c85792c9e304e647803f016a49b4897485b86424422321c8752ace46f4321429d90520a7410596791e19181e283860a853b008c41586070d1a49fc3ec829d1f1e0e3a3b6c0a70211065e22a8437032d0a76011860724fe0a74b3183250eda4be4a8a930501b222e23b6c6071e1a008c93f82a50d120a74b3186f10a2a1ebc28193668c0f0a74b318c410fb24f742c08e4d2c9d0a764148c410af64f2c414829d1a42216c415868d2d010a7662087d900463c343788829003621e457085b5053a598c2bd85d327ba3f247de429d9e1a0a74626887918821f6401186f11052181c7de93dd28e616041fa964f054a1b0c7ed81ea8c0f3c3414e8879105614542098868853b3104414801b15c216d4786887900461bc460985070c0e598c5cc829d0eda1eb436191528c0f17442bd8606982731044148f0d10f2008c3788fbd295e2e64b31857b27952e662fa935493c30fd4166482b8046594237cc3f528e50ffe2bf8c96804720a46b18f491e1a0ffc3b28d210fd61cec011820b0d4e560442888532b3222045b0885b2cc50ffe78688290046082c37c8c41110255441ff8d211ac63d244f0964f061605ecacc80eb10560fb24f0c8290046082c78686a729851be641480231f6e082a1ffcf0d1052008c10586a70de221d43d58c41080e00246b28c1307fe593a203c8751bca13d478243ff860e3c34414802304161a9c6b18f49165a3f84aa840239882008caa888291ac63d246b68f0d0b0215ec635964f2cc63b7c8c44023804631041ff85810af6593c76f966287ff20a46b18f4917120fd41898f8f2c9d008e4f08d631e1a1bc44149189173234841ff86f9004622e428a964724f61ebcb3284071fbe2fb2011cf0d23121bc44f08c4118d620a45cc8d2100462b8414e87af0a0e33b2635cf0d0b0215ecb2791992cc52e6643c964b1cb50ffe4148d631e92310401194f315c1008e6b186f11e1a278400d83ff0df231acb3188291e9234841da91890f86117434281bd00460fd45cc4023a3120a9401187af0a2a22e2635c8291a42310460e8f4887ff1bc478689e1231231ac1df88b90a2a0ffcb234c6b8de23c344f091891ac60ae41bf8aad06c20484635966f00ee49ec28a8dcb23b559be00685fb053a08bcb8787af09aa0172635d189158604a43148c2b18d5278678688290d560fd4344901a8df3278437c89dcacdb13fc27c85a8acd7339c06b82fb0c4e1a1a98cc6ab03b21a126b1d3191ac5589e34d901aa633589cb31882926320fd48458c41105259a41054d63ac4e598c414931907ea593c8b38d63041559a62bd8b88ac4f3c34743c6a908ba339459a80d91d0d0ffe1ff87aea6333c34378882903b214b4b3496272cc6036498c845d060a1f4468056279e1a20a43788475065a082c19596272c9d59a623a8325065a076493d86a9001a462414d87ad25de22142fd92aa88eb076493d852d0d52395c96c8167001a462413b96f5004611d43d756659e1a0a9437886c30f5d596e2f785eb0019594651786f91475454e41483f5205f49fc80d4fbd8d12454c93f4e87a3122b0c06b4e5ba31222e414e87ac819f06a472d40cb951615cc2b780cf01963f92545c7d1151614ca6e5c2a50f5d3106b348a2090b715542eb8dca87eb4fe418396512cb6216c7438fbd04160c447a482b707ea343c8c48c4116b2552c17e800d03be57d4313917498834fe41fa965110b63a1c7de820b06223d24b2d82b71a1e462437892f91882591a6e5d66927253106b2d885b1d0e3ef410583111e920fd497c93f92ca20adc68791890de20ffc3548c4087eb216c7438fbd04160c447a482b72cb6594418393f90de240bc68e8c9d005206346e58c9d1a3a00a40c6966501a20adcb3583f505b559ae3d88f92a05f216c7de820b24fe598c81793caacd31be4512502f860e5944b2d885b1f7a082c74383111e920adc3e1857b102644241c88d2905fa0e841e48d21205e3ac2b31ca070df2280a7ded65b2ca245349fc4ed991023ef242dc9b92cb659449fc885b1e920c448a6820a90b7596cb28830727f20adc8a6820b10b63b641fc91089db3470c68e949d2795216e9fc96512cb6453410591c3292a598c690885b2cca3b62a8ac2b72a29599697c8d1c90b7598c9fc96512cb6453410591c30de2599442d8c9d1f26) (ReplayFast.packedGroup 6 0x356400d873d0dea23ec6f98527174e277a077c81101de0ce45b440ef9022303c3a8873d13621d4cacc87510e7a0c8c0778bad13911d4e4088b6881df04ac3a88d590e76566439e899716121d4c077886c8ea71d4437a812b1ab2006c47d95810ea620ca463c8c71213204460748c790221cec2c4880f067217d456780411162109c9d888c727fa18ba47dcb091e9e16d439e8a148ea717d45cc873b1b9621843e987d1159e006c1b5836324be4ff48808b3d11e11d460958a510036286451388111016293c2da8ec911fa27dc0bd875117c615e43a98c2114111d4e40891f50ea320440958a5111fa1cec4058a4f0036286451385b51d92273448489e3214628245678751074221b42e885f50ea5231e15c8b690b0a149c68393b116791d4e15c8ec9144e23f44fb817b0c123d542bc8507101e33b48d385271a0e4ec446193fd167a18ba3a8cec90256294400d8a19144e56044088a451016293c2da88fd13ee27348518a091212278c15c830b003225dc47d893b118e1efc3e28e770dfe1c049fc883106d60de4b64889d008226d48358a3d0ea21d4c0e38065017a0bb2463cec90256294400d8a19144e20444058a4f11fa27dc4e690a3141224244f182b9061605ec1f6836b1c0a146c3eb8b3d118d381676489cd102204ac52888fd13ee0c2c513817b07da0dac00d8a19214628242938ec90256294400d8a19144e5604408880b149e23f44e690a3141224244f182b90fae184470287cf0fde28f430e88c7a7f2231a702d58f167b161416c854f0c9a0b82484c9cd200227da47ec3351211202e4378b2e8257202c764812b11fa293c4948d2f167a273482b9281141203047025281901623f452789291a5e212c408902d0baa2cf4095958116c221f4abb505790163b2400c83e7109640b42be963d1411405e02088c2967b202c47e8a4f125234bc4258811205a2cf480b812b20ad23f61f388fd202e49b619a8c5e98db01b476e48fd9052212c40883e911fa212c1f48829101620442c28a09205a221c63692f5139923f644388089017212c40888fd101639d42c988090682221a405c73f101628925f0c6270c5201b2405c84b250220444059017066a425a405c73f11fa212c40883e9110e202c4d992f52ab244f2405c84b11fa0fa4443873f102207b45b0880b140e488c5f048fd90221cfc49488fd0306539247ec73f102221f459d884b101215e447e8341125234bc5b08f3d140e1474a7b5057812e003c0044d2f94321cfc50b481190221ab41f348118d5a49b482b95872b321636437858d06722f14697881128fd561e82b873b24da21bc0698abf2b0e17eca22944707d2025ca1f55878d5a5114936873b20ae511c55f886f1b962e6400483cb2b324344af095872bfd5786356926d21a2415c39d9447157e2e641e5959910de0e8451e8a231362350489e8996ab3327dc4fa873d13e5561e39e89b3126a272aaa8cec91432289c5049527a1462732a3fcaf1233a097c6315445a0ae49b44378c72a86f0f1c9935419a14627429bbce7914414d6688b8a008bd31fa42f4535593da16d44fd48c7949e563c4634df1867637c26accd5914854b9616c86458c8a153a936d26d0d5a0f9c5288a272176006c50c85b50d72563c9fc9581105949b635c86ad21760f9c9728a4b1462006c9368a16a5cb1ae435690bb07ce1cf45218a2f00362854936c087161142ee5208a4f0e7a292282bca511ab21ab4521415582aa54ba58dc52920ea2c6c15f8ddb200e49c40948237070e0d9a58dc01b0256294429489e320ae170c93885c124da0eb405792e5275242ec58d8ad2a5cb14a482b85c324e249b483a858501ae4cb458a84ff0bde5ba2936ca4f003604ac5288529096a57c439d90ed0ba24ea47b98b14a0af14a483a926d1e5218ac66784b52a4e3114838905726ee17ea936c529075a4b045694ddb857e401c6ed525ba83229028edd3c928e5376e2948df520ea2bdc09490510b5e43fc00694451bb5454e3ae86e8807318c43f98f770d1a00e452140c987d2295c3ed863127ba330c6b693f10d2e290c4e980c914a12bee57d962d0b5616bc27d800c95f7049c57d4c718d6231c25bccdc703722de42a782dd1f9310fca214dc785be371c1714fbd8fb21f6c4fd8cc913e13bc62e985d71de10bd659a845d092a0bd43ce86849e93085c773973b024e496a654c2b71951371e3e98dc7288533266648e5b95e20e6c72d4cc99efa3324789cb6f016e0e742a88655087e4a82664cf7d1e263c3416c8cc90cb90b6631182d89e273df42a88f0d888e2c5a72dc5cd15e22dbc0dc8e5b05c23b7e3e994431d2710fc32e4e5b95e206e42e68b6f0a8e396a3b1c78305721d8c5788839037250dc1708e5b8cba4d6416c476385723df45ef8b6f0e5602dc64287630fad372e432886707aa2e626b1c3e710ad348609e9634980b51fc5034be5813e33525d6cc2d00112b860e38e2e93c31abc5df48b993e2355c004429d8c4e035a085c9c713961f7408589c501d6272468489d32b6e0a72415d58710d10a6e19c829a853b54c44e0429b8d7e425a085c9c702160a6c4d1868f18be272214dc10b1396342462f8e5f13a627244e0874f1ae62712085c9c706721f744d1868f01d62722011c8290216082c011964f0b2a3c3435f8c0480473c34414810b04161afc2c78be31052))) (q (q (ReplayFast.packedGroup 6 0x7deaeb80ea834b5d5c26286ad02ea189468d4175856e5caca21417182e205d415b82b91f9905d60b881f71f9a28e4521817118a607dc4e989bb038e27f41848175034a01042c4868f012e35dc284888f8a4e4e9c5894509abae162451c861302563d0435f842f151e124a0d2c58913fa0cec2848d7682eb05c44fe89bb03ee274c1848a43038e314c0ba81a50a13025c7178008834b0cec2ca8d7682eb283c0b889fd137607dc4e983091486071c6298a39145a241c4a3804113420304262858f0a12295c5d7817514a2069428b851523665aecafe836106c657a411781270019069635f85290b1e440c8e68495088201dc671966d0a0246ccb889369111e49c20bac3090d1e0a443818cb11caa06943a481748a1307dc0b880971f9913165078a2d1e7a540c7aa41f782e20c8caef8bc118a605c451c887b02562b4c2c789bb13fa21ec5288a0f0646290c5168983120e251c406901d0a52426c09889a1143e06242be817b062a05dc30684c50a1215f4309868f17e2363422580bb0302007c0fb4bc1864605c45e04c5382e2506c67b8323178316246bb887b1e6a04aa0b8ca39145a2f042c492c7118a294452b8c7f18a605c4a0d4ce989aa123a629c9bb14722f042c488c5258e2944095833514861a3c629852f1e5e184c3338d8108921cec2b9938d241531fe5e08589118a295c9638a51148628e451689bb038e274c0b8cc7f02e1314e6748a56978328e45168c53229a29440958bc114ae575c3818a431bf239e421795f9143d314e51c89bb1486268462989d30b1e283c19a8a2d2cf223144078a510256295caeb870319d214a47978d510ba209b4968837f1da649949974d519e5e03042be8d51280220bc416800906d616cc5d382b906b22bec315809099d305c45164c53941e28b44d0857d19ee314c5bb80b926ea31fe294967915a604aa629c335078e31fc8fe8c5298ff0adc19a8301237606342c78cc707f22e92629c0dd2415308605a8b789677058c0094af9857218b49d8806d05c123ae15c8563047e2b54989480b8dd21bb427e84b68f033dbc3c0480786c20f441e7800c8ea72e344ff4751875e2432144c8cb15f104ae095828908033f1c49e8335110d0a265258a510256295c37a8a2d1472575c0438ba9143e16cc29495d313761a642c78549085e3ce20b8c087143d04ae0958171051247bc4dd42899486292c077938314a21a4c30c89fd1d1e28e489b96a082e304ac52191ef137605c42008c53148629444dd8693149603bc1449592880324a48f789bb143e28b42e9851d0b1e03bc5168a510d26292c7aa828997c61ae46968a3882e30a24528829102e227f20c0c0bf01762a320b8c87d066a0e54206841502ba10040c0412b8d5a24a409581712a062da48d388c282e347bc0c189bb13fa28b45288171012e303c3cd913d134105c65169057141d04ae494887d16764e3c5b08809141e540c79e85792c3d03be3a9812b102205c450780ef10162832077c75302e228040958a0f0ea203bc408873b003627fc50388292b0239dcaed955682e347bc0b8432d954e0cb42968e5682e33564077817111d6201c81682b313dd23ae41480ef0ea204ac408873b0de251bc37a93f913ea3f0c6db887719d1201e0b880ef0256201c00d926d13f9201e6ac817101de04ac4088807143e0acc4f648078e763edc73b880710ee46dc4f848079052575c73c42b390ee3eda0b8cd5901de04ac0b889bb135a006c4d585d30b6a0acc4d1908b1bee261a159d0a32eae261a0b8c0ef2eae201c915801b07d2356441480ef0ea204ac408873b2b02090473b93f902e20acc61087dd0e87284c4ca8741a146271a159cf4f0b6a1d0c3a08a130fba31fa0b8cd5910521cec40880ef1cee4fe41f48807048248ac00d8751052256044b388eb125628944e28a111326288489f87430e821fc428e86150fba30842dd87cf02e218dc31c82b505662a6c0d2843098ff0a442da85bf0b7a23a44738927138620bc1bb889d02e60192610c7511ab230849a8928118fe2662940c01b214631fc50b527980ee01cc2fd974ea45735641f4882921ba03ba403cd5907d220a4077880721bb221c7db480781de204440383d907b6003493c82f118bd201e077873b1022422c020875310ce21b491588071596163c86e48078fa60c147e0867b100e22c2915c73b0cfe1a0422b81df015e509a8fbcaa71ff5356609591f51ab2459c07751f5803624a452b4d598ea604ac4088d592a0614742c78ff9143935664088d5910161d4c077812b205a415e79e97571eab26842be961e957f2afcb0294469cef47dc702c58f268a1114098818d18b5356650e80ef13a228acbab9460984331fc5124bad86460adc95f8909284d2cf62e9860c961313fc55f49cb80da0b72484c7d30c52189c036886a91f723f451c48c7910e2d823a9c9092c7a03be3a8812b1ab203bc85d8811101503be3a8812b1ab220443a988fd01dd1d4e3a987510e7a204446394c31331231e15c873b02561d446ac801b0e7a285c584881101ca163c8f78be3101e01044e590a3140e2b3c6839245118e4ec422c922b00191d4e3a8873d0ea620442c791ef17c64f023a9c12b0ea2356440888fc81df56643a8812b1ab22c2400d88fb147628543a9899701de05ec502857d18411d4e40894c281df03bcacc812b0ea2) (ReplayFast.packedGroup 6 0x25ac4bf86a118352b660fc82b712a62b64187894a95b307e45c2897b060e2b625c2c311056e254a338c58112cd07e60fc867112f60114023805f00c2018c02196f90d361f6c3b4d473062e41144ad4671808a011c02f806100c6010c0fc96f90ce206843b481ff0d3237ea3b4c30718bd07e60f68671170a07e4351861d1ec21a0c8c487650ed2260c7ef8da32066257a6d1c0d9165107e6351861d034207e44bd8e050d0507e64bb86a30c3a1a7403f807b0d0606f40fc4b859b4625dc058807f01020ee43788e77170a25ea73bcda312ee116c33881a10d3a01fc03d81ff03f20c1c1888317037a254c4ad92f905f9368e6d1867712f5368e1dc87310c3a417c4bf844508ba257c22b86712066260c593818d015a04c42a78e770af2368a819d0330af2410e8218966a067187482f897f268a04c40c685d90e7635cc4b34e77860e0c5c16e839312b52e16077878c8ce319c44bd80b1170a37ee4bb887b205625fa5c2c04500c6011c030804300be227c3c280ef00fe02043c690c50de21bcc344903312d519c6022804700be018403180431bf65be473b897f0fb219c45c24dfb9cee25fc33891111bf64cd273bd0cd0ce20114031804700c2010c02f8e772df2478e3ed8b84a19b0c1c18b82db072a256a73bc61d10021a7482f89768ce319c44ad806300c2017c0238043008a4a2c66596f88ce33ad44b344c586d60e54ace895a8833008c41640b1816225fc33884c5083239dc4bd87d9208b259c9ee8eb58b0215ec933894a9cef0cd447e880f0af2259c82289828833106473b897a8833131433880b112fe18940f6869d0d3625dc4b5870f02ea535c8a38eb52b8a257c20c894a898b02c44bf862512b613144bd87d9062e43344b58c1520fa25da866c4c512f6332c4ad44c5816225fc03f806300c2017c02380430102011481589771cee131486696f8898b02c44bf86712056131273bc0b112fe19c481589770d3225ac262ce770ede1312815c06300c2017c0238043008a03ac33b87dd2df13b1672d9068816302c44b586710e2e05c42cace5b17bd05c681581711d8a4922058c671016225ec949895b23c60c1c18a880f0b2a252a8f1c0b112f64a4c4ad91e312ee1a6403f807d012e255c4b383ef2b3a0ea41b588e900fe0204b22807d0102211c42185b310de04ac72cc5d50c1502c68f189770d321f6c8f9895b1cb251cc18d83111296254c05883951f6539668f9895b1cb20c6c188894b269a254a90bc4cf0dd939668f9895b10e6260c3ed91e312ee1a6472c51f3a3c625dc18b8a82a3c719c40f6887b12f61f6c34d91e310fe256c18b9472a3c718943ae87110dd21b9c3d687ab1d6e09cc26582a71622378a338d22b2502485c18386a30c4a07b418b831b0622256c4a58953072a50c491d82b705b62ac4687889723c647cc3389236a503485c351922b12ce0c5c18d895b12964f442bd92679c9a257a90bd21724571ab44bd5217808a011c02f806100c6010c3518c192df147d621b854ea3e7189434392290601478e312867303be0784053800d09621b9a01cc0390d2e294275ac61f1d6946de7c194728c37510c03844ed8c36070432084ed089d451e3129146a2a704ac25c5103a4e22bea87fc33117d9422e31c882f03420dac9d7412ba3de04aa82dc4b5058d415ea898576a05b187cb524a8d927e23fc546500bae8658127bdc8672ec61dd456546458fa21912745c33f1d153d5631291529e9f1aac8e24f418036249a79cc2b7193a00a47e94ecb867e39ae2c78e6a9d6706cc15b82df1c3b3ca40364df982520d9a542c6a5150915062a3854116f1356629b900b1ffa16ba674c6ab03e103d641483952976541407a4ca395762cd40b480da8973032452884b914aa1a5c3188a2d19464f2a25cd4e7019229545288a2d147212e437883b914862aac651c58120b639344d04b3f8262160c9a590a90a9e3bfc020806d00ba11546744b1983e60282542c52d150912e651c84b9088a28b452b94e71ab112e651c844529ce032452a8a510b663dec29488af0a9233dc6518b19167e2f0439a87d30c42188c1328259097202441b34ca38a5215242bc8ca2967f016c51c84450b663dec29485490b2242a467b80c909a2135c59f85a91aa213fc72e91a49aa341c42fd85a89783195cb838734819329444fe8bc11aa2032451c844514ae539c52a8b8915560c5c9744d599cf220b450f939f19ee187cb148656819329445e08d5113fa032452a4d5194aa28b42c0905b1342149c6a88a392696110421b94432c762a0c18390d324cd3546222934a99ef1a8c0f84ca387723b2a63fcf7d1cb6485a629c0b716dd2f064448bc11472310e7be84451cb6154416c80b716de2df44244bc1911212243188a55145a328c2178bc10b02416c9a589a097832954bc58a50975f14dc0a6814923e612d40504aa5aa96547c17f4a8f814e153a4a6c0170c5a202a25cc1310a863acc04890ff0971142681f8f450a1217548f1803d1429142650c85d5144d07de552845d19ca14ca082c46f020905c630f902b0e2e542432b9177088610e403b894d101504ae0b881f70256131630f86b908021c5c5e541f782e21ae42c78445127a310c8d38731092e387428b9066834b0b1c3eb417182e20694bab963d10f607dc52b41a582e2459c0b89757098a0694095892923ea)) (q (ReplayFast.packedGroup 6 0x256c3ec8ad8913f0a9444f48e9970a306c4bb804f2b8e23a44b34c1b809e2a1a609c6bd036e0b6c3e98bd1986a510a5c2c07b129e1f643ed897f12d60e5459ec6bd26de06dc22282d90cb52b660bf91c912a523a603d894f054a16044a5889f867a3a923b4c04f2b6919c608e805c8c8714b4bb044c5809e2a0a20ac04f2b8d05fe0bf804f10021a2403d894f063e05fc02795c70fb6237c4b541ff8ba6175c47441fd863e1af446f417f8ce205fc0fe895e82ff15e403d894f063e48244b385331d6a3462027c07b129e0c1c4b3804f12b60c64186894b12a60adc0bf85790af6257c0fc8d1882ff013c4ad830d12a610544c18319129607fc0bf895e882b259c03e8081082a568c4af4451903a215220ac04f12b60c344a9831912960c1c03d894f043f482460941ffa086259c03e8081130623a40ff8b3d12bd07fe027895b061a254c18c894b02ff347464e83d9269e3f6a027c64312ee05fc4bf804f10e6260c0ff895306261da44a541ff83fe11420bfc07b129e05fc15b8ad882ff01ec4a7864312ee259c75a8d3112d606dc18393bf0d121a4499a896e809f0e5403d894f009e0a7c07ecaf11089013e3218977060e01ec4a7806300c2017c0238043008a013c4a9831312960e54206841502fe3ecc44f84c505c60b6c07e82bb043e53aca1944c580f6253c031806100be011c0218045034206dc61e96f8809f0c1c0278395056e1034a1b8414809f259c03e8081170a013c4af857b0c19114626290c4809f01ec4a78307241214cc7ec807b129e2f444c18307009e01ec4a780d107ee596c4b1943b12cd013e06883f7241214cc2068dc11fa63de4588804f015e13fc2284bd18792363c4338dc10a06507c7299338977f2e64a0f4b858ba2363c4c185d721292d0640a8b4095b3254c1898f8f1295190e03d894f0ed2252c18989530c8625bc3c5c1d924f6066a321c07b129e0c1c3b4894b0626254c3c5897f12ce3ad43f9806300c2017c0238043008a190c2da896319d2237c31f96f88f170a94a18839510fe30dc20a83c725911da603d8f8f129d131639d807b129e1cfc3a2897312de18943588bbe83ff01ec4a786970d2225ac542896e83f325c40d4813081630a7c0e894f480f707e44bd807b12be02c40fec57b12cd02c603d895f20861e2a03dc1f912f601ec18d894b0622254c5c2830700be018402280630086011c0588d430d2a07b464e8f39031a43344bf87d90ed101ee3c5805f00c201140318043008e02c46a181f912f61a5403d891d12fd01fe15f929680f7259c262805f00c201140318043008e02c46a1807f00f607e44bd869503fa071c4a982b703fe068416d83211d72252a47ec2b7072a4eda3c5c9830f1625dc47e935312fd23f60fc897b0fb2017c030804500c6010c02380b11a861a543b44791856e34e23c5c1f912f61e2c4bf88e90f22256c4b385b51d6a41923c8c1f912f61e2c4bf87d900be018402280630086011c0588d43062e2a1a3c5c98312ce1e2c4ad81f912f62f1475a85b320c91e2e0fc897b00be018402280630086011c0588d430d2a01fc03d831703fa1e2c0fc897b062e017c030804500c6010c02380b11a861a540ff81a1098a1e444b582b703f225ec02f8061008a018c02180470162350c04094b9113e1cf4879479183f2332c4bd40539052187c063805329721b9c2668ffe83f307e44bf88fd13061e4439d9447074221ec077886f00fe163cbbe9607101a256c1b58bd08f2307e44bf805f00c201140318043008e02c46a1887b0f2225da47ec05f00c201140318043008e02c46a181f912fe21ec4bb869321951e4634990c483f302c40fc879112be25dc414805f00c201140318043008e350c4b388fd12c623a400d803d080225aa47ec07d010216d42e9860a8f2307e44bb805f00c201140318043008e02c46a186930f22432c4c1479192ce212c47485b510321e440fc897700be018402280630086011c76a8ed72df11e4602f8061008a018c02180470162350c0fc89770d2601fc03d8307064607f43c5c1c712a507e60fc895b00fa020435f914d258e23f44b3894b12be260c2eb936a8c8741944b341f983f20c1c18a9683129507e602f8061008a018c02180470162350c0f6959d2b6a0dac1b883a112ae0ae40fc8953075e260c321887510d2219c74f941e83f30ae46638e1b031a079403b827b100d02c63c580b12eae25ea058c1f9056e254c15c895715b201fc03e80b11cee256a3c6c43f18fd02c63c58333183607e415b89530572255c0228063008e0184021805f0162227c0f68da312fe0e543c683a1076a260c5e288732b2d1e363e1807f01020e543c688430de253343c889768f1b21cc43f898322ae25da3c5c1f9056e254c15c8957008a018c02380610086017c058889f0f161e344bf8dfb12f61f0c7ef895b10e621fc4c18977076a455a7efc1f90572255c15b895315b201fc03e8e7787460fba6fdc92910fa21bc4b1895b1306259c3f5800e8f1b0114031804700c2010c02f80b1113e01fc0408dfb205625dc07786f50f191e2e3c5897b1cee306c56c88009cef25ec338c6711295381621b85489bf725ec6d1c7d918362b64a394c1b83f207b46d1478b9bf607e43e9804500c6011c030804300be02c444f81ed00fe02043c280ef18361e2c6d1c68902e9306e37886f30dea) (q (ReplayFast.packedGroup 6 0x298c7268e5b121e250c2c097768abb199c2b0893f0f8600bc018855d1276259c2228595036206e4029895b05862cfc491459580a616544af49678d6a24ea4afc561127e014c43f89430fb2199c4b3843928860b6c183895e92cf196c32f87d30c46188439880ad05c1256e1988c130d6e06dc2ca466780a6158449f86890d221a54346893b122624bc0db83311826165696a81718e463a8a029c561127e247c4ad894300a6245c1868cbb125e05c434486910d2a24ec4898721036e41020b8c91f0ac224fc0298917061a1f0c017803112be1eec333405392b6250c48f8561127e0b0c491802f0056259c4b589130d2a014c4388d0b1275014e2b0895b12861f2449788890e42014c2ca891a80a715844448947127e25ac48986950f9224bc15b82c31246256c4a1866100620d1c6e6893717ee05c429987990362014a4b5c96b12551da63b4893a92d70b0c49187c9125e256c4a1896b121e365c051856112ce24fc015802d0b0203c24b5cd97063e482429996ff014d259e48f893f06320c5c487919f12251f262b0893f0f8600bc01887c892c70ebc081495f8ac251cc49f495b8ac224fc3ec88290586248c4af8cbb12b624ba4afc91f127e0c64186890f122e34747ed88611109256e2b0893f058612f4a3995c70d1215e44abd20712a7111416c854e8ed31f0c3b4494f8af21a2434a8913097a33a2320cbdb122515864a789470fce158449782c3124600bc01886410d1e4344489494f8ac224bc00d886f10ea249c4a1892b010e24ea2b0c2c3124615843f7891706463b522b0c561122600bc015894f128e21d443b893b123e1a4c850961b121d253e4a788051279253e16189230b0a00bc0168b6917c60c1c19a89171cd2247a2b0c2c321a2248a0dad041036a2bc2161c2c3124e14743f6802d006215842e9892a85871fb401680310036251c161893f125615ec655494b925e1f2634686408ed300bc01886912a890b0e00d89471256175c3b487ed005a00c42b0855f0f9215f44879539122e252c8a68341058624ec49e8943007a24ba4a5c9471802247a3b4c7ed005e00c4344855d0ed21ae449f47698cc21fcc0f889270a3a00b401884c522091576320892e898b15ec49544158fa20f763118621151d0d0e15b81d91ff60c7c5da8ee128f20b720ffcef9104e28720bfc3d706c60d8408c8ab1046e0206578884680fb1a2432b8a5e80c708fc11b8123023212ac02e406180e601d4403936880bf286443d8a1a808f0d0c35786250ede017c4f080470036018485a80610d5e1dbc5b6862513c21a040e9801b00c627b450889c3200200240988ba680c701843b78b6d0c4a278402380630fca26fc4e289c10b6a37da031c06116da011c03189ef00f7428c4f54063808e01ec500851d00c61abc3b78625008e28043f880610182327c33f407b80c20c2c3578b6d0c4a0f7402385b52146018c88f85d10fbe0e8404283d720ba0022031c57923510186357876f0c4a278433f80470036263c4c989890fe2264428e8449235215e42ae405f8cfe2c2455f404f80b62542023c6250ede4232022cb9922dd010e022894b008625ec03d968d129d0116023895f00fa02040228966808f01ec4a7804312f60ce403d894f0086397c4bd404583fe4daa021c045008e017c0308063008605fcb7c804f0d1a25bc4b387db15b2257c22e868900f6253c2c180cb2c161052027c045008e017c0308063008605fcb7c87db009d05fe03d894f02fe13144b9861f1bb113163b4897700be018402280630086011c4a98d430d2213140de87c31591254e0bf83b8809f013ca39417f8ed225dc031806100be011c021804502fe10549458c1b1a8505fe03d894f02fe256c19881b70fb2371c629897e82ff13140de817f12a6013c3e189631c5e255a4b1c96b12e61c644b1496b8de21da44bb807b129e018c030805f008e010c040804512c6136c6d38d431db633424b1c07b129e06dc2628c85236a0b641068a7a8ed3258c4ad8b8513061da43ec8da312fd1da64b3896312b601ec4a786b702fe254c0278ad912be12f43b483a312ae5bccae3807b129e15e42c0894b088a065c547496392ce01ec4a786b700fa02044b1887f12fe1f6456c895f097a160c222933b14c6153c31186210b66533c5ad860a92c701ec4a7896712d625fc3ec8ad912be258c62787309a6b04845814c4f8b0611142048efe92c7259c03d894f054a25ac4bf87d91a6a2b644af86b7098a3aec8e2929b0f6a394c4b18c4f16831f44299818d0cb1258e9a7965b201e260c4b1836b1681313e62892d5189d34d603d894f0d6e1c8c28b87b492d701ec4a786b70e4245f470b8b11108523a672d8551088e10fc7ff92a0898b05fc4a9807b129e018c030805f008e010c02288e912de259c4b596f90fb62b644af8b2b25de11743e886250c52189c262897723121d9468091b9130647a42bb8d3512ad2b662bd841492d7259c474896f00f6253c30e8b2b12be15ec0ff8fb491d301ec4a788e912b62b643618967170a260c69c87d90fb625fc4b58da390e2310a69cc04f00f6253cae394730af216042bd868d1296257c25e896b19d3065c90384450c462a3a5c2c17f12a6013c1d795b495b301ec4a78b8512fe2b643ed896b0d7a06dc22284091cb6196c61bc2d90aa12b664bb869115b2256a5c2c9770d22) (ReplayFast.packedGroup 6 0xb67c783330b2202d4aa993c5188e26941b592d51372206c22087d91c4a154a015c0f3127e00ac48f802f005a245c188831312263e3c487402d81fa00bc18380f3127e00b44a187d90056247c02989330ac2243c18d891300962a1423a892f2f0a24ea07ec0f3127e03f4262892281fb24ac015891f01e624fc2c08e4d121d00be49580fd122603cc49f802d12861f64ae38581005e243a07ec1f701e624fc01689430fb21a6c49780fd207624aa0fbc0f3127e00b480d8942820706e42a0865c808b3134006402d80a624cc01683b9125600b4079893f0f86014c4998045124e14a49a280fd0af2087a022c02d0e4224ec38b89370056247c0228873128e03cc49f892b0f863a3207ec0f3127e12f4491805312661874351933a808b00b4015891f00631cac588872d01f900b6015891f01e624fc016803112260c6c188890f269a245a018c3f70062243c015891f00a624cc1ca804b03ee467caa983432b96251c491891b122e261449340318056247c079893f00a624cc1898917072a0d0a016c02d125d00be079893f00a624cc2bd8044805b03cc49f802b123e2b8c541893a805703cc49f87c3005e00b40158917061a00c40f6892b02060bac65f83a10f7e246c804890f016a0a744a1838b237e45a43b18896853b03cc49f87c30056245c186892b005e00b417587bf2012243c08183af128e014c49982ab053a24ec491876523310aae079893f0fb200c40158917061a3052018c0f3127e00ac48b830d122600c4487866701e624fc0158917061a1f0c017802d0f7e0baa018c0f3127e00ac48b830d0062250c49580531266011414ec0f32cd224fa018c29d128e006c49380f3127e00c48cf892b1b7a248a14ec02b122e03cc49f802f005a258a022c0cb124500ae079893f008a1f5401583170632244c0fc890e8057014c49980450262077c079893f097a1f4414e894707d200bc015851b0afe243c593893b0556244c34e8d0a85571ac401f832b0555146e02280f3127e146c25e87c321790116022855f1245011614e89470c8203cc49f892b008a321c487404580a624cc2c38fdb23fe0112320c0f3127e014c49987db1b6624ba14ec92b01e624fc2af84bd1246014c499829d0b024084487429d853a244c015802d0ac23f74487456181e624fc2af84bd1246014c81089328abf03cc49f87c3125615ec10f429d83fa24bc079893f0fb6014c49981d90d6214b414e855f08b6115c2b08641121e0cac55295f50c523b82320c92301e624fc18c8d368ac3014c5da89328abf014c49986b103b203cc49f868319ca1a1431286270e7624dc40e855f2bee590a2afc0f3127e014c49980352bea4624487903512750a7602989330d62076459a845d1656339414e455d9a1e462497e44138c3a05d4a6b96b12b890fde02986b1126507de43994ea81971ac422e858b019503ce079891f00a649b449940f383ee248c029893307ee245c49580f32eae243a10fc02d0062157c6c685d7043d03ce015802d02f60c2c2be80f287ef014c49986ad03ee248c015802d258254e4489890f125615f47ee421f9e82251a0fbc05312663f8c029893303ee087c49389290c4a404a10fc1f710fa247c437894710f624ac0298933103e17543568b691802245c96288c283ef16140fb892f12861f740298933043e03ac49d421f8f0a014c499821f123e21dc161c6ad2e7a352c7f6421f83ee24bc4a187030f0a1f7449583e9110e006c73c892683ef087c02989330d4218740fb421f922e087c02989330cee469c161906b128d0b0e10f8335123e0c1c017802d21c9087e02989330b12424a029c21f07ee1fbc48b8323043e0b0c491805316cd0fde10f80530586248c1fb8413125e1a3cb24891288270b0c491821f00a632021fbc2c31246087c0298c3f0c263204497421f80a624fc10f87d90fb6250c621892e843f24fc3e180530586248c2b0894707ee1574487821f082624dc30c86410f92252c489833d122e014c1618923005e00b417582b10b2a246a4a5c7c30d2a30fa3e4cc490ed3362c5cc46418586248c7c789130622190210fc55d121e24fc1618923123e1da4183830d062e245c10f89128ed31574487893f197624bc16189232b8e253ca39455d927e15844a383f70aba199e804892a88271d7c209455d81ca0c4c18c831b122e247c5ab891287ef24ec1fb890f0aba2aaa1fbc561128e0b0c49183f71226083c18b8311123e19065e4891687ef24ec34882c31246162c2b0894728e60c1c320891701a2257c29985711a320fdc5cc4641a3923e3c48f44139e6e104c433459586fe0ae4875957f173115863b48595122e190448783130ac119062ca89170ac20c34188891f1f1e244a2b0c641005e32ec4978595122e1f0c01682ed075e15822cac6670586248c2ca80d112961f54299895f12261a546e887c9060e0c047c982c3124614cc0178cb509f6140c49b8b0d2599257e19592089297165416189230b162a2422a8459015e1f24489832b24c64be468c47c98cce165416189231ba20c1c18b8fd325f2247a333c5950586248c2bc8667097a357422284551ac22a3a333c7c3005e00c44a54595921e1654489831b0aba37422cac90f0aba2aac66195c7127624bc18c856192b6247a2aec5811255014e49587c9125e15740298561127e0b0c49184bd0b06))))) (q (q (q (ReplayFast.packedGroup 6 0x6a487f403b807624643008a8526c604a423782b9128a14a400d81f10fae5bcc78b819d292a0c1c1988add077e0fec1fe800d1d7a249c14e9490807724643008a8526c604a42378a8f003650942e882b9128a14a455f807704722b747c0806704ee1f5cb798f17032618a4a4a8b09060e0d1417081f10446028c01d80f1164e2d2c5c2868d27ed2e164cb857f14092d2e4ca857f14052c9e00d961881e35a2c4ce8a0b139e03040784abf857214a400d8f6726d12a3e15c801b2aa602d442d82e11d5a063c9b4446f92322a14294931f2cb624643008a8526c604a411c8add04ee0efc2f5894500ce0ae440382b90a521f5c78b81930c520d1417081f1044615142378dd68c03246454290a91b0e14a448c8a850aa20b64a4a806d0c52066405a801b278e0ae44a280dd0c020dac1bf82d306022b22300c9191b0e14a4542855100da18a47a980b5128a03740f88193033a066400d8add0c0201dc27a849100822d2c87f83e48c0325143004a85a4e217042ce83871e06430c0364919857214a448c87d694f72a1452a459b8af23d8c2cd491994f6174429486270c42108454785510a9202d42bc8abf164e24641e793051661246629484210aa202d421585af0c4e07c415c8945001a596c48c80831a26010418f8b4b040a0bfc1a882da96db0ae41de837f063a52ec56e82fd04f63b42593ca47147e006c6ea8a54957f1884a4a862700364f1c55f836b06fe2b265848023105d2afe2108529151e15242bc8551016a1884a4a8627003650a453d85d1002e4f1c55f8b2704862b741d08ac916b628ec2288a4296b7330c1c74ac9803650a4a084abf88422a3c310862703e2109c53d8945157e2b745648b27a152006c7564ac98a52154405a8945003600341f2891918fa469255fc1f100360964129822f001a596c48c85030f5e192c25c83e7207e35cc78c4a8f8c4229ec00b82b9128a006c2d992710b8216741c38f03281a58b405a8255236a2a3c19894fd2e8d29ee15c894514f62c9c55f8ac8964f0ae4ae7972d070e0034b87880695930ae400d85b324e20e1c42d8a8f063e5872547d49516b6294c8e189b91f4a267a53dc2b90a52508c15c8a8f0a5216a455f801b0b8216cc564842d0c4e2c9c0388a7b16b752549e38418966349fcadf4b278c4e52549e384191613525452989fb15f7274451b8ad98bda2902564c2b90a52109c3eb4abf8a522a8631087d6951f0ae42948aa0928b14a40398127128a005c54782b9075605ac2d88aa188561f5a54dc5292cb62a849614a8f928a14a4b8184b50c5641c493882370fc609948944a8d87a20eaa544c7d308ae3d82542ca532aea477a53dca53238655024a2c12714f656e400d82c721f20f044a28237070e018253dc945058e14a40b581692b7a2a1483849458a520b1c03a8d2502d6049c1b48f6723d10f8675f8a46835f14a41f081af128a29ea542c12706c643e42568217175e01724a2c9452c262b1cac19568928b005c1f081af024e01cc15c83aa87c3049c03985292de60f8493895b920e205ac4a2855114f612a425a805d048605248944a7bade658448f449458a5210fcb08936287c3049c29483e1087e0b1cb0890d521f10f86093958b003604ac0938529074205ac1e883e1160629ec72786a10d664e144a295810ca506be093816b2b7214a454281af14f607c40b581272b722a1468b81af824e05acadc81670a52579486a843f2c260b1c0d780a0950b049c0b58b032b7214a42a38cf714f701d4b83977f0c4234924f0c7e71e8e0c024c2c23f2c7d260e9bf91b3046e04a4a06497f90f2367a4bdca291416543c2e9801b143500ae50588ff133a3bac01591d092ef14a457d4973839211345e1496f93e2488c510496b94224c1c4f64967a8c228aa4b1ca3310f628da4a7c06511390606060830f05d9010e0218a8c805700ac021818088fb010c23e436d80560db2218c043005610c24a5c043005651b21bdc04306f5251e021802b2775044601580430221250e0158043224d0df6021837c912b00ac44a401f8056010c00f470580861c12226c04308990ede021802b076d24fe0158f8a912300ac448493b8056010c54d4065808600ac03248998056010c44c404980860122450c0431141224e0218892913b010c44e49378b862c5c59890a492670c3c4d889af007a26d2497c9ef1de227aa495c37f24c1249e2bc91d31dd5248e4fd89b9199628da490c193031e485c4a6491f8902406a48dc961099e253248bc16321c11f2618087c905f9244e18091f105f901ee03d898c921f3b245048ca5144d230e0b2941e90372c8c70d87c987b60372396cec713c9199e9f282fc8c831b0c246458b8dde13ec92545618d6218948c7455f8c4e18a48dc451b9af21754697402d9c9a00b20ffc1ff2855131634a8a3c808b21e48de804487ef58d42b94107814e07cc08342eb8b1642e422e89210ae618a40f9402d81e600b2155c87900360ccc1bf82b916be0f0c1558ea902fa04b400980a705b90aae1bf92fe853b1fcc3fe85f1136a4484519402d8fe602d4199859100a6311c07e92d50882153c09892fb292a00b410fc7f32b8e30649cb41f78b2203f602993c481e700bc9e280f3062227141b5837f072a0e444e887d91fae4a0c4e1402fa8861f542c8802e81e716440168053a8861f54017c0b523e9) (ReplayFast.packedGroup 6 0x4d486f824d14423c2432483a11c6a46fc15c82591a0e1b6c39946498fb628cc18c87f3227a26bc400837d8d12297c9ad845d0ef643ea126c7db13e21d044e387c90f72300451c41358fb61d044e384e526ae26544f88319094223bc07a87d9169a1c449a981351462288451c849b02f619241d7834707da0fbc126837c8e8313942aa84a10e822d3405b858320491d063ed89f121be1d043f9888919f523de55896e28e83149c9ab87f326a6437c3a08cfb173217d4430930523fe57bc02086c70b0633b42a688b100da15b40a747c98fb627c427285d10e831f6c9ab899506322884784817b0b061f6c9ab89950a4e15342b880a31fd1192e784880089cb03d42cb87db1f561f6c50184a101ea165c27282b90716192c9e28a21132a1f243a048bb809617c23e4c38b1fd650c498783bd29762ac48809219237d192e272838b05721f6c50184a101ea165c3f984990c961f245fe8a211176265485189c712ba2ef41e9808305fe0c1418f8e7d04f604c474b8ae703c922ee1c58845057202d4a20963b22d204c444b91bf281a217c59d8b0d1c8d1f26325838b108a1fcc42588888c970e2c42282b90fb6280c2cb87bd0e521c9c5a688710e221fdc3d087a3174202dc51c8a5b0bf23214325899512de271c18f9265112e34a40c988070a0a39042248d5f145d192e3ed94412c76216c69487d10d024fd2272c7f30f922ff45e284a101ea192c5fa8cfb09b6139405a86cc89cb1f6c5a584e51441192e3ed87f30f922ff45e280f510e2288452d84e58fb628cc4f88a030b2e1edc272899529f60c6432544e58fe658ec01784c103f21392457c02f28811f263ed84a10f9227743db87b910aa25a4a4d9431138d1f263ed87b7016e2ac45a690048e471f6c51c8a310f6e400a368c7db28c5192607a87db13ba1edc00789f0894303d42cb87db162e128486f8faa89431f6c423839513e22c5c5ef80f50fe61edc25085fd29362ff466d8a211466437c501864914b6130432546cd8b22154a325c7f31b1a200405c8a5f176a17c2324c7db14421fcc24c89272c7611044ca84df02f63a52250c7db108e0e544f88bdf13ba1edca2580f50b2e1f6c423839513e20dac58b8cdb144228cc25087d50262149c52d84c10c0207e4a7d831f03a21f22300c7f309cb17c440044c18faa0c6418b899503f226ba250c4410fb6154405a8cc5132909a631686ec8207366c7e0886d060a0c7c33c81e481eb1f6c24c87bf0f72040c07a8269003614a42e195cb0b5e0dac08784a114722f7c1ca89dd29360d2a250c5c308e72c5c223847284d303d408187db0932284c13484739efa396c2a880b705b24a1432e81b90362017403684df08e62552134c10301ea1f6c5098e5b1e1903d608187db01ea284c125ce5b1efa3c4a0d7c3fb0caa154207ac7d90fe6126429485c30b5216bc07a8b6f2c521c8409e864b115e192421f934681eb14a424c85c30b5e16a42e8801b0fb61edc51c80f5160a2d344f88121027330bc4ee40f58fb6006c51c84990b8614a42d485d10f6e28cc07a871d2dc503d63ed8d7b003628e429484990b8616bc2d485d10fe6222407a826300ba36ec09094312192277207ac5c30fe603d405b8d7f22aa10dca2141038fb2287424c810302721f643ed8a372c52292400d87bf0f7206bc92686cd0e621c8c05b8d7f087e1954a218c8505c2279c1b58348835f1fcc00d94e70f722ba20abc7d305b2234209cc1030a52006c3ec87db146e1fcc0ab81af24e204e49d681b90c025a940f886210c46197c2d895132d4506be9c381578206174409cc7f30036539c3db87b910a9040e3f9801b29ce1f643ed8a370742092c09c810302ae5324a6d831d1f0e06bc2e0927103724f320d7c529035e53747e041af99ee4a120abc529007606bc755861f015223d40064103874214a408185a924e206e4abc82d92d49040e1d094c929b60c7429485a91ee649c47e0810282731f643f9801b29ce092c09c815684970ae415b94da82af006c3ec87db146e58a452487f329ce055c398924d16a1055e02c80b71afe10fc32a9443190a055a09cc7f30036539c3ec87db146e174409c80590b8a02dc6bf8d350caa055ea3a94c8827317441d087f30036539c29487d90fb628dc39885a90b624674af1927111064eb49a5825f04b2398456e8411299100063488001103a1d143f384e510a100063f38cf10d2209a447b8157113222ec49d87d9103a1d146f486d11d1220b409c824b098216644498001094123de40e87450fce214a134c7450f1209a465a48f382523562300c61d2d490f8607783e088df188431180a687f74a7405b88e8853b0afc546800c84ef06dc18f81712369088e48388f30e9e23da01dc919057214a400d85d1150a18049b18129007646cc1bf8357088e088c13b8df506a20ae40c9830505fa204c9d88567010509dea4a836b278e09dc0cf8629159109dea3d949503520b5c2a68a7b0af229a4ae342238c022464542936302520ae42949390807709dc48c8601150a4d8c09481210076557c56e403b923218045429363025211bc547803b063e010400d808304460ae42949315079e573427f84f50fae2214673819303e20b846758545116109de48c8601150a4d8c09485291e2d088e1de831d1cfa0c0a01dc9190c022a149b18129057214a455c803a81e3)) (q (ReplayFast.packedGroup 6 0x20f40d994fd139e55d41859026853715342a78af1107a10dc0d992a0800f149c0c286890f0a17c4632837d14be160c55d8b3502d23f94a3c85610fa615342a79289000e172c0388888830b20a4344887b012e2d94004829b16c24344607886f030a04acb1e83a9057a258c51088cf135d0af615e86991dc50af64da868f14790a6e2c7829b0d122d9443d87bd1ff2203c5a38be302560cec0c282e7057a452c76442e793521a6450442bd85ce289c732857d05790b9e34c913f2446268a14dc68916ca20a44b18a030b1e3fe44078b4717c628e419d914b037f25bc4e341358d120a6c3ee8135292a06fc4e382e706722d1c5b48e750af2576c4ca87dd144252543de82e9244223ea173c7dd037e271ca4a89af05ce0cd419d89950da228cc3498a2f2c7a244617495da8da3525417381bf0d120ee63ee89c70f7e1ee43ee8335067626544f882e914062d8443a8a390a4e0c1c2c283af204d0ba6510896f214604ac00d8a1285cf1a2484b41bfa92a1a240c141358d1206fc3e480f5122226dc0df8689088a1c8c09a80b705b22f2c3988a4d0d2636cc51f413581ea244434486d10b222674514858312f615e42228723037e15442d982e70772195c51f861f0d26291c526860902f627e409a8dd529cd0b9e2d980f514524674a558d1513f1070e22287230aa241048ce82e0837f1a2454280c58b221b42061c0b5066e06dc6e340438f7e1edc17382e9037e070c06180c500852a1607a8911139e267407a86890f7a1b442c18579141629fe4bd8ad694f744644f24a5b93362824a938a188c0f265c50a90a313910406080804085371a2407a849914a6296c520829b14f629fc4dc8693149e11146f58a2b150a14a453192070a9e16cc3108623012216c405385d100821e1c3038496950b111483d8a4901ea294c5158d0914ae2904a078a1c94ff1a244078a41053603dc7e58e8b1232111420485491dfe0854200801b0b9d085622284dd09aa08548204a7b81ea163c529429b946e1a2c347958f053626e252dc0f514a6296c2c7868923522f8c40790f706760cd448c958e94b703d44888a5292332b4453f49118d12241e2c786d091ef06dc8d483391b4e15146e348ef8a4e02d4190858716f1237e35b87c9863e237a328d067279904d615b831d1f0e1cc43c88d9729564bec09a92d50262154463b84d5295e079209ac447087e4b5402e94432e0104361ec891081eb04343ec87db026a28dc2228a2b01ea1b4434486510d7a1d0405a805305c246742a94741933e1604adf46d1888a1c8c2a782d9240d03d609a87d9021a1f6c51b844501ea165c2bc85830b223fc43688ecf03fa26e4adf86890d3a1c8c5278551016e1cc2391c7d1183e04c2368c0f50b2e04d43ec85831fe228342c8810d0b66150c8ce86d10fb228ac3c38e428da304d4a558ece8c8b44dc4e8451b816e0b649e9805c87e31f445398130821b1f6409a87db146e0ee4520816f13721a54222810d00b6146c0d88b3f141a0fc405a899f0afe56fa1f8c7d90fb628dc0b784450a3606c409883b9148226e434a83f10a9d146e3ec87db146e0ee4520816f13721a54222865d20820b649af8645060e309a086c7d90fb604d451b8445021a146c32e86498fa60b64170451b8fb21f6c51b83b9148205bc4dc8695088a06e40d8805d02623bfc1f8c5790b2256fa086c7d9026a1f6c51b816f137211148d992d5021a1ad49b890410fa20b64921855082df06dc35e9040821b04d43ec87db146e0ee45208a4f25aa27ec8d989e7126a274496a89fb05220c5c8d9836b26920fc41d0816f0f0e38fc05a8591064235bc0864135826a13a624c81388943396c25044738b2e1edc3dc85d50a36214209cce5b188611cc72d883b0271128609c8848835f1ef42748dfe82732dbc7be80b7035d04d63ed81391466192409a8a210da227c42508a5b01ea165c7d58a030b963ffc2d987f31c8605bc0178c8f10b617c424088008c931f6c09a86d113e2128407a85971f5616cc32446d1826a1f6c2508a5b01ea280c51085cb0fe62b8c51986d1132a428c3a089c68da32b8c09a87db094203d42cb8fab0b963ffc57884992aa602d49e283330fa648fc17188432a1221cc39144a1826a172c09c84a11c9a1f6c51987f3132a3c243688741856e01c44d785f119791b464ca8a330fe6271c189880114be17c455d8b3500e213960b4809889431f6c09c8a330a4e04d457885cb1ffe17342d980f50b2e1fcc4f8824d0ba23d141be84a109ca02d48b185870ade15c420d81f3288658ba272c7db13e226bc18b8a330fe60df432544a18fb6467c4ca8f09247909363ed89f11442165c3f984a117fa1394126437d86fa17c2272c527016a458c229802f086e01cc92f8d0705c204bc0c98b1889431f6c51987f30f6e212c6788889091228c209cc7db026a172c7ff8af101ea165c3db935314723d1457189f1094228c427281388c93093451044e58f6e1ee415c8be7114d12863ed89f11442092407a87b70f72127424d86d1057255cc13885e510b65be44ca8f0902ed09364ca8f091a2904d607a85970942139409a8ae30fb62f147a287db178a28e451987b7049a271ca1880b711ed09363ed8bc514721edc3dc88550fb62f1451c852707420ed44ee82b9170657742c18914826b1f6c2729357132a12844f88741138e) (q (ReplayFast.packedGroup 6 0x20242c7963d02ea3fe439187d702563cf43129576930339945044723812e170c49485a90e4618947978c44901347bc07047238b86354229ec2f109d203848f7815485e303843db87b90fa204c417881df0b1e1a047fc873b0256426c42842f181c2163c29480e10f6e3fe4404812b213621f404b8f9e8457149c99d40e18e4608ac3e986290c4e1894036847305e203d411586290c4e01b43e984990e4604e44fc804301c214f4165c2cb0cf726740368fff05c206ecb1b85b3145225ec7758d1485971f442e582ca8a7b1c8c11586290c4e01b43e88fa3068606cc7ff8af1059711042a840e18c4e18a43e983212bea4b64484404381ea27e45058625148e18a4313806d0fa6126409c89cf01c20b2c4f2838b233645a4a208307136e06ec44b95791bf20e8402142cb81ea273c5058625148e18a4313806d0fa6126409c83a30596043c29e8d4705c2510418389b724ca572c021ca1b093e1274021453d81ea273c1d187bf0f720dac1a542cb81ea1f444bd8a0b0c52189c03687d30f7a1edc05080b905963ffc2e589270ab50b2e05c87b71a8e0c1c65f40e181ea273c4fc8a0b0c4a18a4313806d0fa61f444ce82cb014203840b391e914f50b2e07a89f90c52189c03682cb13ca0e2c08e91691a8e0d140d98af100ba494c42342cb81ea0b2a178c22b0c52189c03686250fa61f443918473028618a4313806d0fa61f442e585c30b9a2bc47ff925d1a8e0b8412a81b30a7a0d1406b80a10cf604bc8df880712ba0bc423295b3111119ee314862701ae1f4c3e8816302ca0c1433d85768a7b189c31487d103e6407a239c0f51452126409c839515c64554a188c47066206ec44b926524ba572c59083fd143629548df847284571c8c11589810a7a0aec24c8139150a2a3458b804b24c92a363918a850456260429e82cf0592173478e8174950b1c8c11587d5130214f416782c928860ae424c8a8515e206cc0ba4a859ffe04e42a88b1719f6106c91f867f00ba1fdc78d8eef11112606a2187d5093210ecbca453d8456510c8c687231ffe14f4171822b01ea06f44c089f9066205d24c0c307056e273c15c8e2d13c914f607a822b056e273c15c89e52886126405a899d1302282c29e96929303118c21b8f9a8a7b08aca2187d50e4612640ba804b162e151cbca422b8e4603d43eb81310a52149c546822b1ffe0b8494e853d2996017412c819f03a6077c5808bc5150908ae5468a8f01ea1f5c2938a0b0a5204c439187bf0f6e172c11581bd03a606540ef89b729c2273c4f28a950aa602d44c04a9581ea273c3db853922aa0b7c4fc83071c5d08ae3eb8131151a4a7c07a84990e4604e451a819f109208ac42485cb2562211c5ef8395255e2aa4444422b949a1a0439d822b0f721c745858a46951b2a3c3eb81310e4606a40c681ad0d062bc45468553016a02dc16b804100ba532c26b8496951b112407a852714161ef43db8a8c951f03d43eb84990e4604e451a8007085e14ec54781a108822c5c378863a951f14fc39188cd05c11c8ea4a861d151e1f5c2228722951f03d430e84990f7a1edc3ea944312aa10fc2318a0b0892196c16482cf16f22a362bc897b0ab12a164e78a0b278a267477580c123a117c6578883d2c5d04d64688af0800f001c274813485eb5014b1542e7887e04c40d241858bf6003454a8868800f04d434480f5030a001c50582e714aa006c9a98a1b149a297c2f882f523ee273c467896f81ea282c4ce88fba14628a2467c0b5066e164401f963b24de042217ac5cb1ffe28a41a182f5139e1b46851899c85cf04d40c280f5000e282c51a868909321edc17389f90da226dc2f8868f149a28fc0ba8849119e170c2e68af1145225ec47d961701ea3ffc24c87b912de4a1c0988c07171a273c1d08df52a5a55e24b7d0c31e0604c403689638c4e5e5247dc00701ea04d40c288cf12f60b9c51486d10be2293424c8a35136e21247ff86890d1e28fc0ba89f914161ee45f98897227227945f491be919f04d424c80f5030a1b442f88a4d146a26dc4248fff0d1e28fc17389f90d121edc46781750e522d3405b82e1037634a431487f70d01233eae58bdf143622eea2e8a289093172c39384412c011b4607a8135030a0b9c00386d10716279407a8848915f1f540fc484993f20ea450587b9171a28a2368c0f5026a061417389f9000e282c36882f501ea282c09a899d01ea12644248a292446273c15b831f29d20b7457880b70a8a2d34b00805c909321245149223139e020615b831f29d20202424c729169a2bc405b854d026206a494e46d1830a27e434487bf14be0d0c4e782f51a22267217ac0b5115d0b9e09a818501ea001c17a82e714350bd61ca81852b962c1452688bb14bd0b9e0c28395141628d434485970bc20b9c4db85f10d1e293451f8175278a267443f839514161ef47758ad7139e50c418e80b7169a212457882a318c50b9e0c283951096282c3448f8f133a0b9c43f8a5f1dd60d0c8e880c1139d0b9e0c294eb15c6297a003c135030a03d40038a4d26a62ff451a86890b060b9c4db868f147e2aec22e8b3502d246247f29199121201045fa8ae305ea0d12173c13501ea29341738bf486fb28a42e885d519de286a173c0f5149a149c2c1829b016e2d3417390df162d0b9e07a919f133a293443f89f926a6149c3df87b915e2) (ReplayFast.packedGroup 6 0x420c0fd81c105961c44b1d8a47093e00aa165c0bb292a03d452a87b917be59ec4f241fb81ea02eca4a8005147e001c24c8cb5148e2124b0640bf81ea02eca4a803b1436273c05f8a4d26a62b8ca5940bf8176525405f8af101ea001451f89b7139e12640738a55178a07c439d873d148e1224373883b156258ec05b83451e2907c607a89cf000a28fc00381c38f7644da073c0f5000a28fc0e380bb1c9228d205fc0f5139e26dc05d949501ce27e457180be81cf03d405d9495139e28a401d8a1b22ca29549a980bf81ea001451f81c7000e12643dd87b7226e3c9c39d8938817703d405f89cf0176001451f80e7036204c422290a905961542073c44501cd04e629390a681cf00ec07a84990272294c7cb8a29017e273c05d8a1b01ce154405a899d2152428c50540e781ea28a44e785271416039c05a86d081cf03d41f887d505c20dac3788a530f7220ca05fc0f5093204e4529803b000a28fc3dc82b71f2e039c4098445017e0fc437881c325760b820e1c3f10de2149c77580f512f6282c00387bd016e14e43988ff5149a291c39e8dff089207f40209497091d02fe05d8445017e1542073c1b10262070c0d881310176039c2a841c38c9a366a05dc499027203d401d8445038602ec409899d056e427c2d98a2902ae173c26e83f10cba197c31182d926be4b946cb831d0af227e40bd8b3f038b25ec30440e7826202fe16c8d9a817706c40dc81b7088a03d40028a3f09321ef459f8a0b12f602ec05a806d1dd6444c4aa40bb837203d40db81b1088a2cfc4bd8a0b145204c44db85b30076286c0028a3f0f6e153c2bc8591133a039c0e081c51b1a03d40028a3f11fe1ef405f80bb089a37fa073c0f50262153c2c8899d0af2068400381f10c1203a407381fa83e303d401d8a1b0f6e36320e1c445093204e407a803b1436001451f89cf03e2070c0dc81b1167e04c45148a0b0596153c2c886d0859703d450584990f7a02d4036899d1dd6255406084492209070e07a8a3f03e226dc0e380070f6e070c05b82d90cba3fd43988f26838703d424c81c30cba196c8ce82e10faa510c23b854e838716cc52987b90fa6187c17081c3148e0dac35a8a4d0dea20ca0f8c6bd02de06dc32d919d0c91055e02d8db4807700140f882cb292a00ec2e292710b8206e433688590e6246740ab8bc11f92578a42cc1b9208119b6b14902c80770b2ca4a80f50036295400281f10a5228fc24c85a90ba200ecab0855b8c3e58a4a8d403b8a5216a487e803b0ab3187ca3442cb81ea006c52a8529000a12643db87b90b8616a42e882cb17be43f45588b4d1efd0b2e07a84990a52170c2d485d1003629543db89e50596211c1ca9492859714a42e1849901ea16a42e8801b14aa001451f87b70f720b2c3888bd2859703d429485c3093216a42e8801b14aa0014ab08a3e81c30df4428400581c21ab400240438de209a49fc40058086160c07a866d133a23fc02185790cc2282c1658131031225ec3de87b70ab6156405d80048f3f06a47d142cb80861264165854517c21f5cbca9442859703d424c8a85027219b43cf82b728621f5c4fc86290c4e0b2c35880e08f3f03d4505866d150a010c07084831c6e23ea336c591008511ce1ca885882670adc42d40438266014c02142f1866e462a021ca8d026619b48e985cb1ffe03841788473278a1f5c6e480428cdb03841788a8d093204e409980f5016a001c3e887d5026207e495389b715e2154c3548441149a3ffc02e8b172b8a0b8478d86f113f2063c3cf86ee88e702d415b8a8f10b504ce17880e101ea04cc50585270cda15cc23982b719be1f5a336c66d290111ce54680e1093204e417880f50266282c2938ca315762cd43588169245a026476e87d7068a1894239413385e2155477581330aaa2a3417880e101ea245c15c838b14fe50e447991d109d70f4c2758bbc94ff03d417889cf0aaa26743de8a7e91f703d44e78a1b133a03d447d491781ea0bc424c8a8d08da286c09987b71b1a28a22f8c13100da1532236c5c316fd04ce2aa80f505e2267424c8a8d0272038405c80c1139e0adca1c8bb5060a0c0418e89f9152a17c4236816302664f7c852446d8272245c3e88131033e0b5416881ad15e258cc4238553108a136c2368733244e222248bc7d70c52189c33dc06d014104ce0b18917025e04cc02c867a8be303d417889b7056e12645468139146a03841c59615281a0f4c1e88a5511e617c452685ad148e2ae631287228be344045fa96330b9617342f8812d0cf523ce29485c32b4237d457386290c4e23ca54ac0f505e20c744fc89b709322a3409c8a3501c2225c13e8a95071645a41e980b714aa2ae457896332a0a29342d68a4695730e2c12c8233299601b43138df4952b04e444b82b7152a0b8405b8ab900ba0964a658ae70fae18a41234ab980b6172ca828244952b0b4c547cfff0b964ab2546c2f1150b03843519494901302d44048c2094f702d46d9832110134bec09842f18d5a038607082f110122a144078be323520cd419d8a8d14f62a3cb1e8175222a1f5c00d86252e312a3eb1e89118fba271c488899494f714a429395db14f64452546c33b066a2f8c1dc8918950b163c0704a7b8fba265417489c69013241c07047238ee21bba29ec84704ce2bc2178c0e1298603845b2853d05e221ec24c87b70f72)))) (q (q (ReplayFast.packedGroup 6 0x551a0dac33b1cea11042438c3281a7009c0c4802701a64a4c274887b000a12640da8a2713ee025c244800910de04ac1d481c10e7607343db8def038a4b3456941cd90f61ee48688b8d141107163db8def15a6386c59181310a4e47c20e0c02701a621ec0da848910de04ac04b8009252650d44fb41b5804e034c2748005036a0e84949809709120024437812b1e965444a4d8bd51c3506d601380d32526001424c87b70f721224437812b173e025c004887b0f6e1ee44f98a232612003c2c2846d142904463e88ff681eb4e141f140d3836a001401380f50222034c9ae886f012e31cca1f41b5804e163407a418b8de627c2088c0f5004e21bc274800521a221ec5b383070b0a155449480ef000e025c46292b11a822eac00486f125a62c7c4228af10492062c08881af8f6e54ca0c5c7bb137e27cc89b89a68223062c0888a2f2dbe28ea088c111146239544d94111800e127c24e849b19fe235c4c389a302f604420c5ca15142e5b0c4d540f5804e21ec07a8585118a025c4948005000e04ac3db92e30012161407787bb0cc611246d485d12a2d06262c78c91005e407207ac027125203d2080c445127a420435c90370aa6102408040f59e7a001443d812b0f723d7a073c86f1f8d034e9ae886f10f6061477d80d2806321cc0188b2081c302bc182403b8d7a173401d40bb8d7a42ac627803b96de06d2013c0f50076286c05d949501c229349a98a551452175457189f90f6e009c1c59616804f03d401d8a1b017652540708a4d26a629545148ae3004e039c0c4831f29de0b7457880b7169a211a0c4c0f513f2070452a40e7943617543db82b9056e3e7a070c0270176525407a803b143612643c280e11452039c9588189133a062c578883d29de273c8518a0b15e206cc958883d017e172c2c18477053614642a381af29d2341c0e2806d033a14f410d8219092d07162c1842719da087478f41afa88611547cd418b81ea02eca4a80e101ce2c844fc8a29031226740bd8499162e110486f84df12f63bac74a41898176525407392b1004e233c0bbc0b515e220f417840e781c2009c05d949501ce0cc4015cbc510e600aa073c0270176525407380b5066e48fc09acaf1119d039e07a89f91452009c05d94950076286c0028a3f11fe001c4ce817b01ce1734578919d156209240d994ef04b2291c4e794e1093e127424d830b21462794088c3a302ee0dbc1f640e781ea27e401380bb146a525401d8a1b000a28fc47f80070f7e1ee409a84370882510c7ff80e70aaa149c2c18d070a9a02dc0368ab100ba06240c9819d148e0924a7794e1093e127424d89cf13ca0e8c088817706de0d2a0bbc893116e113c92340e781ea26744fc8a2912f63bac4b789cf063e039c16e413581ea26744fc8a29215225ec775896f139e039c3cf81310aa1039e37880b7156203d4523849b03da05dc07a8a3f148e1cf43c288ff000e1edc3dc9501051e3c9c585889d0316228c0e640e181ea001451f8a550e8a00ec50d87b70f7236b4514402ba81251fa013c0e701ea03844fc89b7017652540159353149a0a4401380bf000a28fc0038499162e1bc43c480bf162e3ffc3e8873b0e7a291c3778ab1112e4a72073c0f5017652540159353149a009c3e88005147e1264073873b0e7a291c38e86e681cf03d407089f9136e02eca4a802b26a6293414880071d3603d44db80bb292a00ac9a98a4d004e02fc07089f908820a4400384990f1e137a015c0f501c227e452a80bb292a00ac1c589e50752009c29387b92a4500ae07a8a5501c227e405d9495004e02fc293813103121f544db8a350076286c0028a3f000e211c3789083226a29343888a29148e07ec24f849d0055038605d9495004e02fc07a8527141600ec50d8005147e2b8c5268bc5082e295205fd2a90261009e07a89b7017652540028a3f017e1f4c0138ae3072a4f1452680e701c229544398b211f7e51fc18e9487139d038607a949515c629340028a3f09321edc3dc874501c1039e07a80bb292a009c5718a4d072a02fc4db8bc5108e295407389cf11fa064c932402781ea26dc05d9495000a28fc4fc8135038a29540f888470de206bc5268745004d06be05d949503e2211c0d78b4d059702dc0a141f181ea29544fc80bb292a00ec50d87b7071622ea0e2c0f5017652549a98a4d026a27e405f89b7146a001451f8a29038a41b43e989b7292a41d4315806d1dba0c844ce81f106d63f420f8c84724ca0b820e2c13501ea02fc3e989b70176001451f81f10e7a58ec52383450c5a18ac636413581ea27e405f87d3136e02eca4a8005147e001c24c87bb0b962bc47ff82cb26a6293409a89cf1602225c13191370e761cf43758a46826b03d405d94951452172c7ff85b3017e1f4c002849910b626740bd8539038a52542e58fff0fa6216c02093530b0604d229cd4950b963ffc3e9885b00824d4c2bc8eeb026b04d42a3918308ef17d49b341358b963ffc57887d305c2497409a854f035a225c21b80d70c5e15c442e86ea859703d405d94951452172c7ff85b313f202fc3e9803b1436001451f849914aa0df40fd899d02f618242bc8eeb22ca273ca1e87d320ea18ac03680d7265a02842b8845902ca17fa0fdc85b038345944e740bf9b3602fa0d7c0f513f2295401d8a1b1416178405d8a35292a001451f8927035e) (ReplayFast.packedGroup 6 0x3bc74742898256002414489c313da459c1288a14851304ac17289ed05120ebc4f691ef135644f4bab89908a7b37b44ff42c99f8e0b244f6887d110221dc20042c99f8e1fcc164812b10ea1ae485091ef008238242228db885cf5c1c32b849705ce31bc39a42e78cae125c2498719210d06ae30f86bb008e02ac32c865703560b9a29cd2c503890b2629e8a190d660b2460783e9109614e490f82c90a7a28643598a110ea654e4465453d8a72212c1f48fc70f0a221a144ca150fce0a22164c53910960fa47e388870cee264450a83e91f8e14e442588870d66287429e89c3119625ac4ff85270b0a2da429f87d328860b2461a453fa3de26ac0e387e7062a0bb405c8bf70ae619ac50b453d8fe638245f1453987d2284404b8f9d29e21d4c2938e5b210113ce3f58b9e89d31fcc704449f87a6219c281960f298e05a40b28f6488db384c605846c893b187c350847f88fe364224dc47b1e460f247bd447fa01645c2236cf3f10ca034c43443cd9f360b1a1e5c2b92275070e03b80730bf5036e4398843108a11b443980db079a5df4422884309ba1ccc12f900f10e646141e583cd283e219c1e4801b1436282c28e897b2812267477581c2879b2ee4af643cb97764964af640db90e65024439884510865df423f83c9139e006c50d899d01b625ec5058eeb1ae1036e4398843108a5df4236847f079a0f241e5925918c2149c2bb809901b618cc66a447f90e654345238a4d147e1cf430c831d0662273ca5489b688db17345b7444f899e483c43343eb876a0a6a1f1cfa7088e01c214dc30f1c4d0a3e8188abb166a1aa43b391ca839b0e5425041c395ae273a0dac9910ba6264a0d7ca2b0fba288207ac9c70fba2742069c0f50eea0432021c2c11225009e1b4827b0755001e05780d7237500160d781b501a6009c002858f038627449608041000e302422286b90652125c0e285070a4e46846b085b3221a28ac3c38dfc800f009c0d780d30386274496081b5000a0c8c15b80070262509c8dd8edd24162b4c14d84210399001e01381af01a6070c4e8858f17c61afc5d582b706464b040da8005000e386c591816701ba149c5698f171c765c6423b8666800f034c01381af038627442c78be30d7e563c5d582b706464b044dc80051482001c24c818d0332065466394650fae010c0a485290a4e2874aed8417025621dc4fd82910f121cec0778b0d2771070e013858f035e06d406980050fba086c4e3899523de2eac5f181c30d7e563c147829b02620f8c5918b77031a0e84663836b07f227c48f383ea87c7001401381b50932034c0d7821b0fba271c8f7828f053614ac098858f17c61afc02082b7064607c400387b701ba01d40b3846705fa06f40c6819518f214fc24783e304d2135c8d743e394622044718429b856e0c8c3eb952f28e20a6c1a5c06d268247f214dc0dd03324522147c58f17c61afc5d582b7064647bc3ee87b70a4e2b4c3eb952f102251c405b828f086e11049cc862f00ba3c5c9f18199070e386c45c886102550a3e8f785272a5e07368d080d9016e0adc29387d723de01042c78bab06464c9c0e685cf02ae135459f848f1e2e0664a94845924824de46bb41cd8b1e2f8c35f8bab003657a42e0888707224f8c9e6910d28b2096ca0e9588838b1114249849709e62acc81b9206835f009c10d802701a606bc8f781c393721f744d741af81a6009c0d781c3038a1f74b3c81cd13e10716b3c89fa838706bc0da81ed01a6009c00284990f7e1edc0e181c5133e27ec520830f038e0a3c64d8a0c851f0b943dc85270b0a11ec095925b051e24349ea94da838b070c0d78027000a1f740e289f103f7187c0558b42838b1f740e181ed05ca06d40698027000a12643dc81c50a4e161423d812b03f60a3ca0a890d076a4f54004428f8c3e02ac37387d708fe4e1404c85010ae507ee2c2852703e2187c05591250c0a2e9c02b9212838b070c0da80d3004e001424c81fb132e07c4502861f01561bb451181c50ab6428c50a41fb81a6009c002976910ee086c3ee903f2d96576a0e1c02701de001c3dd9137004e034c002821b03e106be0698027000a001c0d781fb01de070c5208a3b23d628f20e1c007035e07ec01380ef0385086e35c890684331eec89b81f083f706d41728f0f01a6009c00281fb1a1207c40e387bf181a04aa0fdc027039b1acc48341af804e00140d781cd0c3e02ac3598bca839b06bc0da82e51e1e034c01380050f7e07c40e38e27181a0e84572812a835f06d40698027000a001c24c87bb039a563c0d781f103f62ecc37541fb8b1e07b437881fb146e395439d86ef0fa21f4c315862d00da4994170919d0a9907ee1f481ed0fba265461682e90012576c9698b1283e328bc3ee8a40835f034c0e68027035e07b444b958f05221f4c315862d00da0b8476e836b129200242c793b0835f034c01383e903da0b9400281c5001206bca5141cd804e034c002800709321eec30f80ab0dce1bb439d81af226e29020d7c3e903da0b940e28009185a06ba0e2c2b9047e509a0dac0d3004e001400390a103690706086885f10c214120dad68d067606d4b41958e836b0cec2c98c03016a29d43dd8785005e442416f8edd04c206340da8553246224840e080ef10ee49046568e450fba28bc4e39137135d07063c2812b110e38ec1bf95410fba)) (q (ReplayFast.packedGroup 6 0x11e24281a1008e1acc1dc82c9030a3cf443a82290ba632c4513448586720ee41648819030a3cf443a892f0452174c513848506d60dc416d82b900111216381915c84530ee450081851e7a21d402386311052125a023c18507723cf443a8229008e3eaa114c1b70451011e1dc82c9090a166479e804717521272242c18507723cf4023849d10ea03bc41484ef036e1212277c18507723cf4023849d10ea03bc4148229090b3eac9fc861509dd08a63578b470452121462d432d8d5e0cb21dcd1ef0da200243a987e5003624bc09581851052221c335871907711d4e9608753093a459c3c7c5292ca91d4e497801b02561b4400483a922ce534a368c5290da237d40c288290036221c4a292c10ea6200c40287a100d21a9c2a794712d0a515a3b6d1fd299d1d4e36883230da254e496085291bea203c3a9819900851d4e29485d10ea62c0c2d895b9099e150c7814753857e020c094862723751b460c288290036221c09586d127561c6635380eb81d6317a368c01b025624bc3f283af030a20a444386d116f61272368c9450ba24b443b0805b2be2260a1dcc935275503ae33b83b901d51ace51181af140919ae4d681af135106160c28b2e893b289450381af8bae174c095801b059106160d781850d7e1272334c5291b062fda24ec12b0bae20a423686ad1e3111b64148400830b06bc41485d100360b2440c85d30b6a06143598c0b2bb610620c2c92f035e0614004801b059216d42e985d1130237cc37a8703140e3eac24e86bb10961a244d4950708da5114a53418580360b242e985d11bca281443488651c260f5c39d89c1030a1dac3ba8981140e1bd430c8689105244dc73c89a90d76576a0d7c1af0d7e20a43568669080240fa334ca010d5a288c3f686890ba221a44328e1307ae06143ba86c528ed06be49785d1001206bc79e826d0d4e1a849d48667aa6e28820d7c92f0012199c0d78a228ccf006c34485d10d4e1abc3508a27135a3eac1488cd91b5506be4148667043606ba333c92f0cce289c330892f0ba248e4512846d0fca24d48f789ac8ccf006c1b885d118161acc512888d1f551926199965287fb0e54bbe8fb125262b8c15c86490cce4e545788237114e53841fe814b188d199e15c8fb10e2e2ac438e8f87016e01c41fe9169112e46fa324c5290b86541409090fd20b625da10fcfa91f3a27a2084c0a703e60422059c0b3043d18ce55d845d0bde3f9230bd50f27521a5cad34605864a14b40ec8b628b1b172c57885c31f224a1c86144e9888a10549b842358b962bc42e182351299087e19e8f56828f0cacafa8300816304c42a64053816215ec3f98eeb0af2014c4d6803f066e3e3c27488ce80a71fcc77580b50af2014c058857b03da087c877885b11aa051c4048edd06d614a45108a110fb622a42c685530b66467405f8921106a52722c6c0b10af61fcc77581ed043e051c294857921de2024510869b0a561f4405a88d5112e0684029885b085e11047ff949d0c0a18ea10fc1ed0fe63bac05a8579016215ec0168a690b1a087c2a946058de2202c620458d8fe63bac01680b50af2014c058857b0b1a153c3e880bf026252743028a210362356c170460583da29a4b13458d816215ec3f98eeb005a07b4534821f888a28843ed821e81631fcc7758579097a02c48e9802d016a153c2228a0327e614f601f833709d3415464c4497941a280c5048f19010e4582058c7f3097a3bac05881478af2474c877880900a602d488488d51dba153c0a681ad2ab902c605884bd0af2153c3f980b51dd502c60a387f31dd600fc2bc8441086e017405a832b021244bc05895f4828f1fcc7758579016613a40a3902483ab00fc1958227001a0754112805d0882125c26a85488a1703345484227807e0cac285805d115a10dc11281d12bea1db2112c22504b6089a285c4410a22125a274c32b1d5d0b261648a1323de26ac2c6853d143213a44f682910a16285c0778d2c8a17017c2858a1d10de1222285c05f2eca181429e8829143228448f789ab059227b4148850b03fe185c4c8893121620dac1d082b906c239bc44b8e1d05c1185e414850b03fe1f1c29e8a190592284c38187dd0b1a18e40d082b9067629ba285c9ed23de26ac1648a130a7a286430287030fba163450887f311ce33fc39d8aa30a163824417837100120ae479487dd06d60ddc1bc88a11166185c0d082db05c22be405b806d11d62cec73746058a7a28641648a130e0616348f789ab01de13a467f89ec89d3017c274939c8b2b0cd443b8b5f21d6165446194e28b1b0b248f79123143214f6684805f80be2842144c13f20a1017e095805f243e025c7ce405f82560b2450987f30512017c50e87dd143203ac50a87e70a7a00248f789ab11ce16344f68c2f124a420c2eecb750bb617742de85bf129d14f61448a192cf214f22c6c2892cf228622adc7dd2c4514f609587f30512017c50e82c914261f7450c91ef01d628542ad8a170b1a14f4569458d82561fcc144805f143a27b41648a130fba28640758a150ab6285c8f789c30b1e577c19d888f1322488c4ff455ba3de26ac1648a130e9e19a468f89c28a7b28543f3909b2d0e04c2144c12b0592284c3c28289143a00f450a90dd02560b245098289143a00f49368a14851304ac144887d2526285c5d285850a790a2604b82888a7f) (q (ReplayFast.packedGroup 6 0x2dea362c6290c4e029c43541e783ce07a4ab882831dcd1abe0438a2e8cef24d44c6466d810e2732335c8750cd3388c8de8b99105519163a18a028c6b1ab47f1858908ba21d49224615a3fe2e622f2d53b08ca14cc2f1d66b0aed177e3b78ae70fbe54ec299422980360b2411489f7010e27c224fc875093e384a2ccc5d521d914e64e28a230fde289c4d6869328ed0b0e2c482c28a6350bc17f42c3858634aa277ce4914810cbe091836284e31794138893a820f07444c2401d865e0074083858f2cf21afc48c44e7857e376c4a28529200e1714938876120ea316411b81290dd64144259800c87bb58c4905432f8b1e007435f8be2809b139c03288bc803b0074197804d07ba1abcae843dd809a0cbc083901680bf505c036404d865e01344dc86af1d96041c00e8887238247e2026c01d065e43740f6801d275a28341978107133e013452b87f307ba1cec1f0862500be14a45d689d1061e03047e289e7128a069425a8d550dde08f454f405f865e3ee4506801d00be041c4b343dd87ba2744083899f145615f400e8a570fd2485442843dd949e28ac00e8a570fd20cbc1ee85291bda214452493ed09c718946fa43dda2be017a197c01d15d600742c7832f194e1b14ae0439783320e5c0f2432f937200740268a37149e2904345861324b60cbc3c78644865f007452b804d146e293c520868b020e2924a3e872f0b1e14a45d5832317c64b5c443806927b22db42a4854f04da412493885c127c63dd41c893cd06962a6c12d941d0815041eb46801d020e3eb419788872d0a041a197c1072a721ab4083859328be54e43448fad065e013451b801d14ae290492d82b7016a442476e8e3b18f22782083d7572986013400e8a570d7e5532026c01d020e32042c4847b110e0074083858908f61ae41ee804d0f0e2da49628a2b0a4e11145318d61202a16cc88685071bf90f7608386b9003a162423d89190a4e11141ee9206820f041c00e86770801041e0838c7b0b1e007408386b90a7235da083d0a1003a041c2c7847b9bd61002083d1f9003b006c083801d08f6428488a41018b1e040200ec107003a162424ec52712ad126e6cb91ba820f34240834183896e1baa083c01d0306163c00e8b47020e007424d8a4113a21fbc51b8a4f0d16006c4dc8041222a071c77b924489370074a61447b803a060a1dcc4490c690dde3f7868b17860724271889121110d063f78d2282e709ec54c4107aeae3edc43a801d1456006c164899f2c7a28342c78be32831007635686c50d7e29044dc8a4f06ee274400e9487149100761bb801b020e44543568a410d7e293c51586890d7228dc36289b906ee27441a089fb08f61d243a380e506120a440e3817300ca226c00e8d0a820f0ee436289b90d7e0d041bb89d10d5a290435c8a370c261a242c4849b093a2ecc083449d93a227ec18481c70fde4472083c01b159e0ae4ba88107002e18b411f8ee7161a492c3749571094e5bf49f0819e820f14cc083862b174d126e36289b906ee27441a089fb06121afc52782910d5a29040e387ef0d721e1c88e8d3d162511ee309913687731b141bb83410d5a1ae451b8689100a0ee44dc89d11482184ca5291370e76372a1dcc37700360cec88a434186ee2744515801b059211ec506858f1bce0d04a3043778d5a1afc362837710ee0ca45b383b9093620da1dcc3c910ee50821bbc6ad14821ae435f8a4f0d8a26e44fd83770d5a0ee463988050d8a1ae435f8e2104af006c15b8ad3093a331c16f825702920f4c6568b7703ca58d410b449d95a61f4444b848b1c36217c37786e909a21ce2245c18d03c9095e3e882b70036331c16f814928064ee41cf91af0eea095c66086ec87730ee435f89fb0d5a290435c8a4f0d8a0ddc4dc43b98d5a1b1435c8f34874b0f4c773437794924fe4b61433990ea2daa15dc01b07aa08f447286eb099e173a0fdc1c310d9078e03983d7075506d63108531174d0616310841d0cad011e15d8de080430084b3c8829030a04ac2008046830b5d940104047808e4e4a0c0c0210ba220dc79e812b0a520604b14866d0c3e19a42458e2a83034e4c0c0800910963cf401088290ba214a40c286250fae59e4a2182b7096a333c3f28e4f0b820ed41d28ee4830b212c79e80210ba24eac136803d165a4ea20c0c84b1e7a00842e892d10a5208dc0c093ab007a59e49d441818c4a069425a87232eba5692023c497007a4eac93680218ba20ee479e8047067200840fd813b8c3e1a843b787df02763f0c6e18ea124061b9c49c86ef218e483497381e280430ee479e818510ea125c16488191f561f74381882d008e19ac1dc82c9030a3cf443a8497125e3eac34c8703004220a42e885b3230216e42dd849d0e7621b41d081811a4e0c1c18a81b5016a39d46f8859304df121c2a9418187720b242ef85e3008e19ac79e892f06d60dc41bb8229001222743f282b900ca1fc4885826f030112761dc80470cd6061479e8875092e5c844974181830206d219cc18507723cf443a8497008e19ac49780ef093a1bd419c8e551f55125e4c08a26867320a40c283b91e7a21d4023866b2142010419c86890d261acc173c4450b1e18741734339808e19ac49783b9093a1bd40c28f3d10ea03bc67f40478772011c7d583391279121609f963484530dac1b88ca900120f4c5de8d2116ed) (ReplayFast.packedGroup 6 0x26424a7c3951bc522f664e89910f0a22f4490ca110592286c2c0886b27ba200450e87db0636248447e494d863a589249cc95d25ce08f45cc41f98592286c29380530c0a0b2450d852700a623cc49c8ae303f227b249cc2c91436149c49bc053105516362e6858c90570b2450d8a1927ba2aac41541f9ab8e1f541648a1b062e0c644d581f91321239e0298cc2915339bc10b816510c704fc00945d98592181450d41e382ca078a0a3c2c91436176430a80530c0a051c9a988a8828f176430a82c914360c1c49c89ab03b225244f6831911ce26440868863056e13fc49b8ce7028d25261e488731a1a05a41d349398592286c18b831b13da26441e48873074e0adc68745d98592286c2ec81d9135624e40ea8317143a363c4f6493992722d3c454c8a9143124e62ec81d913560b2450d88fb91f628722ecc2c9143624e450c8765169e25fc2ec8a1d14264f240ea82c914363064ae3882f135524e649c879113d924e61648a1b056e22a418383170632239c955896d135626443bc8937028e06a440949378c4e4ccc230868691530b2450d8a83115124c61c582c914360c7ca7e8ba103421c7455b4921942606dc4d5407980f24dca173c1311c0a0b9a48cc8b71439245e60c89aa92272a0c50c490d826238142f8490783aa0b2450d88fb8fb222b4a3946058c0a2872479c2c914361f6c7be8a1291cf0b2450d830d062e270c7fd89aa91b70afc4038485890a0da246acccb1355230e8e489c2917b28641648a1b0d3a1a4470889ab142a187459548bba0c6202a338c28502d6140c0064063847a08dc031800d094e480433848b9877e494245bc2c914361f640ea9472915b0b2450d86950d362854454c6991425228e38488929137224448e4413877a104a448c7850592286c70882c914361a7490e89aa911f256c4d5486b8592286c302c1d51711104e5ac8feb2c6a2ab2113c3e903aa0b2450d841313221814113901a88270b2450d81d50fb24024508415b863a0adc97c840b264e056ca8a431182622dc42f840b183520b5c05841d58592286c0ea89ab06360c5c18889c3082618164d582c91436284c34d89ed13221f6405a8813296e063464e850b80a64f72209c2c9143607544d5831b13220c1c42c422793560b242098a1a83ab0b245088307143605f44c8858106320c4c4f689c303fa284c0ea8a190a16285434682268a17012c23a422785924efc50d41d58592286c0be89910626270c0fe8a110b0220a43c28e11279505f67c781258b2214f446740b38b2202cc0be8125007e075411387d10a56149c269860508cd04962c886c3024905f60be850a88271a2434e86951432104c50a48598b22202241dc05317111ff602987fc81fb0b2450d85790b0203f44c848378d7a187c6a44835890a0d82417ca110592286c02985810e722642415ce110d322852408cc8713211dce62e8a9d02191d3601689908e97284c00d8a388e8f0b145c947058a6615da34cc4451b4e05d223fc47f0c3a14b43eb45dd8bba0d92336d18925311776ba0824282eb1a8c30e847f02ea1f5a249c6a3088a316c0d8847f1a2e18745e592552d6e1544b85979500d911fe351905888e3014cae342fb85f63b8221cc6a30c3a117429980d901ae10e4baf842c88db0cc43a342e7826215242a68441015a0172159cf7d11d2151416c865c84f30a943ae915100e22a2430d415d854a10345aa91c502ba4622085d4430ac503d630f907c81d7189423f4085810a274c07a89d101d619b207ac08513a647bc4d180eb138e21ec43789cd01ea26fc244869881eb163c4624085810a03d44e8887b139a2714425847101ea2744494858f2b42110449b40f581d602144e4882929be042c4e387dd27ce47bc4d188111312236c4e2858f0d7e59e440789bf124a420c0bd80f50012223c15c89c10fca3ca47d785b30b6a0b2429490e30a9903d62ee8c2e81d702148f7881100821ae42c78445038a124c293845512a64d82042c6ad010a21ec0754085902258f413c8785010a03d4173903913a103d61598085810a274472789d30fca025c4de8821254a3942042c9d304f227144e08085105211b44e380f50e06054446d8d7301c61d2c3a682c900ca251438289bc88db09e43c2846c84f320ac4e640eb81d62742042d26d105e20ac17389d1137e20ac35688350c4a021403b877304f25d04b9a9727211a4a8c91b86ef0dd2115c0e18057107e2b6c29b811f0b5520d64e691ef1346271c34cc69901de5b7467f482f90560b9c4e886a18b1e3df49a242e7a3de20440208829105e1a84173482f905219b486e482b90f61c644e84811a98629d485089c3138e1afc0c489cd13a2021c4e2447188e2270a360c6c1159919b64e2801b1386271c684866c900b27245558b5b12b62732401c2b715cd13a62c884e88fbf111c63f43a7874e31223d8c7b115391e7e2c185708f1f0f5c1ea800d0ed61c4454e84fb0dd60d3c4214787969e1d945b5931909fe04323a9cc291c051d264d5801b13751d1e0db8bd1249d183e51185812c9a1ce44cb449d8eee2e62073c9f32142265c0738a230036285452085b51446290430785790afa281435c849c8c1f288c0bd86090c1e174401085070d7216142938b1519da42649038623299d1d0e2c08b88824b089c092800c8e7352244af85328e47160c9c046d18766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201a0bfc2a104cd02ee1c58fff0e3a4aca014c0bb0f720b2450d8a11005227b40bf80b5102105fe1258a1d0af62bc42e58fff1cb6284c05d82c9143605fc10f82b922d20b740d98307122d05fe1258a1d0af6396c5098af101760b2450d802926a6286430292b322d205fc0d98a69150518161258a1d26a602ec3dc82c9143624dc1258a1d0af617345588af103f228441648a1b0c0a15e42c0854f1322114c23b917729f118161258a1d26a602ec3dc882a8af702ec3dc82c91436284401489ed0af627fc9ab88108af728441648a1b0af6092c50e80bb0f7218145ef821f26a620aa302c0bb0f7220ac1258a1d01764d4c38890ce8c07154447484470caa2c5a125c1f90592286c1258a1501763d4477c8dc51122284a125c0bb1ea2189477c81f9174d075630f937081fb18b459940bb8592286c508802913da02ec4c88581063221acae3880103aa287205dc0fd13b20ae41648a1b005227b405d838b0ec6223c46a8a1281770b2450d80290176092c4658a1d2a4203f44ec82b926ae4d2c26c91b3111e241c4d5424b8592286c01489ed049626ac18b88fb064203f44ec86030fbe5a9a301c24b135600a44f682c90c06286a125c2c9143600a44178605049606dc50980fd13b20e2c1648a1b0fb600a44178742849703f44ec82b912e103f61648a1b005227b407e8a1d04960c1c18683170632270c4d589910dee0adc4b846f780520b2450d86f700b220bc0db8a130fb64f746618e11142a2d3423a4743a7ba330c344834314291bde15b8fff23b24302125c0fd143a00a44f682c9143628441258581132207e40be963b1356396c301cccb14250fee19082b71ffe4764811424b8592286cae380fd143a0b2450d880103ab0b2450d87db1426092c4798689115a26ac0db90f505b223a20a3c3a90f86180c61740fd805227b405d83a90592286c50887c303aa0dc48a788548177287c3a18a13017628741fd814701f90fee1fd89d905721bda1fdc1f9138602ec50e81d50e86284c1648a1b142200a44f69001132202d41fd8b888def07e405d8a1d0e86284c3f080fd81fa2852326c2d90c9a553a29ec58321310fee2bc909881fb0b2450d8a11005221ac45b85790b0203f434a89910a7a26aa05dc7431426226c4ec80bb1ffe0fec24dc7d11cb6111c61b446f8c46187423795f50642126a1fdc7431426226c4ec80bb1ffe1cac1ce82c91436284401489ed07f626442c083190592286c400868925090fee3a18a131136276405d87df1ffd02ee50f8da1143202eca21878d132222ac4d581b707f62dbc36440bb943e368450c82c9143600a44f680bb13221bdc4d583170d3a200472d80fc8177368450c802913da22ac4d581b729fa270c88c80bb13fd22ae01489ed0592286c18c91731421226e3a18a130e9b0e2c3b147438592286c0fc874d143a07543a1891691231a3445b488f816a51023a1c1f90e9a28740ea82c9143628440be874313211e3e3148c3a8e9b0b2450d8631143e4d4c70887db005227b43a686111b36230a3a6c2c9143618c450f93531c2200a44f6878f061a0c5c18c89c313561d344c8478f8592286c50f935312251d3640980b5034206cc5a28af1195d05fe0a382b726a60e2c4ae8bbd0e9a225c8b4910102fe20923a6c9311ed11b263108e928d371d7c438878f10cd19b68c28b988bb321cc8c28bb929b110e631281d91d864be47858025015e0364914931681fb28441648a1b00a615ec39140298592286c07e8a1d03aa00a43a68b88844f0dfc15c82e105ba0cc40dd41cd8c5a18ac37284fb09f2415ca06402981fa07340a38a1f005228641648a1b143a075444d4029839a03f450e8029142e46ac11341cd81fa19b450e40fd81fa1a6c45e40fd8052285c1ca80fd1d8a284a07ec029142e253c50c81cd14220e5407e82c9235a286a0e6c0292efa285a014c5d90872224450c82c9143600a402986c910fe073434d89c3111e22ac4c8469b8872224450c83950d120b2450d834313561a6c6798a128d930b2450d802900a618122ecc2c9143600a402985d92766284a2ecc2c9143600a402985d90d92270c45ec395056e24849e289908d9300a44ff8a11116e287436489d9183a00c450f46c9916e287401489ff14221e0c5718873143237b450f404590f2011454b8b98808b21e48c38044805300a4172874d0d920b2450d8ae30c09223e164802d14351d3650882c9143616043a646c994321b2444884388d93284450c802912320e5407e86c9142224641ca80fd0592286c50f8873039a4f72364c84b0d9107361648a1b0fb6073450946c985ca0b2450d8801235a0c4c5098e5b26ae2642336c8b708732854164866d143500a61648a1b0f86270c45e81bd0872112401486c9142a223cacd46c9863a119423181df03c23e5401a9514805310e422488bd13860b2450d87c3143200a40ec936d142900a621c88bd0d92270c0148227143900a61648a1b11fa0e540d0818d156e06e4970895325da00a24a9c2b7063a34745ac840b01b24c9a21cc9c3087235744a944398592286c21c8a150cdb223c3488a1888731a2445e89c30592286c67281d91122078429989ab14321a6c509866d087234045ac48bd93860adc45e8955129a4c8450c868925f2223c23295b2911f0b2450d8a150d1a1a544478a1292ab270c64e89539242) (ReplayFast.packedGroup 6 0x6ae019811100461f7404c801b1cf200a204cc0330222026403d807f010a04aca0d8c172cb902662c28097022216540d580292aa62514019807f01325b64af485eb2cb60e0411788b906c10266293807f058e026473641ab806603bc03d958100fe04aca0d8dad207d060e1a085230a4a0dda088c1b50a4e5bcc0888527299e14f2088c111058e149c33d41118a4e0444048853c8223149cb79407b80fe5d5c15c80332b02021403d85951da60dfc19a812b1db2351c3f580ef1a36214442985d11e7a0e8458a85851202242c1b2407b812e007403f807b0e32437203dc183012e044401980ef003600a400e807f23de5d5c04286992c7a008c32281a500f6395452d41a5930e428c4d44183812e044401980ef003a47bc5128a2713de26b437a82910d3244fc3c4418190f600ccac080ef00fe1d4404241118d4e1d945e788752ace3c142038ceb1aca1ecc27f82090d0903e6312823d05de20fcbae40ab886224ea04ac7d30e8500ce03f80950e7602ac07c852903f206ac055801d030203e42948033026222a411f80950e7601fc1e5811110d2340c0954111806603e40988e6f236608fc1e58529042e0d3c09f87d1012a01fc0888c5909b6221c3b7858f0aa60b5c3a38b9503cd04462c7803301f204c410b852912c239bc09f801300ea45dc3e8834f00e6025403f855305a60b5c40787470ce62e540f440f98156025439d803320e6060c1aa82c7034a047409481230c4a1b84aaa8361022204ac03f938b1e7a09f42e580f884fb3e442e74111a0e6060c1aa8111034906ae13e812b1c9e3cf46d74183812a00cc1af40f9a1da0072055c0950066149c83980ab01f204741ae40f98a4e16140d540ab86b6149c8398095006602ac02e80f903060d7e1aa835d858e35140d2435585723ca20c1c0911e5218ac255835e81570d6c29390730b0a00cc11b81830a92386405587d3058e10743f141838066149c2c2835b06ba0e3411b805b030643e41638ac70b9d060e01985270b0a0d6c1ae838d046e016c83983550306173a1aec23706c20d943e982c70fc62b1c21183f686b7149c04a86d3174d06ae21b8efe829b13743c94095857200cc7738095046e05342c782e6829b00cc0d583631dce04c404a8237029a017426c913100663b9c70e41ab812a00cc77381311e5208dc08e809100ba06ac26c9130835700cc77394271e5204460488110812b00cc773809503061f4cb4482c683073ca40948368812b00cc7738095057202ae794809106d1025605580950277137426786ea812b00cc05588e5012902ae0198ee702623fda04ac0331dce04c402e8095034a48dcb9f8d550b9e154204ac03300ba1f4c45385cf022100ce03f809506b60d740b18f29015604a40489427023a04ec1cb8111006609f455885cb19c6060a019c09506ba02ac1ad8f290122509c03f816302760e5c088811d025200cc2e784a724a61baa019c13b00fe02541ae835b1e5202ac0988129012204740b1839703560074a13862517ee0214019812b2836142479d41ab98b21bac0d583ad896e45dc26785508357338c27d8ab4827702541ad80ab284e18947948129005204c45fb811d01220e8494983c3027659e4095897d1e3104ee70c80f90b9d02ae839852700fe02ac1e18e4f0a524a4c90f812b1e7a5a1a055c09506ba41cc294835b1e5218b459d80591016058c03f83972496162c6718c0b04fa5bf405581ab02750d3e11f919d123500ce1eb83d5006509f643788ec81f31614908409585723ca407c837f06b24c4c04a90e281f303e40148097003a20641d0807f04fa1f44098852726260e24475873b072e0f5cad8812a84fb0ae4794807f20e62e9c6e290e30142059c13e8397075a08dc1a788f0875b5034375925323650e5eaaa915a84fb1b94a0691b3099e13342a840f980fe006c294894520e603e41f2827d281a0ce68d984ad244903e629488b9285a12cc2e092710b620e0c11b867106ce1f4c96e407f857e03e400d8529128a04ac03f8f291bb60eb483a8bf70b8649c42738129003a40fc87c9051102a0e840068b73171a3c6203fc323258203e449482bf0a521f5c00d858f18be57a402d95df077a01fc1c1839683f70eacb1a8057027e1e9a07cd2c1093e0f4c15f80f903f60ce443794470cea2bc4476850303c60e3492f8032867307ec09880f9093e0f4c15f81570672053470d8b772c6a0da413d81e515ce0eaa19cc3d3057e25745de81412c6a0c1413d81e515ce090a0fdc49f07a60afc70d88ab16ed03e624f83d3057e03e40fd83a5047e55549be8b7683f70afc07c813115ce2fdc56940f9893e0f4c15f8339284e226c07c80d70842468207cc13103f6544c041842101f107ee1b490f9075638f40fd489b893e0f4c5bb4339893e0ce41e982bf113622b4182814f1cfa3d9409f8825002522b624f83d3057e386c455c195090a39f244dc49f07a6077c70d48919ebe04aa24fc49f10d7025c00e482f8c5a1d1a24fc413093d20ae29382bf1e5241cc06b48119442289451189ad0f1b1a3cadb449f905245e21a8c35101410ce61e98339093d19d64378e12884b109433a809b06091d8e74c805c8e8718ac36d811d06cd1bde31580068cab00244f2460585b2180a2bdc12b14a90b263ed95c700a6160406589a084cf2bc4173424bab861bb4374936909fa)) (q (ReplayFast.packedGroup 6 0x3cac73f413780663cac0958137012d05d60aa91ef01322b4a0aac58f0d7252f2034c0210b1e01a4055d4431cce11542728b2880d3163c2938f2f121a3ca4871854f015605540ab88d1003601a446341558066490447840ab8066026404b84890b8621bc014821f0256506c055407f825600cc3cd824100fd054e1678e1c82231b7caaa402186760084608886f016a164c19d8e751be200cc017848722120b7c92185528157175477e402180420624055402182a600cc004812b10420264088801d00423d32088c0330f3602640a98009025620840884153867635040a98189110d04de7d080288133026409b887b2eae58f204cc1370fe6026481c857a8133026409b91ef13520554bab898e82ab27ac04b887b141200cc70f8008826f5d5c35681372c7a06045b44137aeae007404c8097006600244f5898f18be0c1c1918fe10109039e3e986c4813304dc04c801b02561fa42948033012e06bc2aa800901ce200c69d40e7803604ac01980ef12524ed204cc137013223dc0ba409981ce021404c8033012e00240aa848910de3074095415581ce00cc0048029104e5d5c2aa8097003a16d448892da81cf026431297570aaa0adc95f856281335d5c2aa87f301321fa43f8857b010a4afc0988db32eae155495f8131065a055204cc097013215e42be91a9131a26644c381370d323b2407389948133155404c80b903564afc5da81311b662eb20d5c0990052147404b81af0aaa00cc0048085018226344cc8137121e06ac00e86a129f647bc07389868357209c1b886f50b6a20ca09bc18118bd039e3c2853e813300a46c680978066025c072809901ce04dc50040e78066026419180e703562c7a0fccbe10fad06ae04b80e501ce01043f981ab0af602641918634835700cc00480990646021428f89ef0356289c41087eb03f2355c0198009104203bc3128bb683f3550c51141ab813227bc07389ad006600240d58a23064624d404241ab8132060643d801d06461c6209bc3232345026604c812b030200cc00489ef0752208462f9309013204da0c0c033001227bc04c812b18be288c3f3818102a721ec2c48d768133025c4f780e7135a0c54019800901322da45b385270d1221d44378a27003a0dc40d58d2702a6147c4018ad283573b5404ccc5f127a280451187ed0066002404b89ef01ce26b418a80e514421a3c04c801d15c202140d581ef03b6163c406887504ae054a0f7c2b71dba0d2c8dd409990de31cc04c41ab9646206c1ee41819fde355a0a9ca27144a03bc8f5413790f6577a073d0d125820266019800913de025c042830b0562147c9ac409793265d5c0738a230132039c511887b1d9227bc0198097001103de69f952a81cf264c07b80e72eae288a07bc993003a27bc019800901ee1b0451095371d91039e4c9866100662c7c055d5390b2600cc6f880b5102632a4921826e8133264c33080332d1a57ec58f409784a204aa03fc03300120214158900d1f8a4044641407b867e2d22019c0972cf2026404b887b003a0084055807b0066560403f89f301ce006cb76812a81cf025c01480ab13de01ec4f9803313ea01fc04c938b2b023424738812a812f02ac03d803300fe025c14589f6812f025c00e80332b02026403d802101ce2242080c18f102d03fe07f932681cf026403d803310ee0f0ca1040ab81ce1fcc0558d090af5039e0738101006604dcae981ab0d16060403d8e0d2b02054c00e87dd0572422a0d5c09900fe55420c0c0e70c6200cc9fc8153826e1fcc0c095850af504de01980e70c6204dc04b93f8826f01ec07382bd006603bc0808e0d00fe02649c5808528ee04dc89b89b4826f04040738e55012e007401e80870e910406073807b006628ec08080ef2dbe1fcc09b857b003601ec5118099140a01fc2c789750c0d04de03d80990d6600cc08095811ebd040603d887b003a026403f938b010a1acc5118101228604aa080c09900f6281403f801b10ea324430340e787d201ec3f980ab0af604040738a2e82031fcc055857b1a120fa43f980ab0af6006c09b815303561aec04c807b0b1e040449e84450812085478041ab87d2054c04c807b035601040f4c58f0d7207120d5c3e92142054e04c803300fe02145188a0314660ba44ca94870b1e25d44d7413780360264019807f010a21bc3c195511462521c65389ae815701ec03f80990066560404283af01560074088c87b261102ae1f4807b00fe0264019958100424cf204cc07b006601fc08880990cd604ac0d593f5035616140198111013219ac09590d100f6560403f808503f227cc0558689181e20448b2802922da5b62055d0d100660264335812b00f607a4ab1807f010a06ac0fc89f3061228ec3aa87571ce621ec0888223003a1f742c285270046506c9d19581204e4a34146933d056a174458a80b905da18e431b81ef07de04dc0a980aa83f3434401980990cd604ac03d81e92ac606ac03f941b2b0202143a781c713ea556418482ed1fce55aa0f4c1ab00660264335812b21a207a40fc89f50f1a269a0fcc09910f6007403d807f0cd6506c09596cf010907a604c887b003a06ac03d807f0cd6506c0958e731d6106ae04c88811a9e0266435803301de4344088807b2b0201fc04288290132006c01481e9035628c451989af145e555c349821883d301ec019807f0a71) (q (ReplayFast.packedGroup 6 0x1ee44e8813705ee18944fd830d2b8e40c4a4e4137802200a440c8a3700120044014881914a6290434689d103fe487c3dc8a7701df47244fd4067802207fc58680fd09a2019c8d9931280cf00240088029103207fc90f83a513a2294c77383c313f60c345868017047e18b492584f907aa162c07e87b900ce1c3c0638fbb264a30544dc40678012004490f81ff07862cec014881914a627ec3dc8a372dfa019c3d0883f15b1019e004801100522064529921f237a364401cc05301dd004600d8f2b0022049c01c82c7025208fc31680670dde2f7407e8adf096622e4ae683e480cf002400d8f2b0022049c3b081810022006c795803902520b1c093812100ce04dcb0989610b4e05d209bc01100ce006c79581270ec23eec09b8039025218b416381210b2e1f1c0c4852902ea1bc436a85a9262a140c7a4878103422b020bac62d2b5a23d402e800d2cc23dba09bc0090af62054529403980363cac0088597026e06240ba857b007206940c193ca834b002400d81751e560044090859d2ad2316425c4175902a002400d8f2b002204dc529812100ce55a462c9667002e2bdc3dc93dd02ea016caf886712c11062651b88150e95060e004801b1e56004409381752be21d8425a85350b52019c0c0c815097105d600d8f2b25a2006c79580110242049c2ce862b00ba55a426d859a8023004400d8f2b058e05d41b39313046e14dc881417580360ce479540a986322682008c01b1e5612d429a8b530b5e49c4af885030c5608dc3f1826506ca44a4142801080cf006c79581210b46019c094862b026e02a474e8aee8153006c7958067025218ac2d1812702ea004414280a909ba58220bac00900363cac0338129026e294c09387612cce28dc31585a302421f1c3dc8501128210bc26c805d1a661f8a033c5a300363cac093812114ae0b1411f862d161a09a43b084dd233a58a4527805d2bfa28dc13194d5037a019cb9d84ee82ab321c4cf4137824e048429a84b50c56584cb8680a900ba35d4006412b80a64f2a077ccc31481034e11e83cf01a9029e0048a530132267c4fd83191a6e283204cc8df2791025e00485270a9e0b741708421032606cc0f980d706890226004888f160102169a584d9111e25c48cf91b3248501ee0048fbd13f101a60ec852d0c3a435a010c5271bea0afc01080a10252048c2ff879e803b295c29389a10b0e00744e982bf1fb635740688df509fe109c01080a70142429409185fe80430afc0cc95cd060900760048a57003a294457189fd134215ec186802114722ff4019ca2d0af651cc9f8868d0592290a010c72109d100764d087850012554c06440198cda1762004c021003259e42c78089025601ec04c91ef066a2314726840116d201043448009003a021470d8b7700d206f406c952925864e9458d8032810b0adc8f780211c9a01042c78ba525f20fe49b3845909ea0d645948f211e3e5342034c0210e8a1f9c0348b7701b254a45d192c2806717fc03b84f509163c849e6401d804259e404c8a3d0b1e231400e8401145e1c0c0f88009056e00cc010833516d21a248f78e4d0082163c5d286390c6e068421793cd198e42a426a83f9091e35345bb4033945e28f400e903f0c22398c04b4009804259e404c858f118a1004726949923de149c09580690066002404282b1076a034c4d8830f204d034e0958033001202141da806909e604ac0198009010a0ed415880212cf202642c788c508023934a4c91ef053626d204cc0211fc621f4161407b804249b4044858f004259e403d802108f63c6203dc02125262ce403d8c048113163c9ce802080330064010926d0b1e0084b3c8335004230246f38b49207d00662aa802101120ca4b3c858f1812317c59c871b0256034c01480ef01320062077c55501a600a4010858f16720ca46048e6b18be1c6c59b82b702560074b3c970903de15f4021818d198e0fe429840d38042163c1948c09006639ac62f8b37056e203c53a826d03de070c7928043031a0fe46634099803a35cc3a286ae812f021c0144089835e00840348033001202143f880990112025a04cc02123de163c462858f004259e402080850aaa02640f4939d003a00cc004812b293203044998fc4813349b401040979b2a04aa034c03300121fcc41388210052006c2bd4021804201a203fc01b005101a610d807f23de026451789f300d256040198009012e00740f880231ad1025e04c8069147627cc43d80ef2dbd01fe03f8097005101fe0349581013200cc004801b125214a409591ef0b1e577c1838323010a1e6ca9f807e812f01a4ac0809701a6163c5d58be30d7e04dc437801d27f216d41148832826f01a404c9581012e00cca4f812a81a747bc0198009010a0ac42cb809900d2560412080d3134e235c4d7898713660e8c09b80ef136a1bcc0aa91170305055603480ef2b02001465b413790f6342409b40d3810a071c3f7803300d20264069879b0bfa342415e80ef1b01034e1208033001238a404240698042026401991ef0b1e010403481e902aa0c8c5d58be302ea07bc35f87d1008606340ca81db28ca331c05b8ad501a62ddc06e938510de095a0aac099004247bc034807f806601fc00d80292a32021404b8033001213c40d290a30ced01a62c791ef004200cc004852702aa05d4042824100d20ac443d8d090256) (ReplayFast.packedGroup 6 0x196201cc3d3057e0c1401c92e7268605948ea403980120afc1e98305037a294c3e18a490e7600e48f481d11c7226e452086951c6100e600482bf07a60bfc182807300ea005c31081e3298200e43b28673087e195c74b836100cf100c445403980ea0afc00b81e329820f4c17f830500e61df40f2879510f223641958203014e197c20d92f080230044aad801b278d004600880291032487c0ff80392aaa1dbc1eb80d300ce28dc063808b01de0afc00b83d7036a366c392841f0cba06dc7988cad05a213aa077c009011600440148819243e00e43b781ff2aaa0f5c0698067146e031c3af8fbb1482294c3dc89d101de0ae45798361023208dc02e843d0cba06dc52c89b881df022c295800901160044014881903fe00e490f955507ae034c0338a370ede2904529875f1f761a4439d87c7236610f425590851ba5022e00880291032487c01c876f03fe55541eb80d300ce28dc063877701de085c079815113a2022c2998dc482a30b1c18282ff03ca08341018658811700240088029103228340ff921f007255541eb80ef042e022c3b78a4114a61d7c7dd869102a21cec48187c70f82199433181c903961132079c01103fe487c01c955507ae03bc10b80d322d646e401a864e81df00440ff921f007255540918011243e00e43ba81ff005220643b7955507ae034c0338a37018e25848bb8a7281a71f44316862b02460d72033c00901e600440148819243e00e43b78a4114a61d7c7dd869103fe55541eb87b900ce1b5c069836126fa0da40b2807913a2060c0d287fc80cf00440ff921f007255541eb80671cde03bc095c2c7065d03be03380f301a603ba033c0f300ce00240958011243e00e43af80291032294c5418fba82570024008921f00721d7c3b786310d8e07fcaaa83d7005220640c189d1057e2e6c0b0812a830700240c18a5281e7002431880110052206490f80390ede2904529875f1f761a4439d87c10771034e00882b903fd019e008921f03fe00e4aaa83d700ce0b1c0698e6f065d034e004806701e600440ff82c70052206490f80390ede2904aaa83d714a6034c03c89d103070c341bf89fa81a70024033801103fe0b1c0148819243e00e43b78a410eea5554529818301a6048c08c8961117645dc2658189091906960048011243e00e401488190ede29045298575031315e464b40d381e600440ff921f007255541eb82170116034c24e870481a7002400880291032487c01c876f1482294c3af8fbb0d2255540a8873b12061f040698a0c81e7002400881ff058e00a440c921f00721dbc5208a532aaa4df40b0823f025645ac8dc899f07fe2832069c7f912e5019e00881ff00ce1bb406980ef06ae04ac00480110052206490f80390ede2904529875f1f761a440794183802200a440c921f00721dbc52081ff2aaa0f5c4e880790022487c014881913a200e4aaa80d9030504ae00480110052206490f80390ede2904529875f1f761a440ff873b0f820c1c09589d11e8e32b2095c0090312294a077c009002200a440c921f00721dbc52081ff2aaa0f5c3bb8a5306c60584978807913a203bc186831313f600b44cf40ef8022060a03cc0090e7601e452940d380ce00440ff84370799019e008921f007207fcaaa83d70dc62b742558011236607fa01cc01103fe034c01c862b0dd208f403340398022487c0ff8039058e07d4033c00901de004490f80291032294c5cc805303fe04ac51b80d30f724f7466181832386599c520830714f211d414a403981de0044069806703fe487c03187d10c56024401c85f5173208f41d686ea80c71ba403186e6807303bc0b285fb00120044014881901de04ac51b80d314a6487c27d8aa9007104de00482ff060a07949e78b9b04121ebc44540ef801200440148819025628dc52981ff243e4b9c4e881370c4a21b452083c30d1a03ba0c4c30d16be27ea09bc011026e21b490f41378012004406986e703fe1ba411e921f07ae0034014881925ce274452983c313f60c3427c83a100ce04dc0c1c0090052206452987b9293a571a09bc7cb0f8214cc83b85768257004403380d30c3e1b9c0ff812b083a0b1c0988bf6814b0294050412b801200440148819025627ec529921f03fe04dc97389d101a6187c3dc86570d12472209bc01103fe0ae4008921f03fe034c30f86e9047a2e6437384fb0bf60f5c8bb812b00ce018c1b183892e161ad40c0412b802207fc90f80d30c3e1ba403386e700c62d7a069c011005220640698699018d03ce3dc947281a700440ff921f01a603cc1e981810022104c0ff40f380120044014881914a6034cb3389d1025604dc0c18189062603cc4cf418980120044014881914a61ee43fe4137801204dc00881ff243e372c567800d047a0f2c445412b81a60044014881913a204dc90f807702562e64436412b81a6002400880291032294cb33812a8307002400880291032034c4e88a532cce03be3dc80ee83030024bc341758012222c8b8413780120044014881914a6599c0ff921f0f720f0c07740d380121c4c62c80110052206451b806714a607fc90f813705ca0afc1e992e710ce1e840ba8a410302034c6ee88e683030afc8d98bbd12ba24e409e823d05ba079419084ea82eb004490f81ff25ce0afc1728625221e5d0c70091b31d3d04de00480110052206452981ff243e)))) (q (q (ReplayFast.packedGroup 6 0x1d7c15c815113e618942b18d6b01f9054600d801113f64d540a8882c810b02149ab415193f6054434686f1277e03f429985790b02263448682bb08a50546346814f80a64efa07dca7901a503be0698a7913dd034e00480f5292a00443e1875f003600a40778797008a03cc07d8a23138a280451080d313b503ee07d80ee826f52b44ef40fb801203cc022805301ea525400d80292d8a03ec7d585d31972281207dc0f3008a014c3af887901ea006c01485b527961a2493f82a5232103ce02288790ebe299c8bf92df0bf503be07a80ef13e603cc07a80ef13e6189400d89ef0ebe00a4344867f0892451c6de89ea81e703d49e5914700a503be00489fb13e25254077868d28e61a343308307137e27bc079898d0b024efa079c50b01a235747ed873908aa2e640a7800681df00244f8868d292a0b949fb947302fa55ba06ec68d277d034e1588d0480eb002495c89cf1d8227e202ac009139e068c5054039802220c2013c02707a60afc00d803900e60154182814f04f607841b0836917ca04fc0964055807201dc01383d3057e006c46d827b047232b402a932900ea00241839495063e0b3203ac009004e006ca4a802914a6082c73c8a2880ab00e400d807707a6236c13f80fa807301d401c8ca11c2605a45df4039857e0f4c06e836306d6009c07782bf00360f4c03a8055115632b406e836308060dac1838039033a1f5c0698027064204dc00680d9097a03cc4914137a52a022a06ec2bf00360f4c03a80550072063cb1a8059027a3212069c0d301ba2ef2069c3d3164a0cac8788e1325ce0c1c15f801b1156319c01c819d031e009c1b580d301b203bc25e80f3014e0466b3391da81e72e245a5857f111a2662077c0091ed5034e00480d281bb00241e98b25065643c470992e7057e006c4558c67007206740c7816101a733849ff40558756015441a407581ba01d204fcf090d1a183a03cca3700f2290203ac2bf07a60c14013801b00ea1cbc04f819501a60da40b292e70f2a384a04fc02700ea1cbc15f83d305fe0c140f28e970eca2dac1b092e70f421e949a18b990bf60c848d980411e8501d615f83d3060a009c03a87d703320eac0f2866f0c4e19e48f4809125ce49dc27a809f296e060204fc2f72e221eba03ac009057e0f4c17f8307060a009c03a81e51cfa0dac7b5808b80125254166407587a6019e71c8130804f0f4c15f8027060a019c73e895d177a09ec74b810100ea079430e87d70cba107c04f4075804e0afc1e9830500ce39f44ae827b1d2e04045cd904080cf0afc1e98027060a019c0ca827b06ae0eaa033c06704ca022c39a84db2dee0afc1e98369004e0bfc00d82d105a6494c2a8865b026203bc41280d280cf022c013807500ce03be15f83d305fe0c143398ca108060602033c009004e022c15f83d300ea2e6c1b482ff060a006c41280d303ca01dc0334075857e0f4c01382ff063e022c15f83d306d2009c18280ef00ea03cc4128e530bf64b9a079c2bf07a6009c17f861d05a2196203ac3d3057e006c03a807701a607943bc861d2e864b9a077c2bf07a60da4182801b01e6034c077807721ce0792079c2bf104a19f456740ef80120afc1e982ff00cf019c92b408b857e0f4c1b4813f004e0c1439880dd01e604640778b99031a236432f8b4101150466013813f0e620afc1e982ff060a053c14182750a660b4435a87af0cbe3e24234857281e70afc1e9830501e603bc14180fb83864b9a079c2bf07a60da4182801b0c460634069816511b21962077c1e50eca31a434f92e709fe4d0c93b40dd857e0f4c18f82fe811715c42358576804f0f4c15f801b004e12141b04027804e0f4c15f801b00aa09fc97381c301ae15ac3108df480ab0eac12180572c69009e1e982bf003600e411c802680734df40694027857e188c6838009057e0f4c00d88ab195a009c01c92e71c26037402a8e4b01150376004876525e6222c0b08b8681170afc00d83d3115632b418380b91712002400d8029141625ec6ce4055801215e4775832701f61a640e28799111500e615f801b07a622ac656816917320c8406e402780120f4c15f801b0052294c3e1803900aa4b9c01380d3047206545cc965f0609009e1e982bf01160c1401382bf07a6022c182805525ce00e4524801b01de09ec1b0813f025a027c0048a53057e0fcc4dc83d3060a07845208695037a1f0c0e180f30892566a079c009057e0f4c17f83072646294a077c2bf07a6022c17f805519424b9c01c800d09fe13d40778361027e100c0c08c690e6204da077c05525ce00e400684f5057e0f4c0458ca10036090c74b8057026e04b404f87e081170f4c15f801b03f6006c1e9807711b609ec656805525ce0c848788d9b0c42035c0e1405580720f4c15f808b01de03cc02a83aa81e7006cb1a8057027e38f44ae40ef80121cec52983d3057e0c140de8e530ed61de45498a40811700e41e982bf0036034c0ca808b0609034e1b0886306d1022e00482bf00360f4c4558cad00724bcc520827f001a1dac2818e130116034c06e83271115034e0048a53149e1a44068874114550336004888a81170afc00d83d311560c7c656403987a60afc00d807500e600e40b4816111b6033406c92e729820a74080819d115632b40458cdd1ff60024527830714a628344cf857f263a26e2045c7950f32) (ReplayFast.packedGroup 6 0x55d2111c009280d087e004947a843700249cb42198012525210ac00928510836004949084130024a1241ff8012519a0fdc00917f907d60048b0083e300249c441ef8012392a0f4c0092729078e0048eea839300246a941c580120d120d7c009136d06ae0048a28834b002447f41a3801227e20c7c009111106260048a46830300244e74157801229320aac0091105045e004888481f7002452940ef8012282a070c0091339034e0048a3e812b002451a409180121b1a046c00914bd02264ef8cbb13b9007e06c8c248037045c048809501de034c07a875f003e18ac295801b00a65b140298d9b0311006e004862b0dce12c400b8e4b292a004400d802914a628d451f8a0b015a3e5c309851d00c64d943e782af2255007e07a80ef01a6045c04880950ebe007c0be801b0ebe03bc07a80d3012a024408b80fb003e02340448009292a22946438cc3132902360048a2902fa0382044c00902fa3baa00fc009003600a407d8e4b07d2525400881551452294c51a8a0b12f626dc7cb801f1dd6324c044401f8012184c47f808d02ae32240c0801f08962fc200fc8a11166007c2199052830305e430441578e1239e2046cd9d0a3a02343e7415580a649fc9e54089a886216c04488970dd21f4431681bb02ae58ea07dc009292a288c51f8a2f190e265c0be8ccb1361024604a80ef0ebe024456780fd0b0611dc48682bb0019024600480f501de034c08b809101f60554a4a801b031e06020caca23148216d4ae4418f831e288c643817d132d063e1f4868d02fa4fda0c0c009292a28dc4ee8f0716e903ee004801b01de294c7cb80f501a6525407d855682ab149c797801b063e0adc79480d721c6028417f82dd02c64caa07dc0090ebe03bc00880f5292a294c00d8f970cd20ae407d886d08ee4d920a8c459189503ee64980fa812302543af801b02a201dc03993ef27d6055411e86e90dd61f4c31581f501220eb20aac00902aa045c06980ef01ea060468e818f132628a45158319205d063e004815501ea03bc06981170302063c68e949514ca0024a4a927f190e30a480d899e831f03d407780d3022e06042d9815100ee02543af807327d60adc79485830be10606004949507d206040c1ca6905990606004965913c905560a88077012a006c1ea93e9291a18ac8bb84b7099e42a20a8c009022e03bc06983e901ea52543af8b9910da054422c9365021a51ac0aa8689123e05ae00493da82ab1d7c5cc886d02a211640068167012a034c1f4801b02aa480c02d84cb289d05563af886d26ca025437386eb241e1f441298c510f5d05463af8b9910da025406983e902a203f40aa8161a6ce04320aacb9910da43645944151973214cc2c1856e822f025408b875f01fa18947b084570301045e04a8aa90ebe1894374801b095e254402d92031ec102b6004801b015903de5cc853311c621b2056ca5313ca3e5c5ba409581a60fa400d8715012a02b407b87a1107e436c4a8850c81c300247758a531f2e26744bd8d14815b006c01480f501de034c3788095015a0024a4a80e100a60552070c009292a0542056c009012a1c5438986f101de034c07a94950ebe006c01480ad022e03840798a5281c3006c0b0857902d603442fb92030dde254422c8455021a03820b5c009292a006c01480f30012525457d41618012525400d802902ab03ccb6241178012025437880ef01a603d4a4a801b0052045c0b0815514a5045e004949501e628aa06ac68d289902b662c862d0c5602b43af80d510ce0e844328e1501de034c1f480950fa218b431587130de203d400d811703e6159c03a816b00120fa4a4a854d1e0216cc21781831446321c4cb41838306471c7844183801252546618f3282d700245148a5313ca41744ce41178c5618b43e987d118b202840a0814281ab1d7c62c87d10fa618b431581170db21e8c06a85f508b2141208bd1b9022e03e605680a081ab00243d286db0c5618b43e987d10e2a316407780d301ea52543af800d02c2294c51b8a410d1a03548e489d081ab0f6406b80d5050e34a407c41618012025437880ef01a603d4a4a801b01e600a207cc0ad05c204fc05040f39b4a39e44ed409598b2034c07a875f003605840b58acf0cd203cc3d087a50f46025407c818908ee4d9400681831dce08f43e9862b023a0da20c1c5790ebe2b3c00d9365001a21b411e82870b161bbc0f38423083a190207cc62501f10256004816b0cd21e843af8c5901e62b3c0b080ef01a603d4a4a801b146e274404a85ed01f2290204acc590e2602520b5c71318b205ac04ac62d236602520b5c16100a603bc06980f502d6060cb6281899ada271c66189c883071d7c15f83a50ac505ae0b0871301de034c3af801b005249e40b5867f0892060c9b2927710da05942e8818923662ef20c4c0530f863a4415641838ebe006c93c816b107e2c3485f8181858e158a0b5c75f0d561e8465088651e0a219c0b584fb161a49f20b0c0090de203bc07a9495003605460148a291cf2294a07cc0f91856003207dcb9910c23a12079d2e712720a245cc40d381e6002407780d314f227e2079c00901ea03bc0698a3513f203cc51f8613003600a40228a0b0a3a1d7c3cb9389292a00443ff40ef8e2221c434d875f17f6210c8c9844f1ffd034e004801b01de03ec9aa89fb01ea27c406994950022)) (q (ReplayFast.packedGroup 6 0x62c14083d9260a010404882b710da219c43981db060a159c2b688b083b70a040208091056e076c29987d70c5e109c17c857911610be621480f7185209fe046880083170f64982807300ee0adc03f877727d64fbc3eb862b01ae001c182827b237e1bac2568059099e04bc42382d30141058e1ec930500e601dc37893f90eee38549f580cd0f220c7437b8f308207019c0278b990de201e408193670ef9040e5cc810282c30bb418c86f31335040e0b0886c81ef27dc0c589f480f32e6415b807f1c2a149c794907521c6035c05081030aee058c08683d310be13e409780572121019e02782b7003609fc011807917324d9c0334079809e006c011827f04160f641409305067e2cc2033cb99021a003443680d900f1013e02786f100ce0eac1e4810d07b20f6c3bc82f907ee08e402980f7253228cc3ed834509270a6c9ee40f78756013c033810d0ef20f6c1ec80f725320fdc11c80532f1628c211cc10d0ef218542f240f787021bcc027806707560fdc1e4810d0ef20e8411c89f1135e288418b913d132a039c07b80530c010fde37883c9021a0f6417c81890926055a17cc2f910e20fdc5fc82a6892704343bc83db07b21bcc94c80948757019c027823924660eac214c18902ae1bcc04a43ab856e1094033804f0de20eac31481df282e0bf4a2880bf23f6211c5ef82d1255e067a1d5c06704720adc21280531ff648cc14d81310fae3b341ab4359940e1bcc501423980ce3df46d940a79326136c4c74067809e0adc053823916d621a4433842527f21de46d98acb00cd08e627b810d07b61de494c86f106b24fe2053c04f0472043405383ab06964fe21d5c3db10be0f6494c409b8086026c18040f787b20434232953b01ee1a1a053c85f10c204341e487d10c3a039c05384650bc5029e011899f13f64fe41058a0d014e0ba493540e78c52189c15b83212bea4b640734239809e0adc7fd8425047218741d544258c2a439c43691fb0cfa003211cc04f0472077c11d43ab8416008c10c82e90df108ee15b942684730adc3eb945110da1d9424993f880d7062437a8156809f1bc415b86250ede1ba4027910f07b241bc11d842515cd013e3788aa90ede189400d804f19420f4c0318b830471013e312876f0dd22aa415b807f0fae0eac21484e5021a01ac256804f28a113963128aa9056e5ce42b14239819a08e45e38b992289136e3e18bd884ff21c43b48772848f09fc12344cb8d7a197a240c05310010f3e5cc80d901ae15bc22f800c861312040c08309035d039e30e80e680d31aa415b839d06020bf493d811502ce18743139479001a482c16e83cf08ea01a43939402873b18a40ef90d680d30c7c8d5806908ea48fc02e8737073a0d0a0ebc1d72b650a0664e82811a3912ee18f8eb280071a3c001421b80ea086a0aec6ab02b912e63158af88157160c05542eba0420baa25bc05b2c6d018e07e806285f73df417d42f990e21e1a08ac2f305f1000637a8000813b027408a438d8c420e3225ac5970b9d12ce2cb85fe802b165c00a40138b2e004a096c597025912be2cb84ba895b165c25b412f8b2e04ba254c5970bf100a62d78028894f16a401444a58b5600a2094c1290051047e08f8028893f170401444858b8a00a223dc5c9005111be2d1802888d31694014411b823600a2090c1210051049e093802888a71684014444f8b8600a2226c4a90051112e2e38028889317bc014443d896600a2219c5eb005110c62528028884312d4014441f895a00a220ec5370051104e2978028880f14a40144039905200e2001c00309d9086e10d967084e3207c138415d86620572201c339120910062ad894a87ff4acca5a43f9844655da055c02f01550fde43887b084f31b0c13c43a787920e9a1f9c6331fa90fbe15f84ea87bb1d0407d42eb81960baa1eac6a90ab90f3630f8ea6871f0e3c04a43c5844635e21dccabd0af50eb61118e50814b14cc05242fb9cb6180a17cc2f905f50eae30a85de84ef1ad413b43a58fb24a0a030d26100c1045608a9324872f016c78142c1878a44ca00fc2c1003d05462fa8150871b510c23742c58aaa1c8a083c2c5020d0e0635891f686fb189c98b43778a7615021b4c2b912550d7e15f880686bb149c229435b8b0633b21acc7672c8d0d5e30e890886ab4674a86434f90e650221a5c76722e90d163588aa686830cc478e432b8c4a5d72057c32b015d0cfeb2080fa8677149c29e43399696025219ac5cb21bd0cbe162858c865b167c0984329a90a0602191d49d01f50c2eb3380fa85db4ad40c442e9a38603ea172cf770af503467848094817702ec00840af81a2257c29980ae844b14b435892d9044a5bd48ee40af83b24b6418187d3015e118c98b86710aed0b0e2d88028844b07642968c71044a237472b41e18fa618a40f0862705850b7e310862301ad0b3e0ab80d3035e1a4c12b42c981a24cc2161c0d7060902960f980a4857b5a2c5ad95c7100a0c4c4cb42bb863a0bf215ac969030100260049046855b002430b429b801217ca14ac00912f50a36004837c81b7002406d428b801255ea144c009172d032600480c8850b0024493427d80121cb2137c009277901f6004807c84db002483c426980124b3a12bc0091e4d094e0048aae84170024105425180125852120c00924d108e60049234845f0024acf42298012) (q (ReplayFast.packedGroup 6 0xafc6fa96f3050658b414e810308b24c2a0ffc7d30fa20e341bb8358815b2b140c04065801e025434c80ad01f601ac00780950356062406981ff0de201920edc2d9067502b60ed80ad0de20e5442341ffaa6203ba0edc00f012a062434c80d3089e503c0d540ad815a03ec007809510960624378874d1cb64ac432a818f03b6034c63b8b1683b7308c0d140ad801e02540d586f100d602b42d985b5080e11141a640ad80d6003c04a86f1015a044e27480e0815b01ac00780950de202b41a481a3035605ec304833b052902b607281e300cb0d2419d4049801e02540c486f1022602b407081ff0af6012403281e3068a0cec72d82d901f64dc40354065834606ac0bd87bf012a069403283a9076219543a6840501f61c040bd89470c1101960d181ab02f61f143df87cb012a069403286550e9a101407d870110620de40ed889c80cb1efc04a834716ea09f407d8f7d16f636cc0694049815a038408981a3056606bc0ff857b001e06ac0d284c900ca19541d4831502f6093c89e905d07da0dbc0244065801e02542d984c9022607fc3e581ab031206943a680fb0e0216fc44e80650d32034a032c57b03462dec3688229076201942f380ef179a0b642c18ee888fb003c34c809488cf101c6fa44058de212fc26384c90dfe03ec7c888471cb2113a159c00f012a0acc03586b70de21014229c1b708a5101646f827c8567003c04a86f101f61d3413e81b71efa396ca7e82b326063ffa128c47b04a107fe0078095080a09f40ff874d01f507fe202800f012a07fc0db827d0de201ac35b845397fe193432f41ff801e07fc03f80950de210a2202c1130346003c04a8453080a03ea229c07f0f7e06ac41485b5004e2dd432a44298a4e160c22290a914c23bfc72d8b3f00b612d20ffc0ad0226003c04a81ab0346038414a81e303fe10163a6827d07f73df472d86051b3507fe03f817b176203ea056c11303461efc007809503fe0fec193802701590fee089800f012a1bc4274806b031e310c07d43278fbe0fea0ffc00f012a1bc413e874d03fd0bae60380ee855f08a47584049809223043864233852a33c42bd41138226003c04a823304fa0c9c42c4233aaa6044a0ffc0fb09d201aa089c00f012a06ac37880e105d6060413e81131cb603ec03581ff055e06c40988232855f1bc4007809505d609f40898e5b01f601ac0ff82af213e12d4378800f012a0bac13e81810226396c07d806b03fe03840d584d907e208ce202844883ff127c242805d037256541198c85030b1b240364113801e0254175827d030239740d781890de22f7c07d806b085201fc203857b022601fc2bd84070ba2129425381ff0242061494286230251044e0c4800f055e02543f0811288530bac0c0827d0de22f7c07d806b01c206ac21480450893428c0774429801e0254175818104fa0d143788bdf01f601ac0d580e10f9a15ec2ea8ad701de149c20241ff8d121a7c0ff4405855e06ac02287e10af6002414643f79bda03ba1d9d48701a50bae157800f012a1bc417580fb00d60ddc1d943db852a37521bbc31d11be3e1c1bb865109aa31dc1f88a610756366c1ecc8df00820c7431082d90c8e52ac20284910a02119a1d9c31d055e1bc41d987d11f0e04c453e865087671bc41578358875736ccb7f800686b30c747c38651088e0d362a8834985b24dc21a2c579216e078a175c00f012a1bc417542f999e2055a175c3951cb6211a146c7c50f9636b2141c12908a62a82128c44b00b907fe7e780d283c301cc080806083b72074635894310a505e635482ea82071124219800c81ef210c420844b1621003e318842904162b8c007404d82ca04ba007c6310416062407b857b08521bc40d1800f009a19541d4810302c72dec06941038af6068c32a83a9089e211c2038189103a06ac081814902c2043c2a48179094a41240b1805f8aee118c02f41798af6174427d8179231217ec0068565075a2f8483741798af6068c32a83a9035611240b1cb8d01dd0586253909d0051043e7fe8e0b2a7a1292081c57b034619541d4844f108e0dac20381890aa2040c014810f03fe101c146865507521142081c4cd162d01362278bde801f068c07b857b03561754026800f0762215a007c04d001e19540d580f70af617540c4881d020613844288209042a087c2938df504a2189c31481e123d20032081c04d0205044e6ea80d2820706ac07b857b0baa068c0c486fd0df61bcc089810302f205841d98899117e06ac287860a82c306ac8bd857a820717540d181a50205044e2ea81a3034a16dc081c89312760ecc42b404d801e195407b857b03121bf437d86f3001201340d581a312fa45940778103030101362bd8757035617540d1881d034a0ecc4268943113a16dc0bc804d0c15040e293930d1be9003e0d580f70af617540d18189103a1bec0d283a9001e215c3e287550eae1b2c1a4834d08fa044c49d40f78c6210a49a9820a809f013c03386f1011a4fe421480531642040c1ac816301ee10a4400926b02c226520b1c6f127f22c8407b8429011a0adc40093dd0fb64ac42608133102602d43eb8fff107a064c2a8843b0c5d040e214806700a6013c8748a3c80cf013c033808d0de20adc081828102c6062c21481db05064bdc183953505f2266c51e8a330b02325a17cc4291506192a0edc6f102c6) (ReplayFast.packedGroup 6 0x68c19382b7060e010c05c80e9102604cc13081351a520c0209ac0e9034e04cc4098261026903a60d181a7056e0c1c0708315035e09940748fff00ba02dc16e40e9860e069c0d180e1062a06bc178826515e20adc1798307034e068c0708315035e0bc41328af1064e010c05c8bb5056e03a4273884703830164a82818901a602542688b4d09ae023421587d7108a0bfc21381c08857055c39e89e10af503a60d381a301c20c540d7826515e2010c05c82b7060e10ac074854518620c42215c059060e069c0d180e1062a06bc193804301722ed415b8e071562095e04680b9060206f419a80ed83de095a074c1a70346038418a81af04ca2bc418382f10716010c05c80e901da0adc2348fc106020744036842b02c2137c28381ab23ca15ec288810c88d30c1c0d381a301c20c540d782b705e21f5a193c32701c20c540d78d97036e148416c80b71ee23ffa021c1a3034e010c0d7831501c20e6640980b5026616441308fff15e24ab2021c307034e0c242bd826515e2233c15b82f105e602dc02e833501de010c0f1806d12f211344248161031e2bfa184c26515e20adc17882f3016e017419a826515e20e0403f88cf01de07bc0d581e31b190bce16e88cd0aa10bc62938131115e010e0e88042856311340364297908a211c05b8293969a063a132c39b29dd08b61cd82f0834f01d40be81a6843b03bc6cc865483bb20845eb41c9852a24bc18687e4834f0c2453481a2833b0e542648846827b077c021411b8562068c06983a3228102ee2938583066a02ac05d8fff03660b84049c09300cd02ee39980ba812711dc19a851910e6149c049809103920d6c0368fff1e2d024e19a858301263ffc0d980ab06b6115478f821d05b5019e19a88710b06149c55d85710ade1154a678067034e05f47ff94fd245e337414b406790e22aec046887300ce068c0ab8189001e034c9fd81ae80cf2aec43885830a4e15c42b78455299e023419a88731cce341c7ff81ad1e2e06740fa830705e60d8403392b328e600143ed8a33146237a4517409390ba2e642938293215e046c1168092823f2aec9ad877b215d046e2938b9910c22174ab290af0127024c66a40bb80ba2bc42a68149108d01962e5805b0d320e5419980b508e63c5202fc7c31872101c22780bb00ca2c441c28399119221544298b8d0ba2129c25284cd083e41242a883e700be046a032cc390176113c42587c3108e019442a885708a209943dc88c9023e358c52286991c8e406434b813d117210cc285413d889e211c203813d08d207748ac82c7090710dc4b141dd8f8621543dc8259256e245209ec02914e20d9208fc44f108e101ca82871d0242105427d8421117240f2032cc390ba2175c032411b892e455c5034065889e211c20384a5094e0194a82871f087a108436a811b024204f408f8915001a23242a8814308d6120c98481dd0d09019626884990f86019427686530d322aec9c984972e62281a276c81d266e281a132cc39089e101c42384a510961f0c42a885708a21ee4464812116de541480c83e7148a1a5c55d850a8177113c203884b0f86063c422884104ca174405d885484cb21044228265094e129458395d889d710f425344e9a32e15ba110c6c30441139ea218e8300d913963e9862d0c56272a270c7d51d0604c226ac41f0dd90f8e0db8edf07c5132602584c9035e1f54187941701c2499432444c9860e012c88481af061e0382031c0631559131e09084c11e5a04a2260c4210c561b9a25fc6291b9d125641b803a88df03bc6b981aa88a70d9c7cc846e86cf1f4c315812906cd0cae229841f242600a42538165065511be11b87e3117211bcac6448f887a22e2177c2ef0c4a03f4373843d0842107c45c800d070604aa229c6250ee2114a195c00d16ba0caa23ecc1d01dd103645c840c88a710f43734425883e129a20ac12100510ca614d8329062605f44ca91ad133510262c190a92696117455d8041091e135427a8518880b1a64183831b10b2265a1fdc6930d2206ba1fbc599035500ee22286bd007629aa0b7c18f108900ee0b7803b08121812115c18902ae0a54678416f8d7a1024222816f14d61f4c16c855111a25bda0edc1db04550e9eaa596f105fd0c160048d5683ff04a425241b5891619720b1c4950a02473203ec18902c615ea032c42320fd012635b8452801f0624378800f012a01942bd807f08fa034c30c804900d6055c07d873d088a0fec0c0807d036a164420a407d888a034c6ec807d226e06ba0dac0e11cb606ac85584488227535cb5892bc809306d4007804900ca15ec23e80d3012a1bc418287b712b606bc9b881ff008a060407787a902250afe43c87d30c42188c02283a71b16079415f43b19c1e03ba182c0650af601fc0da83050a3a0114077430580ca15ec0da8189009211f4022807f01a618644118304836b01942bd807f001e02540d586f103464d4c07d85b5036a0a540d584e906ef03840f18d14836b01942bd807f001e02549a980fb0a4e02941bb86552de606d4036833a814b4d2c21f80a486ef06ac378837711be10a21bbc1a301c20d368008180814b510c29385872696474c26c84b5213e05040d880a4868b0b7417081b703890c160f787ce847308e421242bf806a0c12159c3f7035508ce1048232853b040c2524283843e08a46ef424f8826))))) (q (q (q (ReplayFast.packedGroup 6 0x308c5114231908a0a4c42341ed80f21f0c02181e300b208c42d9844f038207b4ae387db2b5201ea0f6c07900b208c4227826515e253bc0f185cb017e150c0f68043065e01b4400868904ae49fa0e0ca2d13fa26840e08d7c83db01e402181ec846302dc11881e300f2010cae387db00f609ee0fd8a211406334c4ee426583c602dc03c804310025a2c34481bf16de0b6494241bf8fb607ec4ca81bf1405095e98884830a2a12ba118c42b17bd043e2038161021e15220f6c29b1001018615c88a7046e0e5c0308ce3025a12b424c416d889e12a457885cd0912063c11881871cb607b406f83df002a05b2118c62b0ec23a7491b84b1046200320d9c2e1035a06ca117ce5b0b962bc419781dc845b27bc51089c50fb647220d9c1b305c1077615c8c85036706cc14441c18ba61754507418b908e1c440c7848882f717541ff4177987225f450040bb9472330c5214059894201640c74079834602ec15b8177091201e41b58fff107a1104193817b26a63ca40d5818b03ba038412b81568317438c2a8417b9ffe0cd4077838b0caa15ec66981aa80f302ec09980e102ee122415b81a3035605ec0e08cc9045a16cc196883915ce09ec0c58078845b0adc9a98157026603840d588472a0a1bc438f80b705c20b740a1831f035e0a6c69481bb052208bc79741c1817604cc07081a3035605ec0bb84890af6063c3888847046a16cc22785cd065a17541168021856e160c79490e3265a035c22c8021014201342b8417781760adc0d181770b662bc42e580bf1cb606ac1cd813301c205ec0e082650fae08e413dc295045908e609994ef00820adc2c1847704721464048912d1a26151cb17862e84cb068c0bb80bb15e20e6c0e081571cb653bc0d78095031216b42bd41c182ee06ac0d180bb15e20e6c09980e102f6113c2d993530af617540e0822d83c618220e0c0bb056e05dc2278af1073606ac9a981c1012e0a3a0e0c57b0312503c06941a79ffe3df4395844709362df42a84177817605dc05a822d026505de0d581a301c205dc0ab81c106d6069c12bcfd1035d069e02181a3035603840bb81c10716069c2bd8cc901763ffc15b831f0702095c18441c182ee055c0d581a301c205ec05d81a502de3324422884700ce0a540f181990caa07040d7860d227a0db47e8422fa27a0e84a288e8110d9070605d817702de332442382b7063e0994178838105ba0c242738733017207020ccc3ef12ba0f4c73e827b1d2d019e15b833508ee341c2c18733021a3ba4486825904be019c0cc885d050e2e620eec31f05e105de07081ab0346010c9a9857b02ee01649a9857b034602ec15b8847169a02dc17082dd063e225c0a180ef04120a546178655281a46fc4b281208287149c0a1417786d60e2c856865482730b8405ec2dd0352071205dc13902ae02ec2448cc90302068c02181dd017a0cb441e8177035e0a6c148802f18ae2b9c0d08cf501a502f605a80bd045b04d47ff40bd816a025442386f1005e16444678c570aa60a6c05e41dd827202ec244818f00fe06ac0c080e103ba2bc4196883d214603bc0558d07043a13940d981c4843b3ca487182e083bb04e405d8489031e01fc0c081dd0a4e160c797890c83bb038407781e30a3a0a5456b41cb8a4e0b2a09cc0bb0302068c9a98711035615ec0e581dd016a06ac5ef81390439072e9a9857b017606ac38881810346010c07081dd039507b63888235091220f457882b9278607d40a5828883972f7c42381a79502195205dc1a70af64d4c0078cc9012a07b457880bf073602ec05a822d053600bc2c88c570a9e02f60d0842f0c7502ee0f68af10736092405f85b30356069c2bd935302ae01fc0c48cc90302010c07090a301de160c0558d0705d6025c0699487035e02ec08d85d10179046e2b890290add025e2c18097166902f60c081a30caa0e8c0ab817b034a034c117811b039632fc1f6860b017a0dbc49f42eb88ee497c9b28b9926b6152a0f6c1a70af64d4c6648f1b03da02d40178135096e01720f6c1a70af606ac03f818101c211240d581a301c205ec02181ed173a069c2bd8cc9044721142938583121a088c0e28f168447149c9a98583121a505c05d41ed834e15ec66493531e3606040d183a1074619541c582b917be0d8412c833500b9069e0c081a30356069c0eed165089d025e5f08096834f06ac0c4881d0302068c17581a7034603a429381ab03020ebc0c4916516f6129406989011669069e0c4818103460ebc11185d108a103a6293931e80b31c8472d8f7d162e0bec302884700b2016c16b8f5a80870c1c0d382b7008603a402c85cb084e1d4c0c381ed05e207749a987d70c0a13240f182f317c20234266831900f6142a266c99519864a3a264c33501d111a6188806d0a8a15a45c541dd81d211a419a81dc89331d8493944698086109c3a980e90b9601640d3838b1ed210ae149884483bb0c1c0d38043084e1d4c15b80e90b960bc417981dd07420bfc02c80b9209210ac0b084311596129208ac2b71cae4b645f086b1022907760ee8319125e27544fe8ef317ad07764c9898b1342263c2eb81dc8857078c21583191316263c94889a088571f0c4978d9d13d5109e07485cb064f02d409a43158bae0ea40ee413588821b32074c043034e0adc1838fff02660b7416d80b700ba06cc3a94043834e) (ReplayFast.packedGroup 6 0xadc0df92f902b6552c98041bf8c4a225c7cc801d24c9069e00a83bd22b1061e7fd8bb508720f1c3b6404f802a00b402741278826040c093404f809e061c51989b500be478a0c3c04f1f060a6c325804f1f062a0a0bbc52703f1043e227810e824f13ac2528127001905b60bb810f802a0e140b69505021e10720bbc015070a11ec2258ab100ba08dc14f960308a505b600a8385108e541420a8421087a1b7416388b922b1013e027819f00a5017e4cd8581144d013e0c3804f089e05b40198583078a520c3f2805f29fd05b6027844f034d028e20380a2809f061c0cf817702da013a0d9c32927b9069e00a8395066213942709505016e3cbc3fd810a82ef00541ca833109ca067c46487c3032605dc39d884f267e1ac402584730dce17342e58f850682186c2a19310833f005419a8199815601c20c7c6b10c4a0fca0c3c01507fa31f487f8af1034211cc0f4808d27461bc46c9818680bf0ed402f418b939a125ca294187a91e20020b6c3c50bc2281c0b689d682f702349ee416f99e2455c2e883a1094e5774ac8416d8e7e05b2027c9cd1dea013a0b6cff319f1013e52889cd13c60ed402741519202533c1cb95ae82731a344ca412f861a274a095ca4302372a1c52841118c4a1ac40ec8642821f04849894105847e04aa072c41d03fd037e10a830481930f6c0c440bd8e762cd455d845d20424c3406c8ce7192a12cc06b804114b9028e2108482813745940c0409780ee12ca03dc62b09561b9a03cc41f0052019e26381270ec101860469472809b25f425e4043ad164fdc19c86972595005e0bd8550802b00547ff85cb064e00547ff8335002a005c02681e326a63ffc2e581a700f2010c400805985360e04046404d802a3ffc19a81e30b96069c1c58079008601340f195c70fb609ea026c07b2b8d005e00b9353002a3ffc2e581a7071601e4021833500b217f4541804c80b301fc6c481e3009e5a2c54187bd1406174c201404f93c6266c4e688e11411013690289e2802f00547ff85cb034e01e402180168067101c087854c802f0cd40b7401580f2010c00b8489002a02d42c8802f05f6223c019807f26a6013457885cb017e20e42a7843700b205441ae84ad29f1013600a80b505f600bc447803326a60a6c03c804326ae1202019c015005e223c00b80b505f60b8444b85910266122403c8043009e113c57885cd0b9602fc41c818f035a153c03084371eaa49fc24081f301420134097857502b2041200ac04300f2019c72d8017002a0adc05f8ae715e253bc12b4015802e019c2448839046a17340c38e5b0b962bc42278079008600cc0ee81b30fa6510c055801502da078c06f9353022248dc373825508460b8c0e28c9504fd00ce00b8067091220e411a8e5b00f2028c036862b0066024e0558d0680cf005c03c8043108e54148348711016e019c15b82dd063e050c14d92ea80cf005ca8280b7108e1c4483480790086026c0e582850aa210dca218ae704fd013e0c58016803b5ce455c401780f2010c00e93531992005c05a8591005e05f462b804f15e202fc0d6854f086e016468380970c5d016614d8480809f00bc05a8327108e12dc3994017803a33249a9807f00f2005c02c82b7009e0b8416e81a1063e0a6c03385b315e2172c05f87d72f2608e46c9899513e2486c5104067803a33249a98059002e0adc16e831f053601e40218845108e019c9754059802e0074664935300f2010c04d809315e2172c11781b3288610dc02c8963011a02ac975405980b201fa049c09b108e024c2a8409b8faa04e40984093888210dc39994430365005e00e8cc926a601fc03c8043016e005c2d98af10b9602fc2a385430192026c05e808d0126046c2e8824d28e503269a982b729de1f5c0208be10191026e03f8be1282e1f5c03682b900b2120a00bc01d19924d4c4228847002e019c1114017803a211c664935300f2010c0f180bd033209fc15b8be11b3604c400b81df01360b540cf8259048a070c95540bd81463324019807880b312bc27d84fd294100ce0f1968b0fb6086a00ec079105200cc07280b502661644017888f18ae016444b80bd089e2bc405f81ad0a9e10dc0e081bf03e62cd493f822d187200747e641bf80a605dc0df41c1874246fc3cd40bd806600bc62b8059111e225c099807926ae58ec0298407037e3e040bb40338066016405e844f15e202fc0e085830a9e10dca2182e1036606b406b8b290ae2028422c81650965070605e844f0b66016403c804303c60704ae381e30fb628849c991e0837f28e417293b28327457c42885d5140105be0f181bf2b8d02f6019816f00b201e4021884704621fdcb198729017a0adc17082dd063e499469481930d02095a05ec0bd0a9a154421b846b28860b8416e81c50352080c3428cd4817b1f5409880bd253905ee0148ffd094900ce03c8043016e07b419a805d00b20a5c2a3803329de01040a581f504ad052e2c1826501930244896403380b207b414b85b3089e151c06480790086052c0bd8a3903f600ca0bdc1f50f8605ea0facbe1051d052ea7680b7066a01742c182b9065e052c17a81f500da1b0c22a835b0a2a003474f8da88193016405b833500ba01e402180c904ca023411694730baa0932132c5830a4e11742048be10d6213a212bd27f10020b343ed80d082f705ec51289ef13b6)) (q (ReplayFast.packedGroup 6 0x98e003949884bf001cab64259800e09a212bc0070645094e003825284ab001c9d04251800e0c2a105c007041509360039704848b001c81f423980225a1a11ac01125b508c6003951c845f001c7c6422d80220fe2115c0072b7d088e00393ac8437001ca244219800e0862106c0070419080e003947c83ff001c9e541fb800e53220fcc00705d107d60088b8e83e700441d641eb80220eea0f4c01115d107760088b8c83af004442841cf800e29220e5c01110a905560038154822f001c08b41c1800e274207dc00701f506fe00389fa819b001c06641a7800e267a0cfc007149d06760038a40832f001c5154193800e295a0c8c0071419061e003839e82f7001c39b4177800e28da0b7c011106505b6008882c82bf0044367414b800e26e2084c00713cd02ce38588a28053101c00f80b3091e00a2059c079003e0e0cac68363046e0b1c02e8421090a00a201fc583054a00fc19e889f0166065c0844079893e1c4c03c410983d6073c084408b800e022a0a1c0070ac20f5c0ba41218eca21e47a74119800e30644dc410f8de2008c07bc6250eba1aa4075c6e91d6e1eb413982a681b71aac1478abb08ba2cd42af81d70205013e378804f004503262c180070a4e451c1f98abb166a157ca3c8ee90a9e462425984d90a2a12d488387ae8183001c00885550432451c1478583166a1064a3c85b3204902fe0038a3704324dda047c007043211c2040c00723b5019e046901a80cb001c08c4055853651ca00cc0070031013e3ae82ee806700443e7401f8242316403340198432571a00ac4a708420392008c011000f0054003814b0102087ca1882b7041205dc10a4007802a013c00c8ae3000e06ac2bd801f052a17540ee844f0285007e027801500322b8c003857b07fa195400f82b48033332400c40319fe615ea00cc04f002a0e5400f8019006202fc2278407000e055c4238181031215ec04780e100aa00640d7844f0caa00cc57a858301dd015615c816e809f00545718080806300c40c481ab0af617540a582f8806300545718006805703dc51c401f802a2b8c6648081000e00640d58157002a15ec1ca88fd00560f840c48ded1bbe03bc1d08953003e2532015c0070af60adc00c801511fa225c0d3865510420e540ab817b01a61d1401581cb01dd00ae66681aa803300ac01881f1041200640f74031829600540038055009e00c42bd404f80aa00ac003804f0182062202ac00700ca0154075857a8183043c0774055800e0154069802b019200ac00380ef02ae01540698745052a105c0b696570ca9019600380650af602060038015072a036a032c00700aa034c032818900560f6a032c007002a0194bbe857a80cb212c003805501a600ac0778157052a105c0b6826e80ab001c015805501d615ec1158055002a0c9408840558056001c14a80ef002a02042bd807f01b61474588806503c60152040c007010206240d5802b018203ba087c1ab018337b40ab4081800e060400a80810af63e3c01580ef002a078c07080c102be113c087819d1f8a19520afc02b12f203ba0a5cae3002903de51089c729e6277205fc01510fe03dc3948b4d04a23152015c015072a067c2c18335286253bc9f18266800f052c00a800710e6310c1a7802b060e095c00a802b063a2c845e28af104c6097c05f839510e646142ec9417201e49f43e98be105c1052e00a8007066200ae00a802b164103ae00a8d8f10e60f244338503003203ac66e877d283e0b2414c92752d9a5522075c01510e60c941e48d8f10ce140c70a8f3f2aaa3d64565815f06aa0bfc7bc840f06a61bb42678b10803300541928d8f003207644a44081802a21cc35880ea800f33240038a511472052c040417b863a0adc0df81c08297005447e81a1063a50c41ca8133016e30f452584e515625414578825504b63e640ad408f8c924f140c892648103001c51c8a2d14a2020400a839503ed02064d091951919001e664800680ef4be41d34051903e064a027c61f0e2e3762003c015009e4d340038a330fb6017c249804f002a23f4a18800700be28cc3ed81a900ee01440bd4077809e005447e81a9000e50c402f8a330fb6061c0bd4007809e00541ca813301020a6c00380d103f2265200fc2752601001e0f4804f002a23f40d087db003e001c0298c3d155628ea003c015009e23f40f48081056e225c0d392b3003e2bf4003818d0575001e0278081003e02440208015063a23f415b83950376001c8dd825b01b2056c03b845f03e615e4458945a803f02043ed829b0a16013c0f482b7002a23f40408897034e4acc18e808f03be007c4a683012a520e848eb966a811f013c0408041002a23f4a1883950376016c12d815b08ca07cc2bc808f086e052a0f9c0810fb6124a040c1e9009e005447e94310f8606a40f98a21146201445878a2f1462005447e81a9072a53bca1882b70a660b0412181a715e20204ac8940f02c107ce0f48015009e50c447e81a90d2e014400a88fd27460e540d08eed010101460288ffb176a066c0ec92b3074251e4a67846123ae1a1a0f4c1f303d203444ca81f5053607e665e89ae83eb013c00a9431072a53bc05b8af12a0907ce1cc804e83db0a042458c9c837f06fc97c8aa483d31a5c3ed804f0396142a0eec015072a02dc22795048397005447e9431066a4f8c0a941c1863a) (q (ReplayFast.packedGroup 6 0x752032c02b0d32019c0848064831f101c401410980561a6411a80670326063c0fd81090056064c0cb823b0baa08920bcc52702f108d60338193031e07ec084802b032608ec0e080db044625a206dc407051e05e406d82348477064c7438223051508b644e83b71286377a0c7c06702ee00ac0c7804b0231083e09e813082e70c740b9418f80ce064c084802b032e063c2ea820f044b25a40e0420f863a00dc743847506ae04f411d418f8326063c0e089690ba22aec111418f880e0c740c7817386ae366a090c4072962146c16485508217012c090408f88261d7431288031e5e042c1be8ac308421aac0b9850c80cf00ac34c820f0fb20154033808f05d5019e033820f0056047c13f408f841e023c033c20f00ce0894116832d0fb20cf2116c22500ce083c1dc832b00ce0894107802b15761744116432b841e1f641958339067b05f402a433980ce0894107832d8fb2010a195c02b0c4a1f6422e85830a4e549427442eb841e019c3ec817d0085044618f8110844b083c03387d9005602c402a4115a5961c0c19c40b1856e0c7c35881151cae3e8c5da81d902220d0c9bd973302ce089413784790161019e03386990055019e10787d900aa019c015827b823e20ea047c0592035019e033820f0fb200ac34c804b00a9019e04782eb041e00ac34c802300ce20ec0c5c2b7261a341a033c27b04ea406c0c5869700cd09ee2c18ca304f624320c7c2b7033601c421884410a22127c26f408f841e1f64015869900aa00ac34c818f011d0c96203862500b6127c195409f880e027a175c02b005a0adc07382eb0d4636dca2a865885d7083c7c7827f8536406a13dc5b304f509ae0ec831f00d108d60e2835681e703cc82642318d320adc0be80b506420e7476e420f8056065641d80c18d32030201fc0370d520adc18e839d0d320d0c6a394bb069606ec12d815a806f0adc07383d4805700dc015803f033a067c1448bee818b031403f403f807e1f64030d4732b8e1a240ed8052807f1f6401b80608057011c01b802b033e067410c8a86805700dc015803f0fb2083c0ca4047888a02d42c890990aa604c41f8919d008d00ae118802b005a09ac41d4231807e40ba0c8c791178e02d463c94b6818b08d417585b5144e199c4f7403f8fb200dc0618060806f00dc0ce81970322052c34a827f007e1ad40624191806e065c015823105120c9435b81a700fe07f40e081db1e220642192c03704620a2400c4231818600fe01f80379076406c34481db006d06563ec802b032a01fa0eac5330add046e19082b7102604cc05a81b104de46ec0988551087e57d201bc02b003600dc011807f144616d413d40bf808a014a01bc02b0036008c03f901b0d1a02fa015c037023606740c982310236064c01b81bf021200ac3e1812b0436355a095c0c703a9046e3ec811b064a04aa165c70f0c3e1304a2187d7083a06c4825411b8fb200dc0158325148627a44fe8a2d0236274c80091cf1342030c4dd411b93fa1f6446f82ca806f046c0c9832d006e09a419ac7c31b62065a01bc11b0056256c0a581930212067401b811b033a00ac4ad814b0d2a0c8c12b8800865b046c196819f033a00ac5f78257028e0a22199c155080e06740cf869100ae1944223849f184e1522196c02b02360cb4084432f882657aa196c19d12b6052c0c9830b006d046e3ec83251486046c192802b12b626eca628a42865306dc2654325864a20ea193c2b7063a3e1c32884470e62044c9b8851707b10ac626f82b10aa1044e18e86b5056e0e34089430b863a0adc203830a864b247434481db00550aa626289b480af0c7415b8057072658e429082a8858b0b1426e84288647256c29382b7063a3e1c3288731088e29841d5430d866206dc6e380b71fea0f8a185cf870e62194424f835885df277c34a8691134a256c4f141478666161c404408993b61604726898a80cf423c4ee402b811e086401f802b059900fe10c82ee8057019c0158089010208640be97670d1a290c1b88a23028e2dd2015c067061a0c2c0408689011a00fc01582190d1a288c4cb858105790c3610c89f3281627c2185c06703330664184c49f21bd019e10c806705df0674a058176858306f415dc3a1057507b624f810305dd019e10c8067059904fe0f68812813f0adc83a8f2900da52da033c06702fa020404f8b8881af0c7c15b85271e521f5c83a90e309ca035c25d80a1027e061a033c583056e01c417282c108822ca46d480d9096613d43208066860b27cc4f889ef0c7e2632160c583056e0b0417281031b51094e06682528603021c04a42fb87923c2a17ccd7301dd0bd630e846685e7160c24a42ef88261092175c9dd2a16276a174c1d116390b9622a845925f236fa005c3d1001500de01b81c085ab187c3878dd8859756ac4dd42c9890a0172163c485093e017215ac5b30071048e09180a0854f5cfc3b1429f877a32ca129cf371b964d9424e82528533006c14042978802072a064d531031100a667e8e790b6600a2052c0c901b5004600883b0800f001c0524293800e12d2145c01117ad065600381948513001c19f4027800e009a0bac00702e902660038098850f001cb7e4285800e0a2a140c011083109fe00383dc84f700444ac4275800e454a139c00707e909be003924284d3001c92d4267800e42ea132c0110bd1) (ReplayFast.packedGroup 6 0x5ad42b1402f805e10746e24069808e00ac016806902ee07ec08c4069805a00ac0348a69011205e441d408980560222034c3210056000c15c80b51026434c76e8053031a01a406840898432060a02fc0b5080e1644b1d854f090a127c21b805d190a06b40948396805f007c017403d8352041a017c23f262618b48d9871309a900b6092802baaa6000e0158307005a00bc3a98075000606dc6cb8521045e05240c3825d05d20612001c003005e00b401581bf0632069a001c02b005a00bc110803d005600bc016800300ea1d4c1c080dd03a100f62bc802b005a00bc03a8753060e000c02982f1056e11dc0868b25260a0f3c17f402f805600b401e8a69005e29ec08d403d818600be0be802f005600b40fd802d04320314001402f805605f4001801b04e600b40fd821901e601fa016c02b005a00bc1838f83007a0adc7c3865100be00ac017802d0112000c7c18bc7017201fc26d80a7063626a2048c79107920adc7c386510e6231dc22382bf0369010634c8326807b00ac017802d03aa000c7c18bc7013201041838089015600f4698857900a60364a94847700ee024426940ab80fe16d43ec8298805b011c0178003032200b2017c02f061a256c01d402f805e000c01580ab021602c2055c02f005602ac058cf8f2236523c015802f0446000c03f8087032d02ae0178003005602fc7c7813b04460374a47402f83fa00bc0018f8f056e0bec5ab808d009900be00182b705f63e3c5ab808d00560c1c17883c9164a322c5e383cf0af207fa001c02b005e000c3a98047005600bc001875314d202d415b83071dba00ac017800314d21d4c099881304c2061c0a2826f016a0adc0fd83070b22359c2a98487073a04e2001c02b005e02ac03a81fd005600bc0558075000602c405ec0a904be0c6413140ab805e0492033c691263500f64cd831b136900be015800300ce00bc01e80ab00a61a641158edb080a26c2055c3071f060adc7c3865100bf0b14184403d80ce00ac0178003053608ac029808903aa0a6c7c1809900a20c1c3e185270456017c0848137007a265c05e8598805f019c001802b060e00ba026c05303fd00be05a802d008e16440fb802f10264b541c88d29026a110417e849f0a9e09d41d0804c80cf019c90e802b025e02ac0298003043206ca0aec04b01460c9430d40ab825e019c358845d1516160c05583f317c24e6c038412f80ce000c13a8ffb0742066c0ec86b108b605743424067800609d401583070f863e3c0338223032e032c0db86bd167a11b496a87d10c3e4d7c22183e70652134426e859902c1032e126831304c5019e0fe8f8f0006023412282630b0207fa001c02b03e6019c09780cb0005057639d81e8819700ac534807501960722033c15d03e6019a0aec00303e600ac18387c3005a46541118197019f033c15286ab009609e411892d500e2186c6a3815d08ae2a2421b879d0d061244123820502fe413c17142318262145c22087af0e76166424f82b0844b1d9c28987ae8447070418981a6819f074c06741f3800600ac0f9826b04461a7c1188752844700ac0f98307000609ac3a982b7016a3b740ef806883e7000c0f9802b0f160c1c01b8173827a04c40b941f39d0e000a03bc2b700ed02660a5831b034d000e0158003013204bc111802b025e07260e481f2844700ac03a8a69010a161c9a59443083636a42e881f2825f04bc4fe4221932a0c644f840a9815227f20e8c997063227ca04cc003005602640e881fb837e0c5c0a541d18006026409c40eb8d6a03aa09cc02b0ea6046c0e8802b027e1d4a089c305063204e44cb4099800600ac46f8099024a0c1418c89a11316264c18a898e81330adc01587c301ae021418282ed0632265c4d094bf1315000e001819d0056044c0d3831b0296256c0bb868d0626070404c828927b9044e001802d02263e3c01682b7032604fc0fb881304460e4469482bb051507564d7831b132904ee4cb8313139102ee3e191de80a326ec18d89a080070144001806780ce00aa001c0510006014c4ad802d03a901460018051064e0742028c00300a6256c05d800312b60144029892c80a30adc038802b060e3e1c001813b12b6014c3ec85b527ba1a2428b8281054a1f0c62c87af0e76014209dc30b0276000c0e8c05301a104ee015830700670adc038849f05e20a94220855102760b5c11081d1006601b209dc2f1056e01c424f84410aa2139c019c44d02c1000e015803300ce00cc001895b027607563ec82bc832f27141898992827700b4019c00300660c8c068c7d924fe4f72044c9ad0636264a019c2b705ca160c038851708821902001c02b000600cc033c02d1f0500ce2bc802b0aaa12f43ec8307005a1b0c8ca80ab00e2145c220835b2152153c2d98c7509cd000e033808900061ad40ed4003805604dc1838109056e1fd42aa87d90f8604fc0688f87132e26844698993130e184c2da892505020dd41d2855b113a22841b588b52976068444b80030c7a2254217803321520a34149873b027504de18d85811359042615b8e4d06123e1c96a93cd00ba096c0ad843326cd022615b85790d860b94038851708821232033c0890fb2019c17793dc80cf022409b4065866201ba015c02b0d32019c0bb80651506067a032c067005601943b2817704323064ae3814b0af21e3c12b845d215e)))) (q (q (ReplayFast.packedGroup 6 0x153c1ad806c8027000493f808d04321a240158003057231f40788071044e145c036835b00a6009415e400180261a6402d80010056069c0df83190045000602d819d000600040098e5d009a052c02881cf004e099c30c91370381016e032805b00060004013802b2825019600182b90026187c683814e80c70ae41e98e131942158caaa8165042d016e01580130006397400080c300a30f0c1bf82b90c3e39bc2b1404d800221e400d800307860f2c5af801300560076730837f05721044abe82a31cf6040417080b71eb500060008699002500060158001034e00740df8319000200ac011c289100100760008193003a09a419a801d0002004c0018e5d0326008c1018003018e00b4026812703da02bc2a38120804700ac0018e5d01320cca00ec0010026000c72e814b033a00740e081c70256095200ec01d0002004c001837f03260ef47f594ab0e620cd416c873b00c6086a00ec0130172000a000d01b060e004c015800305720194041800100de3e0c3a9801d00b5000680d80130056030480d808300ca004c01580030f8639740288f83077a0344011800107ce335a041c0130056000c0798e5d01060bd47c140f3802600ac060c75303fa01d2041c003060e00ac15c837f1cba2fb416e8f8305b20ef4060930f053e008c04195bb0201019680d8307002600ac00182b900923e0c3a98feb06fe1cc41a482dc80b70ae4032837f063a0ef47f594ab2976016c5c0954b03624c04a67824308160d940ac812c8003000450440eb893e113425340d18056000c15c837f1cba0c747f594ab16b2253416d805b0ca20b6497081b102b6149c234815518c5029e15c841301825bcc31082df0252028413b83ab05a6093cb16829c803f1c3c30f8e3305aa007c053812702060b0c26791b28197101c05896f30c42039202dc05b037246d2024c1b70d6e01240b88731016e3212060c4131be902e620380b10c9a0b640578550809b000c72e80890047000c016837f005652ec18e83bd261e122c04183028027004c015828903fd004e02680030046030400980270056504c001804d004603040098027043200ac8db80ab86fe0ae419884e11a8e1f5a009c07f0572189405c876f0ac60a1c77388eb07ae004a039c625057206a40e98b92809b013410c802b0006032c0268219005602aa026c04d01a2030401182190056000c07593f70a4e0ae41bf833101e201c487f8d4705ba01b421d8463085a084c10384a3099e22e43bf8311081601cc07f40eb8046030400182b9063e2ed47fd8f6d00160e8400684652cd642cc13a40e7880e0ae41bf833101e201c405f84e7089a120a06ec407063e005c6fa8d47093e46ca06cc407000600aca0b80b103162cd4184862723660542068c023043200ac06891b7003b000c15c93d70c4a00ac2b1823f03be04f400e882f05a20d7a068c0030572008c9eb80c1043200ac0688043063e0bc427140d18c4a0ae407885628183030410c802b01a202aa00bc4071b36505c5f086270252005a068c0c100460864015826b27ed030601180d1009600ac060822a8097000c1bf802b05721aac19880f100e231f4152804b1a8e089445c80690bb903460018023043200ac13c80cb810246da062d73f00c603f445c8227016e0a9a060c0c100a5030e0138f83203502ae3a994728117101c15c837f0162087444b80aa804700ac011821901161d4c16640bd8572101c03c801f2366503444b821c816b149c15c8079003e46ccb16940d024e08dc164408b8056008c00180811f06022a054c37f06d20f04082408186fe0a7c44b94ba805b0efc11e83ca802b101c15c831f007a53bc16e84e5002a02dc2738e9f00ba10ec7ae85fa8047008c026402580060cc487f837f00560ef49878083004a0804730840a8047000c011802d010200ac001802704324fda040c0c3000500b615c8d0700fe0dfc19880f1008a3e1c5af84e50c5e20940964023843200ac011802d017a51ca016c0230056000c01680cb010100b687f83bd016a08044a64023843200ac011802d27ee0c7c0158003057251cc05482ed09860742016c023043200ac001805527ed008e011802b00060a9487f81a1005a4e8c05a80811b26523a05ac37f077a254a011c02b016a1e14011811503fd008e05a8703145e1e1401182190056000c02a80c501962a1a062c0030572149c683862b0c5a438c05f80c38036094a05fcc7d044d02d60118219005602d405f92cb03fd02fe015800300aa446ca3940b580460204026802b000600b402a8074810b4f0c07890ff02a6089a034ce6117d5015629382b9063e00f46fa882b0c56139417f90e306a100b6293800327860ae41bf833101e201c411384e509ce10ec25595d48057000c15c806900aa067c0158251016a1a74042814a8057011c10c8055005600b40fd947281730ae4312876f01fa158a000ca05141e000450340b580d20234061806780ce0aa2042c33700dd01560238085005600b453487d900d20152057c49f090a419c6424085808e000c04280b500d204cc1c380af00a60a6c9df40b581ce22bc6fa40af902623bc64e80af03be06ea058c2b9080e1f5a042c047010a014c034808d277d0216023802b0fb2000c15c8085027e060a055c62d06cd029e20981170572187c00f8e3301d6092c08186e30585022615c861f03ce) (ReplayFast.packedGroup 6 0x16d400d800f001900660008005003200940f7800b12b606bc43c801b01a6007c0c0802104fa0aac5af83c3003a0f2a010c00101de011c3d480e0803f0c740484019808a001200ac0e103c62b5a008c00100fe09f4008400d843205b2005c2190002000c002800980fe06ac2da801b001e05b2002c00300020024002857b042a0fda002c00b017200042bd82150caa00140d196210002195400281a3001a0102004c0010af6002c07a8008800b00042bd80050012002c32a830b01590016000800d0e7600142bd8003000211ba006c2cb001500160018001001615ec10a8413000a003400f8009014e0aba006c001000a068c32a804100021954005857b065e0604562800b0e760b2a002c001001615ec18581470302038400687bb000a005432a802f0312003c004815e802b0004005895b035e0c3c06981c70af60854576400d8002000c005830b0af6034c006802f0312003c67e85b31baa1744065400d8002002c4ad81af03020c3c06981c70af60854576865480170004005800d0032034c10a800101de15ec8af8001043202542bd81a30006579c3ac875b004205b401c83790029008600180130b7616e4449800101de178413840158002000c00980ef0166099449d400d8006000401680190346034c04a857b002a06bc05e8925210600340d54015800215ec00c802d001603bc02f80e1080e068c04a81ab2446060418f961d004200d403c82c90029008600080ef01a616cc0648015880e01e48d980148017000400c81a30af606ac005809b0002000c04a81ab001616d401a8527005a0ae44158f291e5e01b4050811d0041002e00180010032068c00581af012a15ec0699083124a06ac01680b5001b0004069857b03121b4400080030af6062406982190502000c00985bf0b7a224c49d85db1ba9002e00080030032068c0d5802d012a15ec00585b5006a015404d400b80020064016800b045202d4000807c801700b415c831f00163db4006810326cd00b600080030032068c32a80410af606ac01681af007e1c1c070403f800219542bd81ab075200fc00081af027e0902020c00101be15ea016c0010caa068c2bd81ab075200b402080d7007d0106000800301c2068c1a68654805b000432a81a30af606ac1d4802d007f0774077402d8002086407485b304b100660018001003202542bd8215035616d401a803f000206ac2ea9553005603840c081d70e7611240208583005901062ea8c590e2a02dc11c8226805b149c042837f005a031431584e5097202a444b800d039a1baa01fc019000215ec0d580d3042a000c2cc80010caa17543ac8001012a000c0098296806b00040018ba9031100660008019012a15ec069802b030200d40d7868f01163f3c0c4403580020064203837f057215ec10a833101e243fc03882dd093e01e418884e703c203fc0758beb0ba20e840e5402baaa60dfc1de930f00d2020200cc001003209f40c08655035615ec069802b035e0fac07080339c9a11f2015c0010032060432a81ab0af6066423e4019803200040698095035e1a3c15b857b042a027c0c480091b020b045bd4023880e4f14b1d849f25a9006618e8032802700040d2400381f6000600080030026010412840138082000c01582890026069c0df83190031004e00986990006000401a81f88007004c34c802300020a6c01580130006010c0e28357051e00fa021c02300020a6c0098e87007f008c01580030ea620ea001c02300020a6c015801300060dfc01f8f830329008e02080230002012c02c801300061f6401580ab023e010a025c0130d32012c01187d90056013402880530086004c01580030572328c59a8abb120205a404b974680a7008c00080131ff60e840c582ad017609d2028c04d002600ac00180d901ba010a026c00100261a2400182b906fe03c419890ff00e202fc0988d4700da055422b8483086a128c108840c8097004c011811100061f6401582b927ae010c001801300e604c415c8071017e110403684ab12c5008e01180418d32004a011c0030026008c17b802b0036009c03a827a804700d4009802b04d601d45c48013006a09ac00086890056014c0528ca30542008a01ec2b92c5a2bcc5c884a4806b004c13c804a804b070c6264013802600040018025033a1a4434a819f0092052a012c0130002009401a803d0076019a01ec0250fb2004c015800300921d4c030403580260004344802b00060ae430f8559071202dc1a287c920fa019a012c7d900260004344802b0006397403381db00823e0c0304013802600040bb868d0339004e0098001011a000c012801b004e00f2012c025002620ec000802b022500960128013000249fc0468035007b0864000802b2d1603541c740358b06149c000868900060ae418f800b2c3a3db400681170a2a4d9c28187ab029a05ea012c013000249fc0468025006a004c015821900a65a2a01ac001011a49fc009802500064f0c10c868905720c7c01e82f1022e00d4a7e82dd016e01b462c805d086e01ec255851709be1ed42a1821102c500d6000868900060ae48d984410e26145c3d58761009a01b401a8122809b000c8d9836b09560ad426f402580064f0c293805520e6008e2c1852700021a2400182b905ce008c8d9805d02823bfcb168af3086e0f940b380f88047160c29384410a2e)) (q (ReplayFast.packedGroup 5 0x1ac1f88bf6803b001c00080d30af61d14009800b034607f40d783fb05221e240028001000611140d586f100d62984a588b3f05f10066a9b81a2802b54dc32a4013800a000c0008007001e0832005c00101a60054009800b000e00040c081890e7a186400c8005007500660d783fb226d002e0038001000a034c009800b03fa0fec3c881bd002a03b45e382df17990056005801900260074000807f03020004077851d008e0a5400a401d8026187c00c8092803706ac00380870005006600582b7063a1e44009861f061a366c2938e2103ca46c4af9844507e1004e00380010006002c007c07f001b0c040d5400b800e000c00080d30af61d1410a81ab0b32001c0018001001606040d580d30af61d1417c80050002101c106844501a6085417983090b060cec0d7851b1dfe071c7fa82ce801700140008155041a015c32880030002001c0d580d30af61d1418482f8800f00140008156800b001434c8003000200340034009800208a410f84070af60024094803c8013000c20391b323be174407580e4800f00042bd800701c200140d5800b030200240d1922301de459406d40098002002c0c081ab000e038400780ef214600040018013000a002410c81ab0af6013c014818907d20d1c04a855b19fa0a142df837b0492101c058941717c2089a007c003000200241bf800b0356001c10c80050a4e47b40078e79002f149c8f680b1282e2cd431381508017000400181ab0012001c002802b0346002c00885b500390046203818f0162505c00b8be10c4e127c2428129072e0172005ce870009002600080030caa15ec00380e1035600240d7800b0e0e068a005c001001206bc0d586550af6001c070800b0302087c18794f3002223e407740118002000c0c08655012a0864002808f0312156c001837306ea004c1da81f503d608b2005c009000e001418e8173000a0c741ab8bcc8013000c00081ab0caa15ec00380e10012068c005807520c1002e1358004801300040018005035615ec198878b043e033a003c0010006086400480030002002c2bd8007043200140d58117002216d467e86f101ee082a008c05f0002000c32a8007022e002c0d18219000a043c6d2400b824a001e00082192aa6001c005801b008a09b40f880108017000400381812aa619542bd80330355001e01b80058002000c00c81a3000a01fc0d585b50016001c023801d80020a541bb81aa800f00040018005001601fc0d585b50032068c00d800f0a4e001c00e801f0caa0ae40248ba7038a0b6416e836b02dd007e6f98002803b00040018019034606ac002807f0b6a006c00780271be61952006c07f0356) (q (ReplayFast.packedGroup 4 0x15ecaa980170002001c15980128023001c0008013001e00c40c0400f80161a640008011043215ec001800f0002038c0d54011801600440058001000615ec32a801508fe06bc00c831d0642068c07083a906e2007a00cc015001636cc53d8527041d005600d80150006001c00080950caa00640008007002608cc005831d00ee10cc55d4013801200040c4400f8012000c002800100d500260058699000e0004001800f0002002c0098009057215ec31293d701de08242f082390ac5004e00580090c4a02c2004c0010026002200dc001002500260058001000619542bd8219080e028ca21800901c2008cb1d8d850345002600580010146510c9eb80ef031e06040048af5035d0026005800500121dbc00d86a5013a12fc90e817502860f3200dc0010006001c00780098012005634c800a80130004004801380360252004c013002a002c08880730016028c036812900120e5c1634015800e000c00080130346005404a40138016039c0ae800b800200140058013003a00ec0d7401d8002001c0c4801d07660602005c001003a002c010816b0112004a010c0130c3e1af4536401f8002001ca4581a2803b007400982b70016111400f80050006000403f81ab019a16d40108655004e187c03140218002000c6f981a2803f000400280030de2) (ReplayFast.packedGroup 1 0xb0d3200040038003001a01fc004800500060004007821f0af60f841fb800100120014009800f0af60f84141800b0002004432a837f001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476676 : (runProg 6 (evenMask 217) (s2476676,get4 s2476676 0) p2476676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  intro h64 h90 h100 h106 h112 h122 h123 h125 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2476676 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3078 u64 64) u188 188),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z978,(R Z4124 u112 112),Z978,Z978⟩,Z1623,(R Z2433 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3308,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1153 71),(R u100 Z1838 100),(R Z2642 u123 123)⟩,⟨⟨Z567,Z3934,Z567,Z567⟩,(R Z1372 u123 123),(R u71 Z2003 71),Z2762⟩,⟨⟨(R Z787 u112 112),Z4012,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1509,Z2242,Z2857⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3118 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z999,(R Z4140 u112 112),Z999,Z999⟩,(R u65 Z1676 65),(R u121 Z2522 121)⟩,⟨⟨Z417,Z3375,Z417,Z417⟩,Z1202,(R Z1874 u5 5),Z2675⟩,⟨⟨Z616,Z3954,Z616,Z616⟩,(R u90 Z1404 90),(R u57 Z2080 57),Z2790⟩,⟨⟨Z845,Z4031,Z845,Z845⟩,Z1534,Z2309,Z2896⟩⟩,⟨⟨⟨Z188,(R (R Z3205 u122 122) u125 125),Z188,Z188⟩,⟨(R Z1051 u69 69),Z4156,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u106 (R u100 Z1730 100) 106),(R Z2567 u178 178)⟩,⟨⟨Z484,Z3817,Z484,Z484⟩,(R u121 Z1257 121),(R u6 Z1914 6),Z2691⟩,⟨⟨(R u70 Z668 70),Z3974,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1420,(R u106 Z2154 106),Z2809⟩,⟨⟨Z902,Z4067,Z902,Z902⟩,Z1563,(R u106 Z2360 106),(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3247,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1100 70),Z1784,Z2594⟩,⟨⟨Z525,Z3912,Z525,Z525⟩,(R (R u90 Z1320 90) u122 122),Z1958,Z2739⟩,⟨⟨(R u71 Z723 71),Z3996,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),(R Z2196 u171 171),Z2835⟩,⟨⟨Z942,Z4085,Z942,Z942⟩,Z1583,Z2394,(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3099 u122 122) u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,Z4128,Z982,Z982⟩,Z1633,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3315 u112 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,(R u100 Z1842 100),Z2647⟩,⟨⟨Z577,Z3938,Z577,Z577⟩,Z1380,Z2019,Z2770⟩,⟨⟨Z792,Z4017,Z792,Z792⟩,(R u90 Z1513 90),(R u100 Z2257 100),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3158,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1003,(R Z4144 u112 112),Z1003,Z1003⟩,(R u65 Z1684 65),(R u121 Z2529 121)⟩,⟨⟨(R u106 Z451 106),Z3384,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1212,Z1883,(R u100 Z2679 100)⟩,⟨⟨Z625,Z3962,Z625,Z625⟩,Z1408,(R u121 (R u106 Z2096 106) 121),Z2794⟩,⟨⟨(R u90 Z873 90),Z4038,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1538,(R Z2323 u125 125),Z2903⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3210 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z4160,Z1057,Z1057⟩,Z1746,Z2573⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,(R u90 Z1297 90),(R u6 Z1925 6),Z2700⟩,⟨⟨(R u70 Z676 70),Z3978,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u157 157),(R (R u106 Z2164 106) u122 122),Z2813⟩,⟨⟨Z913,Z4071,Z913,Z913⟩,Z1567,Z2365,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3260 u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),(R u100 Z1826 100),(R Z2619 u179 179)⟩,⟨⟨Z533,Z3922,Z533,Z533⟩,(R Z1345 u155 155),(R u7 Z1971 7),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z730 71),(R Z4000 u112 112),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),Z2205,Z2839⟩,⟨⟨Z949,Z4089,Z949,Z949⟩,Z1587,Z2401,(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3103 u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z4132 u112 112),Z989,Z989⟩,Z1637,Z2488⟩,⟨⟨(R u65 Z399 65),Z3319,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1181,(R u100 Z1848 100),Z2652⟩,⟨⟨Z590,Z3944,Z590,Z590⟩,Z1384,(R u100 Z2038 100),Z2781⟩,⟨⟨(R u65 Z826 65),Z4023,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u90 Z1518 90),(R u106 (R u100 Z2264 100) 106),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3181 u64 64) u190 190),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1034,Z4148,Z1034,Z1034⟩,Z1699,Z2541⟩,⟨⟨(R u90 Z459 90),Z3613,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u57 Z1229 57),Z1890,(R u100 Z2683 100)⟩,⟨⟨(R Z631 u69 69),Z3966,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u90 Z1412 90),(R u121 Z2104 121),Z2801⟩,⟨⟨(R u90 Z880 90),Z4042,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1543,(R Z2328 u125 125),Z2909⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3232 u64 64) u191 191),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1077 6),Z4164,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1769 u36 36),Z2580⟩,⟨⟨Z510,Z3902,Z510,Z510⟩,(R u90 Z1306 90),(R u70 Z1941 70),(R Z2722 u181 181)⟩,⟨⟨Z686,Z3982,Z686,Z686⟩,Z1457,(R (R u106 Z2168 106) u122 122),Z2818⟩,⟨⟨Z926,Z4075,Z926,Z926⟩,Z1572,Z2382,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3292,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1130 7),(R u100 Z1830 100),Z2626⟩,⟨⟨(R Z551 u140 140),Z3926,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1353,(R u71 Z1988 71),Z2753⟩,⟨⟨Z745,Z4004,Z745,Z745⟩,Z1485,(R Z2219 u123 123),Z2844⟩,⟨⟨Z953,Z4095,Z953,Z953⟩,(R (R Z1613 u64 64) u160 160),Z2422,(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3111 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z994,Z4136,Z994,Z994⟩,(R u1 Z1653 1),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z408 65),Z3328,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1194,Z1852,Z2660⟩,⟨⟨Z609,Z3950,Z609,Z609⟩,Z1394,(R Z2061 u112 112),Z2785⟩,⟨⟨(R u65 Z834 65),Z4027,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1523,Z2278,Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3198,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z4152,Z1041,Z1041⟩,(R u100 Z1722 100),(R Z2563 u178 178)⟩,⟨⟨Z474,Z3651,Z474,Z474⟩,(R u121 (R u90 Z1249 90) 121),(R Z1901 u69 69),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z653 6),Z3970,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u90 Z1416 90),(R u106 Z2147 106),Z2805⟩,⟨⟨(R u90 Z889 90),Z4046,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1550,Z2337,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3236 u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),(R u100 Z1777 100),(R Z2589 u122 122)⟩,⟨⟨Z519,Z3906,Z519,Z519⟩,(R u90 Z1316 90),(R u70 Z1949 70),Z2732⟩,⟨⟨(R u71 Z714 71),Z3988,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,(R Z2191 u171 171),Z2823⟩,⟨⟨Z933,Z4081,Z933,Z933⟩,Z1578,Z2389,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3299,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1146 71),(R u100 Z1834 100),Z2633⟩,⟨⟨Z557,Z3930,Z557,Z557⟩,Z1360,(R u71 Z1997 71),Z2758⟩,⟨⟨Z755,Z4008,Z755,Z755⟩,Z1497,Z2223,Z2849⟩,⟨⟨(R Z974 u148 148),Z4099,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1617,(R Z2429 u112 112),(R (R Z3074 u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3095,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z979,Z4125,Z979,Z979⟩,Z1626,Z2439⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3311 u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1155 71),(R u100 Z1839 100),(R Z2644 u123 123)⟩,⟨⟨Z574,Z3935,Z574,Z574⟩,(R Z1373 u123 123),(R u71 Z2004 71),Z2764⟩,⟨⟨(R Z789 u112 112),Z4013,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1510,(R u106 (R u100 Z2251 100) 106),Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3122 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,(R Z4141 u112 112),Z1000,Z1000⟩,(R u65 Z1679 65),(R u121 Z2523 121)⟩,⟨⟨Z421,Z3376,Z421,Z421⟩,Z1204,Z1879,(R u100 Z2676 100)⟩,⟨⟨Z618,Z3959,Z618,Z618⟩,(R u90 Z1405 90),(R u57 Z2081 57),Z2791⟩,⟨⟨Z849,Z4033,Z849,Z849⟩,Z1535,Z2311,Z2899⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3206 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1053 u69 69),Z4157,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1731 100),Z2568⟩,⟨⟨Z490,Z3823,Z490,Z490⟩,(R u121 Z1258 121),(R u6 Z1918 6),(R u100 Z2692 100)⟩,⟨⟨(R u70 Z670 70),Z3975,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R u106 Z2156 106),Z2810⟩,⟨⟨Z903,Z4068,Z903,Z903⟩,Z1564,(R u106 Z2361 106),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3257,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1102 70),Z1786,(R Z2615 u179 179)⟩,⟨⟨Z526,Z3914,Z526,Z526⟩,(R (R u90 Z1321 90) u122 122),(R u7 Z1965 7),Z2742⟩,⟨⟨(R u71 Z726 71),Z3997,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),Z2200,Z2836⟩,⟨⟨Z945,Z4086,Z945,Z945⟩,Z1584,Z2395,(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3100 u122 122) u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z4129,Z985,Z985⟩,Z1634,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z368,(R Z3316 u112 112),Z368,Z368⟩,Z1172,(R u100 Z1845 100),Z2648⟩,⟨⟨Z578,Z3941,Z578,Z578⟩,Z1381,Z2025,Z2771⟩,⟨⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u90 Z1514 90),(R u100 Z2258 100),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3176,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1004,(R Z4145 u112 112),Z1004,Z1004⟩,(R u65 Z1685 65),(R u121 Z2531 121)⟩,⟨⟨(R u90 Z453 90),Z3390,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1213,Z1884,Z2680⟩,⟨⟨(R Z627 u69 69),(R Z3963 u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R u121 (R u106 Z2098 106) 121),Z2796⟩,⟨⟨Z875,Z4039,Z875,Z875⟩,Z1539,(R Z2325 u125 125),Z2906⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3211,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1065 6),Z4161,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1760,Z2574⟩,⟨⟨Z504,Z3896,Z504,Z504⟩,(R u90 Z1298 90),(R u70 Z1935 70),Z2704⟩,⟨⟨(R u70 Z677 70),Z3979,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u157 157),(R u106 Z2165 106),Z2814⟩,⟨⟨Z916,Z4072,Z916,Z916⟩,Z1569,(R u106 Z2372 106),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3262 u123 123),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1120 7),(R u100 Z1827 100),(R Z2620 u179 179)⟩,⟨⟨Z534,(R Z3923 u112 112),Z534,Z534⟩,(R Z1346 u155 155),(R u7 Z1976 7),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z732 71),Z4001,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2209,Z2840⟩,⟨⟨Z950,Z4092,Z950,Z950⟩,(R (R Z1609 u64 64) u160 160),Z2419,(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3104 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,Z4133,Z990,Z990⟩,Z1638,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z402 65),Z3320,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1190,(R u100 Z1849 100),Z2654⟩,⟨⟨Z596,Z3945,Z596,Z596⟩,Z1385,Z2040,Z2782⟩,⟨⟨(R u65 Z828 65),(R Z4024 u112 112),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u90 Z1519 90),(R u106 Z2265 106),Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3182 u64 64) u190 190),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1035,Z4149,Z1035,Z1035⟩,(R (R Z1715 u36 36) u42 42),Z2554⟩,⟨⟨(R u106 Z460 106),Z3635,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u57 Z1231 57),Z1892,Z2684⟩,⟨⟨(R Z632 u69 69),Z3967,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u90 Z1413 90),(R u121 Z2106 121),Z2802⟩,⟨⟨(R u90 Z882 90),Z4043,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1544,Z2329,Z2910⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3233 u64 64) u191 191),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1086 70),Z4165,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1773 100),Z2583⟩,⟨⟨Z512,Z3903,Z512,Z512⟩,(R u90 Z1307 90),(R u70 Z1944 70),Z2727⟩,⟨⟨(R u7 Z694 7),Z3985,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1459,(R (R u106 Z2169 106) u122 122),Z2819⟩,⟨⟨Z928,Z4076,Z928,Z928⟩,Z1573,Z2383,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3294,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),(R u100 Z1831 100),Z2627⟩,⟨⟨(R Z552 u140 140),Z3927,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1354,(R u71 Z1991 71),Z2754⟩,⟨⟨Z749,Z4005,Z749,Z749⟩,Z1490,(R Z2220 u123 123),Z2845⟩,⟨⟨Z956,Z4096,Z956,Z956⟩,Z1614,Z2424,Z3052⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3112 57),Z35,Z35⟩,⟨Z995,Z4137,Z995,Z995⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z409 65),Z3351,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1196,Z1860,Z2662⟩,⟨⟨Z610,Z3951,Z610,Z610⟩,Z1395,Z2064,Z2786⟩,⟨⟨(R u65 Z835 65),Z4028,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u90 Z1525 90),Z2304,Z2892⟩⟩,⟨⟨⟨Z141,Z3199,Z141,Z141⟩,⟨Z1043,Z4153,Z1043,Z1043⟩,(R u106 Z1724 106),(R Z2564 u178 178)⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,(R u121 (R u90 Z1251 90) 121),(R Z1902 u69 69),Z2688⟩,⟨⟨(R u70 Z661 70),Z3971,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1417 90),(R u106 Z2148 106),Z2806⟩,⟨⟨Z894,Z4047,Z894,Z894⟩,Z1553,Z2339,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3237 u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),(R u100 Z1778 100),(R Z2591 u122 122)⟩,⟨⟨Z521,Z3909,Z521,Z521⟩,(R (R u90 Z1317 90) u122 122),(R u70 Z1950 70),Z2733⟩,⟨⟨(R u71 Z717 71),Z3989,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,(R Z2193 u171 171),Z2824⟩,⟨⟨Z935,(R Z4082 u112 112),Z935,Z935⟩,Z1579,Z2390,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3301,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1148 71),(R u100 Z1835 100),Z2636⟩,⟨⟨Z561,Z3931,Z561,Z561⟩,Z1365,(R u71 Z1999 71),Z2759⟩,⟨⟨Z758,Z4009,Z758,Z758⟩,(R Z1502 u26 26),Z2229,Z2850⟩,⟨⟨(R Z975 u148 148),Z4100,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1618,(R Z2430 u112 112),(R (R Z3075 u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3096,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z980,Z4126,Z980,Z980⟩,Z1628,Z2440⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3313 u112 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1156 71),(R u100 Z1840 100),(R Z2645 u123 123)⟩,⟨⟨Z575,Z3936,Z575,Z575⟩,(R Z1374 u123 123),Z2005,Z2767⟩,⟨⟨(R Z790 u112 112),Z4014,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1511,(R u106 Z2252 106),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3123 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1001,(R Z4142 u112 112),Z1001,Z1001⟩,(R u65 Z1681 65),(R u121 Z2525 121)⟩,⟨⟨Z448,Z3380,Z448,Z448⟩,Z1207,Z1880,Z2677⟩,⟨⟨Z619,Z3960,Z619,Z619⟩,Z1406,(R u57 Z2083 57),Z2792⟩,⟨⟨Z858,Z4034,Z858,Z858⟩,Z1536,Z2317,Z2900⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3207 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1054 u69 69),Z4158,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u106 (R u100 Z1733 100) 106),Z2570⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,(R u121 Z1260 121),(R u6 Z1920 6),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z673 70),Z3976,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1426,(R u106 Z2158 106),Z2811⟩,⟨⟨Z905,(R Z4069 u112 112),Z905,Z905⟩,Z1565,(R u106 Z2362 106),(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1103 70),Z1789,(R Z2616 u179 179)⟩,⟨⟨Z527,Z3920,Z527,Z527⟩,Z1322,(R u7 Z1967 7),Z2745⟩,⟨⟨(R u71 Z727 71),Z3998,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),Z2201,Z2837⟩,⟨⟨Z947,Z4087,Z947,Z947⟩,Z1585,Z2398,(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3101 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z4130,Z986,Z986⟩,Z1635,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u1 Z382 1),Z3317,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1174,(R u100 Z1846 100),Z2649⟩,⟨⟨Z579,Z3942,Z579,Z579⟩,Z1382,(R Z2033 u36 36),Z2779⟩,⟨⟨(R u65 Z821 65),Z4019,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,Z2259,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3179 u64 64) u190 190),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1031,(R Z4146 u112 112),Z1031,Z1031⟩,Z1687,(R u121 Z2532 121)⟩,⟨⟨(R u106 Z454 106),Z3498,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1214,Z1886,(R u100 Z2681 100)⟩,⟨⟨(R Z628 u69 69),(R Z3964 u112 112),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,(R u121 (R u106 Z2100 106) 121),Z2797⟩,⟨⟨(R u90 Z876 90),(R Z4040 u112 112),(R u90 Z876 90),(R u90 Z876 90)⟩,Z1540,(R Z2326 u125 125),Z2907⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3229,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1071 6),Z4162,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,Z2577⟩,⟨⟨Z506,Z3898,Z506,Z506⟩,(R u90 Z1301 90),(R u70 Z1938 70),Z2716⟩,⟨⟨(R u70 Z679 70),Z3980,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u157 157),(R (R u106 Z2166 106) u122 122),Z2815⟩,⟨⟨Z919,Z4073,Z919,Z919⟩,Z1570,(R u106 Z2374 106),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3263 u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),(R u100 Z1828 100),Z2623⟩,⟨⟨Z537,(R Z3924 u112 112),Z537,Z537⟩,(R Z1347 u155 155),(R u7 Z1977 7),(R Z2751 u125 125)⟩,⟨⟨Z735,Z4002,Z735,Z735⟩,Z1483,Z2214,Z2841⟩,⟨⟨Z951,Z4093,Z951,Z951⟩,(R (R Z1610 u64 64) u160 160),Z2420,(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3106 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z991,Z4134,Z991,Z991⟩,Z1639,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z403 65),Z3321,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1191,(R u100 Z1850 100),Z2656⟩,⟨⟨Z599,Z3946,Z599,Z599⟩,Z1392,(R u100 Z2043 100),Z2783⟩,⟨⟨(R u65 Z830 65),Z4025,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u90 Z1520 90),(R u100 Z2269 100),Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3183 u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1037,Z4150,Z1037,Z1037⟩,(R u100 Z1720 100),Z2559⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3642,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,(R u57 Z1232 57),Z1895,(R u100 Z2685 100)⟩,⟨⟨Z633,Z3968,Z633,Z633⟩,(R u90 Z1414 90),(R u121 Z2107 121),Z2803⟩,⟨⟨Z884,Z4044,Z884,Z884⟩,Z1547,Z2332,Z2911⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3234 u64 64) u191 191),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1089 70),Z4166,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1774 100),Z2586⟩,⟨⟨Z513,Z3904,Z513,Z513⟩,(R u90 Z1309 90),(R u70 Z1946 70),Z2729⟩,⟨⟨(R u7 Z695 7),Z3986,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1460,Z2170,Z2820⟩,⟨⟨Z929,Z4077,Z929,Z929⟩,Z1575,Z2385,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3295,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),(R u100 Z1832 100),Z2630⟩,⟨⟨Z555,Z3928,Z555,Z555⟩,Z1356,(R u71 Z1993 71),Z2755⟩,⟨⟨Z751,Z4006,Z751,Z751⟩,Z1491,(R Z2221 u123 123),Z2846⟩,⟨⟨Z958,Z4097,Z958,Z958⟩,Z1615,Z2425,Z3072⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3116 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z997,Z4138,Z997,Z997⟩,(R u65 Z1673 65),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z411 65),Z3372,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1198,Z1866,Z2665⟩,⟨⟨Z612,Z3952,Z612,Z612⟩,(R u90 Z1402 90),(R u57 Z2076 57),Z2787⟩,⟨⟨(R u65 Z837 65),Z4029,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u90 Z1526 90),Z2306,Z2893⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3200,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1045,Z4154,Z1045,Z1045⟩,Z1725,(R Z2565 u178 178)⟩,⟨⟨Z480,Z3689,Z480,Z480⟩,(R u121 (R u90 Z1252 90) 121),(R Z1904 u69 69),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z664 70),Z3972,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,(R u106 Z2150 106),Z2807⟩,⟨⟨Z898,Z4063,Z898,Z898⟩,Z1561,Z2343,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3245,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1097 70),(R u100 Z1780 100),(R Z2592 u122 122)⟩,⟨⟨Z522,Z3910,Z522,Z522⟩,(R (R u90 Z1318 90) u122 122),(R u70 Z1951 70),Z2736⟩,⟨⟨(R u71 Z720 71),Z3990,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R Z2194 u171 171),Z2833⟩,⟨⟨Z937,Z4083,Z937,Z937⟩,Z1581,Z2392,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3303,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1150 71),(R u100 Z1836 100),Z2639⟩,⟨⟨Z564,Z3932,Z564,Z564⟩,(R Z1370 u123 123),(R u71 Z2000 71),Z2760⟩,⟨⟨Z771,Z4010,Z771,Z771⟩,(R Z1506 u26 26),Z2230,Z2855⟩,⟨⟨(R Z976 u148 148),Z4101,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1620,(R Z2431 u112 112),(R Z3076 u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3097,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,Z4127,Z981,Z981⟩,Z1631,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3314 u112 112),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1158,(R u100 Z1841 100),(R Z2646 u123 123)⟩,⟨⟨Z576,Z3937,Z576,Z576⟩,Z1375,Z2011,Z2768⟩,⟨⟨(R Z791 u112 112),Z4015,(R Z791 u112 112),(R Z791 u112 112)⟩,(R u90 Z1512 90),(R u106 Z2253 106),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1002,(R Z4143 u112 112),Z1002,Z1002⟩,(R u65 Z1682 65),(R u121 Z2528 121)⟩,⟨⟨(R u90 Z450 90),Z3382,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1210,Z1881,Z2678⟩,⟨⟨Z622,Z3961,Z622,Z622⟩,Z1407,(R u121 (R u106 Z2093 106) 121),Z2793⟩,⟨⟨Z872,Z4035,Z872,Z872⟩,Z1537,Z2320,Z2902⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3209 u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1056 u69 69),Z4159,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u106 Z1736 106),Z2571⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,(R u121 Z1261 121),(R u6 Z1921 6),Z2695⟩,⟨⟨(R u70 Z674 70),Z3977,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R u106 Z2161 106),Z2812⟩,⟨⟨Z907,Z4070,Z907,Z907⟩,Z1566,Z2363,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3259 u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1105,Z1798,(R Z2618 u179 179)⟩,⟨⟨Z532,Z3921,Z532,Z532⟩,(R Z1344 u155 155),(R u7 Z1968 7),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z729 71),(R Z3999 u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),Z2203,Z2838⟩,⟨⟨Z948,Z4088,Z948,Z948⟩,Z1586,Z2399,(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3102 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z987,Z4131,Z987,Z987⟩,Z1636,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u65 Z396 65),Z3318,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1178,(R u100 Z1847 100),Z2651⟩,⟨⟨Z580,Z3943,Z580,Z580⟩,Z1383,(R Z2034 u36 36),Z2780⟩,⟨⟨(R u65 Z824 65),Z4022,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R u106 (R u100 Z2263 100) 106),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3180 u64 64) u190 190),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z4147,Z1032,Z1032⟩,Z1693,Z2537⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3602,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,Z1216,Z1889,Z2682⟩,⟨⟨(R Z630 u69 69),Z3965,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1411,(R u121 Z2102 121),Z2800⟩,⟨⟨Z878,Z4041,Z878,Z878⟩,Z1541,(R Z2327 u125 125),Z2908⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3231,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1073 6),Z4163,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1768 u36 36),Z2579⟩,⟨⟨Z507,Z3901,Z507,Z507⟩,(R u90 Z1303 90),(R u70 Z1940 70),(R Z2721 u181 181)⟩,⟨⟨Z682,Z3981,Z682,Z682⟩,Z1456,(R (R u106 Z2167 106) u122 122),Z2817⟩,⟨⟨Z925,Z4074,Z925,Z925⟩,Z1571,(R Z2379 u112 112),(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3291,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),(R u100 Z1829 100),Z2624⟩,⟨⟨(R Z550 u140 140),Z3925,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1349,(R u7 Z1978 7),(R Z2752 u125 125)⟩,⟨⟨Z739,Z4003,Z739,Z739⟩,Z1484,(R Z2217 u123 123),Z2843⟩,⟨⟨Z952,(R Z4094 u112 112),Z952,Z952⟩,(R (R Z1612 u64 64) u160 160),Z2421,(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3110 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z992,Z4135,Z992,Z992⟩,(R u1 Z1644 1),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z405 65),Z3327,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1193,(R u100 Z1851 100),Z2658⟩,⟨⟨Z607,Z3949,Z607,Z607⟩,Z1393,(R u100 Z2049 100),Z2784⟩,⟨⟨(R u65 Z832 65),Z4026,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1522,Z2276,Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3184 u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z4151,Z1039,Z1039⟩,(R u106 (R u100 Z1721 100) 106),(R Z2562 u178 178)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3644,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,(R u121 (R u90 Z1246 90) 121),(R Z1900 u69 69),Z2686⟩,⟨⟨(R u6 Z647 6),Z3969,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1415 90),(R u121 Z2109 121),Z2804⟩,⟨⟨(R u90 Z886 90),Z4045,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1549,Z2333,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3235 u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4167,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1775 100),(R Z2588 u122 122)⟩,⟨⟨Z516,Z3905,Z516,Z516⟩,(R u90 Z1312 90),(R u70 Z1947 70),Z2730⟩,⟨⟨(R u7 Z706 7),Z3987,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,Z2175,Z2821⟩,⟨⟨Z931,Z4080,Z931,Z931⟩,Z1576,Z2388,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3297,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u100 Z1833 100),Z2632⟩,⟨⟨Z556,Z3929,Z556,Z556⟩,Z1359,(R u71 Z1994 71),Z2757⟩,⟨⟨Z752,Z4007,Z752,Z752⟩,Z1496,(R Z2222 u123 123),Z2847⟩,⟨⟨(R Z973 u148 148),Z4098,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1616,Z2427,(R (R Z3073 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3117 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z998,Z4139,Z998,Z998⟩,(R u65 Z1675 65),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z412 65),Z3373,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1200,Z1869,Z2674⟩,⟨⟨Z613,Z3953,Z613,Z613⟩,(R u90 Z1403 90),(R u57 Z2078 57),Z2788⟩,⟨⟨Z840,Z4030,Z840,Z840⟩,Z1531,Z2307,Z2895⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3204,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1048,Z4155,Z1048,Z1048⟩,(R u106 Z1727 106),(R Z2566 u178 178)⟩,⟨⟨Z481,Z3696,Z481,Z481⟩,(R u121 Z1255 121),Z1905,(R u100 Z2690 100)⟩,⟨⟨(R u70 Z667 70),Z3973,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,(R u106 Z2152 106),Z2808⟩,⟨⟨Z900,Z4064,Z900,Z900⟩,Z1562,Z2345,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3246,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1099 70),Z1783,(R Z2593 u122 122)⟩,⟨⟨Z524,Z3911,Z524,Z524⟩,(R (R u90 Z1319 90) u122 122),Z1952,Z2738⟩,⟨⟨(R u71 Z721 71),Z3995,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1471,(R Z2195 u171 171),Z2834⟩,⟨⟨Z939,Z4084,Z939,Z939⟩,Z1582,Z2393,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3305,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1152 71),(R u100 Z1837 100),(R Z2641 u123 123)⟩,⟨⟨Z566,Z3933,Z566,Z566⟩,(R Z1371 u123 123),(R u71 Z2002 71),Z2761⟩,⟨⟨Z777,Z4011,Z777,Z777⟩,(R u90 Z1508 90),Z2233,Z2856⟩,⟨⟨(R Z977 u148 148),Z4123,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1622,(R Z2432 u112 112),(R (R Z3077 u64 64) u188 188)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476676 ok2476676)
