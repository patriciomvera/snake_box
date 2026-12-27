import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2173218 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3260721) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 14362116182) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421857) (lf 69825498701855)) (node (node (lf 647199) (lf 12885991488) (lf 647199) (lf 647199)) (lf 1053944579064430763) (lf 44535120453701) (lf 60480052314150)) (node (node (lf 118208171532435) (lf 12482723857) (lf 118208171532435) (lf 118208171532435)) (lf 32989107363860) (lf 7449747535) (lf 1974385)) (node (node (lf 14832378013) (lf 15033172020) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 66526963769431) (lf 141304358772929))) (node (node (node (lf 73733) (lf 3227975) (lf 73733) (lf 73733)) (node (lf 30239724199971) (lf 131956428636256) (lf 30239724199971) (lf 30239724199971)) (lf 9445602264933327044768) (lf 140202833862815)) (node (node (lf 401425) (lf 15704563818) (lf 401425) (lf 401425)) (lf 15906250925) (lf 128107668906181) (lf 129758144315562)) (node (node (lf 101715631349911) (lf 835601) (lf 101715631349911) (lf 101715631349911)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 132507057856721)) (node (node (lf 10805829783) (lf 128655075131446) (lf 10805829783) (lf 10805829783)) (lf 35738356244527) (lf 123709622509721) (lf 3227913))) (node (node (node (lf 1630343) (lf 3178861) (lf 1630343) (lf 1630343)) (node (lf 252224121671548936) (lf 139654083887216) (lf 252224121671548936) (lf 252224121671548936)) (lf 46734412161093) (lf 53332555800609)) (node (node (lf 29138736029715) (lf 12482723847) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 120410282221763) (lf 15906726061)) (node (node (lf 50029725442067) (lf 10201235480) (lf 50029725442067) (lf 50029725442067)) (lf 66524279119913) (lf 132506252353737) (lf 745531)) (node (node (lf 53330676293661) (lf 109964048269376) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405495) (lf 122060556427466) (lf 3227925))) (node (node (node (lf 630829) (lf 1089543) (lf 630829) (lf 630829)) (lf 25841543503907) (lf 56630687899719) (lf 141302345375905)) (node (node (lf 30238650343447) (lf 15704342535) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 7315497029) (lf 61030076833839)) (node (node (lf 981871590655615122) (lf 117659019165736) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124059) (lf 48384350666774) (lf 69826371108926)) (node (node (lf 1335331) (lf 13422608456) (lf 1335331) (lf 1335331)) (lf 7084410014100092207262) (lf 15101305051) (lf 3195173)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309885) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 14362280022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197744817) (lf 69825364418639)) (node (node (lf 1433745) (lf 1089620) (lf 1433745) (lf 1433745)) (lf 3288703013) (lf 396360752573235268) (lf 15638003880)) (node (node (lf 7895918115861830975622) (lf 13422362641) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 7449862223) (lf 62129722499121)) (node (node (lf 8117414157133615939732) (lf 16107044916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658630518499585654812) (lf 66526426882073) (lf 141303419248833))) (node (node (node (lf 1122437) (lf 3195211) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 15704342628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033730115) (lf 140202699612367)) (node (node (lf 1450129) (lf 1089656) (lf 1450129) (lf 1450129)) (lf 8707709976289488486564) (lf 7969930299079227113608) (lf 62129722712141)) (node (node (lf 119309428007063) (lf 16107044881) (lf 119309428007063) (lf 119309428007063)) (lf 31339772813353) (lf 62127843418185) (lf 132506789224625)) (node (node (lf 12819095707) (lf 105565599039546) (lf 12819095707) (lf 12819095707)) (lf 35738356211743) (lf 123159866687640) (lf 3244301))) (node (node (node (lf 79791760605864921497911300) (lf 3211631) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104984289447) (lf 97926090784102505085681668) (lf 436900847076114464)) (node (node (lf 46732801122323) (lf 13422878792) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 129206509461699) (lf 1957999)) (node (node (lf 10404368998033204142098) (lf 10201366552) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023577) (lf 8855446076609906933904) (lf 2105533)) (node (node (lf 87046201075363972919820304) (lf 123158187999296) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691372719) (lf 122060489179290) (lf 3227927))) (node (node (node (lf 1679505) (lf 1187973) (lf 1679505) (lf 1679505)) (lf 10994736881380318609451) (lf 56630687948871) (lf 9445746397716005126304)) (node (node (lf 47830836371475) (lf 983047) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849705) (lf 14832738507) (lf 140203907735787)) (node (node (lf 2214830101) (lf 11275124776) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 122060287959238) (lf 140203773386943)) (node (node (lf 23092294615075) (lf 139651399532616) (lf 23092294615075) (lf 23092294615075)) (lf 1581121) (lf 15101305037) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 94569275629700) (lf 14630568026) (lf 94569275629700) (lf 94569275629700)) (lf 141300197728433) (lf 123710025195735)) (node (node (lf 1695879) (lf 14630821978) (lf 1695879) (lf 1695879)) (lf 7315234853) (lf 396360752573218824) (lf 495455339819909162)) (node (node (lf 18143619768329) (lf 14362001425) (lf 18143619768329) (lf 18143619768329)) (lf 34088619008038) (lf 14966989007) (lf 62129655382064)) (node (node (lf 4228128799) (lf 105565330604086) (lf 4228128799) (lf 4228128799)) (lf 12953559227) (lf 66526426865737) (lf 3195139))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 15704342630) (lf 100617059377319) (lf 100617059377319)) (lf 13624729795) (lf 8265145767599913156766)) (node (node (lf 1812111379) (lf 1105937) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 8560262142083443753096) (lf 62129722662989)) (node (node (lf 7969714099905612644488) (lf 17046683665) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 101553901283135817486237712) (lf 9445818464107209818288)) (node (node (lf 14966841503) (lf 119859250413626) (lf 14966841503) (lf 14966841503)) (lf 34638576148527) (lf 6376104027) (lf 3162383))) (node (node (node (lf 7379454313395251101828) (lf 3162491) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128105521225897) (lf 109964384813188) (lf 141302345490649)) (node (node (lf 46732801187861) (lf 14362402902) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 1053955576194228418) (lf 62129856929839)) (node (node (lf 102814874558611) (lf 10201530392) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 50583441154116) (lf 1941693)) (node (node (lf 106113677893785) (lf 131954281152576) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 53332555816989) (lf 3195163))) (node (node (node (lf 1417373) (lf 11275378728) (lf 1417373) (lf 1417373)) (lf 129204227498147) (lf 113812943986883) (lf 7248584772)) (node (node (lf 84023517438318590189256710) (lf 10200743953) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607917) (lf 15906513101) (lf 140203907735727)) (node (node (lf 6241361941) (lf 139649252048936) (lf 6241361941) (lf 6241361941)) (lf 104466222637210) (lf 999917878962077846) (lf 1153061708313116862)) (node (node (lf 93469629776035) (lf 819284) (lf 93469629776035) (lf 93469629776035)) (lf 35738221944865) (lf 53332690034775) (lf 3326247)))) (node (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 139652607492186) (lf 56627600613411) (lf 56627600613411)) (lf 7121298999747529801888) (lf 123710025162959)) (node (node (lf 927837191354318982) (lf 1089636) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992683) (lf 128107132035271) (lf 131407411765419)) (node (node (lf 3246879176145877778440) (lf 15033171985) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 105015642742935) (lf 16040714443) (lf 141303419363561)) (node (node (lf 6375596055) (lf 119858981978166) (lf 6375596055) (lf 6375596055)) (lf 12953559197) (lf 53332287234073) (lf 3326211))) (node (node (node (lf 581639) (lf 3342685) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 131957099724906) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 53332690051153)) (node (node (lf 10403094675) (lf 11275395112) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 12175328513094859710530) (lf 16175177963)) (node (node (lf 7969822190145161560200) (lf 100065759117336) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542185) (lf 132506252353743) (lf 1040475)) (node (node (lf 53328528793625) (lf 128655343566906) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672799) (lf 122610379350219) (lf 3293455))) (node (node (node (lf 237573) (lf 3277179) (lf 237573) (lf 237573)) (lf 8560118005452542083208) (lf 47833655337027) (lf 141302345474265)) (node (node (lf 85771907383428) (lf 819207) (lf 85771907383428) (lf 85771907383428)) (lf 62126769446957) (lf 5436448837) (lf 69826572574799)) (node (node (lf 120407194820755) (lf 102265856147496) (lf 120407194820755) (lf 120407194820755)) (lf 105565532782744) (lf 1761367) (lf 8523735135)) (node (node (lf 7084274890716363292816) (lf 117661166649416) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866543) (lf 53332555767837) (lf 3211553))) (node (node (node (lf 253969) (lf 12214902838) (lf 253969) (lf 253969)) (lf 129205167055019) (lf 927851487757353094) (lf 61029808136231)) (node (node (lf 100615985504407) (lf 426001) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497320592) (lf 8707854109071898132676) (lf 1144046262788374702)) (node (node (lf 12684861595) (lf 13422362676) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 48934106603593) (lf 17249067233)) (node (node (lf 29140078338083) (lf 983124) (lf 29140078338083) (lf 29140078338083)) (lf 292768064398032928) (lf 53332690001999) (lf 3309867))))) (node (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 14362132566) (lf 55528894308389) (lf 55528894308389)) (lf 106115691389105) (lf 52232909938767)) (node (node (lf 647215) (lf 13422362629) (lf 647215) (lf 647215)) (lf 1417261) (lf 48933166964805) (lf 132506789159081)) (node (node (lf 118209782145171) (lf 12483436602) (lf 118209782145171) (lf 118209782145171)) (lf 30789882642452) (lf 5302214727) (lf 62129856946257)) (node (node (lf 12684861589) (lf 819252) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 53332287348761) (lf 17248952545))) (node (node (node (lf 172037) (lf 3260743) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 15033368672) (lf 56628003266595) (lf 56628003266595)) (lf 9445602263833815416992) (lf 122610245099727)) (node (node (lf 663569) (lf 16107044869) (lf 663569) (lf 663569)) (lf 12684992677) (lf 128106595131529) (lf 130857655943338)) (node (node (lf 119307817394327) (lf 1187942) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 1712209) (lf 132507057660081)) (node (node (lf 12819112095) (lf 131953610063926) (lf 12819112095) (lf 12819112095)) (lf 35738356244511) (lf 119311441666201) (lf 3260681))) (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (node (lf 252227970163589128) (lf 17046683768) (lf 252227970163589128) (lf 252227970163589128)) (lf 55530505183301) (lf 53332555735073)) (node (node (lf 46730922074131) (lf 12483354682) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 129206375243971) (lf 16175177933)) (node (node (lf 32437673615379) (lf 117657945423896) (lf 32437673615379) (lf 32437673615379)) (lf 66524279119897) (lf 8265082710607389065360) (lf 1702429935492874298)) (node (node (lf 53330676293657) (lf 12885590080) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405487) (lf 122060556427418) (lf 3277077))) (node (node (node (lf 9887797121271134814212) (lf 1106053) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 58827831861283) (lf 47834057990211) (lf 9445746397716005191888)) (node (node (lf 47830836387863) (lf 15704580202) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783085) (lf 7315628109) (lf 69826438291535)) (node (node (lf 1286173) (lf 119858042454056) (lf 1286173) (lf 1286173)) (lf 4228341803) (lf 423386749323493398) (lf 141304358887647)) (node (node (lf 2617548835) (lf 128656283091016) (lf 2617548835) (lf 2617548835)) (lf 9371810785588751483038) (lf 123709890977949) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 139652339056726) (lf 95119098552483) (lf 95119098552483)) (lf 141300197744801) (lf 69825364418591)) (node (node (lf 1695889) (lf 14362001413) (lf 1695889) (lf 1695889)) (lf 4094042157) (lf 3246987285079943315464) (lf 1925227)) (node (node (lf 7896026205551422750854) (lf 13422960712) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638441930791) (lf 4058707078566841499718) (lf 62129789829200)) (node (node (lf 1302559) (lf 983092) (lf 1302559) (lf 1302559)) (lf 11658617006051033448476) (lf 53332287332425) (lf 1157564758318907584))) (node (node (node (lf 1220741) (lf 3293515) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 16107044964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 40686628405315) (lf 140202699612319)) (node (node (lf 1712273) (lf 17046683653) (lf 1712273) (lf 1712273)) (lf 1433647) (lf 8560226109437932765320) (lf 62129722712109)) (node (node (lf 119309428007061) (lf 16107315312) (lf 119309428007061) (lf 119309428007061)) (lf 31339772813337) (lf 62128917192781) (lf 9445818464107210014928)) (node (node (lf 14966579355) (lf 109963645616186) (lf 14966579355) (lf 14966579355)) (lf 69823350956087) (lf 119311374549144) (lf 3260685))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160359) (lf 97926681079912863791333380) (lf 436900846807679008)) (node (node (lf 29139004497941) (lf 688135) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 129207314800843) (lf 62129856929895)) (node (node (lf 10404369013426501156891) (lf 10201382936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279021593) (lf 51133264076869) (lf 17248919773)) (node (node (lf 106113677910169) (lf 12885721152) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372703) (lf 1810525) (lf 3277079))) (node (node (node (lf 1286277) (lf 10200743941) (lf 1286277) (lf 1286277)) (lf 102816082665643) (lf 98530627489893313900199942) (lf 9445746397715736690848)) (node (node (lf 47832446984211) (lf 1106040) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 15906480331) (lf 132507192090831)) (node (node (lf 4093911069) (lf 128654135607336) (lf 4093911069) (lf 4093911069)) (lf 103916399583387) (lf 999917878962077846) (lf 140754603065566)) (node (node (lf 11208532131) (lf 14362001492) (lf 11208532131) (lf 11208532131)) (lf 35738356260913) (lf 15101304989) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 128657491050586) (lf 1368103) (lf 1368103)) (lf 141300197728417) (lf 123710025195727)) (node (node (lf 1433759) (lf 15033171973) (lf 1433759) (lf 1433759)) (lf 7315365933) (lf 128106595147973) (lf 131407546245323)) (node (node (lf 48930482233367) (lf 14362484822) (lf 48930482233367) (lf 48930482233367)) (lf 34088619008022) (lf 16040730831) (lf 132507192107241)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (lf 12685107373) (lf 48933972287513) (lf 3219847))) (node (node (node (lf 73735) (lf 3244369) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 16107044966) (lf 100617059360931) (lf 100617059360931)) (lf 111063963566275) (lf 9371954918370892693662)) (node (node (lf 1812127763) (lf 1187975) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 1663051) (lf 62129722662957)) (node (node (lf 7969822190145161576596) (lf 17046839422) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023607) (lf 114912858317001) (lf 9445818464106941382832)) (node (node (lf 8191210140627843104918) (lf 123157785346106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576148511) (lf 6241869899) (lf 3211535))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (lf 6789194545579406164104) (lf 112163408068740) (lf 141302345490641)) (node (node (lf 83417800140907063963435012) (lf 14630838362) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 1679437) (lf 69826572574823)) (node (node (lf 120407060603027) (lf 139648178307096) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 50583441154068) (lf 1810621)) (node (node (lf 123705863938201) (lf 12885884992) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309487) (lf 51133398294605) (lf 3244315))) (node (node (node (lf 1679517) (lf 425989) (lf 1679517) (lf 1679517)) (lf 129205167038635) (lf 118210990497987) (lf 7248584740)) (node (node (lf 87421443301523) (lf 10201735192) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 14832738501) (lf 140203773485263)) (node (node (lf 6241624093) (lf 12214255668) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 122060220711062) (lf 1153061708313116862)) (node (node (lf 1351717) (lf 835668) (lf 1351717) (lf 1351717)) (lf 292768064666533936) (lf 53332690034767) (lf 3162411)))) (node (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 15033204832) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595545776) (lf 140202833862871)) (node (node (lf 1187857) (lf 835589) (lf 1187857) (lf 1187857)) (lf 15906218155) (lf 114912455614601) (lf 130857723322570)) (node (node (lf 3246879176145877762056) (lf 15033573472) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 104465954168998) (lf 14966972615) (lf 132507192074449)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (lf 864795044787617948) (lf 66526963769369) (lf 3350935))) (node (node (node (lf 1122439) (lf 3162463) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 15704457322) (lf 26940786663461) (lf 26940786663461)) (lf 46734412128323) (lf 53332690051105)) (node (node (lf 10403111059) (lf 425991) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 12175328519692063703115) (lf 132507057873101)) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 123709085556937) (lf 1040443)) (node (node (lf 53330676293663) (lf 131953878499386) (lf 53330676293663) (lf 53330676293663)) (lf 96111964126363120197550110) (lf 122610379350171) (lf 3326223))) (node (node (node (lf 368645) (lf 3309947) (lf 368645) (lf 368645)) (lf 8560118009301034123400) (lf 56629748359235) (lf 123709890961569)) (node (node (lf 1237015) (lf 1106020) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 6241787981) (lf 69826572574767)) (node (node (lf 120409073901723) (lf 105564391079976) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 52232641372183) (lf 8523735103)) (node (node (lf 8264866511433774596240) (lf 119860189937736) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866527) (lf 12839366271999406604316) (lf 3244321))) (node (node (node (lf 385041) (lf 12482723845) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 963883583378350214) (lf 7382818886)) (node (node (lf 118208171548823) (lf 1187892) (lf 118208171548823) (lf 118208171548823)) (lf 31339638464533) (lf 1695823) (lf 1080995317913600174)) (node (node (lf 14832345243) (lf 688180) (lf 14832345243) (lf 14832345243)) (lf 35738222026805) (lf 66526426882133) (lf 17249067201)) (node (node (lf 55528357404707) (lf 17046683732) (lf 55528357404707) (lf 55528357404707)) (lf 292766964886405152) (lf 69825498701911) (lf 3178801))))) (node (node (node (node (node (lf 548883) (lf 3326257) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 128657222615126) (lf 55528894341157) (lf 55528894341157)) (lf 141300197744825) (lf 69825364451415)) (node (node (lf 9961593105864873607174) (lf 13422862408) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703019) (lf 48933703852103) (lf 16108036296)) (node (node (lf 118209782210711) (lf 12885426193) (lf 118209782210711) (lf 118209782210711)) (lf 32988905898004) (lf 6375989319) (lf 62129856946225)) (node (node (lf 14832345237) (lf 835636) (lf 14832345237) (lf 14832345237)) (lf 35738221977645) (lf 66526426882121) (lf 17248952513))) (node (node (node (lf 303109) (lf 3342663) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 139653010145376) (lf 56628540137507) (lf 56628540137507)) (lf 1597507) (lf 140202699612375)) (node (node (lf 1187977) (lf 16107217008) (lf 1187977) (lf 1187977)) (lf 15906218149) (lf 128107668971721) (lf 1941613)) (node (node (lf 101715094462601) (lf 15704342545) (lf 101715094462601) (lf 101715094462601)) (lf 1515577) (lf 62128917192783) (lf 141303419314385)) (node (node (lf 14966595743) (lf 12214796342) (lf 14966595743) (lf 14966595743)) (lf 69823350956091) (lf 123709622395033) (lf 3178765))) (node (node (node (lf 79790579942186610048679940) (lf 3309933) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 252227970163572744) (lf 55531042054213) (lf 436900847076180048)) (node (node (lf 29139004465171) (lf 12885426183) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 129207314784459) (lf 16175177901)) (node (node (lf 50029859659795) (lf 119856968712216) (lf 50029859659795) (lf 50029859659795)) (lf 35737953443865) (lf 8855378520966094717072) (lf 2105581)) (node (node (lf 87045020344130017658339344) (lf 117660629778496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405471) (lf 999920078253801626) (lf 3162391))) (node (node (node (lf 1286289) (lf 1187845) (lf 1286289) (lf 1286289)) (lf 10994520702001000833058) (lf 56630151012419) (lf 8302034753247350751392)) (node (node (lf 47832447000599) (lf 16107044871) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849709) (lf 14027432139) (lf 69826438291503)) (node (node (lf 1946378261) (lf 123156577386536) (lf 1946378261) (lf 1946378261)) (lf 279256166205571098) (lf 122610110881991) (lf 141304358887615)) (node (node (lf 2885984291) (lf 131954818023496) (lf 2885984291) (lf 2885984291)) (lf 9371810785588483047582) (lf 14832853197) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (node (lf 92370051022980) (lf 123159932829786) (lf 92370051022980) (lf 92370051022980)) (lf 141300197728441) (lf 105784551419033653416149022)) (node (node (lf 1302663) (lf 14362386518) (lf 1302663) (lf 1302663)) (lf 7315267629) (lf 396356904081195016) (lf 7449976939)) (node (node (lf 1253401) (lf 688145) (lf 1253401) (lf 1253401)) (lf 34638441930775) (lf 14027448523) (lf 62129789829168)) (node (node (lf 2214846491) (lf 17046683700) (lf 2214846491) (lf 2214846491)) (lf 106115557187757) (lf 66526963769429) (lf 3162371))) (node (node (node (lf 1351813) (lf 3342667) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 983140) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 140202699579599)) (node (node (lf 1204243) (lf 17046741118) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 8560262138234951729288) (lf 59930565189709)) (node (node (lf 119309428072601) (lf 983057) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136309) (lf 62128917192777) (lf 9445818464107210014896)) (node (node (lf 12819095703) (lf 12482936890) (lf 12819095703) (lf 12819095703)) (lf 69823350956079) (lf 123159866572952) (lf 3293453))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289445) (lf 112713432342723) (lf 436899747296051232)) (node (node (lf 46731190542357) (lf 1106004) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 129207314768067) (lf 69826572574827)) (node (node (lf 102815008792731) (lf 128653061865496) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 48933972254741) (lf 17248788669)) (node (node (lf 123705863954585) (lf 12885737536) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117047) (lf 53332555817045) (lf 3326231))) (node (node (node (lf 1417349) (lf 10201636888) (lf 1417349) (lf 1417349)) (lf 129204361732267) (lf 98531217785703672605851654) (lf 9445746396616225063072)) (node (node (lf 47832447049751) (lf 17046683655) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 14027432133) (lf 132507192090799)) (node (node (lf 6241394717) (lf 131952670539816) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 122060287959190) (lf 140754603065534)) (node (node (lf 11476967587) (lf 14630469716) (lf 11476967587) (lf 11476967587)) (lf 35738356260897) (lf 1008927827197264028) (lf 3227943)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 25841275035683) (lf 131956025983066) (lf 25841275035683) (lf 25841275035683)) (lf 141300197695665) (lf 140202833862875)) (node (node (lf 1695903) (lf 15033475168) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 110514274869385) (lf 131407546245291)) (node (node (lf 3246879176145877778452) (lf 14630469649) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 30790016876566) (lf 13893198023) (lf 132507192107217)) (node (node (lf 6375596059) (lf 12214501430) (lf 6375596059) (lf 6375596059)) (lf 12685107357) (lf 66526426865689) (lf 3227907))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 783718705347707014) (lf 983142) (lf 783718705347707014) (lf 783718705347707014)) (lf 1613893) (lf 9371950412022486253726)) (node (node (lf 14295127719955) (lf 10201653272) (lf 14295127719955) (lf 14295127719955)) (lf 3154468903) (lf 50033081278531) (lf 13429734148749316948012)) (node (node (lf 7969822186296669536392) (lf 92369177608216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136297) (lf 123709085573321) (lf 9445818463007429755056)) (node (node (lf 1318945) (lf 12483067962) (lf 1318945) (lf 1318945)) (lf 69823216705591) (lf 6241869851) (lf 3244303))) (node (node (node (lf 368657) (lf 3195259) (lf 368657) (lf 368657)) (lf 8560118009301034123428) (lf 112163609419908) (lf 123710025113761)) (node (node (lf 83418980732527781374738436) (lf 15033171975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62126769446959) (lf 5436448843) (lf 62129856897103)) (node (node (lf 120409073885339) (lf 11274715176) (lf 120409073885339) (lf 120409073885339)) (lf 105565532897448) (lf 48384216432660) (lf 140753327849660)) (node (node (lf 123708011454621) (lf 139650862661696) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309471) (lf 51133398294557) (lf 3277083))) (node (node (node (lf 1679533) (lf 1089588) (lf 1679533) (lf 1679533)) (lf 102816082649251) (lf 118211393167559) (lf 6778552356)) (node (node (lf 100615582834835) (lf 11274616849) (lf 100615582834835) (lf 100615582834835)) (lf 7084346957107568115856) (lf 15906480325) (lf 140203773485231)) (node (node (lf 10805813403) (lf 12482723892) (lf 10805813403) (lf 10805813403)) (lf 103366643761306) (lf 1777753) (lf 140203706269886)) (node (node (lf 29139809902627) (lf 15704342612) (lf 29139809902627) (lf 29139809902627)) (lf 292768064666533920) (lf 69825498701915) (lf 3195179)))) (node (node (node (node (lf 873787397950718084) (lf 3162439) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 15033221216) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545760) (lf 123710025162911)) (node (node (lf 139273) (lf 1089638) (lf 139273) (lf 139273)) (lf 11879686309) (lf 128107668906183) (lf 130857723322538)) (node (node (lf 119307280507029) (lf 819217) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168982) (lf 16040714439) (lf 132507192074417)) (node (node (lf 3468267126628559306774) (lf 12214632502) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1564735) (lf 66526426767385) (lf 3178761))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 139653681234026) (lf 26940786647049) (lf 26940786647049)) (lf 55530505150531) (lf 53332689952801)) (node (node (lf 84672462880915) (lf 1105972) (lf 84672462880915) (lf 84672462880915)) (lf 11879702699) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 17044376608787) (lf 105563317338136) (lf 17044376608787) (lf 17044376608787)) (lf 66524816023605) (lf 132505178579145) (lf 876635)) (node (node (lf 35736342732825) (lf 12483231802) (lf 35736342732825) (lf 35736342732825)) (lf 96114251527134608856825886) (lf 121510733373595) (lf 3178773))) (node (node (node (lf 368669) (lf 3342715) (lf 368669) (lf 368669)) (lf 8560118009301034107016) (lf 47834058006599) (lf 123709890896033)) (node (node (lf 30238247673875) (lf 835591) (lf 30238247673875) (lf 30238247673875)) (lf 91880723694654925561987088) (lf 7315529805) (lf 69826438324327)) (node (node (lf 120409073868947) (lf 109962437656616) (lf 120409073868947) (lf 120409073868947)) (lf 4228358203) (lf 51682952798278) (lf 8523604031)) (node (node (lf 8265006124671624773776) (lf 123158724870216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551833775) (lf 12839352759550854397980) (lf 3277089))) (node (node (node (lf 647185) (lf 12483338298) (lf 647185) (lf 647185)) (lf 837765199746654370) (lf 963883583311200390) (lf 7382818854)) (node (node (lf 118209782161559) (lf 12214255633) (lf 118209782161559) (lf 118209782161559)) (lf 33538661720085) (lf 5436465223) (lf 1144046262788145326)) (node (node (lf 10805813397) (lf 14362001460) (lf 10805813397) (lf 10805813397)) (lf 35738222026797) (lf 48934106603545) (lf 141304358904033)) (node (node (lf 55528894275619) (lf 119861129461846) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421881) (lf 53332690001951) (lf 3211569))))) (node (node (node (node (node (lf 548899) (lf 3277117) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 131955757547606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691323553) (lf 52232909938719)) (node (node (lf 1302673) (lf 688133) (lf 1302673) (lf 1302673)) (lf 3020251173) (lf 44535120437257) (lf 16108036264)) (node (node (lf 6715326495144419672198) (lf 12886089792) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 270246767524872212) (lf 7449731143) (lf 62129856716849)) (node (node (lf 14832607389) (lf 15704342580) (lf 14832607389) (lf 14832607389)) (lf 35738221977629) (lf 48934106505241) (lf 17248821441))) (node (node (node (lf 565253) (lf 3162443) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 835684) (lf 56628540203047) (lf 56628540203047)) (lf 4765294659) (lf 122610245099679)) (node (node (lf 1319057) (lf 983045) (lf 1319057) (lf 1319057)) (lf 15906349229) (lf 8560262142083443769540) (lf 62129722712165)) (node (node (lf 119307280507017) (lf 15704662122) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558581) (lf 53331750395977) (lf 141303419314353)) (node (node (lf 10671579287) (lf 139650191573046) (lf 10671579287) (lf 10671579287)) (lf 35738356211759) (lf 123159866687688) (lf 3195149))) (node (node (node (lf 79791760533807327459983364) (lf 3342701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402149) (lf 55531042086981) (lf 436900847076180000)) (node (node (lf 46731190509587) (lf 12886007872) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 120410416439491) (lf 1080994218401956012)) (node (node (lf 10404224882845128286226) (lf 123155503644696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023593) (lf 8855446076609906966672) (lf 2105565)) (node (node (lf 87046200935750735069642768) (lf 119859653066816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117051) (lf 120960977551514) (lf 3211543))) (node (node (node (lf 1417361) (lf 1089553) (lf 1417361) (lf 1417361)) (lf 10994736874783114616866) (lf 56630687883331) (lf 9445746397716005191840)) (node (node (lf 30238650327059) (lf 16107233392) (lf 30238650327059) (lf 30238650327059)) (lf 106114751783081) (lf 13758980293) (lf 110620845065368920025317422)) (node (node (lf 6241361947) (lf 11275108392) (lf 6241361947) (lf 6241361947)) (lf 105016045559979) (lf 122609976533143) (lf 141304358756543)) (node (node (lf 2886000675) (lf 13422755912) (lf 2886000675) (lf 2886000675)) (lf 9371806279240076607646) (lf 14832853149) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 14630551642) (lf 94569074278532) (lf 94569074278532)) (lf 106115557105825) (lf 105785658228184424664121374)) (node (node (lf 1433735) (lf 14630469637) (lf 1433735) (lf 1433735)) (lf 4094009381) (lf 396360752573235208) (lf 7449960491)) (node (node (lf 18143619768341) (lf 1187924) (lf 18143619768341) (lf 18143619768341)) (lf 34638307581975) (lf 14027448519) (lf 62129789599792)) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 53332287332377) (lf 3187075))) (node (node (node (lf 1613957) (lf 3178833) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 17046683748) (lf 100616656707747) (lf 100616656707747)) (lf 13624713411) (lf 140202699579551)) (node (node (lf 1543675923) (lf 1187847) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 8560262142083443769480) (lf 59930565189677)) (node (node (lf 6789122479188201341064) (lf 1187960) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558569) (lf 101553310987325458780586000) (lf 8892402629997261095088)) (node (node (lf 14966579351) (lf 117660227125306) (lf 14966579351) (lf 14966579351)) (lf 69823350956063) (lf 1794139) (lf 3326221))) (node (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160357) (lf 918844288368394372) (lf 123710025212121)) (node (node (lf 46732801155093) (lf 14362001415) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 981897982156300482) (lf 62129856929871)) (node (node (lf 120407194837147) (lf 131951596797976) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719513) (lf 51132995510293) (lf 1941725)) (node (node (lf 123708011454623) (lf 128655746220096) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117039) (lf 53332555817037) (lf 3162395))) (node (node (node (lf 1679493) (lf 11274616837) (lf 1679493) (lf 1679493)) (lf 102815948431523) (lf 98531217821735768159698950) (lf 59930162274341)) (node (node (lf 84022336846697872777953286) (lf 17046757502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030833321) (lf 14832771277) (lf 140203907735759)) (node (node (lf 4093878293) (lf 11275272232) (lf 4093878293) (lf 4093878293)) (lf 104466222637226) (lf 118761685827734) (lf 140754602934462)) (node (node (lf 11476983971) (lf 15033172052) (lf 11476983971) (lf 11476983971)) (lf 35738356162593) (lf 1826911) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 14630715482) (lf 30239321546787) (lf 30239321546787)) (lf 141300197630113) (lf 123710025195679)) (node (node (lf 1695919) (lf 819205) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 119311039013063) (lf 130307900137643)) (node (node (lf 3246879172297385738248) (lf 14630920282) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 105015777091735) (lf 14966972619) (lf 132507192107185)) (node (node (lf 4228112407) (lf 117659958689846) (lf 4228112407) (lf 4228112407)) (lf 12953559213) (lf 66526963769417) (lf 3252619))) (node (node (node (lf 319495) (lf 3277149) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 17046683750) (lf 819750800901554310) (lf 819750800901554310)) (lf 46734143692867) (lf 1843297)) (node (node (lf 10134659219) (lf 11274616839) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 12175256455500821782594) (lf 13429720636300764741676)) (node (node (lf 7969822190145161576584) (lf 10200973336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136281) (lf 132505178595529) (lf 1040491)) (node (node (lf 35736342749209) (lf 12483084346) (lf 35736342749209) (lf 35736342749209)) (lf 69823216672815) (lf 423388948615217178) (lf 3260687))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (lf 8560081976655523119240) (lf 1630279) (lf 141302345490593)) (node (node (lf 86321931657363) (lf 15033491552) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 5167996997) (lf 62129856897071)) (node (node (lf 102815008776339) (lf 100066832859176) (lf 102815008776339) (lf 102815008776339)) (lf 105565532897432) (lf 414379549934518292) (lf 2089087)) (node (node (lf 123708011454617) (lf 13422461000) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866551) (lf 53332555767885) (lf 3178785))) (node (node (node (lf 918828892453732484) (lf 12214255621) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361715875) (lf 118211393151171) (lf 59380406452260)) (node (node (lf 118207768879251) (lf 11275477032) (lf 118207768879251) (lf 118207768879251)) (lf 8855234388183685070992) (lf 15906611405) (lf 1144046262788374734)) (node (node (lf 10537361557) (lf 12885426228) (lf 10537361557) (lf 10537361557)) (lf 104466155389082) (lf 53332287348821) (lf 17249067249)) (node (node (lf 55528088969251) (lf 16107044948) (lf 55528088969251) (lf 55528088969251)) (lf 292768064666468384) (lf 53332690034719) (lf 3244331)))) (node (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 128657893703776) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595480224) (lf 140202833862863)) (node (node (lf 270353) (lf 15704342533) (lf 270353) (lf 270353)) (lf 12685025453) (lf 128107132035269) (lf 1071986469458493610)) (node (node (lf 88520954929289) (lf 1187940) (lf 88520954929289) (lf 88520954929289)) (lf 101167352037526) (lf 16040845519) (lf 141303419347177)) (node (node (lf 10805829787) (lf 12214648886) (lf 10805829787) (lf 10805829787)) (lf 35738356244535) (lf 123709622509769) (lf 3211529))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 252227970163589156) (lf 16107110512) (lf 252227970163589156) (lf 252227970163589156)) (lf 55531042021443) (lf 53332555800657)) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 129206509478091) (lf 15906726093)) (node (node (lf 32437539397651) (lf 109961363914776) (lf 32437539397651) (lf 32437539397651)) (lf 31339638497305) (lf 132506252353741) (lf 876603)) (node (node (lf 53328528777241) (lf 139650460008506) (lf 53328528777241) (lf 53328528777241)) (lf 96114251522628260181950494) (lf 122610245001371) (lf 3195157))) (node (node (node (lf 630813) (lf 1105925) (lf 630813) (lf 630813)) (lf 1400875) (lf 56630151028807) (lf 141302345441489)) (node (node (lf 47830433718291) (lf 1106022) (lf 47830433718291) (lf 47830433718291)) (lf 91882494582086001678942224) (lf 6241755205) (lf 61030076833871)) (node (node (lf 837756402579759250) (lf 11274977320) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124075) (lf 51682952798230) (lf 69826438225983)) (node (node (lf 8265006124671624741008) (lf 13422592072) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551833759) (lf 123709890977997) (lf 3178789))) (node (node (node (lf 385055) (lf 12885426181) (lf 385055) (lf 385055)) (lf 1053937981860438178) (lf 1646665) (lf 6912786470)) (node (node (lf 100615985488019) (lf 12215001142) (lf 100615985488019) (lf 100615985488019)) (lf 32989107363876) (lf 6376005711) (lf 1144045712696787118)) (node (node (lf 12684894365) (lf 14630469684) (lf 12684894365) (lf 12684894365)) (lf 35738222026781) (lf 53332287348809) (lf 141304358904001)) (node (node (lf 29140078370853) (lf 123159664394326) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421873) (lf 69825498701903) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p2173218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29cc188820b043e259254bc737144a1d1c3b5851d0dde28842198a1b086a2a463538670951b03b40758a6094b70db42e44a478f26287c39e8a0d0bca246c44a85e700ee0e4c4f785cb0e6e289446b85b90b7a0dd41b8826b04de0e741e383db07ae272404c899b0a2a131c00e8a2306660c4c06d8573017a291446ac0bf0aa51e4e4f788d5144a2a445238a5b13fe1e4c50d4a5b8d3209e413d82731236235c44a8a5b0132145426485170ae600743ba876b01ee0f1c25f80b701760d9c0ef8747031201da52dc3db0c5e1dd246aca47152209e413d82731236235c44a8739151a283426684cb098a007404c807702ba179c56347939236235c5488279148e09cc44a8a5b072a01dc25f80990316134c13d8a97003a02b44c0839113920d9c1bc85590d32246446a88930eea17bc0d78a451552157c2ae830105fe034406781fd040a018c3d287a70f1e1e4c3c687b10f8a1f6400480ef038e118c1fa83a70109296e2ac8a91148e1a5c13c827b1236235c44a8ac10eaa2afc3bb89c91446291455b8a5b13020e741b683db07ae10fc19e80991532266c27d801d06262a9406d866f017a02fc1814ac18ab22a44523869904f209ec139891b11ae225448c88d51126172c274807702c62b041ce83c707b60f5c4e480991532266c27d8517003a1dac05687771446291451083330aa210fc2238aa50d66018c18887a50f1e1e3450e822500112b065488a4704e6246c44a84e900ee2aee0bd837094b72a44523827904f6246c46b889515761d2456089c914b628843bb8a250e72283426684cb003a02640ae8ac786e22b160d885c2958705742e14ac195762afe5488a4704f209ec48d88d7112a1dec5128739141a1334265801d0132057455ec3c506e12aee5488a470d321a5c3aa8367151a1db45124ab98b86283252dca910e020fa43a48ab706da0e74523827b11ae22544c08a230f160cf41ed83d71532266c00e831314b6155255bca91148e1a6413c891b11ae0dc43c587750356145c04c4ab581ca0c4a558c4450af21542557c21f06212a964ff891911aa224c511833306260c4433980eb01da078c0048791154a2872523ca9104f209cc48d88d7112a291c5578a250e7228340ad8155013229b403b869b0bca147c2e04aaf9522291c1b68ab1155e1db2558ca91148e09ec139891b11ae22543648a8b029a055c0d581a7143a01dc00e867b08ae10cc2b9844d13fe11844ee4a9f8e8e1daa523c8d71236291c54f85c9141a1ce45588a24956715d42b48a4495630dc41ed8a8b0ed62abe3a2869a953f291c548827904f609cc48d88d7112a2a7c5068739144a2ab434d86a514362abc1ce81b107ae0f1c04c899b1392146c31689ff13020c9c189867101b6039421a89470866007453680d701792abe5238370955b1da41b84a9f923622542e38a9f0bce01da551c62b0c520262523caa3144a2a441b383791236235c44a8391153a27244c087490ede1a6c51189ef0bde1b24545833d031618bc0d78a1d148e2aae064830095530c94193831d13352a9e230867a948f27bc4ff891911aa224c19e8a470aba19f417f846908ce084c0f1800906461e444cd8aa58f26089c52e4a778012081453b4aa395220dac139891b112a1ce4506839500ee2a7e2f285c69527179403b4a9195220dd446b891b1526289454f8a8b0d3a225454e4aa187b20dda54fca93144a2a441ed8376953b0e545364a97923622542618395072601da549ca91123622545498375151b0e545464a938d4229b41ca83749523246c46b8895152605e4548815b09d62a2c5128a8d14da1a82275c69d0d460a9c275807695232a4c0bc891b112a29b45484a93923622545498151152d2a4e48d88951526055454bc36f152e29b434e4a939446225446b8a0d0e72289454e801d06de0e7454b83d7078e1a744cd89c90d4a0ccc50d8311152619ca54eca9d06de2a5c54c86a2953b283439c8a2507b60dba54dc2cb03e12a6648d88d7099a132450680990e720f645124a978352246c46b8895059e02643798519144a1a8439c8a0d02aa29b2548c6a11236235c44a837902f20e441c989c900ee260426184bf1522055c00e869d0d9228745118a95867a19f417f8a93842607cc0f84a91941a1ce4512891b11ae0264547c6f50d392a3648d88950e7228341c984c500ed2a2e37a86f301312a263d98a8780c62a163c987a69507246c46b88951506007453d8a1f0d4e0e4c03b85e5098219c421a84f90a461c2c3658a1c9507246c46b81f11506287c34e86a10a320b3404c4a8384262874540c6cb0cf929fe3c780c914fb1e340044a7b899a1a8253cc00914ef018c3c68a7590a61e92539c3330622084c0f84a6f94de1ec2538c9ff13de15ec2ae842513fe246450e86cb08d21184348870b096e14bc4138a6f90a620ba536c6c10d7e01da535c4cb14d318a42e04a678e6e1cf45128a0d0c52298c28c85c90b820db4532c7470edd298e3b587750e8e0db42e14a61844a089c52fc009010a1e4442b87b294bb1ecc0424a5b81b602fc05e4a598e8226ca52bc42f0d3529561188099014a029c4798a5386a204da528c0fd0add293e19e8990949b29344ff859713b129362c0858513b9292e5248991067a25ca524c32d066625da522ca45148e27ac2c089ee948f16342bd89fe948b27e450485771445) (q (ReplayFast.packedGroup 6 0x94c12b8b6916ca24cc45788650136022c044857312262b24230846712161a0c37d876b0ef216a41a888ff151a0c4a5b9c129062e0d5a5b6c0ab014a19cc33a8a730d4e10d4485892b0d0612aa5b5cb65126615d448f8923124e243c05580a9014a2dac33e867b04262dcc3bb8b6d04ae1cd40f98b758d4a19ca5b9c923123e249c5b2893316d619f4109867b121e02a4052808b011224ac37d86a70e161db43ba86710ce613f43bc843f03e6094c5b8c5ef0aea22bc432809b0e7a245c31289130b52157c1a88b6f951a23fa5b4cb65126615d45a2891f16b2248c493890f01520294045808900ce0e745b5867d0cf6084c39f8b69120623fc1b7830f04fe07b412b825306ae2db437d86850eea168c2f7855f12252db6341877712162d843b74b6b8d921b2c3b6877712552da61ce8b65126615d447d892f168a241c19e8b59121e02a4052808b01120c8c18d80db025223cc067811503860fb448d83070ef207cc3b7876d04ae193c37d8b678e261d525b2c737124d2d8e3538b4096b3249c5ac892f11f62d14483833d06f2019c032839b0aea1d4c49388af10ca026c459886912462d8c1ce836706d20f5c47f831306220c0417f873d01b6084c05f81f3122e02f40f885c3003a1894212891315922a325b1c923125e23ec48f890f168a241c19e83790aea1d243a880ab0152022c044876f0eda1b2437d867d0cf61cd41098b6112161a0c47b8203043e0c1c47f80cf06360c8c09488f296c3111423089130c4a186c48b891b0b9a15425a2c927168a0e4439f890296bf1e940314b45968a249a5aec5ef0cd12d6e1018a72968b2d6c39b873f168a24ca5adc0a9014e107c3bd8b598e6e24ca5abc0a9014e0c941968b5588320f0447f4b539682242a53ec78f14f92d464918b4f88c215725a6cb4711fd2d2e067855296931cd44954b47879a10825a2c3c712052d0e067830096831114338482790a6209a59fc42f09ce114a56bc39915ad2cf61a6831a967707542f5866696731dac3b783d114e12cde27b8b358bd601da599c4f308a52cc62e485c10ae602ec2f3815e965f15b424b8572965306840d6841e9527179c5494b278a3214343994773879e1bc43b94b238dde14dc3994ad5879a1dba55bc35303ae04da449c8a7112621bc566834110e529562d2866a91272b5444188a71126222c2c28ab691272c9c4538b1501b6219442f889310e62ca4566833d065a21fc43b856f0ada146c30e8a550131224e44980db0ade229c56a88830b2e115c56a8b2311052cae179841a95ab2b544458b21964a229a56ac873162a21ac02588a701b6219442f85a3165204dc2b7856d08ea069404c8ad510fe2cac5904ad590ca036c58a886b0b46012c5948137026a05f42b681a507d20774573861b15a92cb643b8b2b865a2b2a594c32515992c9e2ba8adb110d2c9658f88869647009c010848c964321dc52ac3c914aa0c8258fc57b15b52ade44d802700422ada58ec213063d2c6e1e6831c963302141dd880d8f6e212c4064b178a4619a258ac8a7159a0d0c4394b138bc21d5241dc85310752c4617384188f7720fc3cdc0850f361eea587c761161b0fe4585c7070c952c26296864a960f2b4c44b4b058bde15b2581c4570ae52c06296849095ff17bc3254afd82ba0dda57dc5ff0ec12be6361873495cb1b0c5724af788c22bd6369867a95e7118433f4af18da619f2577c3c106392bb61eb837095d70b2c04c4ae98b3e15b2573c6110ad92b9636280768f9f214c3e74ae383620f923e8c8570fa12b861c8837095bf0bcc2104add8c46132c2e44adb804e008c2aa4ad98c4e15ca56bc39700ed2b564558739111d2b4e01380250ce92b463128572959f117c33d47ed909e1fb2566c873159700940118302959311a42ae8ac18a1219ea55cc7b51043213c4104ab788c21232551c60308d21572541c4570cf529ce222867494e31474167809894c705540ae815b14c60074137827500ee12f404c4a6382aa056c26084c700ee09ac04c4a47899a09ec00e47939236235c44a8793143e1cf439b8a0d144a291c5418a710ed61dec3bb89c914462884551815d0b82298c3ba8a1b073a0f5c53386a71336131c00e867303e629ca551c793143e29c4523873d157129c63c98a1f0e7a283455b815502ba1cdc51288d712362a8c1ec86250bde2a0c44a876d1436288c3bb874914420dbc353825f04d609d403b801d09a629c255bc793143e1cdc51288d712361cf45068aa307b22a0c3b6874906e12a5610f867c95071e4c50f8737144a2adc3b488d712361cf45068aa305920dbc1c889c907260e543788a21143a18ac36488950ea20ddc50d8a2302ba2a0c54a820e956f291c3c98a1f0e6e289439e8a0d1236235c55b8abf14cd2ade5238793143e1cf45068ab7157f14642e04a9586f20dac54a8980956f1e4c50f8737144a1dbc3a48793143e1cf4506891b11ae0dbc1b882c902b6026254cc26b06e5299e1ed83d90131291e3c98a1f0e7a28342f2891b112a179c03b839311ae291c1b7837104d6056c5338098952f115c21a8432948f291c3c98a1f0e7a28342f2891b112a179c03b83930e6e289446b83c707b60f5c1ec89c90132266c5518a5b06ea05741ce88d7112a2a5c00e8a9914392aa63778aa58eee1daa54cc73d141a179448d88950bce01dc4c08a23067a) (ReplayFast.packedGroup 6 0x22bc04d88650b961e145cd8c1518421d8430085ff0cf619f42a98551084e02bc5304bcd92262f3460f893311fe193c5e785690ae6036c6098c2186260cb447d4bcd9226193c5e68573179f115c60f8933179e24ac4918747182a19ea5e6c5cb0c06244c48785e11236163407e8bcc983f2f3c495864f0eee2edc3b589230d9219ec22b8b450ad1307600c80bb1749305e47980fd11fd304e1ce88ff0152029c1da83ab1206241c1c884190252305a5e7cbcf11fe193c05480a7182615cc06d87470ea623ec1968313073a1dbc20f89330756241a5fdc3b517f60e7c499877b120d304e22b89230c9e304a5e7c64f12462f3c22b8c138e8e2bd44998ba90ed52f3e2e5864f0c062f3c48785e10aea1c042b980db01fa23cc2d68c13168a15cc07e88f3099a10cc21a88fb1837033c2ab4c138c06178448d890f015602a405380a510d201a43a3875308a6301c47d84ab019e1a1c08a81c3120e0d342114bcf979e24cc3278c130ad1306646a8138982f021c459810717ff02ec1b84bcf8c9e180c2f0891b121e15b406d8bcf01fa23fc5ff890706660c4c1ce8a6497ff1dec3b78c0b182d2f3e06d858d11e62ffc47f8337179e241c3bd876f182f0e741894bcf83862f3a5ffc0db0b1a2ff448381c306922f3e5e581148c07193c05580a700ca01a448b86030bda2f3c5ff4c15815602a436486dd0e621ae44934b9b8152029c5cd4bd78afe2f5a609c45715ea248a608cbff122d303e2968488980716442a84bcf8ef219aa5dec7830cd5180e2e58c030c06244c2cf890f1216247c2ba8bae8c07180c497465986f60c02301c9171806196432785cb179e1814499890f0c0623fc3b783d71779180e48b86051266181c30185750aa615444918c0b181e0e743b886c91822156c1878680982315d4457809b10ca158423084671216169447980c314c20c52607c313115e026c432855b01ca23cc2d2890b086e2a3433f4c0d86262a341884c0b864a2d3447d47b58f6a0212604c4610ac1301e1a188fa980b036c0974bcf980615d42e5855d121e154c60285a5179d30164878bcb11e5300e03280690bd9300618988fe97ff1ce44994bfd8ef62b525fdc0a9014e0e741cf8421120d2fe6254890a97ef1a9c3394bf581b60c4a5f9c69909a12fc606d856297df02a405384190ece108a5f6c0db0abd2fae1eb876c968f02a4053877b168d2fa6365867a97cf14b42cb864497cb115c5d44be38d921db25e1c59b17852f5610186728c9f01a4032864f17aa186c31285ec97ab24cc5ea806900ca17b42dc85bb0bde1cdc493874f0ea61a6c36487610e760e741b8890297c31bf434d4bdf8d4a19c255ccab901092f762c78bc297b7033c1814bd98b162f5e296864497ab24cc32786110e72245a5e9c20305fd2f462a68674978f03f41a78136977f16545a54ba38da6248a3ebc0fd026d193e04580870c9e2f1a3c7c1690c8d193e043808b0c9e18c42dd85b90b5e243c489891b177e17bc2e580a9014a02240338b450e8e1d3c3a98bb70b4e16a434d86a1021a2ab4481827d003607840f681ef17461a1c12983510f1d1e5e112867c8f1f23fc47d8577115e219405580a50136157c2ae85510aa602bc0768457084e10d4068800909561e343ca878f0f2e1f5c3e987f702922f441f481c50c8d2f4649788ff11f60cb44838355073e0dec341831107e60d944958923044e1cfc16c8266974702ac052808b116601a44348ba28c9f243c48985ef0b9602ac052864f125e15ec2ae855108ae10d42548bcf9706242a5e4c0a7014a0c941a4813711e52efe4878913125e15ec5df85cb17922f3647985531797033c47d4bc98af6029c05288d502612f1e31985e10c692f1610186749787070c3234bbf81b6243c48985ef177d2f065dd8912977f2eec4974bbd8e82240a5ddc57b0abd2ee6072855e976f02ac05486e90d721cc25dac2db0e192ece2e58bae976318543344baf888a15425d6c5f10c892eae4918ba98d9219ea5d3c1b90c952e9626885c89747114c23e84aa97431b7433d4b01888a2c025cfc52d0e152e76296871097370e741da841f0722240a5ccc6dd0cf92e5e364867c972b19f44914b93888619c25c8c43908b212325c7c0e5171b0e7c1894b8b843e19fa356c6ad1713111c3384b8792162e162228554847b08f408d4b49815602a435286a716912e0e23089229703087c4914b7f837a032c08a4b7d80121fac3c8c8570f212a26544808494eb018c53a87e896f70a3c14483fa96f30c040b9855296ef0ea45b9c0ed06252dc60dd83a907f12d3605480a7067a0cb45a6890696d3032c1804b65819e15525acc37b07e92d4e4578865013603740708a60968b249c49788fb123e2d144838b5912462d944998b6916a623da5b6c6c916d7084c33e4b69815602a40438065040619cc35286a712561ddc39887550d9219f4109821f11fe2d8448183d706e21dbc19180bb0b7605825b0c33d06f60bfa5a9cb651266247c4918927121e02ac0548b610d921b2c49587770e621ccc352868316a52d865b58b65126615d45a2891f16b2248c493890f0152029403480670cfa19ec109845716da07cc12b825316e62da43b38b6112161a0c49586c70d4e1c2c3aa867109fa193c21f8b7096d302a410980a5124e247c4878575168a241c491892f11f60cf422b8b6d03e6))) (q (ReplayFast.packedGroup 6 0x27d2406c67d0fff1b5436b83bd810a20341de44f593d6233448784f50ffe291c4fd8c7f190327dc1798c5698ff243c44486d30722106c20e82d305da1c343528755166a31f66388370948f1db43b7851f0c5e186c53382e7083610841c781da8fff13d452389eb0ef627ec3ff8c6a98f714c4537ca6f01091ffe57a845718f6243c1c887870ffd31ee1738573172f23344878b970e72026431389ec98eb09ec1b74c558a3e02623ffc37118e2106227ac9f1148e27ac2d1804b026e072c27a85a3009604dc23888cd082e104c3ff868304b609740f58237058a0dba3ffc5a3009604dc20b8471132a0fa4486888713ee1dec4fd86d308fe08e463a86b10d662bc457a8213044e115c12981f30cea10d421384490952205c291884f0e1e1ffc16e4bff85e627da523c471119a291c62a8391083a2ffc0d0810698ab291c4f580fb09eb012c2d188cd121e22241c8841b083a0b9c17681d1013201dc23a85330952113459984f50ea9291e63d89eb18aa27ec1c8847117fe1ce44f688cd020e189c0d38a4706e531564f889eb119a22242d1804b01ee31544fb82f30d06097412d81f303d6007423984ad086a19d2523c8cd121e222439b873913ea27b41398a93148e170262ac9f118f627ec369804b13d6168c07d88cd121e22241c8874506de31d435389f515ea09ec13c827308ae02642b4851f18aa1a6a63dc9eb119a243c3bd8a8b8eda1dbc3178625151627b463cc73d13e931d6339870d0cfa07cc63a4c778c4a1dd263ac2d318e7084c1294c71833e05d40ed4c6f8096075c2d2813698db27e44f58575148a16244a0804b156d31ae3c289f698d305d41b84c678e1a07cc169825288e311c44fc4c578722106a5cbc6230e7227b2238c34d063608bc1188aef119a243c4448b970aea315c4f58a450b0a16244eb894101ea012c62081d7003a04e404c84710a6a12bc124841918c30e3c06c4c578aea2334487888901fa04140818941013200742cd847713de18642b44b9798ae27ac1a6831b13e6084c5cb834d0636084c4f98aef020a23344878231013231844fd867d119a22241a6831b045e2bbc081801d121e08c4082809913e61b4c36e89f713ea1324632c6b90d35318e264843298c318b462f4c5d8eda1dbc28f81af0131315e62b89fb069a0c6c4f9821315de036c62e8c5f972e1dd262ec5ef0abd315e1a6831b13e6084c62b8af313ad315e1a68aef18ae1b244f986d313ee0bcc06d868318b631644f74c5b8f1215043994c598bf6157a62bc34d13e62dac18d4c55897e132403b801d071e05441b84c5386ee0dbc0bc84ea98a311ac627c7fb103b214c40e4c4d8da627ca625c07300e21b1a2b1c4610ac52cd62f48b34989317e43258c4789fa1572622c07300ea0e6a621c5770aa131061e580f9063930fe2788542987b0e7c1884c3b8e82284a241c4830902191261cc741136930de4c38c358e7e25d2575c03f15d530ce37883d90ed930c617486f10e6530be2c58bae985b1cf45144c298e7a25aa533c09914ce30a2615c3df185318bc3b74c278e7e2812612c8eb0131308639f89ac98031cfc4db4b9b8e7e26c23dfc8530f611ece21784d08f4f1cfc4da47a58be21572130c923179a180c48785590bc2291448d891f0c9e22bc04d88650b9630842d4810d04c2154421f85530cf62b2433f85610aba0ae454680af0bfa1e3604280ef0f6e212c3e54261979a115c30185590bc2172c327891b148a30842d385a9123e243c05580a51736241c2a88435088e12ac2a9826112661e343bb8c248f1b172c5e686030bc2246c2ac8a45121e193c4978c210b52169c22b8b9b120e247c2a88447014a02ac21a84ab0aa60984499846708d222bc054809b10ca24ac343878d0abe17f43d3867d0426309c3df825303e619cc35980630f4a214c3d8808505aa1c3c31e87b28f7f22bc04d886506a223fc47d80c914c11ece10988af0152029404d886504a607cc33986b30e12018c3d288530f62021415b83f9067a23ea3d3c8af0136219436486d7010a1ecc42b87a70f7e193438187070ce630040318c2781a223ea600c28f07ee2dbe1ce87748f7f026c432863d0382018c35982d90e211e3605f86030bc2246c5e6846708d21564522864f115e029c052809b10ca172c06d855b015e04bc323832506a206ec47f8a610cfa0c44364839d0e8e1dc2130c0bf123e119c234810d115e029c052809b10ca17ec2af86450c8e036c05781bb038204bc130892b0d0e1b4c1a88b6f0cf9098623f88af0136219438086830a6223dc417883110a6215c3c687b10f4e1efc004808500c6034c10c81fd04c207a25cdc603179a15642f085cb0c9e24bc48d8a451842169c2d4890f0156029c0528c01126617ec2a8855f086a036c2558553017e04bc1a7835311fe2e6c3434c01925e02ac05480a7014a1dec6058553184e154405f843509561a1c1a98421025e2d1c1ce80db1801309e3bd8c25976e2d12605c77b1815308648f890f184224cc2ac88af0156029404d808700ca22cc432808b0aa210d4222843f17f2242c2548ac90cfe158423e821301b62a3400c843111fe17240af8c2387ae0c8a610c5fb0aa210d45fc855c983f11142444c158d6619ca609c2130cfd2fe605580a508ae11845fc4bcd979a24ba5e7c39d17e92e6e49986030bc2246c487858d1246) (q (ReplayFast.packedGroup 6 0xbc59945498156152223ec04108f911ee020847a88f3010423c4451805e1142028c03b00a1150e05585428a8f02ac2a345458156151206cc02b01b10bde05482f685eb02a417a41d9814e07620efc0a703bd013601d804c83b7029c0ed4a71808229c2083c03d020d042601e8108821700f408542f981520be2108c02d0421077605381dc846f00fc11b4235807e08d2229c02f08a5113e017844e88ab00bc22a420f805a083a106c02d041931c60538c70990f00ac64b47b389ce1eca59fc02f167d320e2c48bb899030a5417c4c7d83860cec1fa4c6b809604da5f1c4cb0b81013e5f1804f078e27ec466890f07860f1404c87370e7227d44f686eb0d723186265869a98af07442114c518e5a144c39a4be397c627bc4f9804f078e27ec4fb86d3119a243c1e183c501320e743b087370e7217bc4fa89ed099617842e04be393e627dc4fc804f078e27ec1e08995073a2f8a5ffc04b095d2f8e369897b065a2bd43b0831308ae17bc2fd80db0ae627aa55ac32b1569299e0258138901b1a5c2e3440d82ea1072065c1ab06e1013e027840d121e22244068353019627dc1798391083e31f40ea8a67148d11c629f8668877b1aec35e80768197032c4eb880d06a6013c206890f11120ef41c8847113de1cdc4fa8a6703aa17ac20f875505a61a943864a6794da1d5459a8a6384e60dba406c40d190220344f7840d121e22241de8a6305a60bb46284a63881a315a406c40d101a32023dfc7bf0109203606589d7081a14b41de870f05a6315a1decc4d009f27ec20680cb13ae2f8c02789ef172e0ef2027c0cb13ae27ec0278353081a2f8c466890f08e227dc40683bd877a27aa406c76f186618b453344718c6e243c296870f05a60e4463e404f881a11c44ca89f90196275c4bd832d14c627bc5cb89eb0b0a013c16982ed17fe2e5c4f583e9121e22244068c518e1a1a94630480d86b62032027c8cd121e222420d842106f2075c17f8941009e07cc0728c8304a52e5e30d876e94c727e420680cb13ae0e445314a8b8a46192a531c41b083a0b4c17981b513ee165c296870f0c961b242f787708f6319e4188440d881a31aa3d6c2bb05720c42206c471132a1ec41a989411916103464389ea881b322c06589d70f6210343c389ef0a5a31343d6870a8f6327e406589d70ef627ec1c8878713de165c2968c4d0e161c3c1698419036a192c2fd89eb0f5b298c4f844f580c620f43d643bd954e27ca0e4cc4d13ed032e238899507d208e44868887119611fc27a832506a627e44a0897b18a20ef44fd8a8b0b12039418983b70772157c2fd8609010a1edc3d8884b10a61f743ce8049022e046406581c8951727cc4f58a8b047211c44ca84f5064a27e41a9897b18a22e5c4fb82f307d211fc4a083bd13f60e44647890f18f932660ea841e972f27ac545823907d211c44ca847f09ea0c944fc8353128225ec62883bd13f60e445cb8c8f8b3e323a5cbc3e912820ef44fd89ef13e227ac48688cb14c62e5a647c67b08ae1ce44f686110ad12a2e11c83e908e2265423f84f5064a27e41a9894112f631441de89fb13e61b2436e86d313ea27dc17986830d721cb21dec35b121a221c465875717c62a2c2c480e5062a0c4c15b89f30f2e19ec2348467191e06441de4c8f8232045402480c10f3e1e463c8800898fb31f420f4819907a2062545c8cd121e2a2c4f54c5198a227c2646c4570ae1314627a8471132a0d4c4a08c8d18a12a1616e8063150a1ff2628cc5118d5205e427881698a327ac27a8471132a25ec206847f07d208e448688cb0ef627ec626878713de298c4f98b9795e2089c6288af494c71ce44f688cd121e222435389f506de09e41398b971526170453185c299130ac4157831098ff09e41b74c518ce619c4386870b040a109c16e852518a131be1bc836e98db074420e4c5586f202fc180480d901a27ca40ac857102920363ab890d11961b243b885ef0abe157407686790ffe0c4227acc8909ea203463682d305e60b9c4fb8c5513e531861c88b350ea931564a089f90b1211c44ca88cd121e318463f89fb0eda1dbc3108c5498db11c44ca84f5101a25040728c89083610841bc81b512f60cac4fc858905fe0c5464781f318e531760218118901b3224238899509ea156440682d305e60b9c4fb8c5d18de31b463089f2990b1a9c4fa4c6193de243444388cb18c227ec5788af508d2119c5468c8498c3243444388cb0eda1dbc36485ef0e1e19f433d852508ce2a342af4c5d9912012c27a88cd121e222406d8c5d13f632142d281d70272318420e480d80963224238899509ea0fa41ad890d1196106c1bc897b13f20cb417f81f304ba094c341821313e627dc18a8af1062203b44064c97817205dc06c4c9583da083a649c04b025d321e0728c86992307bc1b74c8988e2265427a8c89128232360728c8c991313d46448c9105e627dc63789ef13e611c44ca877b13f617ec64386d315e20c3c3b04c91872232446448471132a13d42ac8419036a27e46368c8f04b61dec4fd8c6b04262bc44f94c9188e2265427a868313ee27cc486888711961dec4fd8af515e211a42338a8d190d323e021804b1282039419b811898c302dc6304c8d990e322a644cc8919171dec4fd4c8981b613d4643c787190b15644f78a4518b113d627a89f29907084c18a4a478e6e) (ReplayFast.packedGroup 6 0x35963698a109ac7135c25c4b698862145423c438387062da26b0c2130d01357e1a08d0e99e332c46784d5d89ca150a6adc4410921356647d8011002a004c42e4d57833617e452e4d55802621526a9c0131165336666c80d49aa302bc2af4d4f85e21cd26a6c0fd0269352e2488908816702cc2af4d498a0e157269ec7bf1a7a2972695cd2b1a8f1cec4c64d45930e1b344c44d4393121b4c4c24d418b1a1efc52e8cfd0aa61544223843f16be031c3c84d3f888a1232061c58d0f7e297467e8553019a030c69ecb5f08761e42695cd2b1a771cec5124d398dba287a69bccfd19f134d60f7827c9a57342c39d89711a56254c19f80cf0606080c5174d2b8e7634ac5214d3381a203245af87a914fa34c63d08d2f8432090602382409a571cec4b88d2b13aa235c5174d2d8b9610d42a84d2b8e7625c41a0858d19ce343c086893111da22ac39f8a2f04062f4c3398a730cea0c0c1bc835f088e153c21f80c916be018c3d48a7d108e1e840f486b5008e085c12289a705a61c241a7864d036a108a694c37b18f9349e4ea839f134d349604e80a10489348e15982b9047d347e2c68d1e9a431efc52e8b5f19fa111c2ab4d1f8f7e1ed452e8b5f19fa10ec3ca8d1d8192154a21dc43b0aa1332e18987ad199603c268dc0c90aa93466369889c9a2f274436989cc9a2b09c434e4d1386f634460dd83f49a1f0e0c686c0d10601342e39d89fa9a13069420f4d07802a004401f4d058d6214ac3854d03840619da680c5170f6533fe26c864c99fb17642eb8a8699f70d046734ced8bae33b267cc58f169533de35a8063108d33d649088dd151133ce07e856c99e307143264cef843a086452f45cf8b9e33b6293864499d70b6c1f94ce981fa0c72673c38119cb07fc17f4ce385b61c3a670c2db06720fca1dac3b50625337e287854299bb28a436e8a2699b71b744c24cd98f821ea266bc0a3013e192a66aca1b140217c45074cd3922e00540088013109d002622580091035334635788c6999f1cec666c7411431332e3e487b499930714663c7990fb933162eb8cc3888e1542660c97f0be225f265fccbf068e0cf44aa4cbf92b60d044bb4cbd997a0cd41a08972997b2554196895691af0dec46b4cbb8e761ce44d84cb9997232ec506860513fd32ee2fa85fb13f932e65128a0b0be2286265bc62d0c5e005265ac5110a3612ba659c27b18a532c62958525151132be6578957069624e2657c337066a24d2656c1ab02c132ae16482cd03e132a613d83bd0d39329e1de869a994b025c28b86a3053609f2651c041007a15ba650c5110a91327e1d283b5132132760d5815e993719c45174c9792e228dc5c589a69917147c37e80930c653206048808d0c652b8638c871f0d3523be0d781088b33166447785970b3a251a477c9dd0b3624fa2ccca2312a216644f34051814a0142475c94501ca2662473c2f705420a5434e48e3916a160446148df930225f42c0898a91b701cc0af48d786722f4a469c4cd08650a6e34d829b0d4523461cf832f155d090e197821f0486011c2c18bb8918f080433945798af22d3a00ec8a50039230e44688c6917f222446148bd910222fa45cc879117922d644a88b8916722a445a48b1915a22ca448c8a11161217e442885e90bb21d442e485b90da216a42cc89d10b1215e44c885690ab21c442a485390fa214a427c891109d23361e08ae0813321a404c484b90d2212a41ec867107900ee014803a806321840184811803e2042464c02d1915218e15e8c8080a300a4028404d80520132023c09d008d011604e80448093027402440478066011a022c0330089012601980488133218c04c4015802a0262009c013013100460088098803b239c00e48c791a20072461c8cd003922fe463801c917b22fc00e48b991ae007245ac8eb003922ce477801c9163238c00e485f9192007242ec8bd0039216e45a801c90b3237c00e485791b6007242ac8b90039214e461801c909f234c00e484b9166007241ec8b10039023e047801c811b023400e40418082007201fc03f003900ee01d801c806300c400e481190be0072048c091003900f601e801c80c72044031400990220022402c81110091f9e40887e68f9b20443e647f190221fc2042c83d010920ae41e882a8f57212c3d5479990961e62411c84b1045200642588008f47212c3d14795909e1e523f1c84f0fc51f2642787c88f83213c3e047a1909e1e82428c85710a1210e42b88429053215c41447f590ae1fd23f0c8570fc11ee642987b88fe7214c3f947e990a61fa23e2c8530f891d0e42c874290a321543a147b990a21d0a3dbc85d0e851ebe42d8742810b1ee404247ab8f6e0212031c7af00c51ea63d480628f331eac03140098f3200223cac79500111ffe36987fe8ac716142b14a8d806a2a32530c03714c12ce60208b3896ff0cec5bf4c958d962a9a647c34f18811dce3bf877296771e1c59d4b4d864a2d32078c03501e10b7e05082de838b027c0e241c7813e071a06ac02301a90b7605082dc840f00941034209804a0822077c03501dd08ae01b822a845300dc114446b807211aa237c03908dd11b601c846c8897009c2254449804e1122297c0a30a5d011e0108046808b00840224531814614c2024c0210091034e01180d299170a5c64a4c818152320261fc0ab187d2ede3bb8bb69667)))) (q (q (ReplayFast.packedGroup 6 0xc9c4338861003e01bc2e588890b062d0c2e685d70bb2230c1bc8385109e2a1c312836f14ba17043ba84fb17e53a262f88c829d0f32b404c82c906ed160e43c80e50b06228444081c3064e3a1606781149bb30e146ec4e83822a06d433348a1914222a2702c0cf1c35228643a88791c0a228474141ff83fe2a1a741c00f001a002c42a889906b6080c1968bd51d030c0c17f816f07d2219c00f82930712202427a84e10ce939fe1dc80e1062539f61a98dc69cf300bc01485410b3e12c2450c8791c0a003c006800b114239e442d44878236121c2984e7b8b962efa73cc00b001a003c1ad83e9117e0cb40678b4306060a3c73ac0cf0b2a219c00f8bbf0aaa05cc26f8e73871239c63cc88069cdf172c736cbbf11112286007800d00160d4c738801d114222b4736889510f20cb4433802b0052007c0168e6f025e04d40e585751ce60b9c04c84fb1cea096442c86850da62bc433d85a3111a17ec2338e77951a157a73ac00d046d39ce0068e05072221e4014802d04a6084c188839d06de0b1411b4e719c0a0e44014800d005a0bcc5958253078608da595c785165539be1a98e6d112a38141c88879065a01b4035802f0052003c006800b005a036c1898315073a084c1b8836f04a6069c15e82f30216058413f8099003a188c26585c10b9622242c68e6f036a048c32685230a5a217c23a84a89cdf0e443a3841c9cdb38141c8802b0052002c3c381d71b8e107409785a1078a042a734c00b001e003445f4e2b84a638aa6e3c02b0052371a702c8a11c3912de21484b691432284734877b001e00340058e049cd720842364e0d8ef63832702c76d078e0f3c1e8887d1c0a0262734c8a11c2d399e234867a9ccb03b42af4e178ef61daa450c875001e003400588a107a2385c461862f1cad398e0ad85c90d320dda730c049022d385e43c88a1001e003400588b3065a0f44035802b005201bc70b886d03961dec3b786210c5606bc097835310aa22642f68e5f840619cc17f86a51cbb0de43aa4e17801e003400588b307a2395c2f78c829143385c16486f51142003c006800b0e7e214c72dc3c71cb30e441b74e178132147c70b8e578ef61dba70bc0990de622841e38e169cab0b0c17b4d138746344a710c0db01fa3882729c343168539462e5855296731dec59c4afb8db22bea727c6d90c121d82726c57b0aa505ae1fc816b07e5392e3bc876a9c930b543d6870e9c8f136426d85509c8b390c1fa816d02d2154a721c17302de154a720c5a30ad938fe113889c9c7b1c3c1f7864c9c770b543d6870c9b6b075c33386690b4a36d271cc23107920c82715ce2b10a938de1028e35870a0bfa719c2251139044e0da80db005600a42ba8113026221b2718c3ab062138be2a783029c5b0c0c33785569c57087c44e4e298a8212c2713c61f1551389606d8e23836a04ba710cbbb1119387e37886ef013138766fd88ac9c37080c1814e1980da00a4016825904ba0afc17c4e178e7e21f270ac5ef1c272ff44564e11978a2152707c2db047d38363b6862f0c5a0f3c04c4e0b805600a46a64e098afa2ee2703c739109d38163148741109d380e68e820503fa38060688dff888e37f621f8a789bf71cec43e4df9805600a40e580f9025d37de0d483e09beb11e42b94df3834a07726f8c2050ce5297e233846914bd37be39e8a3c9bdb173467c4deb8bde15726f4c42d08f9379e2be8b4a856b0dc414c837683cf0ad40f382649bcb0c4c6e783a90f7d378e0d281d89bc30f5c1b74a598f2629626efc7931365377648d8013002222d26edc5c30b92061c274807694ef07f453b4dd980722a1c6e94dd78f022e5a6eac1a7020d374e2828dd1833629726e7c313056e0c526e6c4590ac1372e06083009b93004c00a803c9b8f075c09c4dc588ba15725e9c34117a5161e2ce85871411352e051809d1a95370e29f866c9b8316542a94dbf85e21cc26d6c6111b5936f60f2828704cd36ee06487949b7315ec2ae4db786762d0a6dac50d0a89113e249842d089d36ce0678b848f771eec3064db184062fda6d5c82f0a5d361e0518d86979b029c0558bcd0cd1349669282031239193e6d580a70156193c3364daf83ae16845e34dad967617846d385c3039e057c05d8ae69b57029c055866a9b5300e401a85609b4f178430886669b4b14bc6d1c063106929fe6738d0f060629fc5af4da1888e1ac46814d9f8ba615426cec3410672274a6cdc8d7141d36662058320842b08546a34345868a365e0e183f89abf1acc3864d2b843219f2678c6b10d661f763d087a8842b1cec4b8893111da22ac5128d2b14860d044fd858d19f6357c517820317a6235c181835f13aa033c0648a730ce619d43c284e1087e153c52087a90f321e843ca87dd008e07a412282150e1233c46cac645032619326c9c13b0b91364629584e10e15363e0e081710c8d363639f8a3c9b1702bc0784d6d9ada071a6c4c80305ba1c3a19fc33f1685361e050870e9b0b028c6584cf5913633d26c1c135026e05f40ee4d8184262bc26bfc52d0e1d35f634d8d7b8e961702670c37b19c135e628a84d09ae335c42e04d778f8203526bac5d91ae703442a94cc78c8e19140c781c50a56331a5ebc57f0a5a2f5c0b6864a9ae306ac2e34d6f838a35b63d587dc9ad7192c26d86469ad308cc18d4d678a5a1c2c387828d05b9) (q (ReplayFast.packedGroup 6 0x149c44485a3110a044c0ad884f0b9a10dc2a841139142220443c8327022221b40b3852701f62224007800d00162c2c2ba889508b2168c442818b0ab200ac0148cb1073a06c41ed81a306260c44456812f06aa1ce411c884f0b86172c68e8113070a122a658c5271142220443c837106f237341d588ad0c5e32c43b74dcd914204440b385271112220443c8327112a0c0406482ff03161564433801f03420c4c1f981b501e20a240898cfd0f8d32c6450811110da059c29380fb1112220443c8327001e00340058b0b1166225422c85a3110a062c31787750eee06cc364801d036a216429681a107f61e5c7248cb0834322844408879064e003c006800b07ea2d641bc81a096172284088886d02ce149c07d806b005200ac0988df30ad9149e007800d001622fc450888110f2149c45683ab02ce225403581dd0ab204444368327005600a4007800d001622cc2c6845906260c4406d8131025e168c1aa8885047222642228a730aaa0bf410280c907ea06ec24547a3870a33f2293c889115222840b388950016003c00685270c4a213c2f7806b03ba044443685cd0b1a19142918b0b110a2f9c3d188a49ab709e41bb4b0b805e00ac01485a3026221a62b384a88f47228444081670a4e18b404c806b03ba1ddc70f8c330eda21f41ce837b17e9149e450816700d607746ad837910d222a44508881070e0e14088886d1112059c44a8879064e00ac014852707e20c4c18880db0262168c3d148238fba01123d1c0db0b1a32244338861001e003400f800b0ae6115c23c885909f62aa4112867b1a3e00740cc8b0a8a4f15640b38895022221b443c88a111020c9c433802b0052007c2c6831306220fe406d81bb026204bc2d18355110a08e42458003019234742aa83030bae11143d487e30411122e4338861003e03c43e387cb19fa2a1c3d188230a4e33b4220843b008a1e4424582250a0a11ba6adc8791142059c03581dd112a22041938861001e003400f800b17ea0e741d383a90ede1dd445987770d92007442c82ff0f2e222422c8cb10e1a1c3c1488d84996316344338861003e0fbc16c8cb11a3e192c686c5050cf52fd62ac8167112a044443c88a111020c9c433801f0626222417f830107ea0fcc0898289015e06ec67e87c701e1044e0b388951142220443c832707ea06ec1f98559022221b4015802901b6044c098812f0b460d5444288890472347407887c705fe0c443f0828903c62ebc1044ab1864e0c4a434c8a1110221e4036800f001a002c1ce839f10a60dbc558877482cf2284440887910d222b41d5832717ea059a5f9c2c50d39059e43488ad022221b4005800f001a059c46185a115ce381a5bbc2cf07c921a6088886d0016003c00681671186168430d87790ed61dbc5bb82cf1a1a21a409080fb17e619aa434c5a110d200ac01481310ae207345384d0d90f20444436800b001e00340b388c30b4222844408327005600a45fa813496ef2284440887900d6003c006800b073a0e7c3b7876d10a6187c31086151d0d2a8613c8aa082cf21e44508881064e07fc0b3845d874e38fc18841ff864e2dda0b3c889001e003400588b30af6044443681670b4a2214433886103fe297422e855d09fe122421bc445113107fe450888110f20c9c444800f001a002c459857b022221b40b385a508b222144338861003e07fc3ce87a10f7e11742ae856109fe03ac2448441086e1ea43c8838503f20bfa22cc3871a1907fe2bd8867003e07fc1c28dcc83ff15ec18082ff0192219c430801f03fe1e440fa81f9008a356a0ffc867003e10dc22c85510912123426d81ff0089160e430801f061e078c2c14dcd950e11042aa82fd14e622626e2c6091b89356e5438e471ab534fe0da813096b30c9c1cf8b5895630b2404c86f304fd06861b8885282cf2264450811110da15640d08355001e003400588b3111221e44508881064e219c430801f02ce0bfc1818b61070a0e1c0648675088e10fc27a87a90ff21e543398ab1088a2212558c87911422204193800f001a002c69f801d0d4e2ac42918e4904d238cc0f44ab1805e00a4007800d001612a422b8859044a19fa0b3c8890af607f410282390c6e04444338861003e059c4528d3f110a11145588b410aaa138c06880c90f521e843ca8045172134fe01780290d0638a20b3c87911422204193857b03fa08144338861001e003400f800b10b22b2469f86711c76111c21f8c0d07521ed452e8795150e032468e80eb02ce02d269fc1fd040a219c430801f0cde1ac42a8855501a203243cc87a9106e1e542ed84670b6215720d0c02b0052002c09a81390342042a2c1cdcd0f210446450888110f20c9c007800d001622cc2c188951cda2224067859502220e741d583ed115a04543bc80e5172e230a088c89910f2222406788a111020c9c007800d001622cc2c188951c560c0c101887103fa16547368387070a04341ab886710c200a400f802d06260c4406d80e501ba084c461825305a60fe40888d3f109e174c6fe85549a7f184457385730b3e115c69f88849cdb003c006800b168622fa715c00b001a003c73688b297e7144c04c4583801e00340058879114204341ab8881064e00a401681c30b060c441fc821305a638aa2c1c00b001a003c45f8cf9001600340078879114222041cf8853075622b41d483a7073a) (ReplayFast.packedGroup 6 0x2dba609c111001e0034005845708ea34fc42c8c1306352fd6440800f001a002c477802d003a386442a8bf5005e00a425585231a32338a5fac45715ea227258ec523095500b65fa887d11020034005800f10ba0dec44c88891b5e04441fb885f163a00b418e831b11ae0c0443880cf04623a6c436402d90fa2204006800b001e21741bd88ef116622646d78029005a0e745e9887104ba39e616983f29a7f34fc0884b1d91de003c006800b005e00a429b84ab08ae11d44468b1d10b12fd6477802f0052003c006800b10ba3a4c46183f710be39e444a8ea117ea14dc23a84aa9d4322244408daf02223a8418e4bf582220f541e9809887ef23bc007800d001622244408899005200b42228e8d10e2096412e885905a629cc2aa80cf05fa21b41fb8bf49d270034005800f1d26221442c846116393a4e4778e931d53115c58e889c9d27003c006800b116615644448111005e00ac01484ab095a150429b85a91d26225409780db01f2388462c80990bde22b437883d30ee92c7608885610cfe036c58e4ea784260962752c4570cfd3a8e62c888c9d430444007800d0016036c07e8c0510b53a7e0e181149d3703e404c48ef90ea36bc007800d00162264444888110c2007c47788a51d3621c4341888510b211143388a73052207f42aa80c9019e034474f84dd09c610ec2488a7d0f3a011274fc86710c2007c5438b5f0f3e3a7653e804508b6123274dc899001e003400582031d1a216433a84471a6710fc44c820310ce218400f830319ca033c6994e8d96b62262477c7010d0e1c046d7800f001a002c4598889022221643428e9b1d1a0c6c088800b042608c433e8af10d9222b43ba85ef035e388404c862d11dd3a6e007800b001a1c0442c8881022201b40158029005a0e74719825304260c6457888ad07ae21f41bd8b4307ea21b40da8c929d330b546c24e978eee1dba74ac5f10abd3a4e088806b024607740d1831c9b5f003c006800b1b5e22fa748c8ad02223a3e1e08dfa97eb044418e80db01fa2fd26d7cdaf11512d760068b5c9d0f147c04c4e138996371e375869a9b5f3a1c6e388951b5e21b419281111c3a044474680fd1c4222342f785fb1c253a3618e81109d1703f42d0856e87ef04440158029073a0c6471183f69b8f22746e38e8791020cf443a4dc7864a003c006800b14ea216c6d7c34310e929d608880291b5e371c2d28a749cfb16946e34e6d8b82392628f869a9c7f1bcc31487749c670b0417c4e298da6216270ec3cd07823872712c7750e321dba6ecc34f01fa2bba6e6c0fd0b422b9a6b1c3d70ee934fe1ee83df013132c61658234980b070c7424bf5981222325aec2cd04692c2e109832291c71dfc4714a75910a00ac014888d0b56169c23081d7180a1582471c3cd0ed922862ba800f001a002c44688e30b1239f443648798fd608a222ec2b708b91e8e0f182fe8b0729d4114445d855e0fca088c11110e910de0e18bc30343193427f853082cf1c241fd4113836a2d72088c11310f222844408111115a0eac0d041138aea044c4468167112a044445685fb1142220443c83ab064e003c006800b10b21d8418886790ab90446005800f001a22fc005800f001a10dc450888102ce22544598879022622342c0832708ba068469f886710c2007c22c8111062a157c2b08cb11aae1e8c5fa80c90aa2160c2208dd905fd0446089888d0016003c006843710a622844408167112a22cc43c8581064e11740d0839d1a7e07fc088886d10ce2184035802b0052007c06d830f026237340da81dd033e3124323837114ba0de45858cfc834321e40b3811110da2284440832700d600ac014831301b606840984d3f90f2044443688a111020c9c0158029074e32246e783f901b634fa22ec879022622340b38895001e003400588b311422204193811110da222422e823906aa358c71283a704360c42712c8a1110221e41938113111a059c44a858119ca11640ff886710c2007c52e8d1f19fa2a1c10b8e47062a37343224d638b0200ac01485f9189238945dd4ce5870a339222ec87911422204193845d1142220443c8327022622340b38895001e003400588b3111211640ff8d6306260c440758e1f1c6638a2715c3d906dd38a62c0886710c2007c68f85f90aba297c231c46316fa08aa70fc38505fe37f614483f29ac7044c0b385a708fe22844408879064e223444a800f001a002c4598581111211640ff843710ce218400f839d196203ac1878dcd0aba216452f846914ba1e6c3e88829028e358c6fe876c9c0f0bfc0f4838504d137f636487969ac72254007800d001622cc2c0855d08ce11a42c08757001e00340058777003a19f436587b70b9a16dc6b185509b9b156c33f889c996322844408879064e044c4468167112a160422c81ff10ce218400f83150abe15842f88d570bf21f443da814b1042149c5fa8551084e29842364bf590ce007c31d8cfd070a2c2e5bd82fe8f471604433801f06021e8c2a94527819202d20d0c1b503ba068c0cf81a089170e1c0e083f4886f003c006800b117e22844408879064e0dec17f8113111a0e7c18881e303fe11640b388950aee219c430800f001a007c00588b307e60a246448d1f0bf215742348858822722844408879022621f41cf837b16b206d45fa4113801e0034005811110da2c2c2ba8167112a))) (q (ReplayFast.packedGroup 6 0x1fd62ba8325047211fc53a88f30b460d4448987f511fd23be05480a511de248c33f821304ae19ec0f988c90d9219cc352869d168923be49180a50156115c2558435015219d40f98257042619f436488ee8017002c6ed4bb1801637225c1c00b1a0d2dbe0058ca896bb002c659408f8016023a5a5c00b19012cde0058ca6811b002c046403d801600f2048c00b012100fe005803e966b002c651404180160102572c00b16692b5e0058c52877b002c1de4a9d80162cda549c00b15c92a2e0058ad694f3002c5494077801601da275c00b09d529b60058a6c94ef002c54e47f583fe15d4457809b10ca1a0c491892b15922d143458a7708ce30341d3839f14ba1fd442885cd1d2a154468e830f1142381c52f4a77959207fc457809b10ca19ec2b0867f0dae0c3c1128e1f1a8123be2ba8325123e08e423f890f168a1a2c3ab88af0136021c432808b11de1de43bd891b120e29d447985a306a2244c47f8ac908ce07fc606839d074e0e7c3ba80850f5e16bc3184a758136219448bc0cf0386221408d8d370f3e0122477c90f0112021c045876b0eda0e7447789130b3e18942d1891b19a637b447948ef8aea0c9448788af013621942ac8ac90226119c2d48351181a23fa456c1f9150d044e327857b169a02ac04480870116169447980cf1696172c477811319a6037c45648a988ae245c477891b0bb215ec5a688af0156029404d8865170615544858435084e12a4454857b169a245c47785590b52155448d85d70bb21d5c04d808700ca2194056830306020a3c1bc84f500c6206c5a2844b0d16386c47b87af06b60dec0af89070b860d4c5f748ef8156029c5d848ad819e2d34457809b10ca2efc2ea855511530c041bc87550d4a247c452c8670ce522867018552913b05e40af4899852e09f20c0c18103b5225619682fe911b13fc6e848898e82214a440c737112121d630583af0ec121c62fd864490cf111c21f8a76837b2b2423384bb0855044608881bd10c2219a436c5610a0a157a433ccef14ba08fc1468a8690c30874691867c868b038c2af81930229044e2af8113022906f63398111840207dc53c4099910a2d7a015c343019e00a42aa843f088e2d0c1818e43040a1e643d488370f2a176c06f85b5016900a60fe8302803f0f34007c34d06410036658831c801721d400f809911520c942ba8111005600a4007800d00160cf41a08343117a21c44368d4d1141026644c800f001a002c459801f1cd2165443681110aea15ec4618e0b06a221541018bd10131007e00f889c80d71ddc3b6402d834e042200fc00b001e0034088802d068a2174035888106a2216c44488991b5e08e4067888516860dec4298459037a230c2a9855502222264433801f088e111454387990f3e20dc024811b038622542ed8739115a186c1eb87790edd06f644c8daf00d62204006800b001e0444016834510ba0d4442d8889019e221411c886710c2007c5648555088e111421f830303fa22341c38e4516fe06f46e583fb01c61e441588a5c911b219c430801f16be2a1c53e879f01be3982442c385040a0c1a43ec4610f49197e54584a88873038c303855e85af0b5c100823e868b2264007800d0016215442e820300d622046d78bd5111219d474684e11a65026670d889880d722640168daf0222003c006800b07d20d3c1a688b310ba216c42a820317aa0d14461806b013222b21fbc105064501ae088806b0c4a2ff2035c899040619d42708899040619d4088886710c201ac00f800b17fa383465686c9119a19ec695887d1112109c53f43459132003c006800b005a044442e8daf069a21545ea8203069e15641a288ad07ee213c3a08e8087ef04441fb862b17f90fde08883cd001e0034005885502120c8c1098b5d0cfa08fc3b687050efe22921a2c899001e0034005802d022222cc42e834d10aa2f54101834f10b60fa404ccdaf001e0034005873b05fe0a4c73a88be805f10e411a402d805a02644568dfb001e0034005802d1166026445683f702220f0457788cd07220c6c0d38213005e31c420e8785003a2bc442c409982220f345fe865f035e0c72017c00b005a0d14088802f0b3e04245778dfa805f00b43c3800f0016003442d885d068a36bc088802f01320c7406d8889019e394474140998f0e0034005800f10ba04441e480990a6a39bc331402f82223a3c088802f0052002c18e831b0212159c30c84a90132195415f842087ef0d1401681111bf2197c73e83f68cbf04441e68bfd0ef60c6c3b682cd1d0d0fde44a802d022222b4748831d01b603f47514345805a04440158029001e00340058885116622241a2888d0cbe22542d383f710da04d406d8e2118b2385232fc02d0cbe29d444e465f911222644428445001e0034005855510b6033c43a4345910a2224007800d001604441a2831d01fa216c1fbc3f710e910e61668bf287ef36cc44c4345805a3874088406f8a460b4c397406d887219d2016c02d110a0fdc43a402d9102003c006800b11de00b470c885517ea22b41a2888d1d52003c006800b003a0b6c44c802f005201bc25584ad0a461c4467186a50d4e1b24448806d1a7e151c32f876c80db0444036800d012e144428687750d3e0f5c13e4345801e0034005801d05b600bc014806f182612ac25685230b3e168c67188950a8e216c36483450a22) (q (ReplayFast.packedGroup 6 0x2f24036884b0dba249c369892b0d920fa42b784570cfe084c35c879d01161a6c587868306b20c7a5e4c84b12461b74369892f00da03f46028bc91c41301603680fd0b46242c602890e9c43029c052809b0112021c432808b026204dc05f83511ab2221447b820317aa19d41838e1d89c20e1c67b4d6d85160b7a602c4450aaa111403680a7014a0224043808b017e04bc1a88d59172b2f1447b484b8056246c3ab88af013602240438865011635b41ce83a5075e0eb4481892f172a15642fd85810abe18cc39c873719a609842ae89270b8617040ae84cd10962dac0f0836f12460de46ac8a5f067a02bc1804b958056246c0368d6d073a24bc04480870116244c4878d590b1a0cf45ca802b1236036c07e8c0511e535b66b6892e9c3317343234d6d924601b4015891b0112021c045867b0ec2115c2f785fb122615cc2b480db01fa15d4479890f1ab2070c1a48e8498b315dc62c4d498d662d7a036c92311fe01b447b832f17470eac557406d80da24ba237c25d04b607ac107406d91fe01b4495846f0d920ccc49186dd124e021c044808b11fe1ce466983ab0eae0fa41f286b90d361a742668b6b0e760c4c48180db04f6212c6ac80bd18aa0dc25b5c08700ca2dac00b827b02bd2dae04480671096057413e4b0f886211e23cec0ab01521ae4397446f925e23fc1d580890eae021c1f483e501161d8439b873b0e7217bc493890319a609842e085c3099a0574425827b06de35641bc8923112a07cc5b581f080db1c0411c88ff075600ac48d83e90eae22bc04d892f0f160ccc57d806d0b36070c23783f507f20de416a87b50fda1e7436987051c6208ac582c1e30ce51e7647f83ab01121d5c04383e907ca022c3b087370e761ce42f789271206334c130875506de1a5c2e0406d925e0ccc1d5890f125e00ac48d806d122617ec70e406d91e608e42ac806d1216168c5d183130ec2036c582446f875618040dd8b0e80db00ac48d858d15f6026c432852d088a124424480450f3a1e7c40e806d08de1b4c3858d051a461acc2ec8a8680db1114015891b0b1a026c432806d168215441488cfc982f065c2af444188821542608c0a7014a019409c8137016e03625fcc8af013621945f7c2d517dd2f36352869a907f07bc1bb460f8f3620fc3074b51819e0c1a302c0e30c16157a284c5091a91180e27f85090e1500ae48f802b0f0624bc3bc80a70c0602ac70c85ef0cca2d4448985a111e6167c485890f179a18141bc8e5311f52f363528b4096a3243c01580a70c0602ac49787790f0638642f786650aea021c044808b126624ac304860b0f0e241c31b8b510c0a0de46ac833d179a04343ae8d6c979b00ac497808b0112021c3bc8b510c0a35641bc8e5311e52d463a2802a822713342e0402b822624cc05580a70c0619a40448087011600ac60b464f8092046a015c92f16a21a9432785750c6e22bc04d8089010e2194045890f123e35645a086710ce6242c45085a5005623ca089c113125d2f2e16d83fa96a324bc5e581138156029c30186690bde193c2ba8089010e022c5e6890f1ab2044c5a84bcb8c061d541bc80ab014e19a40448087011630443088913121e356432780ab014e180c33485ef0aea394c47985a516a32d4448546058c06247c044808701162fe466986050bde1d543c18e188c0b180c49980ab014e199433485750f0638643028bcb12252fe630189330112022c5fc87550ca21e0c5a285c30b82133439d890302ba212c13d86fd0d3935b6457809b07e60fd472282d51ad938664998e19123d2fe605580a717f21992301c5e10c052fe63088bf9122538663c389071256386447f83ab1c39386670c8e211226243c5dd80db073a1d6c5cac32304262e52710c92b1c3b2e8c3b04e199c3215d45e5c5a10b3e23cc485890f088a2f2c2aa4e1984c202ac0538089010e022c3328bf9182f244c3088dae97930ccc5e48349182d38560b3864a9c1b089c0614e0b89c61542703c0bb0b85380e14683f284970c8c125831c97e72fcc3b64dfb82ba0dd26fcc1691b4614c26f4c8310a61376e2c28b4e9b6717bc2f88db29ba305742e34bcd9226186c5e64dc9876e1b6c3b04d33827204dc05b810a97f3248c130891f1a66246c2fd891f1a66246c2c08bf89a6734cc3274bf98eae1564043808b123618cc04480870116243c2ae8bf9086a2cfc2a885cd1b6717046694daf8e72334a6a6c4af1bd212c269fc47d08621a6a699c787120e02ac05380a504c21e0c332892b0bde1b4c5788af50ec2115c2308bf90756242c21a84af0cea078c45780ab014e026c13087830cca24ac34385ef0da62bc457a82390ec221d423483ad010a1fbc114424185e61cb20fbc39914d9039618a80eb01ca0c440cb867d08c21eb452f87bf03ee1e741204d238b222eba006c00d063d346613d86a095371a4c1528a9b15ad341e0ba816099df0f443b74cb3879e1db2658c8ff0026004400a88b8995b1e1417987349953009c0128676994f15dc6294ca391e6004c00a801110b53206193831098e714ac2eb887098a707042ec864698271b2c4c34bf5955e280a5f9c379073a02a40528bf286cf0e7405480a500ce019435286a70eaa249c1bc88fb169a0d9c1cd8bf385fe0ff41e681f3040623fc47b8c7306210d9e1b483670b861da434e4bef85b22a225e8c4270ab9) (ReplayFast.packedGroup 6 0x2296015891b0b1a22bc04d8865019229bc452855094df153c338492788b200ac48d858d00da026c43288850aa6175c2e6836789ea1eba08ec06d1266022c04480871ab22d341308367023a249a454c22f063504760368933017e022c04480871ab2030c479802b1236243c608858d0b460474489831f0aa6084c2e68923115219fa493c0bf011602240438d5901520294032830303e6094c11b8819802e03621b3c08b0112021c6ac802b1236098406188f3014e0294649813901b615d42d1891310da157c74a85ef0bfa334c1b38e0702150d9e0368933169a00ac48d80cd125609845a3876b0ede241c364839d06ce3414386848b17f1133e497802b1236165c066892b0a5a030c04d8089010e2194045890f1ab211142488b410d6629cc10180450f3e33f42a840cd924600ac48d80cd1032242c0368933176e098405580a9014a0224043808b00d22d146ac892708ae29bc239867b08a61b2425887310d061a9426749278156029425784a90d0610d45ca481980da24cc5db8261018623cc015891b115e02ac054809b0112021c432808b168a243c6ac8c11168229cc1018b4d040a07f435288f70eaa1cc41a9835106f21b245d5890711fe19f422f845d1a8206ec1d483f485630fd41fd82b105bd193e374877f078e1db2061c261121e030c495806d126624bc6038bb701560294327890b103219c45a2843509621a0c47b8bd511f520660368933176e249c3bb8089010e022c3528b490eaa1a0c1bc88f71ab2080c5a8464f921e030c495806d12661ddc4978c070112021c0458b410d4a1d541bc8b431ab1133e5ea88f6848708a433f40c3925e01b449980c30692302c48340c38112021c045890f099e1b246ac80c30d4a090a061c9230056246c33e8b410e161c3429282af0185090e015891b1246166c06786c90cf6115c33e821300da24cc130809b10ca1acc69b879f0fd6394c1bc87550eca1d8c3bd89070386045408d80db0c9e154c2b983230a5a1c2431c891311fe090c024464f8056246c2cd80cf1246070c08a80290cf619f438782af19c6192c53a82290a0a116c5a944cf91f6243c015891b0b36033c5c3802b1236166c48780cf099e01b4499810d015602940448087011611fc3278bd50ce229d421a890709521dec2d4876b0c4a334c2e685528c9f11fc487802b1236166c036893304c21c0405580a50d4a1a9c493869b167e12ac343823914ea241c3bd8bf30ea9133e487802b1236248c2cd806d126609840448087011601a422b867f0cf60ae436a86cb124e29bc587847f08e6356406186a50d3a1a6c26786251031030e015891b0b36033c01488af013621945ea8673040a34dc061879f0372193a587c08b12162c3c5abcbcd168129be22b802b12360224043808b122611f42ae84311b65212e3bd83e090332dac2e1479d96fa08a23afc3cd167910de353870c80db24bc0458089010e3564036875f11ed01b639d89030472022c04480871ab224bc21b88f3068601b448380a9014e0e443ce88ff1032212c20f8785125629bc067890e94df29bc4874b558a4a1b643854a6f811602240438d59125e10dc4798343060608140148e7f0056246c2cd806d115e026c4328d370ffa29bc06182dd0a4a1b643874a6f9b921b6c644870d0e1e18e4716484b811602240438d59125e0d0c73f82610056246c0368907115e02a4052809b10ca0e7420283110eaa084c352890f17b607cc10281fd1682095c48586831256248c57d8e0c9033022c04480871ab20e443ce88ff0152029c0528419073a0c44109825303e62f6c487479d8152029c1a683c1083110de03689070152029c39d890307221e7447b8353086e2d523cec08b0112021c6ac892f0ebf1cec481806d120e0e445ab890f013621941018bd505fe0c0c33a829301a2121e2708e72886f24bc0458089010e3564196806d120e02a405380a5086e07cc10188f704a6084c1888315073a036c20c8c55025d10de05480a7014a22541818379017e10645e7812e85af2064401423d82120032036c02b123624bc03680cd8b1a243a036c02b123601b448985fb125e248c42586e30dca1b4c49586c90dba249c3ce80cd05ae192c323809b10ca15745a78679121614c43418831121e23dc11e8cfc85af00ac48d88af013621940e081bb0f7e2d7c2ae867908c2242c34188f7047b0d1c16b40cd8056246c662890e80db00ac48d8bc911e6070c21b867100da137c67f406d8056246c4978923179223cc1a481c3086e19cc5bd884b0dca1b8c36988af0136219403686010ebe02143df83f907ea200c5af82df02de08f2036c02b123624bc4918bc911e60d240e184370ce62dec036884b0dc61b4c04d88650c96033454388310a6211fc2d640cd924600ac48d892f086e19c45e488f30692212c37286e30da622bc04d80cd14de070c3258d8f090d033601580cd123510de015891b125e248c5e488f303860d2442586d30dca1b8c36e88af0136301471086b5086e21043df80cd8c02314c487406d8056246c4978923179223cc0e1834910961b4c37286e30dba01b406d8115019a30146d18e21851a0a4c1fd4da38056246c457809b0d6a10dc4208d8f0c021efa602c4e309ba193221bc09b10ca33da066c3490056246c0e1809b10ca19cc3388b7b121e11142a780cd088e368c21b406d9246))))) (q (q (q (ReplayFast.packedGroup 6 0x21cc45d8987168e04f208fc02b012e02546b78cf106120f84554897b1ba61dac3bc898119ca1d1c3a4874513061a6c34e8a6b168a2cfc25f84c906da09cc13d897f00ee21742e685510aa6111405f8979031202f40ef811f024612a2678cdd30ed61d1c4b983d712ea1cfc4c38a6b19e1374e6b789771552262427d8983130a25ec47c887311761b243798987027a25cc1eb8c349b6715d42bd856912f904f63538a951522111c222843f0ce61c343cb867b05120b5410387df0fca20743df8a7d09ea11ac076813d1b47031c05a4d6f8ef60f1c3b589750de6357639f89869a6b0f7c1ee8d5899ff1dac3a387450d3a0b1c6ac81a907b6170c4ba8cf18e8225fa294c21f044a081a221c52908861222676cb5f1c761efa672c981131615d42cd88df0b2e15b449b856912f203ec23a8d5899b7012c2d44cc78dde1daa652c6830e6931be02584a897db2fb419142e585ca1cc262ac3d1079e3562609c2f1084530461c88bc8981f06c43344c0b80561cb439582f10a7e2b945458754980f14346ae40f381e602325fdc1af03620c725fcc29505e92fce1188b3c979f146c0554bcd8b8225fa54dc02b02ba05540ad84cb098a13346ac807710ba09dc54d869d059e32ac151836e97832f044c64a9b80561334262815502ba01dc54d808e97931cec4ba4bc199b6261a5dbc6131ab12eb627484d0975715dc5d64b95864e2e325c3c9b5040625625c1c1ad07c12e062e485c102f6057a5bec0bb02bd242e015876f12161daa5b5c9e116a711142c58c0e96a3033c49d4b4d805600445d84b498eea0b1c3514b479312304c4c2449b81ee036409c4495892a126c27c4b458a1a13942a349278aee249a5a1c23106352c06067833b1d3d2bae0ee81df02fa2b5e025813494df00ac13c8ad694bf0f7449549338c5a24be379876a92571bd43b6492788c211146074923859e1bea48fc62d123711d42b4491388ce3032487c4ad095e13b4229490b835a29c2483c04b04b9240e025825a91ff0b3405348fb820a15b2053c02b014d23de015862f196e004c0088cb1007e00f419146f98d5e37c237bc6f7012e1be2479ccd7198d219e012886691df00e452f48bd813e35ba21cc57d087122be19c8ce4914b162c67648998a3e3292446c0a31119219601c8dd28feb0d3471c41ed83da22621aac0bb1ba90986256850f0961030e01580130022005442c40c18056004c0088015117900b605d802c815700ac57540a780262e0a015c02b123d02962fc855c81370c9c17f408b81820c0a044c3d70635021e2bf8b4e80db00640af4069819e0cac1804067891218e45a74065851e0a2c11f402b80da24cc03480c311e6026c05288ff0e8a30445a2806501fa00ac48940658112019c18e831f0eca0f5c053402b80d201b4499892f0136030c4798c11168a00ac48d890f0b1a1d2405288ff04c2022404380650116036c07a8e951776334c2f785c30b82057c2668b6b1bc102a62c08e94814f34d434e40a591f601b449980690ef6241c3bb892b014a23dc16d892f0666080c5c0823e814b23ec036893300d21dec48380a9042602ac49783330136030c47980a7014a0c5406d8137025e2d1405f868b124e243a054c0ab1206026c49780a9014a0224043808b04a607cc1aa839d1ab22324637889486ab0294054809b04a607cc036893300d21dec483892f0666030c47980a70626036c09780bf060623ea055c06d126601a43bd8907125e0ccc04d80a9014a2fec188821304a607cc5b088fa813701b449980690ef6241c06188f30056246c05380a50112021c04583250136240c05588ff073e0c4c06d835511ee35641bd8b590602070405f8131121e1fd4537890a86ab08e41aa40ab818623cc044808701160d446ac88d711ed026e192892f00da24cc034877b120e1ddc49580c311e600ac48d88af013602240438865011602ac47f835107ae356447b820305b608fc109832301b603f44898581121e2eec70d85610bfa032449188610432297a055c0ab11f50e2e738838a81570c241ad8325125e01b449980690ef6241c3bb892b015602941aa8239121e11644778a6f1216248c58088a50ce2249c21a86cb161f2a0c2544b0180da24cc034877b120e24bc22c87771256030c47988af014e029404d88650d4e1ac435989270f522d7c05f80c90262036c18a8de5044a1b543ca8a7588ca19ea537c92f0056246c2c6806900da24cc3bb892b0186026c43284450a5a12445a08cf1008923be036893300d21dec483892f064a1164015891b0b1a0c241aa82390eee24ac061809b10ca2d143458927114a1ac43598a870f3e01143fa8b0112151fd6036893300d21dec483892f0056246c3fa88ee899f09ec34e411d81b62b42066c0fd063d01a64978089010e022c13084cf1216356408e88f70406243c03480cd11fe22541bc8b750ea9033606188f300da24cc1a78b4680d3022c04480871ab20334495806d12662d3410180c311e6241c03482db11ae23fc11f890304260f5c191876f01b603f42f78bc0823b030c479811d06a60d4447f890f00d301b4499808b0112021c6ac8b4d0056246c066892b120e0984457809b00ce0194432858d08b201a43aa837907362254180835b040a032445288670d4e1ac45af85510b9a1ee2034c45900ce01a435286c70d162294180837b124d) (q (ReplayFast.packedGroup 6 0x1bea52ac54114a93c3e2f885810ab93c36316862f196104060808572904707040e18822901f1e7c02243bf901e0efa675c34719d53c2e59f84aa9e1318bc31680a69e0f03d41ac4f0583560ddc065829904fd3c0e0ad80c29e0303f477fc34f06413bf6378806a9df708c41914ef987ba0f7c00a4ef784620c8277ac61f1c953bce2e68a1081ff0f7c07f83229de303e41904eef899a1a6a776c5950b2224fa1fbc3df07ed01461a8805102613bae08283cb06453ba641087a89dcf0f041b84ee595161d52771c2c10e613b86008801511613b7e28f81b1059e004a76ec7e30f513b6e2668e6e9db305fc0ec42f9802a004400988c2853b096c12c829d05f13b5e37987749dab0a7417b4ed3996e15ca5bec61716f93b462bd85608e3f1c9c38f82a89d9f170c2e081551d9b131403b4a638726298a765c779172d0cde19b893d066624e219bc349066e2642764c94d0692273a6f1c66d1bc6198a763c73f0e7a26c25d5c5cd17552fd64cb8bf512c13b1613b80129d8710043b486689d8306d41fa4ebf8e4a199a1c7c6fb0ee90e361c7838d00ed3af61ca839300ed3aee39e8a049d73281c3658a029c070f0418d4dfd8526380a197c28f1bf9085e19782171c612b1656289869d6f1bac376801083ef1a6c35082c90dd63552015c02b03ed2ce60158b38801700ac0054bb180562ec25b7c02b16dd2d760158b5c966f00ac59b40138056004a008c02b002100560158014996f00ac65b4ae580562b921dec02b07792a760158a9c952700ac5494a8b80562a2a53cc02b14f10136015804c94e300ac5384077805601da275c02b09d529b60158a6c94ef00ac53b4eb580560dbc1b8827302aa01da759c02b0ef60f1c3b6875506de0dc43b782c90a3e032c2dd801102c13ac617f83030cea05bc27087a89d5f08143398ead85260bfa3ebc3510fad30262c28c089d570a8c1074ea986a233a2751c33b1b95354e01580151aa5309601586290c563092750c8af150d3a7e3b688ff06452e0e30d8b970ed60b3c1f08b83034615c424c866a9d3700ac30d8b970ed60f6c53885689d2700ac536869c9d2315a42b985a3020d3a3e015807714f213042e04e8d80560e541c9836900ee29e426285c49aab00ac00a8d549d0f1464742c5c915a21704741c17b1535032e0d880ca9d03006400b845300ea083a73ec3ab0ec139d650b8e718e72290a737c6a10d360b2413e4d5f85b2357a734c02b0026004400a88529cc32b2471dc39f1c730ccc6064dc7858e09f26b7c5e30b852f3600d84c904fd2df601584c500ee178c0a785c2827f2a1c3c880c7027e02d2598c1030645151633386690b3e151254dc1a716f9244e54d8913023e263439c897f0996374a489ca9b023e26344898b310a3a38e2598c913023e2634598897d1b8e26245e686c90d9a1a6c4c34bcd9ade25fc08f898d073a1d845e685fb0bc226026e3c9131536047c4c687371b8e261a598cd6f12fe244c54d8095023e26343118b310b920db43508dd29c731a6c6e94913823e2634489802b0e9e047c4c685c70e761cdc4ba898702aa29b25e6c11f131a0e743b087390bde2f32562c73713192a6e4c58a9b12f225ec4c18d231c761a9471c897b023e26342e585cd158a25fa71cce391c7725ec54d89791682260a71ccd6f12fe260408f898d0d4a1784562ce211ab20b3c1638ac49c4306c47104d6f823e307e39c898c976f164460f4ac58d3a374a54dcd6f12fa2b1454d8981023e263439c897f059e35645db81a90bc2170a562cd6f12fa2a6c4c0811f131a1ce44bf85e1158a1cdc4c3869d058e35645db8e218352170a706c7830e552b1608f898d1ba600ac3a8811f131a35bc4be873912fe2a6c4c085e114da1cec4ba8ac51c0f05541ba4a9b823e26341ce873912fe17ec3b0873b0e6e1b244ba89871baa2b1434e86a30ea22a6c1ba4ac5858e0db45628d589bab00ac3a78a791b2f09cc34e4d6f9baa167c4c08d970b4635bc49b4d978056047c4c6839d10e622ec15582cf058e261439b89870d3a1a944c186730d7229b44c481630da61d84386870b0c020a246c24d6f9baa167c6ac81b1035a15cc5978457093a26145d4898b1ade260408f898d073a1cdc4c38af513121ae4395872f0f0a0b4c6cb89769bab381c6ac81b11ba9381e08f898d059e0b1c4c28737130e1a7408f898d073a1cdc4c386b913121b4c57a876108ae17bc2b44dd5835a15b26e9c737130d36ce30c891a92071a0c4814d6f86920cdc4bb83cb12e533fe19b8972976f06c45db49138e7225fa09ec73d130d047e08f813d0c5225fc489897307ae3392489c11f027a18b44be862912fe262c30f88df09f617bc1ce891314920f1c672c74112e9244e4c288f910e622ec489855c827b047c0d88d59058e1da409e89870d3a1a9469a897307b225d44c58c5514920e7447c8873117625ec4c189850ce21d0421f897f0c4a18544be88df03bf2b24606413d823e06c46ac83d91869047e4c5897b1306047c69a897318aa25dc5248ce503be261c3b587790eee26044c4813d168e1a9c678c5250e15339608f8d3512e6262c5248cff03bf262c4c2811f1a6a25cc4bd839d11f221cc45d86c9059e19ec6ac8457035a36cc2b9897d1592244a08fc98312f613ec5548d6f12ee374c3b5874519e204f434d8515023d04f64c4898511f2) (ReplayFast.packedGroup 6 0x27c44fb8fe1952227d27efcf351f763d9451d8a91147d3f761ec862900291c764ce832d130508f67ec842f113201b453c823d062f09cc350423d913201b453c83930bce178427984550d06128c2508f811fb210b4217801b086a3f0411e83c31f7e005428f820d0b920db438e423d87263f7c7f08fdd07ca006c00c83d503ba036418b835904793f8616382c1055207cc38f86751e791c7e33a8a2e8e3b1c7c1548ee30e3a148400a4fdf87b20f6c00a86290dde14827e0c1b11f813f7679983e5035a06c42b84f3387aa15a431180131e653f6e31285689fb32ccc0364fd79ed609cc34e86a109961bf27eac1ad16993f4e7b288be9fa316e434d851f0df9215642c88b310aa22e47e7c335155d084600c84cd0421178e2f180769f8b02547e24f5f9ebe26227e6c2150aa226b27e5c1f1011d3f2668589ac9f8f16542bd89429f7b147c00a48999f7a01b47e385b91f6606c4599801b113200527e3c06d167e2ccc00c82109dc70b3c7714fc5812e0f9a7e1c57115361722108c2110b913f0604a81a90f6617227dec06d086a2cfc5998019042217247de8f869f7f0bc47c54fbd8362178453c85cb0c4a18a400a82c705821d4c15481f3148a19d47ddc55113e13d962bd8550842305ec0d4815e80db08440368b3f0d420db42e34be397c60042108c06d04223d927dcc73b1dc13ede7da873b060225d27dac30113193d9659f8f651f663ed444c85c09f6b2cfc46d4fb3859e1a6a7bccac31ef217027d8c0110a2e37427d7cee11f5b1cec7344fab937a3ea639d8a429f4f16142bd89d69a8b35144c64fa5936e1b4c4dd4b158e7626ba435cb1510d53e8e4d78c8312753e864e289c1139a32544e8431782620c5c09c4f9b842a26fa7ccc737139d3e4604b83e09ef31ecc2178090970f2e1c4ba4f77934e0cb44c64f338c4600540088b34969702ec0844727937226d454889ba893f127c276854280db01b459f85c11ee61d9c7bb8f65042210d43938f391ef20f047c887870816244c2e3815d190e2d2c00a86230216291479981330942169a5a5c4511696128459a4f798b823dcc3b38f650f16184c7bc8f708e4f01b459f85c11ee61d9c2f78f771eca08443c287270f063e6421280150b8e188c1b6836902aa244c7cd844d0d0601dc10682a89f371c041ce843508aa134c7ce8f9a9f3f279c5a78a089f3b1e4c39b89e31462021c5024f9b948a22ac4ea8a43141628dc4f4833d1a96158a7cccb3f08a212842e3815d1f2f2cd45a54f739ee61d527bfc01100393de600a801111013dde0368b3f1eca08441ce8435012e0f0c1ec83d30b8e17040ae83690bde023c2128755190e244c52788931ee21e2c7bb8f390d0a194432b810b09461cdc0988a05134238244a648938bde3dfc21a87010f0618cc7c680db112615bc2ba84a108aa134c6a5cd4b1f263de43b0873719ba27d44e78671040a3e5622c8cf69f2700d451789fb147a28944ea86750df2314c0fe8b5f14fa02bc2aa4a4f949e269419389d2949f29245274f8d9f1a1cdc18989a09f1b0c4c4d3406d80da3e347c34f91880a0ff43aa4f8f8f0a3e2c1ff87549f1b2cfc7b28a6911b7171c00a801111b6114a7c5c7850e6101b659f85c70b8201b47c34f8982f22a6a7c3cd8d1ec31cec39b89b89b1b36344df406d81260f3c3b38755188a05e40368452817302e47b04f8593c616444fa4f8388a2115400c88da9f03127c27684549eff124c21684509efb0b6c4e54f5184ea07c2798c3d907b6004a108cf511e62006c21a8453167e114403a85c10362004c1ec8275015617bc68c839d03e207cc10886831ef23dc27bdce0912a13de633a8cdd0ec13dde30885c70f163dd61b487549ee70da42e34f71945e28f45488a409edf1cdc51c4f6d937a26b4729893a9ed70b3c163869c9ea3006c2298b3f00e63d427b4c7890e613c8e79189fa9ecf3d345214f519ea23d960d881a90b893d4600b8f509ec70f7c1ee80129ec305dc0af4a4d949a279c504857f14453d7e4c2897d130e32544bc4f5d984e26ba7adc9bd1eb31cfc51d417d826a04dc0be80d89eaf28744db89cd130a34a44a54f558d962a527a9c9f713122d944a74f319e62025459f80170036114c0398f5182be171a7a7c6290b893d26101896a9e633cc400d8435167e11443418f489e9b1cdc51d4f479e8e26327a4cd190b8217bc314839d12263d1c7a48f3d0ec21b747a5cbc512d53d264b48bc5144d3d1e4b88bc5145d3d1650e85fb14053d0e5208a070bf628827a0c73714613cfe519846113c93cf639b8a289e7728242fd8a229e633cc400d843508a62cfc22880730942128c68c80170b82171c311861306d2291479c875501b2244c3c5840b080a04e4799cb651e653ce652389fa9e6f36c44af4f359402281c5488a049e67253439b89529e63006c31485c1097a114a797c989130e2a444c14f2d872a01da795c325065a0c7c6584f2994c20c42793c0771e4b131459b410b834e02ec0854f238b1a15ec512861114153c861d883b314b93c7e10e86e10cf93c7630e86191dc3004c7704dc38f12370a78dc4ed09e619b278cc2e71e2f0f242104f158eaa27a45178a250b162eca55cca79072e179c2f088cd0782056c20d841f069e076a072c21f0cfa141c072831506221eb4235819715713c4e22684ab09ca10ca788c093012a))) (q (ReplayFast.packedGroup 6 0x1b421a8f4b09a61134344889306f20e447bc80151ef618cc7b38d4b1df63aa406d85991ea641726a5c5ef1496352c49888ab11da28f44fd8a2f131a2754512871f1e46314c37c81fd0f5236ec1804d4b94961cdc4c3889f139e3e144d083ab1a963e327bdc5ef0c223d9c680873713d228dc6ed8a0a9ef317bc3118613148a3de47cf8a349ef33e744f48a3700ce2892449c22d1e9611342698075085e1c9c2e3813b1ae2006c036875506de09fc04b8f670f0618cc3c286891126092c75480db0b323d4c4fd898d13aa289458089529ea71cdc7a8c98713ea273c50f8b011299224e3c187850bde109421a8a4b11261cdc49888ab11da27ec517898d13aa289438f8f231f26314c37c81fd0f52149c3ca48938f0a261c51e89cf13420eac4494f4b845a10bc393826f886a1154341826e9c2326941d589d29c1316444ee4d0193c628c45028f85169d216e135905305511ece288851f0e611c9e6b88e6d20160052249c6a7208d08b6116872710b61ecc11690551cda124c825869b0ec61d52249c06d0e4e124c82a47b38f661c9c116885b88a2139c75e47b3845a1d5422984e715c1124e2df837088a3171c1b586a0845b08b47f687b3086a09be7a3873714523d2c4c3422d8d0e1ecc393845100da10d413785ef1a0235c4116875506de32444648f510c46184c5228f710f162cf48068251847a3cd43b0855f0e6e0c3c33e8a30845b1c9c03684510f6609bc68085c702aa005c3428d7101b20e441b583790bde124c25184a10dee1a1c21a825103ba382442d86230ade004c1aa822d14ce093c7a8485b948a216a704c22f0636093c0f84251802e03642f786130c22004c7f8822d02160b44128817d0afa076442d426fa0b609bc1c9836e8f67382439387b302b611440368e110c523bf40094e1180da3fba704c7270f6605540ad8451002e01b421a86870d0a128425184931fb63fbc2f786290c2a004c13a836f06f2396c0ee80d9148a3fc442dc10b1e5e04c47bd8f531fc2394c4a68a91129111463938f791a0237444488e110e4e01b47bc8d011ba2417c2e38155012200ec01e8d710bde189430a88c30eee1d5474f839108a222fc06c88b91c120774250885aa0bf3de46808dd11122215c21a8a91003941764c689fb1ca6254a82dc5c10b86139c0aa8076a0b326841d589cea0af00f401f8325065a0c8445c50558b82139c2294e118e6e22c242ec85d1c22215a829c24705a141464e683ab133d216e098885aa09f09ec1bb4cab80263d4465582bf0e613d467a88012a09b1cdc4e789a107560fd2825c69b20161bf2824c6d31529411e79f8a06a08b255454a897297c3402c7368be0a087289c4b489cd11ae2612820c9cd073e267a81fc73f13e940f64e18f651389019e4fd858d14163d942308066a07718442e050398e7626ca49fc19714b9161e49f85870b12276281bc0bb0079349e69389bea06b0eac4d450339e76290a818c73b135940be0c480769cdb132c736502d9d8a3f2a724c4cb1c9140ae4d985fb135d40a64c6833d13a9409e42c86d30039409631c870e9f1318442e18f890ae13fe604a8ff90c4e170a811d0210c2e3fe42e150218996184c2e04fcb8d3a23fc7e586fca03f26ec80ec73f14711ece2e185c70c521eca80dca051772253280cc73f135d405e4d98fc78e7e287a5e5c96514422f2c4e4428d8e1e0a34385457d9f8e28244fc857d12a13f1e7e389eb0b122502802c01102a64012750cea114b910360bc840ca02b27cc4f589ef010e275a13ec07102a6023c13e501399ae2462807c41b083e0d4c6384f6d9eda25d276ecedd040d3fee4e8839f1345236e46d89949f7b15540b885509efb3df44b3472796661c9c04a8d710f6613142294fa39d023dee50489f91ef62692740ce810e76282c4d38c8312a53a067d1898e8e4f3a0439340b7816e00f2740cb33167e3fec2e048db873e270a393cb331f7a1c9c30a8f868e4f2ccc7de88db00da1a1434384a10946114c59f80730b8e02e47c38a9b02be10d4314862511323a0452290130ef60b9c3b682cd04a60d4c393900f1e5d404e52281dd20233cbc0988727201f3d4c8078fe19fc227c2807cb650e7e2532806c7371341402e34d82c90d41402619683431271401e39d89b4a00b3fdc03b50039ffe1b4c800c73b13753ffe39d89b69ffb09f434e4ffb9666114c59f807300ea171c64e80171cdd3fe604986fd1fb13fde37a8ff584da1a727f9c15901193fc65d88b4b84620c6c191835116953fbe3ba85c10a321eca7f6c68308a1236e59988db08a62cfc03985c10b8e35c434d8eb719393fae4d483ab131d3fa6374806a9fcf1cec4de4fe59d8a1a727efc2710d413f660a781591fb201da783c32306363c1c01e40b98b8202e42e34fd99a2a023246dc8db1f0d02e60d580b89f83119c2ae4fbd967e170249fc9430b0a24fa5d8c0111762029c1914f33944625442c789f894af26d45c3867491b701b45998e251dfa2cfc315862911b52266008815e847b08f436986cd146108f651986dd147101b644c8fd900da10bc3508f6b14ae0db42e481b11f7901b603684f308aa12847c0823d1fb210b421788990b9610d47e085e11fce1bdc7998fe51fbe0f0c00a86230a413f7e53c839307ca0b1c2b485bb06e93cce1e98f33148a3f7c79c4fe79fb63f965228fe39fbe) (q (ReplayFast.packedGroup 6 0x150483d87550c2e184c54590910dda3adc6a5801310ad210635c806d212e3c1c420895f12ca163439d8cc512b22554437895b15163ad47098c7f078a22de0088d5490df163447a88b710de1ae4345870118a60cf475784f5108a1ad4338867310ce02b40648d1d0602172c1bc8eb51c2631fc7108d5490833c1c35c806d212e1a2c23f87010e7621044868887135a25ec4498df90682270c5458eb5073a0f0455789949bf32f541a382ff115e387433a48419bbe1ae434587010b1a2b4c6628f03108237e42e588430c8a424e371908d89fa19ea6fcc701212a2b4c65f89771d5e080c4308bd49087172c53c85530c8e19141418df890834234841858d198a2b4c39d868b068e21046298843073a424a84bc6b9098a14f42f284f8a12b1e14772509392ea3cb675a8a631e593c1e35c85e10f06150483d87550d76185c3098a8b21221b243768eb711fe1d8433e8d4b002635541ce821f1e0e22e2848c7310d3a0af414f82f4971703945c5508197aa3abc4304f03a02624342c6891890871cec3b088c70dc641ca100cf950d1217bc84082011ffe1ae483e82730726384c63f8f0306e908062f782011086422e39d895890871ae483e8273072637ec7098c7f06ea056c6aa4201a11a420c2f7907b0d161c04100890d13de17fc3008a5d108608544bd8893135a2f5433a907d09c20a0c35a50758386166c602864d09b219c2100cd25211a420c2f7907b08fe41d414182010cea10fc84885fb0bfe18043da882108d6422a848c21520fa26ca83ac5ef20f611fc83a8ddf8e76377a842ca6314f11aee35d806d2109423e298864ca0eb42348418ad30bf617fc300907120ea1ed2846c21d0dca19f2845c7590cf542262718670a10f09cc03b50858d7613142ef84f8a10700e401b867e9a4b23e41a08d24a10317bc7ca868920f641fc10a89b4a0ff1ae483e8273072629ec6fd885718ea384c2cc83750352004a83eca791d9d41ee35c85e10f0615043aa8f810cc605fc2d285c30b82067c2628a8b03b141e626284f8a0ef052c2935075904208625efc43517be01b2839ca870716344452e48c79bfa231a838c6011a810866003821908d619fa837c595022941b667e906b8382193252ac78903ae29527cac7010e6e2494470889f145228c44c3896b17aa080c352867509c227d442089cf0f0a21841418cfb14f226e46ddc3910ea921861a086b5108a13d406883029083080c1a0867517aa13844308dbb0dc621041d78dfd1f2921061a087bf10823abc35a4dbb84060d0433a843f17aa34ac4578eb11b760c0a834c0d1070e0c1a833c5a520cb067c831c17503b141862a0859f0cc5417e0318bd110361122776c967152a26722ceceed128216744eb505d935616444d6505b9c4202aa82ac73712d6268454a8a308ad718442cf856aa0a703d401e4e499c9212762b9849d0ad939260818105007a40b42658e491701411e4bc832d132540464bd832d13293fbe0a985c286970d041a589369fdb0e347734fe18d2e0dd2708ce1114853f4e7d88ac29aa732c40618d531f9e35527e6c629198d3f0e1b885bb1c493e8e37787309f431cdc5024f9f86ee0b440ad80129f3b3dac0d88f7a9f271334219869b0a3a412a7c6cd1904f607c4265869d059a1bf27c1c473086513062e185c102aa130403b4f818cd212943334f7b8022354a77fc013002a004417c858510bd38262f18ece9beb11e42b44c7f9ed631fa2f1c5df0bc516667b5859890b72da42b945998dda29ba290c015169a37d2279c3c11dfd09461e1825088ab07d410c81e8889f131c00a42b58b321634704426f802a056c2e4422d9e7a28ba036c22d056a01b45328b3f045a13cc22982b50b9217842f3801908aa128422785cb086a09bc7e1815f148a0254290904b1fc5148659f822d09e60ad42f3826f0bc2113c22a84a11f8629142e584350d063f32137cb3f045a13cc22982b50b9229e47c0844f00da0e4c18b815b04de1a1c37b8521002a0b8442d426f967e08b42798a79062e09ba64fcc9f1a4d3de64f7852d13ad127e24f8a049ea7354c0098fd305f13d2e32e841e8947257c10f8994893f28ec7b289f4841b0e341398c75041a0bc41c682a886e70e341b942b589460ad4312806d045a16ec53c849f1e950ad611685e1148a0ad425185cb086a3f8a54ccc9513e5127e75f8f8705cb0e4c54c42b585ca08b453c84a30b7601b415a42e5845a178453c8f4b0c5218ac3bb849f002a1bc417242b5856a3e1a251cf4b0036006411685b90bde13cc0368a7b1c92402c75f80150c5606bc0d28f53209639bc038845501b212842518683026208d41918fa29ea709cc53c4f4b966608b275fc6230c4e00526a5c6130c2e005264ecfa1139d10be1b782bd08350946175841e845b08b421782510b811d8e75f866484a308b4217801900da10d412885c71ae21c9c05c8c9d113a05d43aa8f830942128c3b18f870c52189430a8a450d0e3fc408590108ec71ddc7c3459993ae165c4f74251845a10bc2e381551ae201b41288629002a3bf43428687089a01dc1c982e10eaa1d8c42d4251845a094422685990d09224e4bd820312bd0946116842f0b8e05543938d710bde01b421a807707260dbc13580150c46184c52285991e723dc47a6868704a2403479a824b01b62eea2ccc701045a10bc3938d71084a) (ReplayFast.packedGroup 6 0x28944ea8a43146e3adc78390291f1f26345178a3d14861be447688ab126227ec356858d043217645af8f850d0627a42228a7303fa155406485c114fa12cc8544f85931a28bc4b88f47040638ba10cca430b1a28f451786ad131a1be447688ab12621c0410c4f258f061aea783c123147a27545178a37148623b445589310e02172c53c85e113f60a0c512858d0d5a263481482199a3a2ebc4f4868312e23d1c1018f1f087e3bbc8348b5f150e044440e8a7d10623c1c2fe82189ddf1b7c33d850521213ade35c8eb7213229e468485bd02ba3f7c4584ebf931a40a469182ff13d2080c34189709d6f2b0c08988b104f631d41ba81a902aa0ef476d4d0984e60dd2106c5e11d7a1d4429f806d1dc613e42df837705920af43984201840208325f2c1b11a111c863aa909515251aee2f087550e421aec5494ae19c0e055438dc2c706e11aee2f090a28b5709ac1b745878d72384c2c387550b8e35c4228900b073222622c3c6b9098a3b921b4c6c5072e1d52106c6bb0d7201dc3aa81790b8508063628755072601c42e18a9b0532044c83d8e130d3a11e438d86ed0ae619a43318899039a16aa0ecc0151bb9048e1068f4d041a08040918f3d0d061c042f785870e6e2b4c49289f51f0a34045398b410c220a440ec4123841a3cf410681231f0d076650f88a50d6a2ebc42285d909e9048e1008683041a2f9434187010b0e048c39b8ad3124a287c4fa8a7316820a4457085d90bae33da091c783212a2a4c2e1875502b60de41c88ebd06d214fc3348663036a0764091824b149641325f2c5cb0bc23cf415a873713c62ebc4fa4ae18b0e1cdc69189f48e4b1e7c85045878e6e278a106c20d0b0e3f9c35c806d1bea2b8426290791ba21c9438d8f731ddd2b8635c8ebd1d6a384c7ce4587840208347f3907f20f908362c38201041a2f9480386b900da37d4570807300ea41e438d8f269beb29e42dc831697cb1a0c6fa8be513c23ffc44d89210d161c048408a1d13e622948574be58d161a0c11c870117ca1cec43d890120ba26ac4d6844514e63ef42a890b116812f966fa86b900da420415a908320263c9480a86271db62f947c786ed1d6e3afc45f4be580e613145f28dd1117d3e3e34d84cd117e3ec413c8ebd1bf53c968408ddf15a61ae43458701198a42bc7928761073a3e3c38c875508a213147964f8f9e5a298c0398f269e4b1b2437186e51f1e01cc7924f8f8d721c04796869b0362132c2668edb0a863e3c85550af9a462d0453985d9215d42ae0d889792156217c4e08eaf08b23ec454383d30ffa29744c982df16e1420635c87830d763bfe75e87549beb1ae42e58a790b720c5c840420d8b0e08046fa86830d161c043b182b515a6404c39d8ddf041a26ac4d68445168229cc4528efe841b1a0c10650b3969e217a840c73b1f2b26ac69189ac8b0f1ae42f785871f2a3cec2f087830d76044c3aa8a8b21013e562c385ef0d72080434190b30226170c2e084c516d23e5438c8fd91db622cc05d85729f2b170426285c302261ae43aa8a8b02f215cc7ca8a9aa16717bc53c8fe720ff0bbc35c90990726429a2c3c2010b0e17bc6fad07f200d29361bd833d07e5161e2f786831bea161c3418df50bde29343b18f44949b17bc34586830e022b4c3b18a4d215a1d646ef8aa713d611145398b41198a3bfe7de90ae949b27642fd89dc8ec71ae434185e10f061aec3aa8e13041a170c0bc8077053213ac38d86ed0cd2067c44c45878aea161c52685e10f061aec3b1866303a6073438d853900ee3bfc1368e929beb17bc6fa868b0e022b4c106873b135626b4480844514e6348c5a08fbd2163138c857c29119ed083635c909920fa0e4c177827304e208346fd88be9beb15d415a85e12042044c6fa50ad814602744888461091d42ae4bc833d208e27041c6c3c1071a3ad2854c45b085514062838501176d1aee29f86baa14f09cc6fd8271116542963d18228a14719a40ba85c29db7384c85180128037006c76d50a38dda3f925f2c4cd08662f9459b4271841609c415450a1808a124284fc35303ae108a84ec4c51a31426e0fe8d40a1331334709859904dd08361548dfb03e6082c539885e8403080410686b91e9942560aa85c2841b08041068f4ca12729e41788ab8a123314c708c645150e13f44188f0694b717843c185410cd21d54331817f0b4a170c0ad81d8841b1a2403690970402296c3c28a8b0eaa384c53c873b0419296e1008fe70d12080403690971316296c7088f2d03620f4c7098f7a94b70804344806d212e262c7088a5b1e5938464b789d3146a2694708821f1901083610689bca1033f9c7cad07d072609cc6fd88b318ea345452d837502b62dda777cb5d1dde22ca52dc3d507a63dec26586eb14b61a7a106cf8304192e9e0318a87106a2e9a733c6e31ccd2e9e52e8531174d3e0e1e183c51ef53c1e52e85310376192270ec4cd1f05352e4ba8bd512b121be02382449083027c05083f884033e5434587010402248444d8969144e27cc4208a1d0b1a33144c2820306824202420c6b90bc21e0c3aa898506f22f4a100c2011f2a1a2423f87010d7201b484b8841112e24744f8886f14361cec4da884315c33af435c87550e323ad47098ae118fe41fc7108fe5099a3ec442b48438b1a172c2a8864509b2424c421486f8d7201b484b85e10f06)))) (q (q (ReplayFast.packedGroup 6 0x184c30b8f7b04f20dd2127c5e100ce1a140368cab1f26408481180b79ef631fc7f3400b816e1d44033824f101a02dc67386850d0e012c7368be1168a131475e8fff1c0e3604724839b02fe05e40c1800b14ce324c0d785a30c653926151829f04a5381e369804b06a22dd439d85a3135226cc4c789af0bf639f2127c0b70ea2019c34285a5101a02dc6738687009601b46558ebd1ffe381c1cd81d3030604e4098835101b61cec4d48975049e263a703c6d3053e0a8c5698d8715e22bd4109845704a63e241a8873b135225d44d7898f1cce119c1d58a8d0e31203605b8ce700ce20345f090011b13131475e480d94ee400205bcce700ce02dc3c587550d4a29b40b1824720023ffc170c0670d0a11fc34382390da619cc01286711b0e1c34385908315e22bd414482af09b22c1427e842716be1ea454387e9103a29f43df87e30ffa08a423580e9040e0b74127c3ab0e31091e0aa880d1c0d02de67380670d0a1a1c6c48247049e02dc35282e11ffe35be03386850b4a1a1c0258d698da61c2c2918b7485c3074c03885a500963b3c309861705c12dd63698bdf161d09de09b8d33169a0f4c75a40b7849e074c03985a5009601b43aa8f932042408c17080b7064a0d447ff86d30cf61cec22b89a9131e12a41d58e7d0ca60c4c091855b135d02de09b8139169a035c05b82771f950b860398ae11d6a2d3452983e4849f29b40368f9320422f84262807720460b84154827304da3eb2123c0670d0e339c6c486850b4a012c0f988c9048e093c7248071041e2dd46b44659867a19626b4c1d3027205dc038869d0d4235bc28c86fd16fa184476f8d691a6539260f98a6d14f62f847368e93098a1b2437e807718fe3dac141820b0636023c52580ad159a361c39d88c1136e25d44d6898f0ce63ac433a843f0f2e1e526c4c9d113122f7c6c48e4900e63a7435286730ce2081480081d300e2058c45189290c6e16bc0aa8ecf0312184405f8a0713ee15ec22388c70aa53a767c98e6d0e76408c4dd8f8d18fe3dfa724ca6d17c21cec26289bb00ee09cc17082a89b1326240f988c9049a2d8433989bb0d4a37ec53d801d1c0e09c484e807699cf019c342868714f217841418d891c920e4c14f90011d3a0c941a88acd2006339a74ec04b1d3a094a75bc9cd067a261274ed0011b023ffa724cd8900ce178453c86c10506179c342868700963a3c8008e9d05c209c41548e4904a60c941a88acd19cf361c39d88c1136e26cc4d489ad131e19f41d587971cfa089c6734e4980ce3a3c53c86c100da3e4c2f086850d0e084c01f82c5046e3f4472480f504960e7433e8f450ec10b86360886305c23a4c35085190df93a763698ffe9d1f29e436085e51fae3cb26c4c0670bc229e436082830bce1a1c4648247049e0a8c74986a10d9214642de86fd06ea0aac7b5831b14962b34800873b1b0e23044db89b31352263c4d683ab0f2e39f4673cafb20e132ae29d9078992f151c2544bb396be2a1c3df88310dae14bc3854ab9810a36146c44a7f943a16045014a5b8c22048a463c063114b20e42ed47639192094a38cc32d06251aee13d81f0897b12642b44455867a24da10cc75d0625083633184990247167c2b440e58e7624ea033c123148628bc03385ef01ca1a0c10c82f30f0a27ec791820d0c22188c3138ee104c626fc51289e9115624c43808b410d4a115426986ad0a8628f43768f8a88ab1cfc857426387220f0c8078370841b27a41068a368433048c4ea80e50d0627a411c80670bde28bc51b8a4311da22ac49889fb1e46111410c8a2514e62d0462988a505222d7c3d487a1131a07f42aa80c9019e3a7210ccf230bde1844106cb4f141503960918a2f146e290c47688ab12621c04344897108fe03943c289fb04c62632072c1231486019c34480e51f36048c4ea8a4300ce1a240728a2512e20d1c4fd8a2f146e2f7c45589310e0226347a3820317aa138410c868b041a21841ce88c68433290c4b883471f0a0862106d0971e59039623f89710bde28bc3c186110c26185c2a0898d14163b841a08f23041a2f544ea86a505d63da477189fb11fe2fb4072420d8c26185c770898d0f0617845ea88d70d4a26fc106875480cf048c5178a4300ce1e144fd84bd144a163422a868313d21aec38c85871f0d1c863c2875508460744549471993f61e143a9874f1e291aee4fd878507222ecc39044558246290c03389fb131a1e145178a3711da22ac49887010d1225c423f826384060d045ea86750d4a111c21f80e50d7626fc6738a7f10c2098c22a46bb87220f043aa836f14f20a5455c40e5945e25c41018a370cea10fc47688ab1262039225ec0670f0a178435d820107223e1a072c9a701ca325a033c123145e019c25e8379148626345e989710d0627a445589310e0227ec7c3868b0ec6289475f85d7215d12f60338123146e3af4361839507263a3c53c8ac3116242740368a432052275451789fb1f1e28941ca83931d1e29e456188b11d7a1b0c3c1853f14b6002c27c89e902b612f453981f31955019e09189d5145e290c51b8f25144a3adc7ce85c30b8227ec8148f9b1f1e1a0c35c81131c2613144f48b690eaa111403387190ae61a747ec8a9b1d8a09f27cec123145e290c2e58ebe9e0f2d7c54387bf106206ec8474ebf93f626fc4ea898d06f63afa75bcf250246) (q (ReplayFast.packedGroup 6 0x39439d8bc9136633e44d6416d8e763db2005c16d00163d3205bc2c503de08da005c16d00ce262c49688e90d0e1a140058037144602dc50481770d4a1afc536816313f21cec4de81551fda2694338865f8ce6219c0758c5882ef019c3438685006e012c0368177094a1cec4de83910cbe41e42888eb509963e0a32fc39114f20bb47c990a682ef282479d8177148a157422b84a9168a3f9c288cdd11a323e4c459417794123cec2f28a79148a157422b84a9168a151c289869f0e7609cc4de40b780ce1a1c342800b006e0d4c02585a30cc2019c34285a302da1a1c0058353009601b40bb80b900ce1a1c342800b02da01b40bb8e1d17c239b42628ff9016d05de70e85e514f22a2c17690a71fcd05b603386870d0a002c0b689851e8200dc50e8a3306a60fa408685110aea129425085a313e63d14501855f10b2036c32f86a50d7e29b40b181d1192602fc0bb855511ba248439d8673136e219c7f680eb133d197e83c8a8b1cda3ffc75a8c7f078a030a288c037143a0d4c02585111e8a280c53f8bdf0abe036c2ae813708ae06d432f48599136172c53c89f30506210a288c03706a6012c28886618d7e29b42f381d1027204dc0bb86608a2300dc50e8353009601b470e851110b202e61c88a8b073213142e380b9153604d242ccbe11cda13147fc80c318fe3ffa288c3530b96179453c89f315160bb42c6827110b203dc46a813482db14440b686d300ce1a1c342800b006e0d4c025886915a6361c5788af510e2084c46186a7143e28142fd8c591cce119c3b080db151a0e7400789a090d300dc02585a30dee1b4c1f48239148e16346b486b315a6361c5788af516ea115c29185690e1e17bc15782dd0c8a33f43fe46f78e6e287a288c16d00ce1a1c342800b006e0d4c02585110aea129425085a315e2084c46186a50dee2a2c2f290788def21c4578821315a61bdc43448c38da6319c3394869a0f23e4c736875515e2084c57a90830da6361c569835307d208e46ef886900ee058c0e888b51186232476282530316053c16985c30e1e1c342f785250d661d8415b8ab8918707c434e824d0dfa0b3c20c48b5841e094c17384090dfa3cb47fe48698da60d4c1f4810d05060bb4138825311921a7443486fd08d2210c2fd8c59055633f449f87608def0d4c1f4810d0b9629e414186c105da09c412988c914f621a437b8871809e40c237bc8430ded21a64618dfb1629210e2fd8c591c9a191c0b488f28def22d46fd90388a2305b403386870d0a012c28886a51ad1198656e85470b8e170c59f88688a2314440b680670d0e1a140058037009601b45f08b450952115c57a451182da019c3438685001600dc1a9804b0bca29e436082ed15e22dd41098b450a8e094c28988c90d3d05b603386870d0a002c7b7816d151600ac2f284c500da0b8627c824f8a66412a0b6c8a3125200dc0b6824f0aea168c7a18a070abe19ec23384690e76036c4dd867d04262a3427989a2849f05b401b8a2106a6012c12786bf14da074409c813702ee036c4fb8bdf0cf6316422b8a0709522b742a3424f80da093c5f08b45161d093e2f28a7905da19f433d821308ae094c25488c9168a151c289869e82db00dc510898911ca228c494847f0d921b8c372816d0aea129425085a313ee3d0c5038843198a316439d89bb049e1a9453686730ce2058c1028867150e03a452e424fa0f23e4c34e8e6d11923ad463f8f8d078a3dfa0b6c6e50dc61b2401b8a2113120d4c025816d049e29b40e8813701b627dc62c8a070fae1d6c38c89a2849f01b47c98be10d3a39b45a284c5119212a422b8d3f0cfe3fe41098ec504a60074173801082db2394494847f0b9629e44fb86c11a2a1634036816d01b631645038e1d01ee00720b6c135026e02fc0da85570c8e1934223860118f500de1a9804b0bc21e1c0eb85a5156e3e046d386130c2e34cc78c8b4c8017002c7a6800b1e8200dc3a8806702da1e2c01b86870d0a002c025823d1ede19f4109873b049e1cdc11e804b143e27d44dc82e10b4628142fd8c590ec2036c1ce824b20b10b8675e8af508ae01b411e86f716ea148c5a285330e1e3dcc6e885c70b8210cc169836b1f3e3e5a127c5e50cc23af435389b882db002c7a080670d0a169401b868700163dbc0258d6f0d4e2dd439d853b1d7a26e201bc00b1e82002c7cc80670d0e1a140058f6f049e1e2c28886a5047a012c38682d30ce607cc578821304a60d4419282e100ba374c01b838702da4132330c5cb14f20a0c6e98871006f35a433e86730aea168c01b80250cc114467b787550b96179453c82830a22248446e89cd143a261451889f3067a1a9c2c68d1d152219cc22c88668a233dbc0258dd30a2221c6462890510fe270c4e489cf0b1a2fdc45085508a2308f433e803715a614442ba85a30cc31cdc50f89f5140a17ec438887518a61d841d68d848a2335a45ba86a70a46151c2888a1f13ea246c2c688711409093e005824f1e821a94033800b1ade3dba127c5e100161d547a080670d0e1a140058f6f0b4a17840258af516ea115c33086530b8615a4643813902620d44085400b80ce1a14005824f1fce29dc673c06d1d7a1794262909d20f2374424c84331165093e033800b049e1e2c1cd8a6d0bce20361238fe68737019c3aa8e8f1fcd093e2f0824f14da1b047f381551d9e) (ReplayFast.packedGroup 6 0x343c5b080c91d5e219c28881fd0d622d7c4138a7d037a10ac50584570b4612a2106c98d11da24c42e58e8f1a3a26fc6878b6100b3219c2a84037801628bc51b80671482290c47688ab12621a1434385af0c6e016401b878712a608344c68a0b068616244fd80cf1bce0d140148277147a1a9c3658be9150220143868173055e372c47742778c6e16bc25e86a514da058c4024059801628bc51b806714821a14343823900b228f436586a713aa18dc476893108fe27ec4c68673152219f438581fd088e10fc3868be905aa13f4297882f0fd220743df822903fe11aa02cc00b13aa28bc0338a4311da22ac49886850b5e1a2c02c86a514da058c4c690290ce6081433889fb0a22111c064806306020dec3db405993aa27ec4c6902900b2254c13b80cf137e0dec7da4059948227544c6902913f618dc51788ed115624c42d7810d00b226fc1bd8b611a1e3abc7da80c90a22219c3588a8700c61f6441c85db1eca282c6e689a716b22e54123c18f038d002e0058f3d0016019c3438685145a091c50d8a2714561b4c11c86051292260c1cd8653101a1a9435f8a6d0d822d5480381630d4a1c341f4834311b2247444b81551d9e3fb42f7899d1cfe372455c828b05122252406c0670d0e002c3428247143618141cd865300da401c127cf93049e2f82329c9491306172c67c89f08c0b002c0338a2714561b4c30286c10d7e194c3b0873b073a3cb44da46538bde41f4803460580ce1a1c342800b145628b41238a1b073618141cd8a2714561b4c32987610e760e744da839112363ad2329c5ef0226170412790068c0b0fa408688970b96179453c89f115160a0c36082ed04e2163403688431402387442b8661200d0e6e3c5873b136a05dc74787551b121142123cf3d048e0e6a25ec7870bc201b46558ee487371cec4da817704ef17840368cab097a3af43298f931cda11f2123ca2b144e1784369804b0b4a00dc4e5873b136a016435f8a6d0d8229dc0e98ecf0bde184430986171cfa09dc1a8899c80b317840368cab1d7a194c75a8f931cda408c63f83e51b9a11f2005c05900163d32106c5e10b3e0832005c05900163f9c0bbca6d0bce091a005c05900ce1a1c036800b02ee0e6c7f345118ce6219c338439b8a221334288824f898a093a005c00b00ce0164342878b0736339c7f34099820612742dd80bc801701644c5800b01321b043028a0914da058c35285e10c6e254449688a70b5e27e443489d307322032434c671088e21a2438ce670f7d21a619d80cf1bce221446346058c2241f47f340998bc20164033868500da32ac7c98e6d20463dec7b58f2d1fcd016602c8f4100b20264005860514da1cec12389b6900b165432fc6730ce20814452405980ce1a1c342847f0016026435288b51ba63dbc11e82390cbe016443485d9148d0836308820c80b321c402e805300b2017c33986710e1a1c2c8418af515e207f415784fd0a5e109c41788350fd220743df8805045211ac16e83330752303245ac0670d0e1a1423f80990d4a08e45368163116a230c32fc6d310e22b4c33986711b0e1c343858d9121062bd457881fd040a0abc292806309ea109c40d88250fde1124235865f0451230e033800b013218145369001048f29dc12348718da62b4c33986711b0e1c2c57a820509b221c2452c44710ce018c4528d1c916b26246a188f910e622d44c086730e1a34145788289160a3b7245ac87311f211fc31b897b0ce619c4386870b15ea111c144887189fa3692302c5cb14f21b0443440998016019c3428099116a3d043028dd31ede230c1f48737047a361c569894d143e27d41a18d0510e2176439d8e531d5e39ca461c78b1cba230a302cdd30c0a0de4461c16d1ca6291a302c7550f0e11fc7b786370e6e273c4a6892511c2227c4fa8ec915ea16540678457110a296c5028e6716ca18142238bdb08b219bc5d948b58132002c2e5886990d2374a438cbbf02d921a60b68bbf148d10162cd859513dd05b639b894c813301b400580670d0a02644c2840502da3ffc75e8eb51ed6388473680c2897b01b446a84bc880b252c2e58bbf13e5026603680670d0a05dc0b680670d0a1a1c005806d02ee22d404c8a8b0eaa3e4c2be878715a6093c80086d315ea2bc44388d871bbe2f2439d893b135e216406785fb18b20d14014876101be0adc477424f9cda2a2c75a83c50809026604c816d898a093c83c409981321e2c3aa837910d102662be809906f23af40b64099a1062b4c7c98e6d204611f432980e520021b4c57a8af11b0e084c5e4834301323a0439d8faf135e3dac5f640998e7614144d489af135a39a443a8de716ca156c06782ab0f7e137c5bf80988ca73e4c8118e6d0eaa3ad463f8fd700263f4c83e803b0ca2194c25448b582ee002c03386850d0e230c45a891b898a2f8245ac06d11aa38747fc8e6d080a400439d86d3179221ec4608901127626cc4d688591cd21654067867d05563dac1098b3d0aa615545ed8eaf131e17643378e7f16aa3482202ca8b0eaa3ad463f840501563f5c0098fd3007622d246ac7871956167c3aa8ebd1b59230e033868502ee002c25e878b0eaa0de45f084c510d33af45e4873b127626b442c80cf1f6d12f60368e1d195618442cf90230b86418c25e866490b325d41a1893a8cc309cc6fd41778bc2172c00580671d1e))) (q (q (ReplayFast.packedGroup 6 0x1be433a81c109b2417a393ca0313d627fc44588cf138a25843568c531e3e33447778f068d5f3c0c5148987113e273c4b582031bf1045e005817d0a4218541b0862b0c521294100872718661db400981168a4308040be85210d06002c712839d07b20f5c1ed8fcd0022354a290c00b02fa12941008e2507b63f34393876a893f28a45188a1f13ea278c5028d0108c211145db8639093d12963128843094912f640689de8403006c005817d040218542f085208403002c0be801b06c212f423f868310aa17bc312870110d232fc78189b510f623044db89b9135226cc4d789ad040225644ba8a5718a61ab456486af1e3e386c2a78f0690d321a439f8a2890d31cfc4c389cf12d6216e1018b6090ab002c0be8aa9097a210c00d852114f20a0c34183610ed6389436486f1073a215439f8987139e25ac46b8a2890ab32fc43d88c1136e24044dc89a9136626bc73489ad12b225d4722818b15923c7c6958d1e9087042c24e8fcd1c4a1bc47ea44bd801605f41b0801b094a12f42f787b78f6e3402406ca27169e2802402c8a116c11ede39f89b7135e2d3c4d547278d921bc406180130022005417c8aa710bd12f6005817d003614842e584bc8e27289c4ef8aa71401193e4f989eb154e275a290cfcd0ed6389438986f10eaa31142e08e21089e134225ec4bd0e7e28a44fa8d2313c512f67ca89b4894b18940858fcd1c4a1bc413e852088270f743b643618aea29147ed8625121615b213ec625035a06a42e4849d10b5006e35c801a849f0754334424386a61082106c3d916ba023a100cd4b136901b613e815e803701b400d868300161ba40be82011f9a1dac3b6862b1db608343aa869d0532371a106ca790bca0bbc2a187308403002c30a85e1040107de374876a83bf1334393417d8eee002a036c01b0d06002c7f487770dd20f641ed806d1db60ad408b406d8dd218543b5401b80161a2403681df0dd21dfc04c8edb03ee006c4718fcd0eda0e741e7817c83ef1ba43bf80991db636fc29b88e30eda0e741e7801502f9077e327800a80db002c37481df00da29e47f4869d1c423b6c6e3406d83be1a24036800b0eee425c53c8efe83bf002c37480711a2a077c3bb8fcd0ed61db431581f70b721d5414c84ea83ef3ecc6ac80150182004473481f711ae215a0efc00b0dd2365a0bec01110a9045e1ed810b0ed63f342f78fdd00220be485980c2821718943b5409987a218ac3b8406787b63cc400a8011117d00de07b803c8017019c0058a370d0e08e401b8a25041a0fa404c89fb148228f43658a2f0d4e290c47688ab126216345fb80b91ee21c34540843f05120b740f187fb0ffa29f43f08cfd1a3a081a04cc20d07d2002c01b8a25145e28dc0338a4111da22ac498868508fe1a1c11c85af0d16263404c86a514da058c4fd867303fa08143388511088e10fc54380630fd61ff440f87b701720b7438687110daa36140a1852701d2039c235824281bf012c1a985a302f902e636b867d055e1c3204cc06d001626341068037144a019c5178a4311da22ac498868508fe1a1c11c89fb0b1a02644a980cf068602e412789bf1f6a0e0c1c08bdb1a6e07cc3cf8f931cda2f8402484c5022e1c7c28880ad01be22c45058ff9205902e64c689531cf627ea04cc06d041a00dc0058a4300ce1a143438099049e02e43aa891b151502e604c80b91eee39b46478ee11ed62fca05cc98d137e02641a9804b144a27ec2c6806d145e28dc47688ab1262343c05c86730ce214440f9843f04ee02b47da835d06c2149c06d8f931cda05f4458902d0b46323c50581df134d02e651289fb131a26fc517809906a6012c2c6806d14821ac438f80bf0172042c545841320f20d7e25281388217282c05f83530096290451b8be11cda13141af807703a204bc0c4810b01f22d347b58ff086bf27ec4c680c9017e28945178eaf126222ac6878b5f104e163434588ed0b5e0bb413884bd06be153c0fe81bd837a29f205cc353009638742d180b9027204d40e8841701ee2a6c45885c704e23b3238fc303068b19bc2aa409986a601b45208a370bca29e4545828305da09c41a289bf0132108c20d81cb1ed63e4c77083e71162132c07a829b16da0c7a04cca2513f616344c685cb1a3a043403683e9145e23b44558931097a3ddc2a88553087e02fc068809914162b243028cc50a222a1c5af85fd0b1229f452e8653844619f2302c8f30abd162636b87031b2a297204cce1d013222c225ec98d144a27ec2c68d1d145e23b445589311a1e14443588e2d16be02fc1af866f0aa10d7e4c68353009627ec51788ed11561c7c17f843f06be29f40f48213044a094c4d388c914f622c407a8d9919250d16139866114f622c2106c00b006e28945178a3700ce290452186850d0e27543c5820d147a1a9c365898d20522a44339867d0e1610d40f981fd040a084c29185250e1a2fa416982d508ae0d144fd439b8fd21efc0ff8228868b23b4455893108fe08e42c68d41122e254c025825309520d442d189a703fe282a106c9d5145e23b4498898d20522f7c10686a514da05dc339867102c626fc1bd8fb513f609de0648866841b26345128a2f115624c423f8239041a254c2cd891713f5083602589fb148228dc4c6868b144a28bc47688ab126216bc2c6820d0eaa0de45f084b3168a131475e89bf1f6a) (ReplayFast.packedGroup 6 0x6c10582811e221a1400585cb0bca179c1248a451fc61d943ce424991620922156c01b04160a04788868704721a1400582ad0b86170428c89230df62d2c2e085c30612127407e80db153601cc26884731fb615d47a8873f10c225d2156c3090502006c34382390d0a082c00585cb10f229147f182ad0e7e009c514892511c2261c4fa8805139d21e63a3886886c328844fb89d113122c044a7428180361a14105800b0ed61dd43bd8747073a047c71085c30b8212cc14088d7089e29141b08286889f127454d80bb00e63a4423984d08503002c3b587470b82170c3ba8e21023e0e743bd801b0d0e08e41058685061222842278281148a21841b0c73f145228e4518892511c2227c50f89f5139e28141b0833d16c2387c56482d51a26426a430c9b510f626dc4dd8901136626b44dc82ad0d4e1be45fb8a8119fa02e40fe88788503047c24e80fd10c2036c0818319153600f448f80710aea0a040f881f31ea2246c5b089d117ee272a48dc9b517ee26ea44ec9cf06662682143c9b5136e26ec4dc86a715222fdc365889d050e1a4244ec027136a23044db89bb120226cc4d689b9131e26bc353843f0d961e5c05c8a811592350454685fd0abd045e39f8d5d139e26841cf81168ecb35747f1889d0eca0e7c39f89a0913b3f8c5258d5d113a1d960138764913b0dec44e48d7812a3e423b2c9d11396231448289c30eca273a44ec3f510822d8444e83008493127412485a3183a041a450c3dd0ee9227639f81691452238413b89f48f3b009c4da88c1137624044d689b912ea1d964508bf6898f025400c84c702be172221bc983168e10dc4c44361930e29344e742ad936a21ec46089b7137626cc4d689b912ea1b2c2c686a717ee02e42a881fd0cfa347421f879c8417006c105868684cf35640608b611cd1082e00d800b0d0a082c3bc85e11f02392c37986f5094a170a105c01b0d0a002c03686c90de61bd4105877b17fa0d84434876f073a0f4408f88ff0022004c00a8b4d0186377473482f919623cac41e8857117e00c4408867d0f2e089c38c8eaf1a1e03b45648d1e8417002c03686f50de6006c34282390d16099c2e181130b8204ec26286930d321d94525889d10c229141568e2104161d243b7420b829e056403b820b01190ab66ac87f70559218624e8861169922763ab85af11ad1d9648d88ff00222d3444e83230eca1d5248dce21034e092a133c00b0dea1bcc00d86850b9629e43a3874f0ea60a0c1b088690ede0e7408f82111236292c52b8acd127e099a52bc6c9136a21ec46089b7137624044d989ad1cd2263c2c6818b0cfa0894113867b1a821494282864492371dbc1ef8d351ec60044060891b1cd124fe526837b16c20b4c0f982a904be1a646c9836480db002c3b587750e8e1d146be85c3022629ac710869d098a40147f2806c8ff7137c84447f781820e7c65842ad959a045c4e589cd118a24144c889c31392271406082671d5e0c4c56482ab19fa1fda08bc37b149a045c156836484cf272c4e688c5120a264452b89c2822f2b34420893f065e099c4c18985117626044bd897d12e633145648e45022e0c4a3fbc0ed14b9099e1978841149a0dec1fa830106ca05a40f282670ff21fdc3f984f50fc61fec10482df0d6219c4223843d13e6232c4f58e611329295e4e2903d15920d7249fc84116c2260c4c288bb12f625f44b98675159210fc71c491b96c23d4c42b883d0062204445088be91e727441bd898891af26d443d8901136626b44ba89a90e86163419e8cc51d5e11643cc48d58fb2071a461c78119dd22d63798c609163147474348a5817630742e484e90b85226623a8fda8537132c14d413f827e2972434c76f04fb0b3c13e849d14e23a1c5a641a3834606b409b413f827e1acc33982890e1921862e181a709390d7621f88a1065a0bfc1ae8c0c849312747ed8a9b08e62e92105c20b03e20924138485d8706361242ac2ed0831210e2ba8c6f0af920c64d288d1146912960cf81751131128e0cc860e866b128c188899482232fd44b08335132d006e005801b094a0444612872787b23bf2088c7770ede0f641ed8110894b006c00589bd094a1abc77e8c248d5f07dc7ac44a58036002c4de84a5184a3d64290c6b91ed512960058f5b03ef1ddc0fb43bd877a384a100c3df07ba04467e68f7a8037002c00d8111040228a43bf873f094a26d2100c00b0222080430a877f1e4a17845458e4b1c4a14fc7614201801604443bf8201094b0f1c1c88fc316ce1db2100c00b02221dfc1b084a500363f3410085210c56127c1e78efc8a431dcc71283d1093f1cfc73442018e02249444f89f5143e127c4dc89870d0633144b58bd5040633ec430417d924242b4484411781da2a22088c00b02fa1294100801b0e0214842f786290c5618541b08f03022e11fc34186af0222289c4b389cb143628044c18f1f0abe2b2439385cb18663ec4406c013002a215a393c9f118a6236444b8fbb0c8e19140c784d91d410446380861506c217bc3578cbf0c5618a408885cb18663ec46ac8013002a355410188bf1c5e2172088cf030e4e2c9408888dd130a27cc4e68a1d01861be435682ab21221572088ccbf164a3c0c841880d0d5a157c7268f651592354421f87930c8e19140b4818f0a62044441889550df22a1a406c9c313de25ec44986470c8a)) (q (ReplayFast.packedGroup 6 0x2d7a712c3d90dea29ba70ece1f16bd24ae43482fe84ef082c4c5422f951a2a02105c22f137a082c30a8fa8841726f411782771f5218a4612820b0ef61cfc4958a3a9c0f07fc640855d044a23ba6fcc3511ded09de4fc8a23141226f44e9822f0b5e3ea46fc85ef194e3094522873f04ee0c9419c8a4f12de0f745a14df9984a1cfc51d8df18a423bf261fc9b91bba39a2399c733187e1cb26eec3cf1255372e6f389529b6f004400a8db69b9303b46e3c85114b92e7e3658b9e90bf004400a801310bd36fe6518a5f129936de00988be893b3474288422f845e12744de422f845e17844de89d306f628244fc8a35123628ec7f38a431a221de436486f50de62a9c7bd89e717fe36dc4a84bff8b4a07343334af98b4a15045ff422f937a1274117453d8a7a2be26d6ccc50d5e2a1c67e8d728d5f1acc6f8422f946a28244de822f13ce118451189f90d5e28fc5a98a2c8d5f26f43578fa89b4b15ec43c4c1b8b22306a6cacb4d1b29208e04f88229b2706c46c94b3d8e022cf26ccc31301da03ac7944ced995233b248bc33b122d365e42090728c0b15dc3024ba799ae2e9a5c1c59f1705098e17382629b2b029c795442f878610ba411c0211045364e0498f0491ef18b447b4c738aee31ca099c5e72129014602881329603163c5804d898c4a3a12605c789181535f61c88eb28b0f1e142c3420d8dea08326b7c621118535a63628fbe84230844089487d869a3c622bfc57f10f9327e1ad8c9e86d31e141b44d118c2a392a5e6c61b1e39135e04b8bcc896f135c25b4d07833e341a24ec73f14761cec24e8a4297c72a1c5af8a5d0ca629f2483c353120d2b2e5af8d1f14fa17f47e0444b9b22112a555c70f0c7a0fe254fc28905222dec31e871094eb0e8c68848b396c20cf4689837b0602034406488cf1222222c6a584c794023abc28881fd0d62347c5af86d514ea29f2252c0d10bb23932117cacb148a01644fc8a231316274c7d48c1d12a23d641178d75155508be4c583251b3a293c4b7804b045e129407a831d063e0f7c1ee80ab17c61bcc54f44a59166044c26685e714f217240368a6d01b2131c7fb84a5192508be454822f07ba0a726aec5fd1aab06ec32346538dae194a555c68b0b5e09de51f837b13f2282451a892d11d2229c5168aab04ed354e05c8d209a971b5c22e867c84ef0dec18082ff040a07f413b8d4b0d6214426a5cb5f104e29f423384ba9a831b5452e44bb885615742fc84ba9a7728fc49688e9145a1a9c2884c279c3e347a0dec0c9198a3abc0fe827700c62d7c41681bc959729143808c2703ee2b2c4db89bd135a26cc4d789a912ea26fc2fd833d18b2157462984691a162304480887b0d1626d466eccdd1d5e000c0748d1e9a170eb437287609597309c0fb8701148a3ea46858ce7159634ea673c73b13a92b2e6a3868b06f60cf456583011a1e032439d88ed126233745174c27948a309c43d8901136e26f44d688c1136626bc4d489b912ea0cf439b89bf19ce263c22c81ff1a7f26d469bccc51d5e2b245af87bf1a571b8468ac2270cf9339e3bb8aa90ed63a5c37883df1cd1309e81f8fc70eca35747ac8a4506f60cf418084590192309c56587011b521cfc4928cdd145108063bb82011d2d33766628cd19d5e33dc2884cab944e28745198a31173e278258ec457163931ee4f589c312822e3c4ca4b9f8d4e2e7a637c73518a2150a630cc611cd1319e1ef8f631df239a40088c618e7e224260ec37b1b6d07b680581ed0d41303649e839f12712e3e1988b8e97eb115c29184a697bf2d6c4d54bb383e63a9a124c3df05f1057e00880151702092403984e902be170a5d2c8ef0ab92dd64db873f14612db6500897d12c236c45024b6793061a9c4c3479d8f3a25525aac9f5140a316450f4b4b8022215a165c2cb046d2cf611e86cb14792c3e0098f7e957311144f445df898a177c2e0480d8022203253fc56d0ad22da40364a6599ba28ba24ec49d1c2d296e2bd89f6822f1dac08b876e94af2aa47bd493f87be030204ccf1101310ca6194898a822f22c4491406d8b823a0c2e44059822e3d6c02c806d022e002c24ec6f30dea3dec13ec3d11cad016608b80591eb5092e0898ff30b85016608b806d00161bd43798f7b13a628d400d8687147e262c13e8a09137a274c4c5837b0dea1bcc7bd818b0d9224b445380590226170c7108159034e22cc0f0824b134a293c1cf8861093a23bc33d449d85aa0fca02cca09137a274c4c5837b145a24b447485cb0bc227e4522849d134a293c1cf886100b1127637a86f31ef60f7c532427d80da006c3428117137a002c13e849d01f63b2c08289511446269448fc39f1a5101b608b89bd00da3d6248dc73f137921e62a9886981a209da3f3c7e7040d21860758312900b153c18040598aa6026c068805884170f3c1e88f7a822f006c005820b023e045a3cecbb512ed1d9639f89ce889f3d441aec73f05010ab64c38b61139d0a1e39f896a850326cc4d6897513522c0449d42498a32134208fce4b0bc21de4124411780361a14105800b0502045c3bd8869148a047c124c5c10a32248c3b7411f8ef62ff42e58fe30f3a1dbc491811f09f61cfc0138a291462249447089f5140a0d744d041178036082c1408f110d0e08e434282ad0492170c2e0813b096614642278a451496045c1434249855a) (ReplayFast.packedGroup 6 0x14c473d473382fa006c37886290eee1ccc1608efc8e4f1c9c0be4c37948a15744d7485b93f2270c4d689f112f6216c4af4a99973e314c5f48f9f1a0a1a9c21f85250e1a11ac16c8ee8905b119c07680eb17c623bc35981fb83f619ca117c9b7131e2b2411747e793de27d44e189f713e627c43538bf715221b2c5408e49176a1c34582881b05b21f9a2c1cf031e3e327425e8fad1a022b4c54c855d1776314c3568ac91e7e119c35386cb15022ed43868b05151a0b642c1417d8c4a29140be8a3b1446262c4e9827706b627e42f786251412329c15585af05ca1572409c46708d20c9c6f2822503fe204c477844b1a350b9651f8a2d0d4e28d4365892d114e34ec37c86ad0006018c27a882d0ff20994172417d8c4a05f423f85ef0b5e19625d3c469194e07fc07588ef14ba07a40fc8b4799fa2a1c472ce470c8922ee81f89ac8f4f1ee43d780851aba065c2eb8e1c8cb329141558503203e0ab661b8f030cb227d444f88e1143e28144e78a29146226e415684a5067a0dec0dec1bd0601196678185bb0f4e1a9c5fb8a911b621be465488bb119e26bc4e288690cb122ee0fe8da91776369480b8d750e7e33f443389b70fd603ac1148a808a073c0c15583d9086e27dc47288a31442281c51c89d1131228ac5198f8d094a33142af8ac9067a1be47088ba701b62d7c281894f0f7e25b46fc81ff134510de7818cab12f6261c45d887313022d1c5b38977130a260c4be84370cfa3414743867b18a611a45dd82d917de2c145af80e914f932ae1ad8f030eae32ac4fa889f143e28145148f5f894a3cd63578cc506cd32ae78185bb1942225c5008a270aba2eec540846908ce036c546821306462672650c6a715221be43568ca9087e1edc50189ff1d7227145f48f9f18a614945af881d08d51ede5fb81fd0d4e32a435686f915220d6c6d4855d177621a43c984a510ce2d7c07487f3104e348413286cf05c916ee46589ef13d6270c4f889f30d4e2f545fb8a910d9607f41cd45038406386c2a7867482fb189452285ef02fa1edc13b449393ca2d0451542759ef227da0bec2ab0c4a17bc1ec82750d920b241ad8a450b5e0dbc1bc8ebd1f5232ac2698f1f02fa32747af8faf0cfa1c4c33d833d15321e8c56986f918a62d7c3f9882704ca124c172c6910a0619c213ac3d90eda09d453c85bb05c909d613a87490e3509d63128ca107b229142f785bf0e8a09d47d484f9086a3cd464e8d01097a3eb454c8a910af2279254cc9eb13ee2a644eb4f1f9e3e27ba13acebd04e93f362c0864a9f97046447841818302107a7dfcfbf0b913f1e1ed87749f87012c12b423387ba08cc1914f4586a2012c7a24d4d809635321abc35704a93f065278a4b13153bee1ee8efa99ff402467f89369f7f14542188bac98d70d4c6354e2b87b216aa135c26b1c553eee71c86cb1d0d06e60dc8d848a07140c25b4c618026318226cc4df09b21912570c687009a12aa13acae104e93ede3658a810e1a0a24294415982b217227dac1130b8611e40d38ad09f6714b41468d7f0cfa341433d82af16be117c3df4fb1954e27fa7d7ca05154e278a7d6c17d113623744f08a31140628745198a270a5a1a9c5f38bd71f3e1c4432587fb0d9e06ec5f742a585de0974152872e9f53279c5048a3b147e325451a4f9f8d4e1c2a268c06d09a22eb40398a9a9f3b00b41914f9b8c5218ac00a4f978022005401d4ec98fee39a214ec29d11fe3b227cad043136d3e4e2668b809f230a5413f4f8f8aba265a7c1cf8313e93e362ae8a069f0b3e144fb4dcb9b9627ea35ec2730d7a1a727c1ca1f14723e0c5144f89802a004c7a94f858d9a27d27c1cb5313c53b0e7618a2e9b97372c5054881802a004c44044c1857a0dba107c2a5041d09d62d5807684d72b0c13a826b0982023a440c01111013e0639b8ee084df024c04a826e9ee70f1c3b74ec585d60f247624f59913e23844928a8891b3225c46c891d15113d4e020803d0ae522064408ee09e8f0cac5ed4f4585d208c412d471b8e360dd27a0c7350e560b0c17a4f3b842607cc12b4ecd8ad215b45b48ecc8a8f12bc25684ed0a8d0ed618983b520693cae4d989ef1392251c60e89809e531f7c1044f25a0061cec7f587609e3f286c51089dd16c6287a78ec9c3156225ea14ec0a705392eb62e48bad0b8525763538b9f12b93c6644d8921143a27344a58985122f163c48b4b4387a62d0a78ac9a1133a267c4cd89a3173e264a783cb6713113c164ce89a10d4e268a777ca37145e289452089e9173e28f276fc9731322266c58089389d9f3afc39b90589d9b0d542e44ec98586096a6e8c74d1d7a13146e8403f807a00fc18f4ec58842106c0bf81da9d872f544b84c8b99161a6a75fc23d0ec13ace06583e492bb2ed44ae4eb197a211b2753c0a7169a308c6584ea1870a361274ec3a705aa0fe2747c7d502953a1e233867a9d0b18ac741c3db0edd3a062ec81bf837e191a73fc70f05aa39b430085ff14ba41b45f74e6d9cda192a73dc1bb0c9539b63b083ef0e1d39868358a8698bb070c62e4b4b87560c9c6cc4aa185aa1c32106c20d02ba2a82351c3d91e620f6c00a8b4a84df1334137420d8dea09e410684cd0d450db61b6869e873719ec33e8e4908d20e6c409406787b2019a724caa70cf6341423384489abf15dc2ae846918e6342c43a87bf1abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26746d689729693361c2ad8da915b63d543cb8b471026260a5a3cbf71b5a2a7c1034583924228c451386ad0b052b2e1ec895b80361dd2462c9a314562624437c4a51a6d160e5188a1d144e26142fe85f90df2129454445038ab20aac2c1847f0a050a1e15589ef13e60a1c4e183cf098e3bf44fa817d13ed0a1e00d828707371bc455243359d0e38ea143c9f9073626b400d805907d227bc14385f9121a0aac46585fd0f6a1e844f988870ab2291404b89f106c61bd4450899518f6236c19988d1171e38ec19a8045084a2e4423e89d700962d243f3cb451e150e6e155801b041a0f64437836284d709ac7158a7886c727cc4fa89f70d960fa44f788cb121a27c43f38bf70d4e36c40fe839b0ce10a1e155836313860f3c2638efd050d0d8e46289f313f2156452282ab00360fa41b188a10dea22ea462c9f300360f6443789f7041a27d4365867b07b221bc4fb890d110e15645228a81042622b45f68994915b119c2348e7690df1bc43bb87708f4f33141bece4510590a162fc85fd06662b6c6d48e4510821eac52e87bf0faa05243d38311050a2e3c3e18b5e850b0df41f9828506c91f0e3d587c300c2175c2a98d3d01a6078c5b0482d90822fbc543837d07e51e9e4dd89b5198a2a1c54f8c148f1f3a4c3a58fee8c5710c45c0462985b621ba312c57717ce15445e884d90aa62eec2ae8bb91aa2191c076846902d222f439386530011006e00d86290c56030c61280131f36004441e8811006207645a680a70c4a0be46db85ef0f1e0c247538e691ab21e7406083cd06451e762bb8ca7067a0dec53a8e5306022eec2ae80c908d21e3407783a10f8e387c5a3478f8c5218ac6db862505f215dc0098f9b002220f440880310bde32c43c78d59065a35d45dd80eb01da20346628d3719a11e3e314862b1b6e189417c857700263e6c008883d102200c42f78bbb0aba20346ac8d750e4f03ac234846701da29842bb8cc5105a1b5c33e40e3806a1e3200dc01b01c6131e3bd8ddc86c727ac29889ac81c7006c6f88727003608343128277148a0aac2f78f0306c60c241ee878f098e27244e288c510fe27344bb855d177611a422b80db04662f0c61b80e314ba1e344778bbf17b607e467e40e39776036c252855d08d215e443f88c50556063c0718d6b127a37e44ad8cfb150e2b2c3cf81f51a5d131e00d83630bde083431282771e060aac3d380390f3a280c44589ff098e281a3cec45700720f741848f03041a0aac56d8bbb01b608cc4568bcb08d230dc5e1879d131223cc6898e530f192f0e1928ef7197d1e76629830905562f0c689879c978729743c68bc30386175c67e8bef06fa0fea3cec0db03760e8c071864b07f224dc38487071bf21e7261bc0ad1aa2023c2aa843511a52f2e5dd80db00720c241558a331d6e26141bd8c1d1a260c044a58d511bf21e344b485250a0e338a456cbbb01b600e41848f03055628744c08469067a0dec79583011ca637e46a88bcb031e1e323d3cf031f1a1574501888b119e27fc263c97d18a60cf41bd8b611a260c0406484c68f1f006c3128a450e4e17bc10682771e061a2c15587570b5e26cc43d88c1135226dc4d78c3712ea157c6298469067a1e9a1b1c5ef0036083431282771e061a2c15587570b5e1ccc3c78039195627244e2887f132227345dd8bb901d603b4234846711de2a3452e899110fe292c4bb8d99094a0d8c45e81e91ad622b2655c78f0b5e1d5c2f786250556006c345820d04ee3c0c3998cab1146281c51989a31ff611a423383331b3132ae2d787570bde1894155801b0d16083413b8f030e6632ac50189ff1a3722cc4be4cab807216bc3ab85ef0c4a0aac00d868b041a09dc781873315b62e946558ce188d2119c71d8bbb149625cc1bd8e530602344c6a8878c995717bc6298bbb15b60aac4cf8333073e0c4407580ed130a118e01c837b1c3e33843d184631a3d2e9601c8a1d133611a42338e3a8f1f16bc3ab85ef0c4a0aac00d868b041a09dc78187331f1a15747c78a031116233c4ff89c506660e7c1888c53044a25f41cf83331a26387c68f86d50cf51cce46089b7135e263c2ae855f08d23722393c01b041a189413b8a4513de27cc2f782ab0c4a27ac10689ad13861c9c486888712f60cf41bd8b610602344c6a888ef03fa27c2393cdeb13d514c64e1890d110e265446d833306220c4c11280eb01da2e9216bc3330621006e00d86250a620b5c13b45318c4a14c4502801b05ae4062298c01b079e3bf400d82d7203e006c2f782ab0c4a29141438bbb01b614c4781855d1b522b6c3938a1f146228a44d08ac9198a20b42ec878f0aa51c9e00d80db0a620b5c3128a45045d14c63bd83cf0c5618a474f422f8e7e26dc233822e85af1dec1e7839106de0b243b6428787d227bc4fa89f713e605f636589f10d4e2fdc548870d15023924144823b05ae0b7200dc17d0c4a006c399872704ee14c44f589af138a280c3788777082625f44cb837b073e394c7e78943050e012c5b08c8105d23cea298c6250e4e09dc0be8a450de20aac2f787771176104c298889f124a273c51889b9130e26845dd839f01d6381a298c5ef02fa1894522872704ee22ec399847f0e023c0c6008c9d0a6230d639f89a88a6315742348da915b60aac61a8c530e7e14c44da4c9d8e7e26ca298c6ad0df2018c543883514ba) (q (ReplayFast.packedGroup 6 0xe7c19a8b8f062238ec3d68e4506fa00143e140a588d20292298c35b1462273c50f87570b5e14c4393c227074e0c42298c22f124a23846e34363948a0d8c80c853104d63274600844b0d571cfc4c7444b8d96361c5648e871502325456d822f044e2a3452e8bbb0fc2112c3538bf71b5a3eda298c887121a232c4f789f3135a270c4ca86cb066a020c2fc853086c70d8c4cb8a031502089c4be89c50e023ae44ff89eb0666233c48885af08b21e9c500465985b21aac38645038fc22d1a21bcd8715b61c343858e4717dd0d8e5228701003616bc1b18437139a19644188990886f292c01a85af0f262c9407b801b10c213ec393839d0a06361c21b8a27133a260c64a8be91d0e2a041d38a8d102510de38086a716c61c3416a87e5086d140e15d86cb0a051c9e4208727144e3eec4ce4727908239141ad8bf70d5a1c9c197807f0bfa1edc6cb48618e021bec7e38cb1101a030c6ac822f0df21b2c252833086c71c044f989c3132a0d8c418c6cb1a291e3e1ef8f631df23dfa2b0cd850e1d00d601c80350ac2233a3b2c0ef10d91d263df8a7d01d621b21bec39f0f5a14241be472797ee0cbc3538ca90d5a21047228331150e1b442848a5c86631a9c7cf8e990e1909ae01c80351da2233a119c011002a3182084c9791e5e11144c1410793ea3de47cf89f081ef006c393810704d626f400d8109141227e4049809713a603dc45083dd0dea23fc5988b81046610c456880fd12a230744c540f781ee006c1cd81070212282413589d3137a26941cf80590e9215b406d806d168a2cfc258883112de012c4a8833106251d2607b826b020e288c0848a0913a626f44d2839f0b462544694898a81ef041c00d8109141209ac3a486f518ee08443b58093012e29fc23c85ad15a203dc1ae803c8e93041c1358f5a89a300643b242c7935a16344d94233812e1344119808e820f006c135839b020e1bd43b582c70126025c1aec7451fc90b1e163835c8c572cfc5a287e719b6129a163c6f50eea1dac163878f1ed50d760498f93011d0a764e08b531395049e4bc8b53130504764d689b3136a2d4c4d54107812e006c1358749020e218408b877b023a28c445086c90cf6115c56880db01fa3d4208ec097003609ac3a4810711421b2443081170ef6300433d845715a2036c07e835c820f09ac80f826b0e92006c08b877b0126025c0838a1f1372273c44e89a1073e0c4c06d8ad10ada049c23c85a3129a34a44c3410784d61d2400d81170ef6041c39f811c824f0064315411d936e26a44c783330239041e08b877b073a1dd439f86c900b2024c04b89b7131e2fa454a845712b22b442b488a5020e049c094829c918b26cc4cd839f139121862ba82b51fb615b423984d0823b2fa4189845702391d2613581091eb909ae1ec801b0ede1d2413547a78b1a1a9c5b18f9f0a22328431c8d1c8ecb11cc74847339da219e418a44c78d5a1be42528a86850f2b6c7218b5f05260a3c339422f8bfa3992106c76513510426106801b0736042411789d11376131c80e422f8ab22914143820d04ee006c1cd8da902120aac11786f5098e22844e689a91392272c5648991120a2b6c4bb8a4b1b5a29747908b72845f006c1178727139d08be2ac82771b522b6c155801b193a300456486cb192a2fa45408d871d0e081c22589cb0abe2ff41174727879e395a106c01b0736042414382ab0b5e083439389d313a2156452286588e4f0f6472b465995b636a42818ac90f26160c4928a29139e261c5a48bfd094a157c2ae87271341160e6d48adb0d9632545408e871b0e081c4e5844b0abe2ff438e899d061e3662103cd8717ee1a9c35681e30e1a08ec14482dd150a1ff425287e1040d140e6d48adb124228c451389850b061eda084c2870ab2042413b8a450556006c3ab85af15b636a428186f51142128c32c8929146626ec4d18333187a0a14456855c8cb316bc3ab82ab0ab22914143810904ee006c28186f511421a2c32c42858bf20e7c71d8005050912ee21f84ba86fb2b6c1be8a5c894736a456d8a1d123226cc5d2855d1da22b24251465995b6118c32c87330f4e027c47c88fd16b224023d3c5f90bfa0fa45258da915b6021452e87af10c2260c3d3897290c329746878b611b5a2a7c4ce8d1f044a30f2399cda907d21564809855d19c21cca32cc3e9149636a456d89191366286c4c0899b174a343c1cf867b0cbe1c14526446387d2292c4908a1d136e267c4c2839f187a07fc6878861050a118c2ae45038212407c2ac8287021209dc1f485af16ea140c50f8a29124e19623d3c39f0f4d19662ac8a45159236a456d82ab16921962281c2870ab2042413b85af07d22dd480b8559148a1b2c6c38c95159236a456d82ab0cb217f452e873f136a36b44ba4109850e156452282ab0b5e08340848a231476262c172ca3f125a23a44538a2d05ca17f42fc88c485cb0d6c2ae8d7505c9112e2fe879b14ba206c2258f650c720a3467e4109850e0f6410683e90ab229141558093012e16bc56d8da915961b2447f82c915fa140c2c18ac90cf6115c5a487930fca0224191837702123fc409481250d0e151c79f895d0e252d264928a1f147228a44c385fd118b36b452e47e587d2292c56d8da90b0619f4553867b15921e4c2fe87e5125223123f2c5fd07d2292c6d48adb1b0e021452e87e51692) (ReplayFast.packedGroup 6 0x115c13e83230636036c07c83250b52250462e890e84fb1dbc3a3811282b3006c07b805903ee1dd4108878f1ec60f7c23e801101862e040ec80111b6e3e5c42b87e7124e217a04cc035071e1b2400d8067148a03dc13e8adb0132395c1ce83d104223154658801100260764061832d0e320c4441e80a51d0e2a3204cc035003607dc1c780f7148a019c13e826b00b21b2434587570b5e02644c8899b133e263c65880a5154e19f44c9867b08ae05641d082af149a25ca0acc01b148a00d409f899b133a33140c589a311fa2b6c1358a5d0f6a1efc3f6828702b20d1c142415992ae08a431581e102b20232142c2db176a0fec35981c1150d04fe0898d2d11a5026656d8099045e0ab4142890513a227344e580a50f2e3a1c33e8227151a331409f428595b60264156822f06660e7c4208285066a32245268984866b118c51942ad845e24044db89a9014a3a1c1568e3884fb1b24443890d119626b44ca8db713e619ec234833504fa270a1c7c95b00ce006c70b80f707c2006c1b6c76b0e8e388204cc09914390b9631e870e850b0ccc0528adb055a0c4419a82270cf20a142ae42ad873e0e9c6e340999392231425183330131019e01a80f70036019c137c2491ef60f6c7318fc680cf00d407b801b04de092403382f907b60ab2124c6f304921daa156ce3f0eea398c17c426f86120f5c71f8a631e5a3a9c53c84c502b61712033c035055a1bcc364806701ee0d6c3458a450eae16bc135826f07b60db4061426f803603dc1ad868b0eae16bc3b782e504de0db60ec8cb10022005400980a5045e20f433e82271b8d0b96061826f84de056c827808d20fa374433042ad80363f1c01a8067148a03dc56d826b02520d6c34587570b5e1dd43b5839d055a092406086a303b232c47988011002a3314052883d0f5e38e4415846709750ab67e380c30493132c534907d0e9609cc34f406781ee006c12486f300ce398c6db4249803603dc7e387750ed636dc2658a690b921d2c1b64237920e07ac11b4207932e0cb44be420193460cb44c4417d8f522d7c3ca874901d6373a0afc3df1df2004401f4125936627245b089808133089c188403581ee006c01a877b0252026480f876b0ede0f44554815e8133006c01a81291eba03dc522801b006a2ff43bd8701013204a413b812509f601641f48b7502fa27d450f89a11452249c11789e30ede0e747e7896b17fa26840948925113e1dec59c876b0c561b24743867d14c202b45c0417da1061c043658a81193a05f456d844b1e0a267405c820682fb2654695817c82531dec7b9412585f232c40618db703b2004c00880152106112c4484035824a00d413b801b0402262c4fc8a450b5e28fc51a8a3b1412288c516868f05c9049601a80f700360ab40948125140e3a5c55482488663274474b8aa9127d04a651c8e9715520f7c7b18ef900222242092c035055a006c1c78aa9203e0ab401a801b071e2aa41988a451ac61b2428e851307ae2a9c33e89e50426022419180db06c20d4409281290d0e12ba1c7c01b01ee140c1c78e9707be127a1c7c78f071d140e6b183d7098f3a5c37d436793ee3a5c55483df1b6d0cc607b801b146214c460042ad86ce3d741b3820d148a00d41b38b750612006c07b84c709f6405c28182ad137224945228adb04d6261c19e837b0f3a1c046a58b48855b1cfc4ba85af202e2b6c135873f094a1b2c32c89b50d4e0cc405c85fd0559140e1b388ba898f1c0437d8c670ee90d9e01a801b1ac60f5c364836712fa27ac4ff89c5140619f410980890646036c580894306a22db21b3c0f7006a1c0400d8d630df613ec52284c70f260d9c4e189cf0b061a3c4e54367948a00d400d8d630f261b246c3835b0eae16bc1b389f5130e129444f8f3514510d9e522803501ee0f5c380801b1ac61e4c26386c91b0e1bec27d851906b616bc540821301120c8c19280db164a16ec1b38bbb0d52420c5408d8716ce260c5da80b9160a140c52e46a9a10619647438d87094a10dc3548be316be1f3c39945bb92f616ec4f8868f8d4e02e2263c70101ee006c6b186fb0a321b244f98a1d146227344c28367094a237444d86590662289a1b3cd5d0b9629a201ac0f7003600d413b8367147e0df63bb8e8514ad0d9e01a89a51476262c50489f9148a288c6ba827706b616bc1178701125a229c5168d3b0d5e1ab407580c90f323a3c05a43638df63f1c7bd4035948a006c1b1803513ea227c4708925143e28144e789a1147222745188987094a02941b389b9187a2e54514822719b90d9e4fa8987094a249444f87570b5e0d6c3478cc51d5e0d9a01ac36301ee006c01a8a0720321ddc7428aa905f100d61b18a45098e1aac1be8c9d1802292c56d8035045e1cfc4808975186a116469f44c786c603dc00d84c713461ddc7428aa91961131e525801b01ee0d8c2988a4506fa1e4c01a84c68d1f3a5c55486a2898f02941178adb1a561a3c4828a5d12ee131c4e5468f814a08bc56d868f0cfa3a1c3d38e97073a21046cc47a786b616bc4948a5d151a29843e889890e67129483b468f8d922a944948989014a08bc56d84a50e661a3c3d38225061e309a3d3cadb0cfe156c5d3453194661ddc7428aa901850df600d89f718423a5c554806686c729141b189f5113e23844928a1f140a273c4d0889d146208bc05285311372))) (q (ReplayFast.packedGroup 6 0xa9c20f4059820203fc00d86151a2217840fb81090ede04fc0888011026601640608b810bbe1a4c772405987d21a2c00d86150bc204243b7839d027e01640888e691b6e004c6ac83e11f2e0dec19e8e531b7e099c67583f303e622dc169835104b90446088801a827f05dc74687548267005458741279c8e049c38541298dea2282093c4e109c63d9208fc93b00d225d208ec3d70edd045e00a801100262242080c0ff022e040400d8615023a047c7138232823b045c00d86150ede1784688811d0df600540998a931eea2eb208ec01b0c2a178455f8d10822f006c30a876f02231784710410b88b2197a084c01b0c2a3444167876e820f2e5c167876a8203006c30a839b023d03fe3bc801a81ef0cb475784a5198a02941178a888073072c12140358de2104a00dc03901fe27e45118035003604040fb8a3f01ee132c6c4845708ea28b45a989e681ef03fc01c8a23006a03dc00d8f7b020e0f7c63b86c9020a2b4422b8a351ac20fda083cf7b137a26940838ad101f606b44a88e5713a6247c4c5410788ae28d45d48f7b06da31da080c0391eb603fe01c80f7003603fc1eb876f1ac609bc088850281ff00e4511803501ee006c1be826f147628b451f80ff15a215a40808f7b146a2e7c4f385a30211040606d812913a627e407d89511602262a07fca3f04de28ec51a8363173e11d44f34039807200d400d8aa901ee03fc37984cb12662b745358e3f0492385c6c4813b0b9629e43a5839d1bee115c23a82830d3e0ad412f811d0202056409f8107024e2622083c37b06c904064f78367138627c413a89d710b6193424784430472208a07fc039006a006c55480ff17fa040408b81070a2a2b442b480db01fa15d42274101803603fc01c83d7037a358a07fc039006a006c554809501ee03fc4588117109631da07fc039012a00d400d80ff020211d456881099d220d5456185c90e8e146408541018b5a3b3207fc039006a03fc2d1889881ff006c01c803515523c5407f81f1073a040456880db0e320422080c01b15523c7c15a84570a2a3e0c08085c117d2172c4f28baf145507c601c8035003631dc0dec76f02231464083c7470b8103fe4fa89f313ee1b2c08340679e3a265201ec405128216344a34039803600d407b812500ce03fc01c8211035a2b4423c828708ae0f7c1e8803d0d9209f201ec01b01ee00d4092836d007300d463b86c90036395c07b8125007204145688457037a00f423f8287063a0c8c1ac821304721a0478c8a26807b006c07b803500ce31dc36481f7024a00e40828ad108ae06f401e867b020328cc5b58a26807b19ec50e403980ce006c0fb803518ee1dbc13b86c91cae03dc07f8125031607c40808d8915b215a42668b45167e036c07d81a7007a15d42d683370b862b8453c874d050609c45668f2b06c20a04169870f050a044413e8edf00720c4c5c68315044e303442e89768223236c08841f180ce006c01a8c770d92395c07b80ff024a115c0f8827d050f03ec720427d84fa19ec142d0411ead09f633d89b683e307c403342778d2635ea0f8c03500361dbc07b81250e8e3ed20dec67b13e505664e4829d13a104fe50d8d2313b9047608e89ba80cf00d400d80f7024a019c0d681a91f7e2b42092c0111f1103fe83e86c104e60e4c6fd8a7b01fe31d47a940ff87b63cc400a8f5280cf00d407b801b098e31da01ac067006a09da04cc92b0aa1014636b8d14806b006c01a806701321bcc70b877511ae07dc522805900a203fc4ff89af140e27144be88b3140503fe135801b01ee1bcc70b877511ae07dc34587570b5e2b6c07f81251392241419889cd139625dc6d684a509961bcc27d829b116a29e43528f4f0172144409d8a5d01d2149a092cadb00361bcc3ba839d1c2e13ec0fb868b0b5e049409f8159125228ac4c488f3067a12940de8b6082b313ec3798775073a2b6c2d78913067a12941bd8b611a26293470f884106020b540648d1f14ba07943e8814906c904fe56d89211466289c75b8985198a3914689813e824b24645108a1b024a2604102833d1a1e197c358866f118e3d9207fcadb136624044dd89b51ebe25d2028c9c3135a0e744bd885b01fe044419e837b149a07cc1a8830107ea0b4c12a825d017e06d418c804b0b4e0142088c9ef138625ec6948940813302644f5801b01ee04445018bfd05f20f7c3ba86c9138a27fc33e82130646036c07c8943160225f2088c067013226bc4cb80f705f2062c4f58035003607dc50389ff119e24444458a451402016450181f1073a0f446fb82110222271423e8333187a05644ec862b0b9107c604c801b006a019c4ff81f7140e280c4d789eb1cae346c4e2415996a6111433c8fbd1f6503fe4d689c316c225ea04cc03500ce02640ac86c9003603dc5fe81f7148a09f41358adb01fe0e743c783df1b0e39a40ec80c30182203469a80a5198a0cf468984a5027f2fbc52640ff948a00d400d809904fa019c0ac86c900b20a1409f847d050e1b245fe81f7148a2a9c33e821301fe0c8c04680db01f216a4140806d168a1a6459f81f1094e07cc4e08b6112f10a1e07b8bb0827f2a0c09f4285803603dc061876f17fa0a144db89cd1f2a26144548c1d06a2252a142c747049509f65228035003603dc04c806702b21b2402c8bfd13de36dc4f989c307be19f432782130cf6) (q (ReplayFast.packedGroup 6 0x2644064127803e0e745a680a706463b22037cd59007e3b8400980150022006c6698559073a007c0608f7b0a6220f4408806f10a63a9c1d4873d022e030c093877903b209dc78785f1115a317a093c03f1dc2004c00880151fd2007400f80c11ef60cf429880c31d4e20f440880310eda22fc42b86c908b2049c3578e870f2e05f2037c01f073a2d3405383230fed00fe0098011002a01bc00e803f03b2007c09f8737022e1ce442780df81861b4c06f413f80de1d5c37e406f84ae00fc0ec801f0eae2d3400a8013014e00443c184a704ce1b2437f873b008201bc42985ef0e72213c2f0813e894f22e41ce832284cf00fc0ec8f7b003e03043ab8737022e1ae46ac833d04cd095e01f81d91ef6007c060875706120ccc1d583e501861cdc08b825702661ae403786c904cf36bc3c185e100161d5439683791cf101be00a801300221cec02088530bde1ce4037884e84af03041d58f7b066600540098011107a00c4369804106261ce40cc867b0cfa14142ad82270f75037e00a801300221cec02088530bde131c704406f94c6382201fc2570eb6007c0608f7b007e0ccc18883090022004c00a8739109e099c29880c30cf2129c2ae80de807f1cdc08b80110026005439c884f04ae1d6c3ab801f0182099c36485311172030c00586d302661ae401f832506a2328c0e183f900de192a133c75904af007c289804181822d3400a8013014e00443b0839d07560c8c45c401f803e3b8400a801300221cec4298391002a0044009801f1dc2010439d8853109e099c25d8117003e3b8400a80130022002c2d387610bde41f417682568b4f007c1ce8eb50ad7131435f85e50b0e2f82289c5ef0bf6049417c425784ae22fa25dc01f1f01099e00f8ee104ce12ec08b4267803e3b8400a80110026010439d8853109e1b2400a80130022409c6ea858681bf3d4c17c40418a26007e061801f0b4e217c00d8cd30ad6076400980150022010465188bf1bda3562020cb4d0036334c2b581d91ef600540098011007631ac1a9812f0b4602fc17c88bf0b9a393200fc5a710be2d34053801f0ad606d40208ca3002a004c00885a710be35645a680a7003e32c42b581d91ef614c441e88110062215c13380df117e1a0c17c80f700a20072020ccb10036334c0ec8f7b0a62004c00a801100823a2417c8e910bde386445f4267969a029c00f8cb10036334c2b581d907d23dec00a8013002220f44088031046e037c17988bf05f200742e682668b4f006c669856b03b214c40098015002222fc2e68551088a20322b5c5a7002a004c00887390e6e1cec427811710a61e1c1c88177162514560098015002201045a6859f0ad614542b845bb8a821a0c25745a79dc2006c6698781002a004c00887410e7a214c08b83c707221db472d8a630d2a2b943aa458385e61a0c62d4257802a004c008803b014e096c12b832506a607cc6ac8bdb1945158675388888a63004c00880150aea2cd47bd80130022005417c857b117d145666987391799144e39c8ee08a0712e42db44c780e209cc74944bb8dba030a253c0150026004442b801b1dc2030465883ab0bde3dec45f87611c52006c77085ef06661cdc718858d198a0eac3b087ad18a6004c00a8011107a20440188d591c3e2d7c5438cf70fd21ff43388673160a2f5411582df10d21b8c5b88d20882b0e4420a875489472dc474e8ea107f5127e1d583130ec2036c2f78c8d0cf511f6464886304a5118e00d8999138e285450986e911c5113e48a801b1261112e2fd85f10887269c00d899887ef1ce44d3439b86ea0dbc0d48b76871f349c64f8fea86fb23ac4fe436d8a7e3d021b3c9990756271a1b1cc9f06210d8662c89ae866f08c43af433593762bd44db43318e6e1ce45094319997633344df42ad8d6235220dfc5d1037d0a86213846a853b19cc3868b05051208ec76e429b94b22832142ccf3063e0c7430e861901550a060d7827684fb1e6c412855f0aba1e34002846c846f0d4c025823704b509de318801b0c6509d6316856884e30744533426f8036002a133c5f10c4909262e682338be208ca121c09701260b9c12d80ab0831022e1a1808a846715ec6218f0f0c8a10d458e422d8a26147c33542118ada03ec09241f790ce15520f8cb3d146d06f60c8818f0625044600d8f670222006c0de8159003608b41f485ef03e208f439b89f5113e23844928a1f134228c42c68a9500a23afc1dc89871a0a1abc6ba8a850ac107c600d8a3711da269c51e8a251dde27ec7918b3d152a1a9c23f867b08962fdc7cf852501723dc4386843f05120b74627846a837b006c0ac81110c2e184c30886370bde06f43c3873713ea268450281170af63d8480d83910786075c1b782bd083d06f600d85af115623b44988a3d145e27ec7918f77131a3dc43538bf70cbe21a45bc411180363d9c00d811102b33dbc52041118bde04443088ecf0bde006c51b88ab1262269c7918a0b167a19ec456867c822317bc00d81111d9e269a088c5ef003604442ac8ecf0bde006c51b89fb115624c451e89d5145e28947b88f23167a2a62088ca451d9e28dc4fd88ed147a28942258a0a820327142bd89c281ff006c7c3405993f62ae4517401b8036040402c86f31a21016602c80ff00361854080876b0ede1bd40888f7a80b3040400d861501fe24bc02c41098542) (ReplayFast.packedGroup 6 0x271c1d289b0817b02f4046473380361cca3a6cefd0c423a5a08fc98f023e26b23a5c76d03621daa2dfc98112ca16fc4ee47339d8e30ec4dc44c18ede0f44005432183ae1e2421142f781263b12162c2eb079e108207ac0f512c60b143a08958858b32fc65e83c11cb203d44b182f7058a09ec61442c5997a03d419282c485ef09e461442c592c608d4044874c81eb13044aa8343126a32fc65e8325003608544ac83c105ee005c07a8afd058a0c8217bc4c1003632f465f8955042a25641e082f70e661d2c773815515261e343d3474b8982006c65f82150e951cce260801b197a32fc10a895905ee1e1484942f7898225541a18935197e32f4192873305ee006c10a8959072223340aa815d0f4e298c53c878e8f4f006c4b8879d8e6e25aa3c7ca6d0f1b31d40ef905685ef1ccc67487330ebe08544ac839105ed1d7e3bd8bfd191e187e32f876c85ef233417b8d0701ea0c72260c955068632fc65e83250f0e187a162c2c504690bde20c82f7052a0dba17bc4c105ed187e49a81d70c3e1ccc210841d0e660a7c72a875f0eda25c23afc73b0e970e444ac4733879a0f0484589708c3f24d40eb861f0d571d2c572461f83ae1aac399800b0a7219a4309861f12c61d3639c89708e970e5c60947498eaa0ffc3d9473383ae0f2c14985e90a7e2fec33446ab85d63c5a34ccad51ade1a62354c1d70d47169433641b98c8e06e4322469f8f0e1d5234cc61f00151a564998a5f1856002a347c97d198217ec00d898c8d0326c439d8a188cc306c413b46218c3e188232fc51f04ed1886310800a8cb30d4477846338dd61bb4005463196fa35c219cc7a91a6237fa183c3391c35022e2ca80cf0d6615540678343005219bc045830702e637fa317c6d5211a1c2a315c791087a2a1a312c68304ad185634e85190d4116fe5ad89ee8b7706c400545a787a6356a2cec095012e0f8a1f2c5cd14310a7635786b3053906a61ba836f03520f922c9c041142115ae1ed83d900151586317800a8a8f1cf44e745318e7a28e228ac7371425144e4bc857912f912ee0898ac30119129e13d8374849f1e24127403f87a20f3c01f403d807a3cca243c59d12a227e42c989e6871b06bc6994357878a002a126c24d0845024603b85ed05da427a047c787039e303c20e408d811a0244047800a85f3075c2d28c6a85271e1c545841c84cf157c2ae80ef010211b212bcfc306ad082614a82f683b3169402585ba827f07f4001802905fe05bc66c41338e761d04096c9d50036271a095c04b19e603f43eb81a515d501be786862f0c5a01ba093c35315bd045e2c08646820f002c30f892e81bf297c4998ecb01870f7c00540c1938e366c4b140418ec21ce43698a1480770cc46f78a18806314b45d5401d996a151a00ac61b020d004e64289f08017002c061401186060bfc0b782931ce5003617f86730cea0c0c0b78293090d002e0188ee100161d74006803f00620104770400d801600c43ad8ee080170054008801300de22e401d803f00623b845a68737022e1ce439d884f10a6002c17c800d024a2cd42f787610d921b4c09986b91bea1a6c26285bf06b23af41ba812d025609cc817400b80623b8400a8013002222fc00585790eb22a9a005c013002a00442ac80311dc21cec4298739109e1cdc08b885f0016076413b85fb0ec21b24263907c801700c40088013002a3b8439c884f00161cec429803b007e1cdc08b85e1003a1ae43c185410eaa0e4c7a0401d8026005400880311dc21ce4427803f0e6e045c00e86fd01bd01be7bd803b116e00fc060834700622e8c770403f80623b8401d88b71ef635641a0803f19622a543ad8aae807f0044009801500623b8439c884f00de00fc429856b071901be0188880807f3ee4018c0150026004442b8f7b0036334c01d88b7107a204401888bf1ab20d04101867514e61d0421f885317163a9a01dc013002a004445f8d591ef614c400f80c1024e0ccc01f8ee10036334c01d85cd03b217542e9806f047200540098011107a20440188c810e32387c3d487e3027e0c0c2aa81e30412219c22280eb10be145417c413f807e3b8400d8cd30076175400a80130022204441e85d300de007c0608f7b024e0ccc70f8a870fb21c642e681d90ef2172c067854f048e0fd41bc82fd0eaa1a9433b8856824f00fc770801b19a6005400980110ac100ee01f8ee10036334c00a8013002215846ac801f01823dec01d806f0a62004c00a8011107a20440618d1d0aa22efc6518c81044e381c17c80150026004459a88570b46111442f403b807e3b847bd806f003e030429880150026004401d8b4d024e22e475388531ab20cf41bd8e530aa6328c05f83511d8204ba093c1271ef614c400f80c1066601bc1f983f50326154c0b48013002a004441e881100620c441898c89015e030c1128d591c3e04fa093cf7b0a62007c06083330aa6004c00a801100de20f4408803102de049c1888313033202bc0618227044a04fe69e85051581049e00f80c1070a3562037c013002a004445f801f01823dec01f8ee1024e3a9c199806f05f20e7476585310036356400a8013002207646698811006211642e6813f07da0fac323864d0bde128c74b8132827f00fc770801b19a6007c0608f7b024e3a9c199806f05f20e7476585311ab207642e68553002a004c008883d0062)))) (q (q (ReplayFast.packedGroup 6 0x16c40fb89bf177603ac083898e8e6b15ec328887b120218dc4d889b50cae054c46382051c5e19d20a9c57b00363e1c2f089b5137e194448088c11c9a34742a8809910ce0de433986a50eaa099c2ef81528caf1fec661465181a22de2258c73b136a12c42cf85a1135624ec22288b089631d5c7c38cbb0bbe17842e184b1153605d4333874502a512c65738cba88a70fa465d87571f0e1784089873b135a15d42ca905d0af624ec4d78dcd0bbe26dc137898f071e3f3c2298959009612c425685411175092e39d8cbb12ea26f44d687870f0626a44dd833d02a615d42ca857b127626bc6e689b7131e077e369849e82a732ec2f0873b137a25d43ab8f870f0e26a419e89b504ce170c3c189bb08b21abc81081df0c6e21ec48088c10e72042c358871f055a231c06480cf1a4615446ff893b135607842d28153049640dc2b680771cd226bc13682ab0d3a1b2443a8871136d099e39d878713520cf43c189bb08b21abc31b887b1202230439c8cbb0bde195c3088651053226bc4c7857b1776042c06d86b10e3e231c6a880cf1a4624ec13389ab1142256214cc9b3197617843ab8f8707d20eac3b086c90e6a1e0c35c875503be0de462289ad0d3a3db414c80770bc605e40c18edb017a00dc06d8bbb135d1cd61f483091e49167619689748b0726f44d58591136a11147de8671136a1ac435989ab120221ec463858b0a5a2a1c3cf89b5088a1244539897504060d864588044803f0bcc2a086830b061cd43628a93153a093c0ea851f17ca107c167801e81ff189c73440cd9366263c4d689b5137a25d42c680cd06c225645c38cc51aea0d04339887b12023ab467b868b01fe3b1a1b0c9bb135a26cc4de858d12ea26d42ce89bf00361ddc4d885cd0ebe154c067893b185e26ac1b08683009608cc4d7475f806a238c1a683cd15aa1bbc18e81af003d16764dd89b3137a25d42ce8859067a26a41798739136209bc3af88b31d5226ba2cec9b3137616741a6878505e61ce44d8826f0ebe26bc4598ea9063a106c21081050732076a459c78507920f2c39b800b13721ae4628475f935a1ce44d8834d18b21cdc06d89b90fea0c7435c83cb1c26002a2cec9b3135216744d789bd135a163462c85fb12ea26d46ba8901118226dc56487371a1622ca2cec9bd13661d5c4d6858d12ea26d41b084450aa222c42e585cd127626c41a880fd1d520c7c2ce905a86c326a411c89b310f624044d5891712760ce61a8815f8b4604aa066c9b3131e0ce406689b3067225644ba89bd131e216419e89a902be26fc19b83cd0ef62b5447b875e82bf26f442c8325135a057c06d80fd06c1057e18f8d81136d03364d689b5137a25d42c68d75198a2564380887b120223040af82050f32201c06680c91a3a0c0438f85cd07122d044d889171356006c49d89bf117e26dc4d786d30bf6357a066c901135a26d44de89750b1a35d443d8cc502be08145af81fd118229f46ff8551152222c42e6893b0f720d444db86d315e23a1c10980cd135d057e4da8975135a21ec48088c10ce619d4156843f0fe60f8c53e802902be2d421f1c0c90605057e4da89ad14e626ac02583510ce61acc3528bf713721c044ba887b120200341f489b70ca609a40f4821306360c7c23e8f6b01f21a741f186f302bd0ce64d689b5137a16344ba898f10f624044608203068222e44df8d75118a232c4d78e1b0bf60324133cda10682080c5ea8a730cea1acc156843f06721f1440e8266919726d438088c5127622fc5ef48c58682381245fc0fd0b4615bc45dc457066922e64ba83411b6226e44d68da1131e21ec48088c1003626c408389b3058e17346ba8ded175e154468e89b70d5e0ce245bce950be2045c0c7867301de1f1415641078ef2041c52f86210edd22d661f86f31de918ae339867103fa18aa242c5a119e5120624084850aa122ce5698cdc8b1f420c5f140f78af603da14ec0610539047600d811c86c70c241b144418b2211020aec597161102962bb80a482a3163c740408d82a202320abc1570119040e081808c81af035c04640d982ba0232056c0ad0119006600c80d882c300640b04017802e0582458c59516c9229630d85688ba717346aa44418ba6110234cc78114be1a62450c04b14a52266303889181da2eea444c73b13611fde3fb89f2909f213c4b943df996e15a2168c27905a1041e52f83df020d218609989a88c63108c430841c8bc7178c318415382a60232440c56d0ae6167c23c429583ae169433240bb878239644668391085e106c20e840d04120a5403b8aef115202ec046827f1a0e1afc84281de90bf156431b85f110be3d0a1dbc3b70f5a1d82431c0bf1c4521861608ed4850b03f4142485f8036285242ec7411375216e03f80810dcd215e50e8d391449214e0e0864a909f25dc1d5898c8897266c22589969097273c39b89d48df70f6c005411d87ae04743b6851f1e221bec1bbce9f059237841bb83950176058241ec61b0ed520c636d828c90570bc414c8be4902718b466348118de61bd4005480d96c6276a1f2c3e513f51fde4a58a11143a37b44c2474d9c4e030c3a647e78e8226b23f2ca651dd9196e32d86aa8fc717a454542eb85d63e2a3f0cc410015057e7b1815e8f8701d403885ed06d11ede1788c6e8f4f025404986fe8e671ccc7c3478f9c4e1d3401a80c28f1b) (q (ReplayFast.packedGroup 6 0x11461bc8ebd08a220147b8462984060d0460a84f50f5220243d0862907111c9668e8a19126222ac45b8a0a88a3131435f85e508a1060e151818300ed1b36376869d04da3c9a2bbcc430aee10d43228bf50ab90e6e1cd863586de0f541e9800a8967025c049863485671b2c50841e7942a1b34509413b82761c6c2e185c70a2e002a09dc15b158d044600d84470d1624c4455898d070a0e1c0888b5f0966079a088c01b00b2111c22286a70d161c041f48379126222ac4768385070e2f544b8867305fa219c1598a250f16163448b8d1d12a6172c3aa8c4b0b82171c6f981110276321c1a880b501b6324a159c01b126222ac2d786370bc240ec4638e4d1415079e3f98a370d4e2cf433e81e70d210a26385871105120acc542412d8be217ec096467788c22702330c59b0be23a5408781168b1318842c4462d8dae35022f1c76d0ed60f6431045df9dea1d2c209800a8b3b251406789ec8b131bec3b745838c3a23ea15cc67f057219ea2bfc5a300963d145e381cb19e632d400545618c5a15822abc78905e6152e2a08ca48a8b1df461985438c421daa277c77f1f45136e3138623001512f63968c510dfd12c62778542893f335425e445387920f2c005442b8c421dc20b0c161034e005a0b0d037034e05821dac2ef19490be636a87031cc216220fbcb5f055a081433b40cd937a03344d589ad0b2226d42228551076a0be44df801b03ee26c21dac0cd135626b44ba89b5040a29ca17cc8c1120221ec06689ab137a26b42c882f912ea26d4222855111621554064832116821ce439b858319ed0c8603084e309b618ac6818724850b168414242f992ea26d400a89ad019a26ac22280d1137a16444d985d90aad0a663718ace807f1dfc374876d0ed61a6c28b803e84af0d3c19040cd936e033413789b1002a0be207fc541195a007e3a8801e819b03fc4d789b7137a21ec48088c1002a0be44d980cd12ea26d44d689b1053203dc00d89bf0bf60eda07fc9bd10f6240446080151366033414c80ff07d226d44ba89ad058e3abc32b800d1aea13d40f98b8710120e247b683010b46241c1a9804b017e032404c81390a22172c20b840f0d4a1d5207fc9b7076a00540668309071e26a44d9847f136a03fc2d189ad127626f443d890112ea3f3c48b40ff937a26dc1da89bf002a03344d4873713721ce44d88309071e0a6424f86c90da626ec35c89750d3a384c64087191f9e232410980db12b2095c2b682bd01fd049e0eb8789024d0a161a7828487c31ae470643b5802a006c4d882f9819a26cc4de887b120223044ba89b5135a0b1c19685cd0aa2154c68e873d088e034443485111d5e13d46ff8cf70ff20894329826984d207a2037c03f00de1dba14cc59d13790a0e72685511a3a3802133c5170cc1092e3008e7a83ef173400a89b282a726ac2bf89ae8217075c1a7842081bb1a0c61840158e6626f44da80dd0b9626b40a989a903ee26fc3bc8975020e263c19380df1376348c4d58459177e24ec572828310f624044608637002a26bc2bd81ff0cae2d7c54387d9038e3a743df8ac9136d00563bc861b1d96005414383e081bb07dc4df877902a626a44ba8107131e0c9c085890111821d541bc89b5135a037444a830110d202647b2905d0ebe26ba0fbc10b197626f40fb89ad049625d44da82670bbd07de0858cbb0bc226f40a989a90e722404460875512ea0de44da833d135a1cd418080dd135e1844229809882a7042c3c38153137e32ec2f090210eaa2a2c1cb84c50bc6402c73441538f0e1a2c14c410b8d161ae43608a6d0d7e2b94085878703aa25d44d689bd02a6263c19681f7137e0a666b788b483ef32ec39c90210e6a26bc308854482a7042c3608ae50f0e25d453681d5136a1a9408389bf197640842f18bd51cd221f44ac410b937a26a40858107137e32ec4da89ad01ba25d419e8153177e26bc6e6893a821726b44c789bd0b3a26d435c86370d4a29b40b181f70ef2042c1ce831104261b047198673170e25d433881f31202230406e8b411b4a26ac4d78b8304ad07de4dd89a90ce219cc4c78901118226fc1c78299076a0cbc4d681990c06111c676410b8d4a26d44de898f0b3a1ae44dd89a90ce219cc5368163120223044ba8205021626fc5cb89b7135e18bc0ff8ced088e26b2085c87b1202230431b8739053226b42f784530215037e3c786e90d723fa47b5874b07c103762e5887b1202230431b87fb05f210ac4d784450a96153c4d58975096224ec7b6885917b605cc14781f7118e1ce42da89bf016a1de406f80dd131d12c62588cbb137e1de430d801512662ffc73444b192ea006c30884b1137d10ae43d89010c6e0be44d788710b2229cc7de85550ce20a444638739137e25d43bc80df05fa047c2d0842a90e30be44d785cb135625d43afc8b112761d7c3c38779135226fc133845309611d7e2cf875f137e32ec3088da715ce170c0e98a9a8ebf167c30d8ecb1c962ffc5388568885721ec48088c10c6e05c40648675040a07f44638b5f14fa1ce42d9842b137e115c45242f990f6240446086370af60be47de85550cea19c414888c716be16c42ae8d5112ea07f453e8467136d0be62e584450a9e26ac4ba875f06820cb419e885912b2263c4d485a503ae1e1c17c86670cda21f40d785351b291d7e2bd890111821cd432883030e72) (ReplayFast.packedGroup 6 0x1ba41398077034e006c0498095147e285c511874713f201f4216844d1da6279c0188a0880fb288c27c84330a922cbc22b8a09148a1e92036c27b04e6055c0a684c300ed00fe3c286b91316028403e8755007e1a6c3508633013e29e404e84511056082c0368b2e807f28d435c803f1cea1e1435c898b014201f43aa8a790bce0ef4366809d0b720bc40058b2908a22cbc10540a18f0a1ae403e8755013e09bc2f28a790bc21eda04fca350d7200fc73a409d8f0a09bc6a78a7880fb2a2c1c889bd00fa1d0450b407d8bca161a03dc6830481008602980210fba0122019c053004200cc544405380a624b203cc6cb0e150156166823680a7014c48488d700a9015e3d8876080ab247402989090afe2432029c92101fe2414029891900aa113c486809f0146163445b4055813a015447e4053920a027447e8053126201561d5842a80a702843c1807d00f601e402b805300aa13bc48080df116913be3be854518661bbc2c440a1920a24a4277809d11fa0284051842b073e0eac48089310ef21c3c36485e289df24a4482809d11fa0284051842b073a0eac498870f0d9213dc3ba412b85e604aa07fc0a1014613bc07f89290e1e1b2436989310ed61cb427bc5ef1e0503fe02a805700f201ec03e8053121a13bc46088f5013e028c34180ff1232163432685cb0b9a24542278587116513be3c2877b125222e4498401f803e155a215c42b108104ae1a98902811b023403b409d8856028404f84ef120a1c941fc839d0256230447a809d013e0c6c1918351119504ae0958879125104ae03c807b00aa01f40298057118223d467a82130e4a04ac3c1878f1262243446c867d17321b2449284f707c31a0c2a083e090f301e403d805500fa014c02b8cf5042604ac45d8a8111c11c9645f88a50256373448a84850c3621e2095c4ef118223d448c87250aea166c2cb858111e22424488835102551c96277890511f210ac46088f50142027404f8cd70e4a24441fc839d1d522282465c0db1f9522d639f8f5889ef15fc48444ef89de13dc45a88bf9196244245ac8c111ea3aa4452c8f10b2a243227bc3c1079a238a277c4f7126213bc48c88a5078222d2452c8f90856233c46088f5013a027c08588a1914223c227bc4ef1232230447a8337866e18845fe44ef89ee10ac04e809f014613bc06d811911e203f44888e95117e113a277c8c111ea0d342778b1b126113be45d84ef125113de2c6890c89df027c05188a511e213dc277864a914b23e4215809d013e166c450c11b019e2432392c5f10bf6113a2bfc09d01461114248442b91b615fc494842b0ef622ec498442b91f21c942158919118223d41a1832d11e223f427b8cd70aea16042cb8911121203f4754840711411c9646987250856246404f80a309ee22947e68910914b10ac48c84f70afe24a404f88a519e6168c0ae8908914b230447a842b11d224c446088f501fa1fd426d88a491d30f345fe876d0072147c32f88ff1e0115fe215891911f20d0c478832d11fa13dc2778cd689ef01f403d807900ae014c05180550bde2ff449885fb1222243407e8cf30ae6168c46c8457176e2422277c8c111ea165c2778683121113be46088f50b02165c488857f121110ae21588d2858b14fc3c482c507a21884005866909ee13ba467c8bb125110ae2158725919e23c2215c8c111ea23e419e890503ae1c944948d870d9223a44988781079a21f421548e98da62482392c8f9067a241446088f50f12049c39283c111c722d449848e19262041c49248db920a0cf447c48d78b222432469c8fd065a23e2467c34311f1232e2bd890c9183349449648bf8bf6192a45dc07900f6015403e805300ae33d445cc6d31b0d22de2e6864c916b1cec48048b38e6e3d62452c739122921e639c893090e3172c3aa41a18342191a42cca250b1a27ea3afc2ed00ed1d2e5df89528c3b1874005426d84da002a085c2f30f12042a39ac7811bba1e043968d6f0de6002a396c76d0ed60f3c31045439ade18cc6ee85428e4b0d04196834311ea23f447882f3079a042a144c58d1a3a0a242a846cf81b20dd22e9c9710682290a228c15b15790f9629285f30c890a266ba8dfe82872894339867102860a244c6893111da21e44fd42898bb227ea0a1c6710286111c4fd4143948219c4339811107d2289449888ab11da263410181fd040a0a245af8a870a5a149440e89fb087e21a443385530b9a18e432183e508d628dc3f480b917d219fc3df87b90452050c79080e703390f962ae855f01d2354c23641778bee174a0afc5250d9e3e7a088c111148628944c6902913f626fc4ea837b0602032451789d5137e290c6898d0f16c216341bd8a41126222ac47686af03fa219c2a885d719fa2d7c53e8a371a9618b433d84651a3d04463c58a43144a05dc08889fb0b1a15445128a4313aa26348148459145e163468e893111da219c17f8379148640a45128a41131a28bc357858d1a3a28f41ad8931115623b469186570aa22efc2a98d75013227a443489530c522d7c6ff867312e21ee435285af18fe0f94184835102be1c921f2c9a70352097c0f48225146d04465218a2f13aa29044c686a70d1624c4476833d152219cc01d8111060221a44fd411186b604444fd4177948629042e58a2f06b627541f289fb131a40a4228875502ee28f47b881111009))) (q (ReplayFast.packedGroup 6 0x5243e987d50f9e161c24f82ad087a19c211dc88f0ff21fcc24b82ad0ce2111c4f640af86b60c6450a835b015e17bc3128a0d0c3622f44fe40af942a0dec1ad8a17067a16e441f8999073e22f448c8b61060230f45c68e1f07e6117411d80af021e20022dccb59107e266216cc1070e650796387870d0522137422840d58ab217bc4d8837b142e0cf45068a45197229d42fc88bd142a03541ce83a10b721dd436481e507f618ec31e8e3c83cb26c41d08a17067a0dec50688bd142a29d42ac8a4505b20fbc0f284a513d9079650a888f0d96114432684e30e15035650b833d06f60c045b0848b1c3e0fcc69482d5010a1fe406a80b106ca1cfc6de40d589ea1f5428987bd142e223c06a81490e8e07941b248bd93620dec50b833d0e0224842f78319107e24c44cc8a11141a0e7c48c87271f9e17e470f88bd07e524c64d8878307d2037c498492193620fa4312873b141a28643c180df0e6518964d8893f0c4a1cec4908a18927f156450b89b106f60cf43808b6106021cec6898a19124226641cf8c3d171a387c1f98d2904761174057880181e20b7c40087ca8c4b285c31b837b13320e7c19983e913fa29145b08c3d07e607cc109823b05a6258c31288a492431ddc490876d0dd21cca490c97f01860e7450b877713620cf41bd83f305a6248435c89318e7e284a41fce971552030a035c3d700d60f5c31b8e9705030f5c377865f050206ac41f46038a12180c623870a925f28dc00d8a10925b283c00d8a2e925703b4189874383362eea281c5030e8524a62aa8fbd01a5249e13c800a877f02141df49258d96192a30fc61f15a924863d98aa8923f204c48f483f9b2620fc1914813902630cc00585611d05247e35c86e904ce1daa48ec963003625c248cc3a9037a0fd248bc7050c5a06461f9819107f5245658b870a92231a945a08a0e91ab114446a490d86660c0470f871918fa12540578d769213252c19c89e08f3303843cc44a38c860fec0b984a2920f1bd42b049058be2045a481c35318ad24066b48ae491fb0bcc84f48fb9bfa0cbc33948f9815e0c4a1b6c07506d923de34e8bf90e6123d60e680f9026d23ce1018f4682cb1dbc5fd861e828f02c40b281468a9b19d42a6830691e3111c6cf48ef82d623b62978063106923ae1eb8b5c91d318f41fd485f90be28820bcc17902c114a606480d10a510f461e8803891c72edc3818b4091c327747d88a1c870725144d883430705223615b8197111911de23b8c6291bb0d0470d429b80360a6a138c35304e1236e6c587c90a89235e0cf81a7026d069665a828104ee069409b48d386a2299a467c62d19c5099e3b682670d35232e71286208fdb15143f682288d3f2a2c34f48c783622f3a460c497108a1ada45fc6a71395217e42f8a06917b021440182de826300dc09840c387ba030a45dc5131b5522e62878572916f06ec3dd48b5812e0d342298b108fcb1f9451346fb9476261c19689a08de719f451b46cf8dae2a82151ce4b1d961bd437986fa852f0a5c53d82a30c6a1b3c2658fde9167288c50490330be2006c50b4329997a25bc19489a4915b1e5c3c8867a914b28445a789da8a5315fc22742898a26113a051c5290ce9014e0518053051122860298cc88c53014c31443218146014c19042f980a6028c17c41f780a607da141c05301460a0a316c0a300a618b2315c053014618aa446c0a300a62c6214ec0530539022e051805301150ab602982ac893b028c029849c827f014c09f41b9814606e2006c0530019128e05184a284fb028c029827c90f3028c0298dfe8023014c008486f80a63b72434c053115905f6051805302f920b6051882c8c1f028c029860e8133014c051809881ef028c02980f6886f028c21b486780a63662071c05301c521960298dac8b1f014c2c7400981460022420c053150920ae02980a31cfd1ffe0298cf68fef028c0298d5e8fbb014c5a547bf8146014c43747bb8146014c5f747b780a6028c43447b580a6231a288c053014614423d8c053122d1eae02980a30f750e2e029838a8f53028c02988668f4b014c0518da48f37028c446479980a6028c6f2479580a621923c8c05311dd1dce0298cfc8e8f028c0298d1e8e4b014c0518d208d9b028c45e46cb8146361230ec0a300a6332a2dcc0a300a6355a2c4c0a30f21161e05187948aff028c53e45498146014c52e45458146014c3da451380a6028c3df44f78146014c3cd44f58146014c3d540858146014c042449f80a61e6224bc05309e9018e0298062892b014c3d4445180a62a1a227c05316bd10b605180530ffd10ae0298a8c825b272409689c48287050c51740ff8efe204c07f42bd8e76033210dc21b044e25a2104c2bd04110f6e52d8a06877b1d044df426b8b9a16342a9420b8c32187207fc7730015028e84188dc81431db43b58f6b0ac100d601a8560813f26542bd8996813b3e9c4ec859113d500c61ed836f04e60dc40a6807700da032c3b780310e8e0f6c63a8157029a29b434d876f0ef21ba4364819f034e006c0498095190e027427c84330a92115c24a8497026219ec3fb409d89a6109400d8435085a11347698ab3093e193c2aa85511f7a02747798a1c813b014c011826b0ce219f433a829103c61ea43ca80c90a2601f6347898080630f6c1b8836f00da31d40ab814d14da1a6c065876f0ef2) (q (ReplayFast.packedGroup 6 0x26c43c18a0f09de28641d5812513b6164448884451c3e043c4388550824b02444e380af136213bc50c83ab141e1e0c50b8333061227b406a888f0a8204945588e1f01b62ba44fe837d0b4a198c2e58ae50e9e0a0c1da821712c504962a0878313da035450b85750af616545de866313fa25140e981cd0ea636cc2b6812502c21c6a087cab106f23af41fa83011232134c087816911a9037650b89c713320ccc1b386d31cfa19ec18981df0ab627f206ac25703aa27f42f788a503ce024406e8a190f06075425980d50a821cdc50986b907c223da12bca1703aa27f42bd89ec83cf079c50c80dd81ba03543bc876c83cf28542f78091138e28443698e7d13320c2450b8a1103aa27f42f78a150da62a9c04889c70c6e27b42bd867b0abe11a433e8d0b10ea13dc085883503ce000c6a887ed0aa6155467184df0a5d079e2348309111e038c3c881e317b625fa0eac091138e186c50c820b01ba03544bf80af136229bc28a40dd8bde0e7406e81d504ae0f6404889c703ce26c206ec257073a285c161876707ba266416289db0a8203744b18fcf14210b1650b82c30c3627f42f7847f0b0a2292161c25714321484198425783620e7406a862119a6286428b8257142a1cdc6328a1284af17bc38081d58b26286206ac51f03aa1b242f780d51432186c31086f10dea28445098a150122271c4fe888f141e1a9c64a8bb513b6258c0f389b1018226645488f9f0cfa19ec21a852308ae210c43441e7815e25fa06accbb01221b242f780d506ce1d8206ac51f0d92145406a800b142219f40d78b0a821702444e38a17067a25fa048c1e70122095c3c3810a83ab0b3c2dd410b821607540f380910a3e0b0c25986fc85870b140ea809103ce082c1618407083d0b160ea81e70122147c0e7800b0592396418c41d58122079c3b4862105921bd450981d506de2e6a0eac3911d8d02460488a1903ce1e0446188111ee61cca048c78703aa042c50a81e712fe02444b1888907221d545078ae51b62284c53183170a320d5a048ca1712fe0b142e5809113da25142ce8dc0858b1e1c0ea8755072232ea0eac2c503aa29b419842c58d4a1e1c0858a1503ce1b2448a85eb14da1452085c1e702161c5438b87890d862a4c54585eb03aa107c3348257859e06c428f800a821725fc08589db0aae258c2a0878904ae1d543548379128a0cfc4f642578216276c2ab89630b962b944f6839705e228444bf8a1703ce1b245df8a95128a095c4cc410b92fe283c0858963040629cc4f6410b8216283c3c4897f07421d541bc82c5024e167418042c58f12283c1d0875507221a7c17981e7059e0e0c1cf82c107fa0b140d883e6874325fc50b85cb012227b44a2844518350e7e0f382cf039e18cc00586ef00750e0e3c4878f07821a02085c78912fe285c1968341068626644b189450216075c04884530e920b063c484710d3d079e50782c103ce28541c1878907420f0c1cf86550e46107a1e1c3a103ce28543c482c112fe24043aa86a51526075420f82f317aa258a1d0c1e7142a1e2450b897f06f22a2c29f86c30e620bcc5e9896287071e241c18a8b0bd214fc3618669081e1cc21c1c78907060e7c549872319310e7e29f878918161a7c3948f4a87071e244808755049e2a4a0f3c78703ce1cb401d41e78f0e1cb450c8889142e1e1c4f681e70e020b041c88a6f098e0dc4572875509c629b42f7820b03aa10344fe841f1776239c1a6835306f9023613c827300da002c25f84d70119079e3c3872d058228641c184070f0e148c38083c3083e075432e80770eaa1b0450981e71f3e283a1c1c7010a460e0a149c78715160a4c20d81d50ebd02463c385eb15ca17a41cb809085830ffc1608403074228541cf8f688743100c1ff8a19073a1c042038ccf002a0cc42638ae50742138e3c387550cd20754536440787220c62201c3ff1432100c1ab8318878717a4278875486af0f0c1ab44038a6a14344ed87371426283c5ab89ec87ff1e0439642c188121cb450c82c10a460e0c394872318150e0e1698a151aca1c3a160c407058210241ce838307fe1cb450c43ff8e6e284c47382ed15ca19a41d0c5ef0b250e0e1c182c10c420ffc20489010eaa0e7e35c803a8707101c20184090cd6196c33443658a761aa211dc4350aa90636075879082f30ea42a4414983ca1c3c33d84fd0a9102c618489630b3a3aa44fe8a110da619f473380b081ab0b2416685a706de05e419140c18ef2041c08e40b183c61fb2057c35b07d202c43c68a19073e26641d083a3073a285c5b0833d06f60c04057888f0e66041c50680c107f62dec16d8963141e07f406a85ef02ba06340a489da81ab0354508418d9b1e24920a4ca0d142e29142cd8339128903564b18999142e223c3ba81291dae1b24005867d04261fb411486590c5e1fa41c182ac818302c41f78a17067a0dec180816906b60fa43c68a19073e26643998107141a1cfc1d083a3073a2d84057814913b603041ad83e901621e3450c839f13321ccc0838a0d038625140da8a17067a0dec18080bf06a2234c19c8c930aea27f406d80d50abd052650b888f173a14b4148870f0d921dd42f78be709c6113c24f84970a2620dc42285070bba2edc35b40b1942e2d8419e837b060202bc70f83f507e60b5439f8a0f02d20dec44781fd047636f41b2818d0162) (ReplayFast.packedGroup 6 0x15240c581bb10220cfc1b0837d8b1a27b21b0cd6b0c8e113c0b8838706010cfe4bf800f138e02bc4d885ef0332066c6b18ab113310cc61018bd511ba0bfc0b782ac8643191442987fb089d0c6616d8d4b07f606440e086cb119d0b262288de8858b1b5467842c38dc62842151c33d005207f45828eaf1b1e19d427087fe848b11d40054047975e068402383f1048906be26c8448833f1634629851082f71ddc48f400f801e28420b0c5cb00a627b20abc4a50c090526101800c80db1b2c450864a801f285c4bf8091141a223c00789ed0b1a01b40a4839d078e0f041ab8a19133213ec1968fcf12c61cdc38c83111426036c112822702ae18046ba87471d5e283a0abc357073a1d8402086c90f0a0bcc35c8f8b0f6622e20a4c06d001e052401d877b0eda3dcc2b082c91cb505264f68091141a285c0ab8a1500da1634007835b12fe0fa4447806f14321b4c0b080410cfa35d415b8a0f0d5e341424b88090712394c4a28dd913320ee454a8895108205220b0ca19142a283c08ac5ef0da627b40488a0d142e163444780d515ea276c22b85690ae6168c06d89450b3a0d0c08a863b0c7a38b4385415780da003c06e8a190f0a0e4439b8a130d7231d43aa837106de05ec04681610d361b24319867b01962c0a036c06d142e024400781af03ce32e44fe89ed12fe223c1ce83c106ae266427d832d1b72119c433406d8122003c0d781e7072201b41b8836f007631d4319808d18c901b6007839106e201b4048800f035e079c3e187850722067c0a6841f083a2a4c03b841509d21a6c01d406d942e0244506800f035e079c65c878513fa27b42c683910f4e1ae463a875506e20dbc2e5806d02ae3d9454b855c83cf1e141c883c703ce3a5a0d7c091142a003c0d78299143232e4020429987221dec1e38f7303cf1db432f81ab155906be50b89ed13fa024450680a50b1a003c1ad897f07d2223c085842d141e19f443282b70a91003e4f68a0f001e11140488a0d142e165c4bf888f14e608140d7879f0ee615420d7ca73040611141b08a7303fa08145a084450b2e124424684dd08b614a42aa40d5888a165c2968a730ce2080c10285510922022c3b9880e801f283c50b897f0122283444789ed0b1a03544fe8cbb14321dec0f388651592086c4cc83cd17fa187c3b6818b035e1b242a4867d043a084c00789628437014407b41e7942e25fc4d88a0f012228344f680d5197628643bd89fd1d8e284c4ed83e9111e285423186b90dd20cb407b807b0762086c18840d59d8e284c18c806f8ef603544998ddd00dd043e268803681ff089450840dd8efe03742b086f1196503763bf8cef01fd03563bd8694816337846b182790ac102464bf8091138e043c05789b101ba02c44f680d505461de45098e9b141e167c40640dd942e02444e389ed12fe0cf405880d501ba26640f38a110532121457481b5128a167406d906e85330a6405881e70b3e286406e8999142e043c4f6897f01aa18dc44786d3090a25145df88b10b96137c33287b50a460a3214cca170122271c4bf825783ee27b20f3c97f13da02444e38a1703ce07de19e845883cf27b450b89db021e25fc31b888f141e074e35781d281bb286450b8091138e043c4bf833d01621564380863706120eac1898a1101ba1c9c020859f0332276c14c87aa83a7164422288b10aaa300c06483210f6902c6058897e838f19cc5a0832f11d904962638ae48163283c0e38125133202444e38a17067a27b4058810f13fa15ec72280af0c6e223c357844f0f6a3d947268de70f4a111405f859d05fe2fdc4ed86290f7216944b18e4f06a2234c0258135036a036c1fc8bbb0c161eea0e3c9ed021e283c3588b88824b27b450b8091138e043c4fe833d0af604940588ab101d6391450786b10a2104964f68a170122271c08789fd067a02c470f8ab101d62ad40ff857b1c8a18dc44784510fb2071c1fc8e9d0f7614244568a108217065c3a140b192fe02444e381250ef228641d783ad075627b450b810f13fa042c2bd8637111e283c05886af0d62085c22887b50f8e15246f38d1d0ec902c64bf8091024a1de450c89c7075e0eb41b3810b073a02c4507412582160e7406a81f7024a079c4f68a170122271c4fe839d0af618dc4478367075a0ebc3c68ebd141e25fc26980b1042e05a40e980991c99085e7de80d10cde0c0a058ca1713da02444e3810f13fa15ec44786030ce6144c058412593da285c04889c7021e27f41ce857b01aa223c10b87550ede1a9450c8367075a0ebc50786030a2625fc33980b1840602c40924217873a035410b41e7873a03540f3821795ca1dbc1ce809114321e34531803a83cf27f450b8091138e043c4f681e71eca0fac1bc839d0af6035431b87550d4a1dbc50c83ad075e283c22284470c0622ec38841e7873a03540f381f78ede28620f3c3790b961d543528091138e0fac4f68a1713fa043c2bd8e430c6e223c1d683af141e180c38885131c8e25fc0e981f6821f024450a810f133227b406a89c70c6e285c44787830f1e2864085873712fe283c22c81d513fa12144a2859d0b2a2efc44286570f69075622c857b0cae05a40e98e4d0f4a026433983850ffd074e2a788850f6905a62a88675040a1ed2092c57b1c9a22142aa84df08b2113a087c97f142e02444e38333142a27b431b888f015e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f44e4852d0b2e32fc192815d17ce06d42e580a708ae2da424780430fae04bc2b28c87015e171400740a782260cf404989c113a232fc1a18095127a02467e08091056102564e489c5025a158c5538bd702ba1b5c36a818f0d99024e089833d068624f465f8fc106722714096809304de1a0c00789d113961abc4e4887f138602bc0ab4093997e3f04089833d068624f419c81b30492084c089833d197e3f041a1893d0672271402589c91386024c12589d5003601ac05782328127024c0898cbf1f8214dc19e8343127a0ce44e2804b064a02544e1812d148a2724099855d1352115c2558435188615542e580af017e003c09781dd02ea05fc09d4093849232fc7e08231014e044c19e8343127a0ce409683250126030c18e424b9a2e19f2061cfc1073a030c1ea824b2051024e04981128493044c19e8343127a0c947e08cbf063e0ce40d9ca4501b604b42af89c4822706cc7e0897d022601f452283250abe036c18f41b38366084c4bb8349126e3adc7528090836306c428d80a6812332fc7e0823101fa15cc78484db012240a20d9cfc1197e25dc1a482b1126d044e1098eb702262bcc4bc41139d6e084c4bb8349126e044c0d990291a8619f20d9c559003601ac65f8977069224dc0258981148a0c9474a80db12f617347268863120906962e4800e81270cf4049801b00d602842a340939f820cf41a1893d01f2024c19290290e72003c39d89a90e6e0c0c4e741a38d063d14025824913920ce452289c5034a04b412f85230a6e192c00581b501f2068c46b81b284bf012c341825f095e025422b8bf11b0509263418f45009623d42a08af90f060a9400541139f8232fc3418f4500960c94124811311ea150457c87831ab20a9628e851b0e560a9454e866282270c947e08cbf04920cfc814804b0d06260419c88df0d1e25f40d28737130e25ec39c855d0aee003c22b85cb0226243a19fc6831e8a012c3a68339034a20fa124ccbf00961a0c2d285a3130225f44bd833f131a006c124806a867f374c2d1897d0b4a01f42ba8fc1197e1a0c7a2832517921ce4007855f01b60c0e35c8e1300160f5418e42c3890a082c11882b0856715cc2878b2f08f10ac607e8351063d099e51f8a231afe279a125c73b1f4a1d8201bc0370495037e01e83390569028635c877701be1ba455280a104cd037e0a0877d09de037a12fc6831a9905063be8542812f024c04b83d700360ddc5f540a3844e089412f818d08d2119c27b8513103620d43ef852f0e160a3415680a30282368c224425f80a222b2126c69d011a1a6a125c0d7017907a627b884c82f716fc50d416582ca1dbc0bd831b059a15820bdc76b082615820b8c01b00d505860e088b6822b006c3a0806a81ff093431840af938617344e440918e72003a020c7bb064e0fec74e8385051100ee1c9827302e1003e50b8091141a0df45078091141a003c4e38a1712fe0cf40358a1904ae00ec05789b1111e05ec154824b142a1e2c07f8161008227b40fe833d198a014c2e5875506f20e5427588050d9219c441586390c863852020c00f00d6024450a803b143225fc4e380af136229dc1b7839d1422010408a8cb882c325fc0fe8a17001e01ac50a89c7055200ec50c80af136209ec0b081e90d4a1a5c33889ed086a1ea4056843308ae2bd450841e980d600ec00789c7142e0244506897f015e26c413d878b14320cf4447875506f23af41b589ed0602134c29480bf0b3a109405e80db006e31644fe4161942e003c4e3897f05520244506888f02c103fe50b800f00d602443c58a15138e25fc15489db0076283405789b1067a223c17f83030ce60de435286b10eaa172c4f6859d019e014c3148963009606a412f81e9042611f41a880ff133106a663f86a10d3a06a428c86348497285c00789c712fe0aa40488a0d049633144f642a9867a38da125c70102f6276c0488a0d001e271c50b897f067a01ac50c82570e6e223c3ff844f092e018c5ea8803106a20e44b182a905662514158824b075e0d9c1f68513067231244fe42b383861ec42ee81a084970244506800f138e285c4bf833d00d6286412b888f089e1c044ed82b105660b241258512856701ac50c8091141a17fc1618760856301ac50c8091001e271c15889990672284465c8d0a856325fc50b800f138e0cf43938a108553258c341870112fe285c00789c7067a024450682ff056207cc0e1894500960aa41f982d305be0974644835113310aa600789c7012228340e18945037601ac50c8367075a0ce42898a111cce27f212bc38709160c043ae8d8e82f701ac50c873712fe285c0488a0d111e057c4f6417185de0aa20afcd75198a2d042228a731a460a4445882030ee61ffc3cf852d214101ae00789c7142e0244506897f015e26c40af8a150eee204c4fe89ed0b1a05ec5098a0f067a223c035899903fe1efc508415f941e25fc00789c701222834057888f0d5e05c454886a70ce607f419f82570706113c0af82b304c90e0e0488a0d0566341212bc97f142e003c12b89c684cb1fcc4138265096e1a4219fc6d1154105c65078a170eae25fc00789c7067a024450680af111e1ee44288a11067e0ab41c3848b03820c046a583fb122e05c4384867b0f2a192219fca11111e285c0488a0d001e271c4bf833d141e1d5c05787b910a2284c35780b9058a) (q (ReplayFast.packedGroup 6 0x1f044108eb11251057663985fb0b0214b45eb815d164237142af818f114220c43664341868201aa1e1c35706e10c6e75e837085eb0b1c05342cd81b20df215fc4850b063b64333429f8a821cc4395829f0d060bd2090c7830a823b8c15f854b0e620b3409042bf8f06150477182e9057e04862a0878306460c6c1ac81210d45069e0d38322849f14e4127432b865625421cfc4311af10e5e39e8a3a8037006c521433f83f60df2143c377067d043e679856d050e043a140c777107e0a045f541ab9476044c0d5434587820dbc701842f083632447c8433f86ce01da190c78505e6098c25e430f819e0cec1a28bda841b1e146dd41fb867e0a7400541ab8e6e290a09ec1c103760a22089c01b1475041e4e888bf139d031e50286a71401004e00989f6816713f4236881f104a20a43e680ef016616dc39e84d50971025e0898981130605c404b81c512f5025e0d580db018e1b2404b40c782e21d044ba81131302262c4c288730cfa19ec10980c70be216044348c2312e5025e0b8874112ea044c4c0813d014226244c1898b020e261443986d50dae025c2f785f70be216c46b18545018e25cc4bd867f061e0894135858d0aa210fc47c8586812f05c40898981027a02844c489831316025c4bb8107130a21cc10685811e1e119c0fd81af031e065c58641af8dae1b543168513102a06bc33886b30e060c820fdcf0f08ce160436b826b175605dc6298d510e061b2c31681fb0b11083609e80a11312261436b86d5022626044c5809712ee05c44bd826b0b1a17340bb8bdd11b506ae0b887410226260409e80a11312260c4c5809712ee1a2c4c287570152031c33d82b90d921b544bd826b0b9a06ac2c68551087e111c0bb85ef0c5a13d43e88829028e140a0d5c171020e1d044ba87751ac60e741898972818f05c40d58113130204f405089891306261404b8977131621cc4bd826b0b1a17342a8843f02ee11ac0d18825103a031c27b82ad017106ae0898981027a02844c4898b02e225ec2c685cd07c9068e235881f104a162432984f6822705c46728779027a244c465876e820f04f404b898b1f82041c08940358eee00d441f417f8dbe2b3a0b0c52d0b2e338c385870f05aa068c22f817f0bee15143d081ab02c2070c6c890a08357193460285d10f75068e296870f05aa0a346718597091e12246c8882302ba19342fb85f30ba200ca0bfc52d0c96173c0b0413d8036261a08accff024e0ca204bc77b022a25d41e3876d0ede147c09e88cd012e06ac005413d822a25d41e3877b0ede1db40b8813d0e7a261c4838298827b244c765813d12fa05fc4c290450d920ffa09ec1710f021dc44618811027905fe4b986210bde262c17381a306a605fa0d1c621079e1e042f7898b0842075c0bfcc83126d04a638684dd0e1d010e4bb803b1f8232fc1a1893d025200ec7e08cbf12ee0d0c49e8043064a05fc4e085a5034505fe01d8fc1197e27344bb8343127a010c0bf8d9d149208344ea8585169e30246e281990cfe0ae43f6800301c5083605084ef041905fe22b8e8b03b219dc4e2404392ee0d0c49e8cbf1f8200ec021812985862712021c97700763f041a189cd072e27040bf89d10086376c2f7812915ee27520bfc9d1127a0ed44e28aa70d921b4c0bf43979f8200ec1cb839e876b082c24243a18e720c0a1cfc9cd17520e7c0bfc17f13a90e7e4e68af513a10e5e7e0803b12ee0d0c49e8325197e273422b8e8b0202270c09989a90182275468b867d042604fc21a855505f619d44e5413f8b4a012c254853b0a6a11f475e863480bb17ec09f405b80ba016a126c4cf0499077606e81dc870716bc2f640178b5e005a007c5c7001d0df62e1800e81b3036400743778bce003a1b5c5bd001d053e0a7800e82ab0554007415b82b6003a1b3c5e5001d0cfe313800e863f185c00743038c26003a177c611001d0b1e2f0800e854b132c007429d8c46003a14bc4cd001d09ee262800e84df2b4c3df413f8da61fda02dc05b05390006000813e813302642a941e5804a079212fcca90c550636076818c84970d3c3f04187830e2aea124cd011475037e06f8a448467008c29442318f0e1aaa013c02710f1081e012886e8013009c00441e787922fca0eec4ef03cd030627780c0803f1e1c00f41c58b9a30ba0d9c59f1b65023613d808c83632cb4453409f813e26920bfc7790bbd05d61038a08820304044e94157858e26f209dceb7146904be44e8a3a825b411c4f340f58e3a28b2061d01113f1025682e89bc81273ddc5214091a052290a035c0f512dd011658f88a68087273c425801b80361cf4035403b82260cf44e68113067a00ec02189c502260cf41a1893d012232fa021c04502260cf44e48093010e270201dc113067a024c1a1893d197e3f041928b690076146c23d886116863aa40d882b08077010c089833d197e3f0441f902910c21cdc4e786b91a321ce400784bb14f20a5c01d4045812617bc089833d025a3f041a1893d01fa32fc2b98b6908ae010c4e4883f20522e842fa89cf001e1ae413785c114f217941778cdf17521cba021c113067a272404989c10b2e0d0c49e8cbf04723f044e8852d012a03f402185ef0ae6270c22b8b69091e01143d087db018619340c98d750389030e2e580af014f170400740439f82044c19e8343127a024c4e089d1012a) (ReplayFast.packedGroup 6 0x8be39c809283db3f040158755072201d40398329026e030c0258325045e139c39981ed0d4239bc05b881904b2094c250840f14cd08be015822f09f200147e08755072226f4399874104f508be7e08329026e00ac0618211168a14cc11781cb0016402c0028fc100560902117c0c31f820ca409b802b04222d140028325045e090637d87550722246a117c755072201d4039804b03da1a8473780b710320d7c12c42118f0e07643f186a90a762a2a07ac273062e0d5c1b5837281870844049800513ce28fc0158fc1064a28d4117878714461cec4de8391018603d45168b9f15ee28ec5048c7f048217340fd80a706fa0a9437e824c8483162c29686d31afe0b4c5ec864d0bde17d40da80a708320a941ab40f58b16172c5d780f4846f17642eb8389093e201a117c0050422024c7e0822f07223f9a117c211012600147f38005147e279c7e08329026e00ac0ec8a230eaa172c1088093146a1b4c1928a2d01861a145cf858b147608bc1ab8615016e232412a82d304cd08be51f89e7144614b420e81b50c99084601581371f820c943bd8211078e35f41c88c6c842305c400281ea840309e4547417582ea28fa03ec07d0d3507663c3909f0eaa0bb457241898e720d9a0aec69b0d7a01f613d807680ab082c108401980aa01ea002c189018601f42ac820100320cb404b898d00563f0439d873912ea0e4410789811a86006419689850b1a0ca404b898d026e043411c8fc107d2057457d87610c0219f433d82270a8a02143e088211006359c2358005084e24a20aec019065a0c2c0ec407d80320cb404b898d0312030c0158fc112fa1cec39c89750722083c4c0807d18b205741868760841f1e1c163875483130ca400c832d1f820c940c489131655062600c832d012e26346088fc0805700ac09b411785e62a4c3c28116826f006467f832b131501be51a873d00de28ea015c18902e2045409b83251f8206240b8877b14da00ac0e8c1d1083a0f1c0f5c741137902ae0eb878714da00ac481874f16760b9c10580aa81ff075c07f4189812604dc7e087370e761ce451d89bd14da00ac0e8837701ad04de00c832d012e062456240ff8f0e04dc36384f101fd062600c832d1f8229b401581d1031207ac1bb80d712e907ae04b8d468313025c60f40d782aa129c0c480d7052e003a0ecc67d130905d63698a3481f703ec2d18c6a826f0bb4153909e825b061404941178732240a047c2a50606029a00cc9a519fe3f0400c81d702ea080408b8093026e0ca41928787213e0b4c17682e715ca1d5435287110a46023c33483a10015006600c812d12e6266c08b809301ea269439b859710ee057c4ca4117803204b407a8171022e266c0e28994822f3f043bd89a5026e33fc19281d7083a0f1c08b4175934a33fc19281371f820ca417981750e4106b613d80a682eb03d44d285cb003204b469180c282731e24545839907222a4c3f1853f1f8a3b8c2dd82c0826f3f041c88117931e1d0439d8442815704dc1c686668033269408b820119fe00644cd80ab01260ca40258139036a05d42d1899f0da6076421a867b08ae06b425441d9932a269467f8019133603d44b9858d0cea0bec2aa41ad99fe168c29180c30b1a2bfc2b44175934a33fc00c844b02ea29147e08139036a045c100899b0156024c1f4864b0a4a267c3698af10e7606b42af4139934a045c1008cff003202ac0498fc107d2267c3698139148a05d4225855f0e762bc473381ad911a1d8209cc139134a33fc194804b1f820c942d18197893631aa0c2c7370df5060e2d18c6b01f6012c121823700160bb4130847500ee13b425741398156269467f801913363f0419480c30b1a045c100809301ea058c0258973068621dc1f48325133e0fdc36986af15ea2bc41bb8d0508ae04e40ba844b0abe1d840cb82b700d904e62d18139190e003c59f8b45095104ae369870c822f3f0419489a519fe0c94341812b00960bcc12e81eb1d56045a02ac12b0d060bcc02a41178256012c179868304fa0972055c9a519fe0ca40258fc1064a02ac179868302561dfc1e88b2304ba23fc0f5820f048102ae4d28cff015606d41008019133603d44ca8171134a1734482822f133d02ae4d28019133605c405580bf04d6030a08ac73d0df502ae00c899b06520c9453385750b46030c0ba844b0b9a045a00cc329134a3f0419281150156006429d8292815733fc08a801906523f0419285a503ae02ac17680ff8f0e2b9433640ab8f0e108200cc5a5064a0ca40258fc103ae04e455b81ad1a6607640c184a90032186410580ab05ce1e1c78d80fe83070ca47e083250a7614d400582e7015603fe12d825303061e1c07f40198b4a012c14a84a9030a006459941d98652012c2d283251f82075c55b81ad1a6611d42b3800b01560b9c12d84990f0e19aa08accff06523f0408a8a5503b2231c095422f99fe05d42d18329009611fc43b8973064a163435782cb045e193427f852b0aa6034417d849d00c619d43818825087e11ac33d422f8b1a33fc192822e85971634323822f836a306208bc9a519fe030c1948325045e154c2af855d022e02fc06d8483036a324c096427d83d60b2c595422f934a3d94061415d99fe18dc01d83e9021a0804061858102ba1b4c28486db04fa08bc4cf43c982aa003a13ec55d0abe09f42a2832d01d6))) (q (ReplayFast.packedGroup 6 0x7c451b870b0cf618bc0634013802a01e42cf81d30356041c0098f0704823dbc39b8a2914622bd40ef84571342078c745894c83c7165418741d3802a01e42cf847f1ede3d340e98239047a15645238737139e28a45188987048219cc33e81fd017219c457a862f03be10fc23582290fe220920e9c7371452261c5ea896a818f0a842978821106501e600a863700f2031c0e98a3d14821a9c51740c7818e281a0e9c637002a01e40d58f070482004c083847f0af601147b78f3d0d4e1ac410b8a31047a399c43a826080f30d6c23f8f6703a628f44fd8a41145e282c0f88a37131a15ec7b880790cfa19cc301844703c6081405c852f105e1cf413241d39f423dbc79e81d310950a560858e4483a70a54523857b0e1a1c2c43a82d51c8e074a14acb211f0a35142bd82410d5e1ce432b86510ce619c4136c7b50f49074e30188ba824f20bc14a4015824e005452181d30e721cec4de826d01b30b1c0fb82cb05de0df40798297072609cc0ad800b01b20dbc1678fe484db1b041704127802a279c5048a3f14862bdc51a402584661ed42a94015802a049c4df8a2f13f629044f487410b2218dc0124259954e11844714127802a01644fd8a41024e28bc52089e90b2228dc64d867b0cfa1acc3588a7308b6078c5c282331319049e02c8a2f13f627a42c889d51156140412c826719361acc35888e308ae09b42288127134e3a2c4a988b1131909b62c88fbc84cf0aec4fd88ab14163ef4085851304d909664f489fb145e140402c859113aa099c12c8a3719361b5c35986b10e0a1c0c471849108ae3a2c4a9834902d60fe40db803284b3016451789fb04b227a2133c9fb145e0d6c4ea88ab134e0ccc51b8c9b11f61ac438288e307e605ac33c8c81071509665058a37193611843818bb6802b00544e089c313a218dc4e580958b22096200ac015074a099c0e98637054e26b44da89ab012a0962153c39d054e298c170c73905972b9417781f706fa09ec0aa8076854f0ebc3ad864f013a18dc153888313be27644f08ac912f2090422c82c18cae0982153c09d0e2618dc12cc7390049008e28987bb055a1c3200ac1d30046005439d8761136a1ce42f782c705821c4a00ac1d304ce008c12c82a70e761d8439c80150bde0b1c160c1f706fa03cc13d8297011a055406c8ebd14da0e6c26742a78c6e027439c8657004a220c4ec8e4f10ea0984722833d12f1098621b87bb0d6603d6476870e804b195c2228d23168229cc7de85db0d66009407a42598c9e40c43b087390bde0b1c0fb837d01e609ec046815502b63af41b78a6d1ed6002a011c26703a61b4c6268261144e1b2401182590525008e36d86d90da6144c4f08591088a2e147de802304d90a56156852f0f761c42130c2670da6289c1338c4d0da60982149c73b0029098604e89e10e7218dc2228a031642154432b8a7304c22d0213ec60b112109b6156867080fb29b403e426793ca27dc2c888a30c6e28ac22287391a46195c539849304c33ef414887b484b3062c39c82ef058e07dc1be80f304f605540058a6d1fea01da0f4c1e90dcd063e303818f177507de17782f483a73d9c12c8a2904b227d40ac89e3139e28f444f8637130e07dc39c81d284b31cdc02c8f7082a71d040a989b682c316242bf83191e5104e62cb81610dae14b412c813904b90636028818d1d29097609e864d0c961744228812c835f06fc0e181af0c9619ec38384a2837f191c32283e50a5604f20d7c1c3037e192c1b086cb09fa1e6209bc55d08ce06bc09b81bb1619059e15686b105f2122c0e0838702ce38f212dc387055909663588b9284ab07042e8890481f7191c6b580fa84a7130c34d400f84f6003c06bc0d702b618ca121c04306921152120c33d0085060e30d8182845f1d0400a41ed99ce26a20e8c7390779066e3198b371d26132413641978e7237ba0c4c5f10bea282a0c2c85711c1060e2b6890b0ad105e64ea834712e104e636a8ace826f066c60b412d8bee1522093c3a702f1045619e848b121903ee2ee80f5893e20da079c2a5014d035e0aa80c316de0362015c02b02e2035a015c0051f8200ac01f811481af3f040158005007e04b2061c2970d3502de09c812681271e142008fc507ce1d542588ee280e7072c07d402b826e0ca4061804b000a00ac7e0832500e62a2c05b87550ef6024c079873903063eac06b807710aa09cc30a835681e73f040158073151602dc3aa877b025902de0398fc1065204dc01580c3000a0c9407980b7012503ce545821102e21dec0e88382816f1ce47e0832900e60ddc03b82ed0eae04dc01580c30096001419281851f5602dc03ac61501e901ce0c48fc103da1dec0498005065204dc01580c30422288c03985ef0bea029c13d818480e700140c48fc103da1dec04981370652030c025802b064a01d439c819700e6113427384a10e6e060c51d8d3318d63eac68c80f2832f1dec39b8a3b04f60b820c1cfc10ef6001419483250816105c05b8e591f5501ce039804b0306102c20b80b71cb23f9a05bc0b70ec5060e2d1804b032d01d61178fc103da1dec049800500ea01cc19481370056030c108804b064a11bc2048411082e060c5048a450aba1cdc7d5845714760dc463a8f1301b108be7e081ed0ef608ba0c4cfc103da1dec0c4809283db07b41b38073000a07ac7e0802b1afa) (q (ReplayFast.packedGroup 6 0xb1c549875102aa1c6c03c837c805300140148a430086049e07a829280873d9c014c005005204c40158043024e27544d383bd145e26344fd88ab0d721a2c3c187010b32082c0b580db1d5e1164558839d14c62b94830875513d23af45a084d30ffd05ae4fd8ae90ada01642d0813f9162254a098c029000a049c51e873d0085049e002802902371ce4021c783058e0bbc0fb837d20c22da408385730b420d52014c02b0c6e010c1c7829313aa27ec5178a0b134e263470f8ab10af6195c0144043800a010c01580eb023622ac4ea89fb145e282c4d38a37131a15ec44c87270cae2b243288eaf0511046e002804301eb1ce4075c6b90f060b1c0078efe8087010c45589d513f628bc50589a7147a15ec1998a37131a2b240ff86ad1a561be4328828881b3198c334906706f902e6163815b063e0df2021c02b0c6e212c0028701002b1ce439b8ac5159a27d451481d51409004e0258130800f0a4c5214005800a03d45214005802a010c00a800700260d24002802102f20b0c4a94005800a0052010c0d90525005600a89d50026001c39d80d91351005600a80070b3e008405c8a3701d619ec22b83bd020f0bbc2b440eb81720054009800701d600844df859f0d921d0416382ef03ee0df42c180f319e615b414b906502060d7433340eb802a001c01080b9137e269c5c680db0e820bbc57440b98526008600a8013000e041c31b80b901d622ac4fd8a2f146e049c010867b08ae263474589530b2a078c5df813f11e218bc385870d0baa3a8c1f581c6804328dc51789fb115602e41ad847f0c6e1b5436b898d0d5e1164030802112e20b6c1838da10322033c314402184720b0c4a98595036e033c08d88f1004104fe0f18bbf0baa1442093c0eb145e28dc00389fb11560054083859f08fe18dc4d38051024e1bcc33d805b08ae263422c816b00c20ea409f416b8cf6115c3cb84fd0c5e119438786b104660c041f5813f8626036c2b7412781d628bc00a8107146e269c02889fb115611fc31b86d5024e01841d481bd12320b5c18983f9051608940738705004e19c2093c9fb08b22632083ca4101eb0a4c075c0070026036639c80b881a7080c2a640b985961b0406c402587f235b41fa4007800e02440038a43141627ec2bd8025159228da051c4fd09fe36e2014c9bf148615ec4ea88ab071e269c7228b8f01d6114424a87d90f821d0412387b516b2034c7264025800e28bc01480b9137e290c5208a0b13f615ec4ea88ab002a18dc05183a31c8a28dc3798e8711f626341bd87410f46195c01240a3948615ec455847f0c6e028c16040b99482275405c801480c3144c0808061024d02e631b89bf1486282c4fd857b115602e41d18e4511f626341bd87410cae1ed404c40b98c6e28dc36b8a43141627ec2bd8509115611fc31685130172099c22381270147343c4c64029800e02441ad8007148628bc5208a0b13f615ec4ea88ab00261a2c00a847f0c6e041c0518a370de62b2402d802912e20b6c10e80f5052a04fa014ca43141627ec2bd805b1592269c1ad88ab08fe18dc11c898d02d604fc32b865108a2113c3f587b90452181c21c80291776254c05f80db0b4a0d4456b416b85aa11741c380f4827f0efc722810081470054009800713aa290451781071486282c4fd857b115611fc31b8a370de619ec74380510f2e2b24434805b0cae24ac0be860f0ca2028a083c35b0d1628dc4c686d71486282c4fd857b0a1222ac35786510cae040422787b90c0e041c5dd870501d21442083c10b031e0fe2003c007052502e672282ad171220b2003c007141202e44c589f9145a28fc4e988a7002a28d4083833b1b3a25444b78e67002a004c39c8325149e169402588f5027e367443a816a827f0b1c155813f1a1505ae3578327010a04043f7838701a20c140fe822915e104fe2f780f30015041e51a8e67114e11fc31b88750d5e116408082d501eb04a407a41018a92144c22882ad1711031e1d682d51a9605ac094838a817305d4003c35b0c6e001c43f89c313a2272c4e281010e72010c4bb86af001a194432b81fd0f6a0a0a003c0130d16031c08381d3000e225c50089830af6090443a8a270ca2399c21b807f11820e1414882fe80ff1384705400783a6041c0638013002a11fc31b813f111625f4120873908b2280c33d867d000e020c317850509fa0ab473e876119c61c3c3f483eb2149001e33e867b017201fc1d78761032a06640c987190a4e0fe428882db055a1fa440e8229000e11aa05cc67d03be342c05c860d10760ab20efc1690f5639f209fc01508fe18dc2bd8b210e7221d432b81df064a090c09d802b197e19ec7338af108ae09841098fbd086a04fa0efc2c7164215ec00a847f0c6e077c4c28e6704c2058c7228fbd14da0e7421a8a6300ee14ec13d84f883bf15ec3578459092a09843da87c90c1221b45df8d1d1cfa03ba0e9c107018e005423f8637110e27c44f5897b04821abc43a89f30cfa399c74387dd02d20eb416a870f025223ba0b4c51306621fb4582825b0f45041e06380150da627cc51386d90da611fc31b87390eb21d6c501889b1a8604ec2bd8e450d5e36e432b8169092a10fc73540c780261a2c31b88a313ee28ac503898904821ce40ea40798606002a009c733002a11fc31b80790ab2004c51e89fb148228bc3538f71088e) (ReplayFast.packedGroup 6 0x1144401805b008e25c40488953018e269c19c82b113d2084c5a0868d0de5031e4b8858d0e0234ac16f8b710a921b7c0bf867b0f2e27a422b84650d06168c0258233047612b2048c58d019e2e143d8405b93f622ac2c68c5300b61f1435686f90e02282c5dd8579014a27a4164864b0376070c09e804704de254c3708971134e03bc025867d0d060d445d983e280f3008c4fd8005144a16345178a3d13aa22ac00a8701146e1ab439f803b158a35d437c805b092e114402388030f3e25c403c89e90f62254c0488a0b0672269c69582df16e2144c36f8d0c812316346ba805b0f9e1be435684950bfa02440a586e1057219f4743855b0446149c2c340918bfa029427b8549027a20d43b981a0808f16346628d7511ba080c0318495019e19d417f88350f42153c02340798b1a111469188b10c724282011cf991e7a00140118a470dee163462980150e0201e439b889f0122195c4c3815f0552278c3ff8bd50f3a1ec419c894c8123001401180150e02291c37b87371462342c44f858d18a628145aa80a5198a261c15487ff1eb203a40cf4079948e1ccc3c987370b1a314c44f8a29025e41644d08a31198a1d8447d83b70dc63f3c24b80788047212c79e8005002a1c04011803b148e17ec3ac8737113e261c0be8a3080ff021403cc13d1006009202dc6ad01b1008e0028dde802b0014088873900b6008c7d58015000a1e2c09d807f1d7a01e41bb83c90d261d5203fc6bf04f6017414e904a80f33af400a8a6d026201da02ec3670359016e0118a35145a27e451f80051446274c4538111141222cc653805c808b3f841e44023800a0444011887f138627244e889cb1a2e27342c6803b12ee2bc435780330e761d8400682b71aea21940fe82030fd61ff416e82290e1e0ee436540338d5e2bc42c685ff0c021cec0068d7503fa040402982af2049008e00a868b000a044401d8b071bbe01fc03c80330b1a008c51389831aea01143b08e6d1a160ebc02d85250a921b2c3dd81e51c6901162c68d750bfe18043ae8e1f008a0b543678129118101162a480450ee636442a8405b8bae14ac71e404591b21eec146838511d1008e0028111002a1a2c01d8ddf00fe01e4019858d160e34140228559004634142c68b070bfe18040b586010bfe34142c6873b160e261433e8af500b6031c080854909ee03d4412852d05423ef2019c03b160e27c44f9897b01d6024468286af0cfa2bd44ca821308ae00cc6858761073a0ebc0b483230a4a03f401e8e6c806717bc2ff86010ae62acc06d80fd1282070c5bf81190f7600cc1d683f880f3377c58389f7145628cc4c4858d0cfa01e42ac817d18a6342c3b082a30cae0eac75784970ffe1fbc0c7cbd5045105f62c6867b0bfe195c0af82571d5e11443ff881f02f30a84338407993ee217c5038d0b1cce01e203fc0050222005401d8ddf0d9207240bc86d3144e01fc39c873b027626da0bcc0050222350c0e486c9002a00ec6ef8b07145628cc39c86e30dca01e439d813b137501e62c6885f140e021c6298cc51d5e0b2403c413b898e01f41bb839502aa0df438d81fa80471d847368c53075e0eb42928022808b16340028111007604ec68280450b1a05e43b08c53075e0eb401141799a0a01142c686010d1e05ae12b875d0f762aaa09dc5ff0a4a39b203fc0450db61b642c6875902761acc03f413b808a1d643ad86db0db2163432b8673065e04f45864121836221ca07ac13d0ee61932022c045111503ae4438a4513d617ec43a87611cda0eb46828525007625ec2a486af04ae1142048c88707560ccc73e8afb0c0225ec682848b00821eec172407f8d621c0c03cc13d0c9500560028111002a3d32014c9c30b1a272200ac84b000a00ec0028111047a2c1c7b780150ab2377c79c858d0e6e28a4518867d00b619ec682898708b20354432881f00520ebc1d6875d0d9639b2014cebf15f618043dd82a107f218ec2a84015800a04447b78b07148a005437b8737140a28a451885fb18a6017200ac005148e0442002c01514860a4c0028015148603d47b38015805200143c180150d7204844fd807f0aea15ec03c8a0b137e1d0409d407f802a04840028a2f131a02444fd89d511561ae434587830e0203ac4df8d0f055205ac03f87fe81d7001400a8121012228bc4c689fb13aa22ac35c868b0f061c0407588f1017205ac0bac2a90ffd05ae3398671093a1edc2e58e5d060104ee16382ef057e1d5203cc005002a1ae403c8ae50ea604c613981a880f31ae42cc85750f0601e2090c005024e005203cc7551d7a0e5429f8de30cda198c0e6820b0c660a7c04e4015802a27ec014800500f215d42bd8591141627a4090873280f31ccc00a8a2f147a27ec4c686ad0df21cf4002898d012227ec4ea88ab005218dc03c80590aa211643da40158e720052090c5830f0615040d9800b07a604c4336812115261d44634413195ca1d4c2d540d98df2113a05cc5d51ae5005601480050f060b1c00a82ef06fa121483286690a7e1ccc163878300863bfa00ac733058e0014014878300861d5475e8079017200544e789cd138a270436e8aa681731a241b64079858e1e0c02187551d7a14fc05c80d90606048400540158a7e01e400a8241027625f45e08aa712f10056380801480f31a0c2a580d90e560ba418186fe802b18dc00a40438172)))) (q (q (ReplayFast.packedGroup 6 0x5c43f3804100f2019c02f816303820e1c0008895060207cc44980c5002617cc2928648802702fc2ac85490a8a16243e484251b160c5410986bb021e37cc009407982e217dc0dd83a916e21924558870701b619ec22b856e80cf1c9c4fb86af13de221c23f855900ce134c3588d050ce618bc338862d03e6224c2a28435087a097c025882108d619fc10986bb015a11cc23b8c9680cf1b2c22880670c5a192403f870e80831abc23f857502e21fec2da85b30b62190431f85d108a21254000804103160ea45b8819d10220b5c16980db042615bc23a856b05a2002a020c817008218b4162850b0cfa1a9422b8465042611242c3867503e61aec056820107bd014e050868b0076025c0b8812100f202e402989cb143626745158a270b9a09ac0bb83e50e4e34742a884f50a921f543a08147012223643a381bf0876110411285f1034619fa048c38505fe07e454f8589085216da029c079017223c402989c9015e09ac2a8849d0f6e018e099801080a723c405c8a5905521734135817700c634742a880530f6e211c21f86730d6a0f942c78cf5133e0e9c11082d680f327bc4e1899513e227cc4fb8091027201e439381c10ba2095424583870c9a0fec1f283a90e0e1c242a2867b0ce2208415040798e4e024403c83e5037e17dc03385130d96059c326871104be0fbc1f888f9060101e604881390e4e1fec2d8844f035e20740008079014602045b8825d0e0e1c240bc867a81471144365862d0e1e192c03fc3ef07e2045203cc18d1e1d00160018061000a016c0b8400580c2000c04b817100fe001456d80b914b21ccc39e85cd00f2273c4d08a29146234742a88a3902ee0244478843f07ca163a03fc03b18f22b6c52c873d00fe273c4d08a29140a1c9c07b407f94b21cf42e6889f139e28a45028d230aa63d9468e85f101a2111c21f87a91b720bfc1c28bab092a028c7354061800605c403f800300c2044a048c205070a026a030c00300c2030416c4061800605c403f80610aea000c3bc818300c2000c0b8808598f215ec75d4061800605c4030807f845e1de471285e30c423a0c40840618e66000c0308ecb073a1de441e861b012e09040b880790ad613ec28e8b0718f202e439e8a39134228a451886af0626014408080db01c215c42d0894c80c3000c04b863702e20184277873280c32c1c63c80b90e7a28e44d08a29140a28c412c889900a22a8c03089ce80f31ddc40940678be604b202dc73d00b5008e0658276801f273450181770b9a15442a985f11e1e02a45d5866117a212040594005800631e40b84003800639c4001800500f2003a00ac9ef1302286c0698964801f001400180150046003c4fd8a25131a17342a8826b01722754455868b0e0228bc47887b702ea19ca02bc24d0635003e39c8003804600540018a43001e011c7f3400f8006290c7f3801500461ae40078023002a1ae406b805706363dac57140578d72035c75e8d090049000e01180150006011c0f680150046000c023868b0e02001402b88ab13f628945178859137e00ec4c682a908b20dec18080c90a2233143ff4057802a008c00182bd008f1ae406b8047001f0d9c00740478b4e3af41b8837507aa09cc0058077054a0ddc1e4402580ba0df41bb80768007001400188590052009439d8156804b0014001803710b20eac0124037932a16344cd4025800a000c42c80250b1a377a012c005002a008c01d86b901ae000c5228859007a1c0444389ef13e226544f9897b0e4e0c4c5578eaf00fe1d8436480c3099e00dc0ae400380461a2c00a8701000a000c45589d513f6289451789a7066628dc012838f137e23ec1b188d1044a015c023837b0cae026440287ff0ce1011e662804680af07041bf83f4808f081c3ff8672804b0ccc455868b06b626346ba8eaf0f5e195c24b400380461a2c00a8701000a000c1c7903110c200ec0908ddf0e76263c4da8975136e011c1888313155e23ec6628d750e4e089401287ff00a61d8433885110a9e1b8c07387248007001401d812100461a2c00a870106b6000c4e189c9139625dc757800d0cae35d40fe87ff00a619c411b88048007001401d812100461a2c00a87010f26000c3ad875d20a20eb41d5884f132a26746ba8eaf018e19f422887ff160a1fac0c74003800a1e4c01180150d72035c01d81210d161c0402b800300ce26744b98cc511f635d43ff8671093a20142e583790b320df4571837080cf008c00a86b901ae1a2c3808047155e0c4c39380db004a1d8436480c3099e02f405f85530b960b340078ebd06e21c6c75940258bfe180427a80850f96200c01281c30c76362c2a940038242289c4cf8985198a011c18883131aea387c22887ff0f8e1fac4248bd50122019c3b083b710b6000c11540678bde18041be8d8b1ca1015e00287930046005435c80d70076048438089f1132a27cc4bd8067155e23ec393848b00fe03ec02b87610376070c2ae86c90dc6187406184cf015901fe2f785ff0bf6180403f84f509a61fec83a87cb1d7a03c40d284a7052e02b203fc5ff0c0201fa06cc37506ee0d9c84340c78bae239203cc73910b1016e4fa858d143d011e2fd827d0ec236e428487ad00ae07a2001c00301e1008e7b38023147a1cf401189fb000a28942c68a2f147a275445580150e0201e4629803b131a28dc35686f9092e) (q (ReplayFast.packedGroup 6 0x3dac20f40318002075c01887870cce08bc177403b8052004c4fd859512a616444f48a3d0e7a015c39940298052004c000803b00c20a1424381b300c7014c15e403b802615d401480610e7200ea030c01300021e1c2be834f01763f242bd8b1480bf00040f3820a80930d2c035402980920084014403180021e1c0298619045a04943334029847a41540098575000200c40148391052500c60098031148e165407240498026000402f8049013e0f6c020857b140641244b04027804e27c202fc013013a15f439c8f6100af00041c881d70f0e0b1c10783650d521b1c29a83570211014e000878706ae298c72c8ae500ad01260008575013a15f4025821106a602aa01dc0010f0e0b1c0fb82ef020e198c272839e806315d40008391009e16540b68029800203fc0ec40158aea000404e80290af9004e0008787002600c403089fb145e263401d828500be254c0678e51002a014a01dc061145e0004018898d148227ec45580130f0e0fa4015804911e208bc3a086af01720e4424b880900760e2428880990d4a21c2030c013004200c200ac0010f0e0e441e080bb1cb21d541a682090029015e0078926809300043c382c703ee0bbc022837d04f60a5c6da8355110100c6000878700ae01245178a3d0062263202fc5d30686254c0eb887d0769015e31b8049115627ec5208a2f147a1a9c015898d1ee21ab433986f90f6e0c0439e855302e61ed2024cf3d1ede291c11e80130c6e1cdc518867b08ae1ce404a82ef0246278a01dc00107d203241f18301051e0e22013c9f512f6013c79b401380021e1c009802713f629045058a2f146e2634024803b00a6174c1a181e712a6323c005822f0089014e0008787045e0b1c00480450016079c72f891c8093263445589a700561abc328805115920404076810b0e31009e009802700021e1c01d8292808b0b1c047403b80020e441e088cd0176396463a834f069a09e411a8f9c804f00040138739200e0b1c1c8820f14da055402240278002009c58383e9007627ac4cb897d14061ce4028873b0cae1b4c35789af152a0e4410786a514da04ac0b18840807700040138b070076010439c80010c6e1cec32b80cd0722083c3528a6d0ce219cc0b1820504d901064ca89f303921cec54a89ad009e257a01dc02b160e26146a1897315e22b24743842b0432157a013c02b160e18dc00089f7145626247578739052619441c8820f0d4a19c424e84470f69004e00087870c6e009c4fd8a0b145e28f44c6801300632904000873f1b6226fc4b8834d0175004e4c68a2f148228f435388ab00561cf47b886ad0ce61abc0094027804e3dbc000878700021cec39b8a3113722bc41e088cd0176084c1a78f9c805303fc108402782b22b1479e802b201a2c1c52387371462281432886af1cce014413e8100802b3264536400980120002009c65104d9003e0008391078a1d541b8814d14d9002618f805d06fa1a7c0a78a6c800b17dc0de864680071f1c2a480f11b9d0006001817100c200040028009145a28fc51189f90b16279c522803d13a6025c007833901a625ba007ca3513f2162c4f3857502e2229c4d2802b0e7a28ec3a089bd02e2025c3a0845900a21abc2e6800f02021b2c2f986d50c92005418080c90a221ac415687cf002500561f8870e8027026c18081fd028e08cc25a85b6801f11640b8818b1022003c35284cf021e08042b0400f8ce619c428887b701ce051405a400981420e5a002c001000600140508112800b0004001809713a6002419d8951064a05c45168061144628fc00289f90b9a1abc05c8d1d0aa2127401386a5035607843a089bd07ae0c7407c90531022094c02b4009800605c404b800113a628b40308a23147e00144fc85cd017234742a8849d0f521a940d582ff06f20dec4de8aed1bc200c404688110d35001651a89f90b9a269401589f91ae60144453873d013212743578d1d0aa20dec15680270f521fcc112826880030184001809700760004002803d148a00a406f803501fa00542c689f11126257c4fb8b611c1e055c1098c22800b018401d8003012e05c40028adb017200244e480af1396331468e8551093a1ea40314009800605c4030803b000a000404b800f00120284616400982e2286c6f689490b9a154468e817704d6289c56d830914561d044da83d70012280407e8ea90646259c7be8213115e19fc11f842703ea0bf40b040098b9a0f942a885f10152021c5e880c701c6194c004400f800a018401d80010006025c0b888f101722b6c1848a590b9a37b40bb81c51a3a15443d4843f16c21cf415480990ce61ffc1f286290b1e25a4484800e800b01840008003000a028401a89f505023082002c9f300c2270c4f7803b00020c24001809702e21d5c4fb80050382174424583870c8e0f946a585f70e820efa002c003012e018401d800113de270c4fb89f102e2221c4f986af027200144f58c790fce01042288013031620446b188eb016215841bc8a771d7a0bfc129889302063bea020c4d31a0a3af436480b080270f5c4e1879f0c5a19f410980890646036c07e894106b2070c08c8239009100164f889f3110e05c42f880a9026e036c33e821318461f9a000c061000605c40028053006e00042c68a58800300a4050803b012e15d401e8a45056a27cc39389f713e21abc4f78887080a) (ReplayFast.packedGroup 6 0x15cc0f380511536093c005405180020e441a2404f82360052010c0150002007c01f8141004201364c689fb00b204fa025c0010d720bcc3c2834d03ce0104319800b0a723e2a020c1cf07961082013c739001e3eaa00ac015004e000c01180211485009e00180151ece008e0b88005072d00560018001002a01bc0b8401d80063d3200ac00314863d34006c00d0027000c52180411f550036001800d12de290c51f89a5209228d2006c00314861ce40078fe68007004c000877b0006003408e8732801b0054000801300062ff43bd83cd0eda147c364809702e21a6434a8a5f0532092c00685a9009a1a1c33d8457003a054c0bd400d943a27cc6f6894a8007004c0b88003000a14c40098003000a05c401180850019008e0098003000a00043bd8dd70c3620f40068b39124615d413a4003802605c401180030a61008e0018022802b00040098015066e00043bd834d079a059200ac01302e200542988023802600043bd81710052001414c885c802b0004009877b00060014006857503060052006c01300060014000809702e2003401180b90e7a28a44d08a05146223c455188990d5e01447ac4023804e1f9a006c0050002375c1e38732800b1cd40004003802605c40118b070006016c009802300562c1c001809702e231e42e6826b0aa21d04616800107d21edc00640038056000404b877b02e20fa40148a4505321f9c61c8ded0b9a23c404c8003132e01844cf40038b9a0f9468e8ded1aea0014025890510ca000a025c6cd114201441c089b6805324cc6ee85610981008e14d80138046004c5208a2f10b2012c0118a2f00262634455800107d200a44b8821506820522014c023148228bc0098a2513f621640008029009e04344c688ab07d2015402b89e90092282c51b81430d4a01842e58c8f03ce002c1528c8b01e5018605286af198a129468e85510c0a10fc2fe858e80af22ac06a4055821a22ac1f481c5017217344f48049141606243578604809f004c0118a25131a254c4fd83430b36290451788ab009d012e51e86a7028500a60118a41145e004c0148a3d0d4e21640a14029804628bc4c68013005622ac00083e9009600a44b8404b8026008c517805510b227ec02b868b148226344d3802b144a22ac000800f02be27a40258a0b043628da025c04b137e343c1a98a41145e289445585a3146e050c75780510d62114438f80bf14ce04d403081b501b6172c38c86470f361932030c04b06a604341f4813504e2036c54d871906fa0ecc2f7806c80af008c4c6801300562894455800107d227ec42c80b904d6173406485510f521d0400640558026008c51289530b362904517898d005622ac4fd804f8286033c0458e2c805308540a4402380463dbc01180290e7601044dd403b80020f0472c402380761ccc01d80230052004c0008dd90e6e28c45aa8af101b6084c279403b8076401c020802880771cec01d404981fa012403987f5048900ee0098029004600ec020800107d225d44d6815710f60c2419a89b708ae1b4c06a8af1135621944058049205626bc3b0810b056e0eea024c5a314a1010639c8040804700a40098023143625244c189f1019e09ac39d89b51e7a010600083c1119a298c72c8279011a0102011c0130046013c02482150065013e009802300521ccc018c001069a0e441e088cd18e2396445a8855115209fa011c01300520004011821500620f044668a631cb209e404687390083056c0aa800b14da01dc34d851f00b900c60248b871f9224ec5ed89748047004c00083e91bbe2c1c011873b1eda24ec4ba89ad19f21abc11b4029857a00a47b780291456004c451835b00020fa401589890e72003c0a4896c805300a479e802900620d6c015803395a600041f48737158a3d240064031805200c4015900d00260d6c6ef800115a6013c2c6810d07d21cdc56286571aea003410280670b1a35d411e8a3100ae0152014c033005201aa019c02b00520d6c00083e915a600cc4ab814912e500ce00980310052377c1ad810d00020fa456980410b1a195c030800d1aea00cc10280678102020c2ff806c80c301a44aa40338b1a00041f4800d1aea080c10289690da600cc02ac05102020ee43b0400f80020e44007403b8026377a018c0310076015451589a312da27dc4c488f3129d015601d8055133a26544b98939118a255a02ac01300760154657886b00020d6c1f4806100d6019c49b8149126901ae51386d31dd9019e03388f300d3350c54a898480cf00041f489551d5e01a411b8cf880c321ac00083e913e225ec449800c80ab286c4cd89ef128e26044798964807700ec7b0803b1ede004c01e802b00760d6c000804f1bbe01540908737158a1d6402bc00107d228a40198a3080ab3dbc090802b00020fa439b89a1129a261c1db8e5317b605441478237037100ee0148031802600ac090800107d240e439d89b512ea26b449d811f001a33e414782368053004c011c00107221ce4007c029001e31fc01881fb0196197c01184c700f900c6079837d02b6002a012c5690ada2da41aa81a4804700041c8807102aa0f2401282a50045003e01480010e8a29b4131800f07920a94005402980020ddc1b38a6d00ee09cc03a40138052004c4fd857b141600042ca89530b2227a40eb85750f0e00ec0d9805500621f8c572874f05c6))) (q (q (ReplayFast.packedGroup 5 0x3d32005c00f002a0004005803d004e007c0208dee803f000400f803f028200940264027802a002c01e81710012010c6c6400f802a002c013804b0e65002e01e8001002a002c0078a0b003307740508732801f005401e8031001e006400080390083077439940398062005401e800f1bde006600087850016028435c89fb131a289451b85cd0312372c2bc801913d1003e018803d02e224b452188ab144a269c015898d13f6003c51e8a371a5603da007c17113f6263451288ab1486003c49789bf01ee089c1d88310806300f400a8041004e1ccc00082f30f0a00fc050803113f6263451286330b9a0f2c01c874a80830054013873300020d341798785006218cc1e58bfb08360174545403d802a010401e8739008700041c88043041d00f601e8732804b00043c2802480831ce401e800b0eae005439980490d0601047d0404980020e44179878506422a4c3a783c902aa2c9c1e140418eae06142fd8737049100f600a81270079002600086b9058e083c1b48009073218cc03e403d8e72003c15e403180961ae400082f30f0a1cc403d8c0718c9009e000834d07220f04595402583ae02dc47e40158006005451d801b00063d3400ac0030016000400a8a4302e20014010c29903d500563ab8003004e1ce402280628017002c00a802300021e140128117004200c401e8a4313f6016415a80010aa2172c1068732807b0084523800b000200543c28025022e00c401e8021056a377c79e8b0700461cdc562815f13c500f60108f4c8063012400c4021804a002c00a80230062008401e8a25145e27a40e289fa807b005400580250e720086018800106a6045c01182f30f0a003c01081fb00ba2a2c390890308462cac14381cb0126066c31980fd05663e2a012c00b002a008c00083e9007a009401880410d4a2a4c0b1804f147a289452188ab131a28bc4fd89530686033c24e86f906021cfc11b404f802a008c00580250062010454986c500021e1439c82870e6600040aa8263067d010600082f30d061e1429e8a8b00f612f43aa87a7059e0602018c00105e61a0c3c2853d15161ae403d8cad0c662ca45f28b2e804b00540118025009a290a012c00b0b5a00540208739004a00043c2834d00620bdc0fd856d0ad22da405381a506ee2a6a012c00b000200543c2802503f6098c3994041801616b400a8739004207ec2b68569004a04145b4863318c9008635c80010dda402c60382ea80170054005800103ae045c1a985a10462370c34f400b802a000400f802300160134010402381ba0002010c0231485002e01080150002007c1798785009e0d3402f80410e720b1c0fb837d16d2) (ReplayFast.packedGroup 4 0x28f40ee822e8017002c000800d02e21dec00780290041003e0b8800b072d00360058001001e00fc006400f9ece002e001800b002605c400780150d7200041c880d701b20832007c01302e2003c015800b00020fa400b8a2f115626344b889fb147a080c39f86ad0021005e005800f002605c410a802b001600cc3f240138006000400c8a5900260004007802b00160fa439c8a2f141622ac4c6897113f6080c2e68f6503a2111c1ad8011802219ca009ca590006008c380800f0056002c0cb868b0026163401b888712f627c44af89f317aa224c10f8bc511ba2254270806502de1ffa009c00f0056000c01181970d16002c3808b070e7228bc4c6897113f602e44788bd51d5e1ffa007c001001e1e140058027006a007c01283910782233401d8dd9002631c4128841f05e209fc6488eeb002e061c10686a5183e1ce476140278002003c3c2801f004a0e441e088cd007601441a7802d18e20c8c128841f03de0bc413f40258e66007e000800f0016028435c801f03a20e441e088cd007631d40468c650c6600bc0d3401f801e02840058047002b0854066401380021e141c883c1119a01440aa815b069e2a4c0ed820d083e0bc4143400f8006003c4c581ab00022ff43bd83cd0eda147c0b88a2314be092c4fc8ded12a1003e0018a430026)) (q (ReplayFast.packedGroup 1 0x400180051ce1002600080031476007400d4001801a002c004822f00021ae4106805315ca1bac263400d801600340218732801b1ce400580010e7a) (ReplayFast.packedGroup 0 0x24000800d001601140018053000a001a006c00b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173218 : (runProg 6 (evenMask 217) (s2173218,get4 s2173218 0) p2173218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  intro h52 h58 h59 h61 h64 h115 h122 h126 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2173218 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,(R Z4125 u114 114),Z858,Z858⟩,Z1616,Z2392⟩,⟨⟨(R u7 Z296 7),Z3914,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1054 u69 69),Z1800,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z513,Z3987,Z513,Z513⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u7 Z1968 7),Z2859⟩,⟨⟨(R u70 Z674 70),(R Z4055 u90 90),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,Z2229,Z3300⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3645,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z909,Z4143,Z909,Z909⟩,Z1638,Z2418⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3930,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1099 70),Z1839,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z559,(R Z4003 u115 115),Z559,Z559⟩,(R Z1373 u123 123),Z2005,Z2897⟩,⟨⟨(R u71 Z717 71),Z4072,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1536,Z2256,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3810,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z975 u52 52) u148 148),Z4164,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1704,Z2448⟩,⟨⟨Z424,Z3951,Z424,Z424⟩,(R u71 Z1144 71),Z1883,(R u126 Z2788 126)⟩,⟨⟨Z587,(R Z4021 u106 106),Z587,Z587⟩,Z1390,Z2054,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z755,Z4090,Z755,Z755⟩,Z1561,(R (R Z2323 u105 105) u125 125),Z3415⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3897,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1005,Z1754,Z2481⟩,⟨⟨Z480,Z3969,Z480,Z480⟩,Z1190,(R u6 Z1924 6),Z2819⟩,⟨⟨(R Z628 u69 69),Z4038,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u61 Z1438 61),(R (R (R Z2194 u41 41) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z792,(R Z4107 u115 115),Z792,Z792⟩,Z1581,(R u126 Z2358 126),Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3603,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,(R Z4129 u124 124),Z868,Z868⟩,Z1622,Z2399⟩,⟨⟨(R u71 Z302 71),(R Z3918 u106 106),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1069 6),(R (R Z1820 u52 52) u164 164),(R (R (R Z2697 u114 114) u115 115) u124 124)⟩,⟨⟨Z522,Z3991,Z522,Z522⟩,Z1322,(R u7 Z1978 7),Z2875⟩,⟨⟨Z682,(R Z4059 u90 90),Z682,Z682⟩,(R Z1505 u62 62),Z2233,Z3310⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3663,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,(R Z4148 u114 114),Z919,Z919⟩,(R u1 Z1647 1),Z2422⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3934 u124 124),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1105,Z1847,Z2756⟩,⟨⟨Z563,Z4007,Z563,Z563⟩,Z1377,Z2023,Z2904⟩,⟨⟨(R u71 Z726 71),Z4077,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1540,(R (R Z2272 u106 106) u124 124),Z3375⟩⟩,⟨⟨⟨Z164,Z3820,Z164,Z164⟩,Z984,Z1715,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z431,Z3956,Z431,Z431⟩,(R u71 Z1152 71),Z1890,Z2806⟩,⟨⟨(R Z602 u5 5),(R Z4025 u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1394,Z2062,(R u126 (R u122 Z3197 122) 126)⟩,⟨⟨Z763,Z4094,Z763,Z763⟩,Z1565,(R (R Z2328 u105 105) u125 125),Z3425⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3902,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1028 u5 5),Z1763,Z2485⟩,⟨⟨Z487,(R Z3973 u124 124),Z487,Z487⟩,Z1196,(R u70 Z1940 70),Z2834⟩,⟨⟨(R u6 Z644 6),(R Z4042 u115 115),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,(R (R Z2217 u105 105) u123 123),Z3257⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4112,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1587,(R u126 Z2369 126),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z897 u90 90) u114 114),(R Z4134 u115 115),(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1628,Z2409⟩,⟨⟨(R u71 Z310 71),Z3922,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1076 6),(R (R Z1825 u52 52) u164 164),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z532,Z3995,Z532,Z532⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u71 Z1993 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z694 7),Z4064,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u126 Z1511 126),Z2237,Z3319⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨Z929,(R Z4153 u115 115),Z929,Z929⟩,(R u65 Z1679 65),Z2430⟩,⟨⟨(R u1 Z373 1),Z3941,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),Z1851,Z2765⟩,⟨⟨Z575,Z4013,Z575,Z575⟩,Z1381,Z2034,Z2909⟩,⟨⟨(R u71 Z732 71),Z4081,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1545,(R u61 Z2279 61),Z3382⟩⟩,⟨⟨⟨Z190,Z3865,Z190,Z190⟩,Z995,(R (R Z1743 u106 106) u114 114),Z2467⟩,⟨⟨Z440,Z3960,Z440,Z440⟩,Z1158,(R Z1901 u69 69),Z2810⟩,⟨⟨Z612,(R Z4029 u124 124),Z612,Z612⟩,Z1409,(R (R (R Z2138 u41 41) u58 58) u170 170),(R u126 (R u122 Z3202 122) 126)⟩,⟨⟨Z777,Z4098,Z777,Z777⟩,Z1570,Z2333,Z3443⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3906,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1037,Z1773,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z496,Z3979,Z496,Z496⟩,Z1204,(R u70 Z1947 70),Z2841⟩,⟨⟨(R u6 Z651 6),Z4047,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1477 u89 89) u125 125),(R Z2221 u123 123),(R Z3261 u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4116 u106 106) u114 114),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1601,Z2383,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z4139,Z902,Z902⟩,Z1634,Z2413⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3926 u114 114),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1091 70),Z1831,Z2742⟩,⟨⟨(R Z552 u140 140),Z3999,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1365,(R u71 Z2000 71),Z2890⟩,⟨⟨(R u7 Z704 7),Z4068,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u126 Z1523 126),Z2241,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3749,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4158,Z951,Z951⟩,Z1696,Z2437⟩,⟨⟨(R u65 Z399 65),Z3946,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),(R Z1875 u5 5),(R u126 Z2781 126)⟩,⟨⟨Z579,Z4017,Z579,Z579⟩,Z1386,Z2045,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z746,Z4085,Z746,Z746⟩,Z1553,Z2304,Z3388⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3870,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1001,Z1748,Z2473⟩,⟨⟨(R (R Z472 u90 90) u106 106),(R Z3965 u114 114),(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1178,(R u6 Z1918 6),Z2814⟩,⟨⟨Z619,Z4034,Z619,Z619⟩,(R (R Z1427 u90 90) u124 124),Z2170,(R u61 Z3225 61)⟩,⟨⟨Z786,Z4103,Z786,Z786⟩,Z1575,Z2342,Z3470⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3910,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1045,(R Z1795 u115 115),Z2613⟩,⟨⟨Z506,(R Z3983 u90 90),Z506,Z506⟩,Z1213,Z1952,(R Z2854 u115 115)⟩,⟨⟨(R u70 Z667 70),(R Z4051 u90 90),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2225,(R u126 Z3293 126)⟩,⟨⟨Z850,(R (R Z4120 u106 106) u124 124),Z850,Z850⟩,(R (R Z1612 u64 64) u160 160),Z2387,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,(R Z4126 u115 115),Z860,Z860⟩,Z1618,Z2393⟩,⟨⟨(R u7 Z297 7),Z3915,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1057,Z1801,Z2692⟩,⟨⟨Z516,Z3988,Z516,Z516⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u7 Z1971 7),Z2862⟩,⟨⟨(R u70 Z676 70),(R (R Z4056 u90 90) u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2230,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3647,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,(R Z4144 u124 124),Z911,Z911⟩,Z1639,Z2419⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3931,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1100 70),Z1841,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z560,(R Z4004 u115 115),Z560,Z560⟩,(R (R Z1374 u89 89) u123 123),Z2011,Z2901⟩,⟨⟨(R u71 Z720 71),Z4073,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1537,Z2258,Z3355⟩⟩,⟨⟨⟨Z141,Z3811,Z141,Z141⟩,⟨(R (R Z976 u52 52) u148 148),(R Z4166 u124 124),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1705,Z2450⟩,⟨⟨Z425,Z3952,Z425,Z425⟩,(R u71 Z1146 71),Z1884,(R u126 Z2793 126)⟩,⟨⟨Z592,Z4022,Z592,Z592⟩,Z1391,Z2059,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z758,(R Z4091 u106 106),Z758,Z758⟩,Z1562,(R (R Z2325 u105 105) u125 125),Z3417⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3898,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1022,Z1757,Z2482⟩,⟨⟨Z481,Z3970,Z481,Z481⟩,Z1191,(R u6 Z1925 6),Z2823⟩,⟨⟨Z633,Z4039,Z633,Z633⟩,(R u61 Z1443 61),(R (R Z2195 u59 59) u171 171),Z3245⟩,⟨⟨(R u1 Z795 1),Z4108,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1584,Z2359,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z4131,Z872,Z872⟩,Z1623,Z2401⟩,⟨⟨(R u71 Z303 71),Z3919,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1071 6),(R Z1821 u164 164),Z2700⟩,⟨⟨Z526,Z3992,Z526,Z526⟩,Z1327,(R Z1979 u167 167),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z686,(R (R Z4060 u90 90) u124 124),Z686,Z686⟩,(R Z1506 u62 62),Z2234,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3668,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,(R Z4149 u114 114),Z921,Z921⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2424⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3937,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1110,Z1848,Z2757⟩,⟨⟨Z569,Z4008,Z569,Z569⟩,Z1378,Z2025,Z2906⟩,⟨⟨(R u71 Z727 71),Z4078,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1541,(R (R Z2273 u106 106) u124 124),Z3376⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,Z986,Z1716,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z433,(R Z3957 u106 106),Z433,Z433⟩,(R u71 Z1153 71),Z1892,Z2807⟩,⟨⟨(R Z604 u5 5),(R Z4026 u115 115),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1395,Z2128,(R u126 Z3198 126)⟩,⟨⟨Z771,(R Z4095 u114 114),Z771,Z771⟩,Z1566,Z2329,Z3427⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3903,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1032,Z1768,Z2486⟩,⟨⟨Z490,(R Z3974 u124 124),Z490,Z490⟩,Z1198,(R u70 Z1941 70),Z2835⟩,⟨⟨(R u6 Z647 6),Z4043,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1462,(R Z2218 u105 105),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),(R Z4113 u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1589,(R u126 Z2371 126),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z4135,Z898,Z898⟩,Z1629,Z2410⟩,⟨⟨(R u71 Z311 71),Z3923,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1077 6),Z1828,Z2729⟩,⟨⟨Z534,Z3996,Z534,Z534⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u71 Z1994 71),Z2886⟩,⟨⟨(R u7 Z695 7),Z4065,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u126 Z1516 126),Z2238,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R Z4154 u115 115),Z935,Z935⟩,(R (R Z1687 u105 105) u113 113),Z2433⟩,⟨⟨(R u1 Z379 1),Z3942,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),Z1852,Z2766⟩,⟨⟨Z576,Z4014,Z576,Z576⟩,Z1382,Z2038,Z2910⟩,⟨⟨Z735,Z4082,Z735,Z735⟩,Z1546,(R u61 Z2284 61),Z3384⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3866,(R u6 Z255 6),(R u6 Z255 6)⟩,Z998,(R (R Z1744 u106 106) u114 114),Z2469⟩,⟨⟨Z442,Z3962,Z442,Z442⟩,Z1163,Z1905,Z2811⟩,⟨⟨Z613,Z4031,Z613,Z613⟩,Z1418,(R (R (R Z2140 u41 41) u58 58) u170 170),(R u126 (R u122 Z3203 122) 126)⟩,⟨⟨Z778,(R Z4099 u124 124),Z778,Z778⟩,Z1571,Z2334,Z3445⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3907 u90 90),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1039,Z1774,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z501,Z3980,Z501,Z501⟩,Z1207,(R u70 Z1949 70),Z2846⟩,⟨⟨(R u6 Z653 6),(R Z4048 u90 90),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),(R (R Z2222 u105 105) u123 123),(R Z3262 u123 123)⟩,⟨⟨Z845,(R (R Z4117 u106 106) u115 115),Z845,Z845⟩,(R (R Z1609 u64 64) u160 160),Z2384,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,(R Z4140 u114 114),Z903,Z903⟩,Z1635,Z2414⟩,⟨⟨Z315,(R Z3927 u115 115),Z315,Z315⟩,(R u70 Z1093 70),Z1832,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z553 u140 140),Z4000,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2002 71),Z2891⟩,⟨⟨(R u7 Z706 7),Z4069,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1528 u90 90),Z2242,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,(R Z4159 u124 124),Z952,Z952⟩,Z1698,Z2439⟩,⟨⟨(R u65 Z405 65),(R Z3947 u90 90),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),(R Z1876 u5 5),Z2782⟩,⟨⟨Z580,Z4018,Z580,Z580⟩,Z1387,Z2048,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z749,Z4086,Z749,Z749⟩,Z1555,Z2306,Z3390⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3871,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1002,Z1749,Z2474⟩,⟨⟨Z474,(R Z3966 u114 114),Z474,Z474⟩,Z1181,(R u6 Z1920 6),Z2815⟩,⟨⟨Z622,Z4035,Z622,Z622⟩,Z1428,Z2188,(R u61 Z3226 61)⟩,⟨⟨Z787,Z4104,Z787,Z787⟩,Z1576,(R Z2353 u62 62),Z3471⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3911,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1048,(R Z1797 u115 115),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z507,(R Z3984 u90 90),Z507,Z507⟩,Z1283,Z1958,(R Z2855 u115 115)⟩,⟨⟨(R u70 Z668 70),(R (R Z4052 u90 90) u106 106),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1482,Z2226,(R u126 Z3294 126)⟩,⟨⟨Z852,(R Z4122 u106 106),Z852,Z852⟩,(R (R Z1613 u64 64) u160 160),Z2388,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3551,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z4127,Z863,Z863⟩,Z1620,Z2394⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3916,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1060 6),Z1804,(R (R (R Z2694 u114 114) u115 115) u124 124)⟩,⟨⟨Z519,Z3989,Z519,Z519⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u7 Z1976 7),Z2863⟩,⟨⟨(R u70 Z677 70),(R (R Z4057 u90 90) u115 115),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1492,Z2231,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3651,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z4146,Z913,Z913⟩,Z1640,Z2420⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3932,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1102 70),Z1842,Z2753⟩,⟨⟨Z561,Z4005,Z561,Z561⟩,Z1375,Z2019,Z2902⟩,⟨⟨(R u71 Z721 71),(R Z4074 u124 124),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1538,Z2267,Z3372⟩⟩,⟨⟨⟨Z162,Z3816,Z162,Z162⟩,(R (R Z977 u52 52) u148 148),Z1707,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z427,Z3953,Z427,Z427⟩,(R u71 Z1148 71),Z1886,(R u126 Z2794 126)⟩,⟨⟨Z593,Z4023,Z593,Z593⟩,Z1392,Z2060,(R u126 (R u122 Z3195 122) 126)⟩,⟨⟨Z760,Z4092,Z760,Z760⟩,Z1563,(R Z2326 u125 125),Z3422⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3900,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1025 u5 5),Z1758,Z2483⟩,⟨⟨Z484,Z3971,Z484,Z484⟩,Z1193,(R u70 Z1935 70),Z2824⟩,⟨⟨(R u6 Z638 6),Z4040,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1449 u25 25) u157 157),Z2201,Z3246⟩,⟨⟨(R u1 Z798 1),Z4109,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1585,(R u126 Z2363 126),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z895 u90 90) u114 114),Z4132,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1626,Z2404⟩,⟨⟨(R u71 Z308 71),Z3920,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1073 6),(R (R Z1823 u52 52) u164 164),(R u61 Z2702 61)⟩,⟨⟨Z527,(R Z3993 u106 106),Z527,Z527⟩,Z1328,(R u71 Z1988 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z688 7),(R Z4062 u90 90),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1509,Z2235,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3670,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,(R (R Z4150 u114 114) u124 124),Z925,Z925⟩,(R u65 Z1670 65),Z2425⟩,⟨⟨Z368,Z3938,Z368,Z368⟩,(R u7 Z1113 7),Z1849,Z2759⟩,⟨⟨Z572,(R Z4009 u124 124),Z572,Z572⟩,Z1379,Z2028,Z2907⟩,⟨⟨(R u71 Z729 71),(R Z4079 u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1543,(R (R Z2275 u106 106) u124 124),Z3378⟩⟩,⟨⟨⟨Z188,Z3825,Z188,Z188⟩,Z990,Z1720,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z434,(R Z3958 u106 106),Z434,Z434⟩,(R u71 Z1155 71),Z1895,Z2808⟩,⟨⟨Z609,Z4027,Z609,Z609⟩,Z1406,Z2132,(R u126 Z3200 126)⟩,⟨⟨Z772,(R Z4096 u115 115),Z772,Z772⟩,Z1567,Z2330,Z3430⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3904,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1034,Z1769,Z2487⟩,⟨⟨Z493,Z3977,Z493,Z493⟩,Z1200,(R u70 Z1944 70),Z2836⟩,⟨⟨(R u6 Z648 6),Z4044,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,(R (R Z2219 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),(R Z4114 u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1590,(R Z2377 u106 106),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z4136,Z899,Z899⟩,Z1631,Z2411⟩,⟨⟨(R u71 Z312 71),Z3924,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),Z1829,Z2730⟩,⟨⟨(R Z550 u140 140),Z3997,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u71 Z1997 71),Z2888⟩,⟨⟨(R u7 Z701 7),(R Z4066 u106 106),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u126 Z1517 126),Z2239,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z947 u115 115),(R (R Z4155 u115 115) u124 124),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1693,Z2434⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3944,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u7 Z1122 7),Z1863,(R Z2777 u62 62)⟩,⟨⟨Z577,Z4015,Z577,Z577⟩,Z1384,Z2042,Z2911⟩,⟨⟨Z739,(R Z4083 u114 114),Z739,Z739⟩,Z1547,(R u61 Z2286 61),Z3385⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3867,(R u6 Z256 6),(R u6 Z256 6)⟩,Z999,(R (R Z1745 u106 106) u114 114),Z2470⟩,⟨⟨Z443,Z3963,Z443,Z443⟩,Z1172,(R u6 Z1909 6),Z2812⟩,⟨⟨Z616,(R Z4032 u90 90),Z616,Z616⟩,(R (R Z1423 u90 90) u124 124),(R (R (R Z2141 u41 41) u58 58) u170 170),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z781,Z4101,Z781,Z781⟩,Z1572,Z2336,Z3446⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3908 u90 90),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1041,Z1777,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z503,Z3981,Z503,Z503⟩,Z1210,(R u70 Z1950 70),Z2847⟩,⟨⟨(R u70 Z661 70),(R Z4049 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1479 u89 89) u125 125),Z2223,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z847,(R Z4118 u106 106),Z847,Z847⟩,(R (R Z1610 u64 64) u160 160),Z2385,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3642,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,(R Z4141 u115 115),Z905,Z905⟩,Z1636,Z2415⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3928 u115 115),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1095 70),Z1833,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z557,(R Z4001 u114 114),Z557,Z557⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2003 71),Z2892⟩,⟨⟨(R Z709 u143 143),(R Z4070 u114 114),(R Z709 u143 143),(R Z709 u143 143)⟩,Z1534,Z2243,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,Z4161,Z963,Z963⟩,Z1699,Z2444⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3948 u90 90),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1139 71),Z1880,Z2783⟩,⟨⟨Z581,Z4019,Z581,Z581⟩,Z1388,Z2049,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z751,(R Z4087 u124 124),Z751,Z751⟩,Z1558,Z2311,Z3412⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3872,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1003,Z1751,Z2476⟩,⟨⟨Z477,(R Z3967 u115 115),Z477,Z477⟩,Z1184,(R u6 Z1921 6),Z2817⟩,⟨⟨Z625,Z4036,Z625,Z625⟩,(R u61 Z1432 61),(R (R (R Z2191 u41 41) u59 59) u171 171),(R u61 Z3227 61)⟩,⟨⟨Z789,Z4105,Z789,Z789⟩,Z1578,(R Z2354 u62 62),Z3472⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3912,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1051 u69 69),(R Z1798 u115 115),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z510,Z3985,Z510,Z510⟩,Z1286,(R u7 Z1965 7),(R Z2857 u115 115)⟩,⟨⟨(R u70 Z670 70),(R Z4053 u90 90),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1483,Z2227,Z3298⟩,⟨⟨Z854,Z4123,Z854,Z854⟩,Z1614,Z2389,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3602,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z4128,Z866,Z866⟩,Z1621,Z2395⟩,⟨⟨(R u71 Z301 71),(R Z3917 u106 106),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1063 6),Z1812,(R (R (R Z2695 u114 114) u115 115) u124 124)⟩,⟨⟨Z521,Z3990,Z521,Z521⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1977 7),Z2869⟩,⟨⟨(R u70 Z679 70),(R Z4058 u90 90),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1493,Z2232,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3661,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,(R (R Z4147 u114 114) u115 115),Z916,Z916⟩,(R u1 Z1644 1),Z2421⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3933 u124 124),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1103 70),Z1846,Z2754⟩,⟨⟨Z562,Z4006,Z562,Z562⟩,Z1376,Z2022,Z2903⟩,⟨⟨(R u71 Z723 71),Z4076,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1539,(R (R Z2270 u106 106) u124 124),Z3373⟩⟩,⟨⟨⟨Z163,Z3817,Z163,Z163⟩,Z981,Z1710,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z428,Z3954,Z428,Z428⟩,(R u71 Z1150 71),Z1889,(R Z2802 u114 114)⟩,⟨⟨(R Z601 u5 5),Z4024,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1393,Z2061,(R u126 (R u122 Z3196 122) 126)⟩,⟨⟨Z761,Z4093,Z761,Z761⟩,Z1564,(R (R Z2327 u105 105) u125 125),Z3424⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3901,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1027 u5 5),Z1760,Z2484⟩,⟨⟨Z486,Z3972,Z486,Z486⟩,Z1194,(R u70 Z1938 70),Z2829⟩,⟨⟨(R u6 Z642 6),(R Z4041 u114 114),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1456,Z2214,Z3247⟩,⟨⟨(R u1 Z804 1),(R Z4110 u124 124),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1586,(R u126 Z2365 126),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z896 u90 90) u114 114),(R Z4133 u114 114),(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1627,Z2406⟩,⟨⟨(R u71 Z309 71),Z3921,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1074 6),(R (R Z1824 u52 52) u164 164),(R u61 Z2715 61)⟩,⟨⟨Z528,(R Z3994 u106 106),Z528,Z528⟩,Z1339,(R u71 Z1991 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z691 7),Z4063,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1510,Z2236,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3689,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,(R Z4152 u114 114),Z926,Z926⟩,(R u65 Z1673 65),Z2427⟩,⟨⟨(R u1 Z370 1),Z3940,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1850,Z2760⟩,⟨⟨Z574,(R Z4010 u124 124),Z574,Z574⟩,Z1380,Z2033,Z2908⟩,⟨⟨(R u71 Z730 71),Z4080,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1544,Z2276,Z3380⟩⟩,⟨⟨⟨Z189,Z3854,Z189,Z189⟩,Z992,(R Z1742 u114 114),Z2462⟩,⟨⟨Z437,Z3959,Z437,Z437⟩,(R u71 Z1156 71),(R Z1900 u69 69),Z2809⟩,⟨⟨Z610,Z4028,Z610,Z610⟩,Z1407,Z2135,(R u126 (R u122 Z3201 122) 126)⟩,⟨⟨Z775,Z4097,Z775,Z775⟩,Z1569,Z2331,Z3441⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3905,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1035,Z1772,Z2560⟩,⟨⟨Z495,Z3978,Z495,Z495⟩,Z1202,(R u70 Z1946 70),Z2840⟩,⟨⟨(R u6 Z650 6),(R Z4045 u124 124),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z4115 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1595,Z2382,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,(R Z4137 u124 124),Z900,Z900⟩,Z1633,Z2412⟩,⟨⟨(R u71 Z313 71),(R Z3925 u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),Z1830,Z2736⟩,⟨⟨(R Z551 u140 140),Z3998,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1354,(R u71 Z1999 71),Z2889⟩,⟨⟨(R u7 Z703 7),Z4067,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1522 126),Z2240,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3746,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z950 u115 115),(R Z4157 u115 115),(R Z950 u115 115),(R Z950 u115 115)⟩,Z1695,Z2435⟩,⟨⟨(R u65 Z396 65),Z3945,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),(R Z1874 u5 5),(R Z2778 u62 62)⟩,⟨⟨Z578,(R Z4016 u90 90),Z578,Z578⟩,Z1385,Z2043,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z745,(R Z4084 u115 115),Z745,Z745⟩,Z1552,(R (R Z2298 u41 41) u173 173),Z3386⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3868,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1000,Z1746,Z2471⟩,⟨⟨Z448,Z3964,Z448,Z448⟩,Z1174,(R u6 Z1912 6),Z2813⟩,⟨⟨Z618,Z4033,Z618,Z618⟩,(R (R Z1424 u90 90) u124 124),(R (R Z2143 u58 58) u170 170),Z3211⟩,⟨⟨Z784,(R Z4102 u106 106),Z784,Z784⟩,Z1573,Z2340,Z3469⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3909,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1043,Z1783,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z504,Z3982,Z504,Z504⟩,Z1212,(R u70 Z1951 70),(R Z2853 u115 115)⟩,⟨⟨(R u70 Z664 70),(R Z4050 u90 90),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1480 u89 89) u125 125),Z2224,(R u126 Z3292 126)⟩,⟨⟨Z849,(R Z4119 u106 106),Z849,Z849⟩,(R (R Z1611 u64 64) u160 160),Z2386,Z3521⟩⟩⟩,⟨⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨Z907,Z4142,Z907,Z907⟩,Z1637,Z2416⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3929,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1097 70),Z1837,(R Z2750 u125 125)⟩,⟨⟨Z558,(R Z4002 u114 114),Z558,Z558⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2004 71),Z2896⟩,⟨⟨(R u71 Z714 71),(R Z4071 u115 115),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1535,Z2254,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z973 u52 52) u148 148),(R Z4162 u124 124),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1701,Z2446⟩,⟨⟨Z421,Z3950,Z421,Z421⟩,(R u71 Z1142 71),Z1881,(R u126 Z2787 126)⟩,⟨⟨Z586,Z4020,Z586,Z586⟩,Z1389,Z2051,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z752,Z4089,Z752,Z752⟩,Z1560,Z2317,Z3413⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3896,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1004,Z1752,Z2478⟩,⟨⟨Z478,(R Z3968 u115 115),Z478,Z478⟩,Z1186,(R u6 Z1923 6),Z2818⟩,⟨⟨(R Z627 u69 69),(R Z4037 u106 106),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u61 Z1437 61),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3231⟩,⟨⟨Z790,(R Z4106 u114 114),Z790,Z790⟩,Z1579,Z2357,Z3488⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3913,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1053 u69 69),Z1799,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z512,Z3986,Z512,Z512⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u7 Z1967 7),(R Z2858 u115 115)⟩,⟨⟨(R u70 Z673 70),(R Z4054 u90 90),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1484,Z2228,Z3299⟩,⟨⟨Z856,Z4124,Z856,Z856⟩,Z1615,Z2390,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173218 ok2173218)
