import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 16913350762) (lf 127005338443943) (lf 127005338443943)) (lf 12953575585) (lf 130307766132901)) (node (node (lf 10403111059) (lf 3441009) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 129207314784459) (lf 132507057873069)) (node (node (lf 7969714099905612644488) (lf 15033630744) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730988573316399126) (lf 1744981) (lf 811059)) (node (node (lf 1318945) (lf 119859653066816) (lf 1318945) (lf 1318945)) (lf 11658617006051033448476) (lf 1567303803656044572) (lf 3514795))) (node (node (node (lf 1220741) (lf 3408201) (lf 1220741) (lf 1220741)) (lf 89464347826477860678565896) (lf 55531042021443) (lf 130857454854310)) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 14027432139) (lf 62129856929839)) (node (node (lf 120409073901723) (lf 128654135607336) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 48934106488855) (lf 8523833435)) (node (node (lf 6644080675) (lf 16107044936) (lf 6644080675) (lf 6644080675)) (lf 139100905971869) (lf 69825364451407) (lf 3391763))) (node (node (node (lf 630829) (lf 3359063) (lf 630829) (lf 630829)) (lf 58827831861283) (lf 56630151028807) (lf 128108608659625)) (node (node (lf 47832447000599) (lf 2031749) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 7449731143) (lf 140203773485287)) (node (node (lf 10805813403) (lf 16644472884) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 48934106505241) (lf 115457101795695841518534718)) (node (node (lf 88253503491431971867082756) (lf 128657222615126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705583) (lf 140202699579551) (lf 3211553))) (node (node (node (lf 401425) (lf 3457381) (lf 401425) (lf 401425)) (lf 3288703013) (lf 48933703852103) (lf 130307900137643)) (node (node (lf 7895918115861830975622) (lf 2064391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93091568007182266614972436) (lf 62127843418185) (lf 13577312605488510992464)) (node (node (lf 6375596059) (lf 139650191573046) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 52233044189259) (lf 16712081601)) (node (node (lf 8412526040113757855876) (lf 2031840) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9371810785588751548590) (lf 6778806339) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 139654083887216) (lf 127005875298467) (lf 127005875298467)) (lf 6644392003) (lf 129757943210148)) (node (node (lf 29138736029715) (lf 3359091) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 981897982156300482) (lf 139104127639757)) (node (node (lf 1269787) (lf 16912678936) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 12544308438262711230484) (lf 7852433461)) (node (node (lf 10625473221738958618640) (lf 128655746220096) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139101174472891) (lf 139103053766869) (lf 3178765))) (node (node (node (lf 188423) (lf 3539273) (lf 188423) (lf 188423)) (lf 128105521160357) (lf 55531042086981) (lf 62129454243941)) (node (node (lf 117110136316053) (lf 3506559) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 14027432133) (lf 69826572574799)) (node (node (lf 981886983818403986) (lf 139649252048936) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953443865) (lf 103367511432038939215052822) (lf 8255135803)) (node (node (lf 11208532131) (lf 117661971955796) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 12913148743045081579550) (lf 3277077))) (node (node (node (lf 1679533) (lf 3490135) (lf 1679533) (lf 1679533)) (lf 129204227498147) (lf 98531217821735768159698950) (lf 132506789388457)) (node (node (lf 84022336846697872777953286) (lf 139271) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 14027448519) (lf 140203773485231)) (node (node (lf 10805813397) (lf 105565330604086) (lf 10805813397) (lf 10805813397)) (lf 136902151184537) (lf 136904298930391) (lf 17114833121)) (node (node (lf 99517145063587) (lf 139652339056726) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405487) (lf 9371954918370892693662) (lf 3227941))) (node (node (node (lf 1450129) (lf 3408231) (lf 1450129) (lf 1450129)) (lf 7315234853) (lf 99135754527523827993837576) (lf 130857655943338)) (node (node (lf 18143619768341) (lf 1835153) (lf 18143619768341) (lf 18143619768341)) (lf 101716973625493) (lf 1080987069898670224) (lf 13577312604388730732592)) (node (node (lf 86441664369572614550798358) (lf 119859250413626) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 104466222637210) (lf 12765696389844770185242) (lf 3162371)) (node (node (lf 30239724216359) (lf 128658162139236) (lf 30239724216359) (lf 30239724216359)) (lf 9371806279240076607646) (lf 6913024035) (lf 3391797)))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (lf 8486322024707362447494) (lf 1614019) (lf 108203214782563847118798918)) (node (node (lf 29139004497941) (lf 3506547) (lf 29139004497941) (lf 29139004497941)) (lf 7449468971) (lf 1679437) (lf 139104127590605)) (node (node (lf 50031738707987) (lf 102265856147496) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 14564368533) (lf 7986798679)) (node (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 123709890928797) (lf 3293453))) (node (node (node (lf 1237127) (lf 3178833) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 1026932878448541828) (lf 62129454243881)) (node (node (lf 7822230218758660702340) (lf 1089608) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62126769446959) (lf 15906611405) (lf 61030076833839)) (node (node (lf 1946378261) (lf 12080185396) (lf 1946378261) (lf 1946378261)) (lf 136901614297269) (lf 14967038151) (lf 139104060407996)) (node (node (lf 1351717) (lf 128657088397396) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 123710025195679) (lf 3424537))) (node (node (node (lf 1433735) (lf 3195229) (lf 1433735) (lf 1433735)) (lf 129205167055019) (lf 127008023109831) (lf 1080992019110461608)) (node (node (lf 118207768879251) (lf 14362402902) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 14966972619) (lf 9372026984762366017710)) (node (node (lf 14832345237) (lf 119858981978166) (lf 14832345237) (lf 14832345237)) (lf 9150449853405433495704) (lf 123709622493337) (lf 17114800321)) (node (node (lf 125906229436579) (lf 131956025983066) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309487) (lf 15101305049) (lf 3309863))) (node (node (node (lf 1812111379) (lf 3539303) (lf 1812111379) (lf 1812111379)) (lf 11611234469) (lf 58829979639883) (lf 62129722712109)) (node (node (lf 84628054252196339615170568) (lf 2064529) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101167217803412) (lf 1745091) (lf 1007733)) (node (node (lf 14966595743) (lf 128655343566906) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 14832853147) (lf 3227907)) (node (node (lf 56628540203047) (lf 139653278580836) (lf 56628540203047) (lf 56628540203047)) (lf 96716463925156082222497824) (lf 59930162520101) (lf 3522869)))) (node (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (lf 89464347826477860678582308) (lf 1613893) (lf 131407277777095)) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702699) (lf 7315529805) (lf 9298240007367613317292)) (node (node (lf 120407194837147) (lf 117659019165736) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813353) (lf 119311307415701) (lf 16712016057)) (node (node (lf 8265006124671624741008) (lf 1835080) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472885) (lf 139103053717661) (lf 3244303))) (node (node (node (lf 79790579942186610048679940) (lf 3424597) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 43435608825923) (lf 57731139051561)) (node (node (lf 30238247673875) (lf 15436128358) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446953) (lf 5436465223) (lf 132507192090831)) (node (node (lf 6241394717) (lf 125356405981236) (lf 6241394717) (lf 6241394717)) (lf 136901614297257) (lf 999917878962077846) (lf 14093884496544902529086)) (node (node (lf 29140078370853) (lf 139652204838996) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956087) (lf 122610245099679) (lf 3277083))) (node (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (lf 1053944579064430763) (lf 44535120453701) (lf 109412288176133265261609002)) (node (node (lf 100615985488019) (lf 15704580202) (lf 100615985488019) (lf 100615985488019)) (lf 29140480991253) (lf 16040845519) (lf 62129856946225)) (node (node (lf 2214846487) (lf 128655075131446) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550665754) (lf 1008925627905638552) (lf 16980517089)) (node (node (lf 125906229502117) (lf 15302656100) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 15101206689) (lf 3457321))) (node (node (node (lf 10109040946669330530323) (lf 3309933) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 12685025453) (lf 120410416455883) (lf 13429720636300764741676)) (node (node (lf 119307280507029) (lf 105563317338136) (lf 119307280507029) (lf 119307280507029)) (lf 93696104730989123407855654) (lf 1761427) (lf 974947)) (node (node (lf 12819095703) (lf 139650460008506) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 999920078253801626) (lf 3350935)) (node (node (lf 96218610196643) (lf 16913317990) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238511067168) (lf 107598382910851810972958756) (lf 3473719))))) (node (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 139653681234026) (lf 127005875314855) (lf 127005875314855)) (lf 12953559225) (lf 128108474179749)) (node (node (lf 1237139) (lf 3457393) (lf 1237139) (lf 1237139)) (lf 8707709976289488486564) (lf 129206509461699) (lf 139104127639781)) (node (node (lf 7969822186296669536392) (lf 128653061865496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091751) (lf 64327672045589) (lf 13651140118578578866226)) (node (node (lf 35736342749213) (lf 15033958464) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187765) (lf 123709890977997) (lf 3547567))) (node (node (node (lf 1351813) (lf 3424585) (lf 1351813) (lf 1351813)) (lf 128104447402149) (lf 46734412161093) (lf 127558852591782)) (node (node (lf 117110136283283) (lf 3408255) (lf 117110136283283) (lf 117110136283283)) (lf 12819226795) (lf 13758980293) (lf 69826572574823)) (node (node (lf 120409073868947) (lf 131952670539816) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 12618104422856315822150) (lf 8523833403)) (node (node (lf 3422871587) (lf 2031688) (lf 3422871587) (lf 3422871587)) (lf 7084401006900703232156) (lf 69825364451359) (lf 3522835))) (node (node (node (lf 9887797121271134814212) (lf 3408215) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 10994520702001000833058) (lf 56630687899719) (lf 136905372803303)) (node (node (lf 30238650327059) (lf 2064389) (lf 30238650327059) (lf 30238650327059)) (lf 3959857203) (lf 7449862223) (lf 131407411994831)) (node (node (lf 10537361557) (lf 16912908340) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 48933972287513) (lf 17114587327)) (node (node (lf 88255274378863047984037892) (lf 131955757547606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672815) (lf 9371954918371161194702) (lf 3277089))) (node (node (node (lf 663569) (lf 3506533) (lf 663569) (lf 663569)) (lf 4094042157) (lf 44535120453641) (lf 130857723322570)) (node (node (lf 7896026202252887867526) (lf 2064519) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 93091568025196665124454420) (lf 12396576851988690042896) (lf 13577312605488510992432)) (node (node (lf 4228112407) (lf 105565599039546) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 51133398212635) (lf 16711950529)) (node (node (lf 1368103) (lf 2064608) (lf 1368103) (lf 1368103)) (lf 9371810785588751548574) (lf 6778806307) (lf 3457325)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 2064632) (lf 127005875364007) (lf 127005875364007)) (lf 11880144576919061954627) (lf 127558718357668)) (node (node (lf 46730922074131) (lf 3391859) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 1053955576194228418) (lf 139104127639725)) (node (node (lf 32437539397651) (lf 139648178307096) (lf 32437539397651) (lf 32437539397651)) (lf 104465954168998) (lf 12544308436063486509076) (lf 8523800679)) (node (node (lf 10625612834976808796176) (lf 131954281152576) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 103916399665325) (lf 139103053766861) (lf 3195149))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (lf 128104447385737) (lf 125907840311491) (lf 57731273498697)) (node (node (lf 117110136348821) (lf 3539327) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 15906513101) (lf 69826572574767)) (node (node (lf 981886983952621714) (lf 100067638165556) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719541) (lf 12618104422856248573974) (lf 16980484317)) (node (node (lf 11476967587) (lf 15034122324) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 123710025195735) (lf 3227927))) (node (node (node (lf 918828892453732484) (lf 3539287) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167038635) (lf 118211393151171) (lf 136904835899561)) (node (node (lf 84023517438318590189256710) (lf 12214919222) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405347) (lf 14966989007) (lf 140203773452495)) (node (node (lf 12684894365) (lf 12214403126) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 123709622509721) (lf 17114833089)) (node (node (lf 125905424130211) (lf 15034171482) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 9371950412022486253726) (lf 3162407))) (node (node (node (lf 1712273) (lf 3424615) (lf 1712273) (lf 1712273)) (lf 7315365933) (lf 99135754527527676485861384) (lf 1941613)) (node (node (lf 48930482233367) (lf 2031633) (lf 48930482233367) (lf 48930482233367)) (lf 103915996881045) (lf 1080987069898653840) (lf 16175194345)) (node (node (lf 10805829787) (lf 15033909306) (lf 10805829787) (lf 10805829787)) (lf 103366643761306) (lf 12765696388745191309338) (lf 3187075)) (node (node (lf 56628003282983) (lf 131956697071716) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 7181459523) (lf 3424565)))) (node (node (node (node (lf 1597603) (lf 3473729) (lf 1597603) (lf 1597603)) (lf 8486322024707295297670) (lf 13624729795) (lf 108203214782563847118798886)) (node (node (lf 46731190542357) (lf 3539315) (lf 46731190542357) (lf 46731190542357)) (lf 4228243495) (lf 5436448843) (lf 139104127590573)) (node (node (lf 10404224882845128286226) (lf 105564391079976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465886920854) (lf 14832804037) (lf 7986798647)) (node (node (lf 123708011454617) (lf 14227767368) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 139103322218701) (lf 3326221))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (lf 8560118005452542083208) (lf 1026937276495052932) (lf 57731273269289)) (node (node (lf 7822230220957683957892) (lf 14362386518) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416605737) (lf 8707854109071898132676) (lf 69826438291535)) (node (node (lf 4093878299) (lf 116560312827956) (lf 4093878299) (lf 4093878299)) (lf 106115288719529) (lf 14967038103) (lf 2089087)) (node (node (lf 29139809902627) (lf 131955623329876) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244511) (lf 123710025162959) (lf 3490073))) (node (node (node (lf 1695879) (lf 3342685) (lf 1695879) (lf 1695879)) (lf 129205167022243) (lf 963883583311200390) (lf 1117024664621465768)) (node (node (lf 100615985504407) (lf 1835015) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 16040714443) (lf 9372026984762365821102)) (node (node (lf 14832607389) (lf 15033876534) (lf 14832607389) (lf 14832607389)) (lf 9150449853405299277976) (lf 136903762026649) (lf 16980582641)) (node (node (lf 99517413531813) (lf 16644784218) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309471) (lf 123709890961569) (lf 3375401))) (node (node (node (lf 3422724115) (lf 3359083) (lf 3422724115) (lf 3422724115)) (lf 12684992683) (lf 58829979607107) (lf 59930565189677)) (node (node (lf 84628054252200188107210760) (lf 92369177608216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103366241058964) (lf 1745043) (lf 958563)) (node (node (lf 10671579287) (lf 131953878499386) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 14967070923) (lf 3260675)) (node (node (lf 88858040197222780681601030) (lf 128658296356966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238779568176) (lf 59930162274341) (lf 3359031)))) (node (node (node (node (lf 303109) (lf 3391811) (lf 303109) (lf 303109)) (lf 89464347790445215167578120) (lf 46734143692867) (lf 131407277777063)) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702695) (lf 6241755205) (lf 1957999)) (node (node (lf 102814874558611) (lf 15033761832) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 121510330671253) (lf 16711884985)) (node (node (lf 1335331) (lf 15301640264) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 8265136760400524181660) (lf 3260687))) (node (node (node (lf 684626317392527492) (lf 3473749) (lf 684626317392527492) (lf 684626317392527492)) (lf 32438747504683) (lf 47833655337027) (lf 62129453998121)) (node (node (lf 47830433718291) (lf 15704563818) (lf 47830433718291) (lf 47830433718291)) (lf 91882494582086001678942224) (lf 6376005711) (lf 132507192090799)) (node (node (lf 4093878293) (lf 126455917625396) (lf 4093878293) (lf 4093878293)) (lf 136901614297241) (lf 1777753) (lf 14093884496544902398014)) (node (node (lf 55528357437477) (lf 15034138710) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956079) (lf 140202699612367) (lf 3490079))) (node (node (node (lf 927837191354318982) (lf 3375461) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 48933166964805) (lf 109412288176132714901618730)) (node (node (lf 118209782145171) (lf 16107233392) (lf 118209782145171) (lf 118209782145171)) (lf 93089501971846011145191444) (lf 8781650092566125297862) (lf 62129856716849)) (node (node (lf 4228128799) (lf 131953610063926) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550600218) (lf 1117012018962530456) (lf 16980517057)) (node (node (lf 6641602578041397330052) (lf 15436873830) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551833775) (lf 8302034753247350751392) (lf 3506473))) (node (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 129206509478091) (lf 132507057873125)) (node (node (lf 101715631349911) (lf 10201137176) (lf 101715631349911) (lf 101715631349911)) (lf 93696104730989123407855638) (lf 1794243) (lf 974899)) (node (node (lf 14966579351) (lf 12885491776) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 1810525) (lf 3416479)) (node (node (lf 100616656707747) (lf 139653412798566) (lf 100616656707747) (lf 100616656707747)) (lf 11806208974138999439392) (lf 107598678058756990325784612) (lf 3506487))))) (node (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 16644964464) (lf 100617059360931) (lf 100617059360931)) (lf 12953559201) (lf 130307497435301)) (node (node (lf 1269907) (lf 3482023) (lf 1269907) (lf 1269907)) (lf 1433647) (lf 129207314800843) (lf 130307900350669)) (node (node (lf 7969822190145161576584) (lf 131951596797976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 64327135043605) (lf 7852564565)) (node (node (lf 35736342749209) (lf 125357211287616) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187757) (lf 139103322218715) (lf 3383707))) (node (node (node (lf 1613957) (lf 3457353) (lf 1613957) (lf 1613957)) (lf 128105521160359) (lf 55530505183301) (lf 130857387475110)) (node (node (lf 99516339658901) (lf 3441023) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 14832738507) (lf 62129856897103)) (node (node (lf 837756402579759250) (lf 16644374568) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542169) (lf 12618104422856315822102) (lf 8255266907)) (node (node (lf 6644097059) (lf 2064456) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401697964) (lf 69825364418639) (lf 3178773))) (node (node (node (lf 1417373) (lf 3424599) (lf 1417373) (lf 1417373)) (lf 10994736874783114616866) (lf 56630687883331) (lf 136904835915945)) (node (node (lf 47832446984211) (lf 2064517) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 100949364644900102929465414) (lf 131407411994799)) (node (node (lf 12684861595) (lf 139650057355316) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 123709622509781) (lf 140203706269886)) (node (node (lf 88255274414894044026257412) (lf 16644751446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216672799) (lf 9371954918371161194654) (lf 3178789))) (node (node (node (lf 1187977) (lf 3539301) (lf 1187977) (lf 1187977)) (lf 7315267629) (lf 44535120437257) (lf 130857723322538)) (node (node (lf 7896026205551422750854) (lf 17046757502) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93091568025198314593222676) (lf 123709085573325) (lf 13577312605488510795824)) (node (node (lf 6375596055) (lf 12482838586) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 52232909840411) (lf 1144052859925168320)) (node (node (lf 30239321546787) (lf 17047486590) (lf 30239321546787) (lf 30239321546787)) (lf 9371810785588751483038) (lf 7181492323) (lf 3211569)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 17047683198) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13356277955) (lf 129757741613220)) (node (node (lf 46731190509587) (lf 3424627) (lf 46731190509587) (lf 46731190509587)) (lf 3154468903) (lf 1053962173263995074) (lf 139104396091621)) (node (node (lf 50031738724379) (lf 98967321215016) (lf 50031738724379) (lf 50031738724379)) (lf 104465954168982) (lf 12544308438262509764628) (lf 8523800663)) (node (node (lf 123705863954589) (lf 16644571200) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 139103053766813) (lf 3244301))) (node (node (node (lf 581639) (lf 3375437) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 125908377247941) (lf 57731273498665)) (node (node (lf 6641530511650192507012) (lf 12214902838) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1450033) (lf 14832738501) (lf 69826438324327)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 14564384967) (lf 16980484285)) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 123710025195727) (lf 3277079))) (node (node (node (lf 9961593105864873607174) (lf 3359067) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082649251) (lf 127007486173379) (lf 136905372803241)) (node (node (lf 84023517546408279781031942) (lf 12886007872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 16040730831) (lf 140203773452463)) (node (node (lf 14832378013) (lf 116560447045686) (lf 14832378013) (lf 14832378013)) (lf 7084382990303170461848) (lf 136903762043033) (lf 17114800369)) (node (node (lf 99517413499043) (lf 126458467762266) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372719) (lf 15101321433) (lf 3211559))) (node (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (lf 90673421238059478307651620) (lf 1663051) (lf 62129722712165)) (node (node (lf 48930482233353) (lf 2031761) (lf 48930482233353) (lf 48930482233353)) (lf 103366442524836) (lf 1761493) (lf 16175177961)) (node (node (lf 10805829783) (lf 125356808634426) (lf 10805829783) (lf 10805829783)) (lf 104466155389082) (lf 12765696389844702937114) (lf 3195139)) (node (node (lf 56628540153895) (lf 16644866148) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260913) (lf 7181459491) (lf 3473717)))) (node (node (node (node (lf 873787397950718084) (lf 3506497) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 1630403) (lf 108203214755541699262988326)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (lf 7449468967) (lf 5436448837) (lf 8855504637150434525356)) (node (node (lf 10404368998033204142098) (lf 11274879016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 14832803989) (lf 7986667575)) (node (node (lf 7084274890716363292816) (lf 14362001480) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 139103322218653) (lf 3162383))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (lf 8560118009301034123400) (lf 8412670172895966150788) (lf 62129454227529)) (node (node (lf 1237015) (lf 1835013) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 1695823) (lf 69826438291503)) (node (node (lf 2214830101) (lf 117659824472116) (lf 2214830101) (lf 2214830101)) (lf 136902151184567) (lf 14430036119) (lf 69827243532351)) (node (node (lf 55528088969251) (lf 16644735060) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956091) (lf 123710025162911) (lf 3522841))) (node (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (lf 837765199746654370) (lf 1035941177349128326) (lf 1117024664621449384)) (node (node (lf 118208171548823) (lf 1835143) (lf 118208171548823) (lf 118208171548823)) (lf 31339638579237) (lf 14966972615) (lf 9372026984762097385646)) (node (node (lf 8117414157133615939732) (lf 125356540198966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 136904298930329) (lf 16980582625)) (node (node (lf 125905692598437) (lf 16913219674) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866551) (lf 15101304993) (lf 3408169))) (node (node (node (lf 1812127763) (lf 3391851) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 12175328513094859710530) (lf 62129722662989)) (node (node (lf 84628054252200188107194376) (lf 98966247473176) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 846777897163456660) (lf 1794263) (lf 958515)) (node (node (lf 12819095707) (lf 16644522042) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 14967070875) (lf 3293443)) (node (node (lf 88859811084653856798556166) (lf 131956831289446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238779568160) (lf 107598678076773038304280644) (lf 3408183)))) (node (node (node (node (lf 565253) (lf 3227975) (lf 565253) (lf 565253)) (lf 89464347826474012186542088) (lf 55530236715075) (lf 128108608413863)) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 7315628109) (lf 62129856929895)) (node (node (lf 120409073885339) (lf 125355600674856) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 990910679573102740) (lf 136904768684216)) (node (node (lf 2617548835) (lf 15435874376) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 1826911) (lf 3293455))) (node (node (node (lf 756683911430455428) (lf 3490133) (lf 756683911430455428) (lf 756683911430455428)) (lf 58827831877675) (lf 56629748359235) (lf 132506789404901)) (node (node (lf 30238650343447) (lf 16107217008) (lf 30238650343447) (lf 30238650343447)) (lf 8855234388183685070992) (lf 7449747535) (lf 132507192058031)) (node (node (lf 6241361941) (lf 128654940913716) (lf 6241361941) (lf 6241361941)) (lf 106115288703129) (lf 48934106603593) (lf 14093884496544365527102)) (node (node (lf 55528894308389) (lf 125358687682646) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956063) (lf 140202699612319) (lf 3522847))) (node (node (node (lf 139273) (lf 3391845) (lf 139273) (lf 139273)) (lf 3020251173) (lf 57729259987013) (lf 131407546245323)) (node (node (lf 118209782210711) (lf 2031623) (lf 118209782210711) (lf 118209782210711)) (lf 93091568025198314593337380) (lf 1712209) (lf 62129722695729)) (node (node (lf 6375612447) (lf 16644489270) (lf 6375612447) (lf 6375612447)) (lf 94905178124557991190806554) (lf 1117015867454570648) (lf 16980385985)) (node (node (lf 8412490009117514285188) (lf 15705309290) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833759) (lf 6913040483) (lf 3522857))) (node (node (node (lf 10403094675) (lf 3375473) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 120410282221763) (lf 139104396091627)) (node (node (lf 119307280490633) (lf 116558433779736) (lf 119307280490633) (lf 119307280490633)) (lf 93696104703966975552176150) (lf 1794195) (lf 1007715)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (lf 35738221977629) (lf 51133398294605) (lf 3449251)) (node (node (lf 127004935774371) (lf 131957099724906) (lf 127004935774371) (lf 127004935774371)) (lf 12953575613) (lf 107598678076773038304034852) (lf 3522871))))) (node (node (node (node (node (lf 1597573) (lf 3178813) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 16913399920) (lf 127005338427555) (lf 127005338427555)) (lf 7121298999747529801888) (lf 129757943210180)) (node (node (lf 1220629) (lf 3539313) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 129207314768067) (lf 130307900350637)) (node (node (lf 7969822190145161560200) (lf 16644243480) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107859607) (lf 12544308438262711230532) (lf 7852564533)) (node (node (lf 35736342732825) (lf 126456722931776) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 123709890977949) (lf 3211529))) (node (node (node (lf 73735) (lf 3490121) (lf 73735) (lf 73735)) (lf 128104447402121) (lf 55531042054213) (lf 1908841)) (node (node (lf 117108525703317) (lf 3473791) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 15906480331) (lf 62129856897071)) (node (node (lf 981871590655615122) (lf 16912810024) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 12618104419557713690646) (lf 8255266875)) (node (node (lf 6644129827) (lf 17046683720) (lf 6644129827) (lf 6644129827)) (lf 9298023808194401697948) (lf 69825364418591) (lf 3227925))) (node (node (node (lf 1679517) (lf 3473751) (lf 1679517) (lf 1679517)) (lf 102815948431523) (lf 56630687948871) (lf 136905372803301)) (node (node (lf 47832447049751) (lf 17046741118) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 14027448523) (lf 140203773485263)) (node (node (lf 14832345243) (lf 102266795671606) (lf 14832345243) (lf 14832345243)) (lf 136902151184553) (lf 136903762043093) (lf 17114833145)) (node (node (lf 95119098552483) (lf 16913186902) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405495) (lf 9371954918371161129118) (lf 3195173))) (node (node (node (lf 1319057) (lf 3359079) (lf 1319057) (lf 1319057)) (lf 4094009381) (lf 99135754527527676485877828) (lf 129758144315562)) (node (node (lf 1253401) (lf 1835025) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 1080978823360118928) (lf 13577312605488242360368)) (node (node (lf 6375858207) (lf 116560715481146) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 12765696389844770185290) (lf 1144050660901912768)) (node (node (lf 56627600613411) (lf 126459138850916) (lf 56627600613411) (lf 56627600613411)) (lf 9371810785588483047582) (lf 6913024067) (lf 3375413)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 17047715966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624713411) (lf 1892455)) (node (node (lf 46732801122323) (lf 3473779) (lf 46732801122323) (lf 46732801122323)) (lf 4228243499) (lf 1053962173398212802) (lf 132507057823949)) (node (node (lf 50031738740763) (lf 100066832859176) (lf 50031738740763) (lf 50031738740763)) (lf 101167352037526) (lf 14564368581) (lf 8523800631)) (node (node (lf 123705863954585) (lf 16913006656) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 139103322218709) (lf 3260685))) (node (node (node (lf 1122439) (lf 3457359) (lf 1122439) (lf 1122439)) (lf 8560118009301034123428) (lf 954875284410613892) (lf 62129454243913)) (node (node (lf 7822122132367603810436) (lf 12885991488) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695688745) (lf 15906480325) (lf 61030076833871)) (node (node (lf 2214830107) (lf 105565196386356) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 14564384919) (lf 16980353213)) (node (node (lf 93469629776035) (lf 126458065109076) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244535) (lf 140202833862875) (lf 3408153))) (node (node (node (lf 1302663) (lf 3391835) (lf 1302663) (lf 1302663)) (lf 129204361715875) (lf 127008023044291) (lf 1117024664621465828)) (node (node (lf 100615582834835) (lf 1105992) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 13893198023) (lf 9372026984762366017742)) (node (node (lf 12684861589) (lf 117659958689846) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433594024) (lf 136904298930389) (lf 17114800353)) (node (node (lf 125905692565667) (lf 128657491050586) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372703) (lf 15101321377) (lf 3227943))) (node (node (node (lf 1543675923) (lf 3506535) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 58829979623499) (lf 62129722712141)) (node (node (lf 84628054252200188107210772) (lf 2064401) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366442524820) (lf 1794261) (lf 974965)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 14832853195) (lf 3219847)) (node (node (lf 56628540137507) (lf 16913301604) (lf 56628540137507) (lf 56628540137507)) (lf 35738356162593) (lf 1876069) (lf 3506485)))) (node (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (lf 26940786663461) (lf 1663171) (lf 108203214782563847118569510)) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (lf 7449600047) (lf 6241787981) (lf 9298240007368015970476)) (node (node (lf 102815008792731) (lf 116559507521576) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558581) (lf 14295802005) (lf 16712016089)) (node (node (lf 8265006124671624773776) (lf 14630469704) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 139103053717709) (lf 3211535))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 1630279) (lf 62129454227497)) (node (node (lf 17044108140563) (lf 1835141) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446957) (lf 5436465227) (lf 132507192090855)) (node (node (lf 4093911069) (lf 15033860148) (lf 4093911069) (lf 4093911069)) (lf 101717107875993) (lf 122609976533143) (lf 14093884496544902529118)) (node (node (lf 55528894275619) (lf 16913170516) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211743) (lf 122610245099727) (lf 3244315))) (node (node (node (lf 1695903) (lf 3342687) (lf 1695903) (lf 1695903)) (lf 1053937981860438178) (lf 1035945575395639430) (lf 109412288176133265261609034)) (node (node (lf 118209782161559) (lf 15436144742) (lf 118209782161559) (lf 118209782161559)) (lf 33538661834789) (lf 16040714439) (lf 1974385)) (node (node (lf 2214846491) (lf 126456051843126) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665770) (lf 1117015867454570708) (lf 16980582593)) (node (node (lf 125906229469349) (lf 139652607492186) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 15101272225) (lf 3424553))) (node (node (node (lf 3422740499) (lf 3457387) (lf 3422740499) (lf 3422740499)) (lf 11879686309) (lf 113813212455107) (lf 62129722662957)) (node (node (lf 101715094462613) (lf 100065759117336) (lf 101715094462613) (lf 101715094462613)) (lf 1499191) (lf 1761475) (lf 1007735)) (node (node (lf 14966579355) (lf 16912957498) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 14698504347) (lf 3326211)) (node (node (lf 88859811120685952352403462) (lf 16644882534) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11806208975238779502624) (lf 107598678076773038304280612) (lf 3424567)))) (node (node (node (node (lf 1122437) (lf 3375433) (lf 1122437) (lf 1122437)) (lf 89464347826477860678582280) (lf 55530505150531) (lf 130857454854342)) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 100344827939109294114947140) (lf 69826572574827)) (node (node (lf 120407194820755) (lf 126455112319016) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 1761367) (lf 8523833451)) (node (node (lf 3422855203) (lf 15704342600) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 69825364451415) (lf 3326223))) (node (node (node (lf 630789) (lf 3539285) (lf 630789) (lf 630789)) (lf 58827831894059) (lf 47834058006599) (lf 136904835916005)) (node (node (lf 47830836387863) (lf 2031621) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827497320592) (lf 6375989319) (lf 140203907735759)) (node (node (lf 6241624093) (lf 131953475846196) (lf 6241624093) (lf 6241624093)) (lf 136902151184565) (lf 48934106603545) (lf 14093884494345342271550)) (node (node (lf 55528894341157) (lf 126458199326806) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 140202699579599) (lf 3178785))) (node (node (node (lf 270353) (lf 3424613) (lf 270353) (lf 270353)) (lf 4094009387) (lf 40136939708425) (lf 131407546245291)) (node (node (lf 6715326495144419672198) (lf 2031751) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 93091568025198314593337364) (lf 62127843434569) (lf 62129722499121)) (node (node (lf 2080595991) (lf 16912924726) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 1794139) (lf 16712081633)) (node (node (lf 8412526040113556504708) (lf 16107962480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084410014100092207262) (lf 7181475939) (lf 3195179))) (node (node (node (lf 1220755) (lf 3408241) (lf 1220755) (lf 1220755)) (lf 15906218149) (lf 129206375243971) (lf 132507057873101)) (node (node (lf 6789122479188201341064) (lf 117657945423896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104730989123407757334) (lf 981902380739608722) (lf 1007667)) (node (node (lf 8191210140627843104918) (lf 117660629778496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658630518499585654812) (lf 51133398294557) (lf 3482023)) (node (node (lf 100617059377319) (lf 16644915306) (lf 100617059377319) (lf 100617059377319)) (lf 12953575609) (lf 130307766132933) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc745b0c2c9075e0be2445c88b0e052d7e0e58608904320842344a9980662a625aec2c30582251a5adc7090e0e26b25acc579082e122a5abc5dd0bbe27ca54dca9b04391e5644c8794960b103c2454aaf8c222abc2fa47ad8e062c1429140c9809a03243cd887b0f592d5616182dc96931c445a44b53858228ea5a8c2b90dd12d3e31485f49073225c41c485f912e217a3d8c8970f612d365a688a69047225c41147fd90321ff25a6ca370c212d2e38f87389693148c3088b47946e211a5a2c6290e162a8c586873a96872c3439b4b41875a0c2a59fc63f0c41220e442888294eb075c320860a907b20f453a82de967b0ed439c4b358cda2cd259dc6a308862ad655a87369673030418f8afd07722cde58382fa89ff003c00984fe966b177c2fb4b338c82181a3ccc79900992cc631e8606965f06c42fb4b2d8dfe0be2595c6a30e6d2ca6370889f913e228443e4b278152041a592c33b02092c8e34e8b218bca184258fc2c306e20b7258ec2c105b90d3e1a780a906a12bde38f8af69637219c41a4b19812a0b8258bc1ed0c252c5636b86508ef707b438186130ef6222a589c3b9156e2c4617c8b0f914a1fde44b87f6961b2294585c89710d52c2638281bd05ba29c45324b07909221643fd4b05908622744454afd8e2a2bf2581c2b9043d2c063848ad895ff02140934afd8182149257dc2b90dc52be6213850695ef1a7c39b4af589fa0492579c339061d2bc61b7873095df082431248ed8412188a40bc75511d91e0e3c1881695db1ab43084aeb85920bea574c33105d92b9e221861495cb1ab43094425884a17d2077c69b0c3d02460c3809101dd1db644d876c8f2f1e5c0264ae3886e149a570c2c105f52b7e04a850a95bb0dc41fa4adb84060c4a3c4c78900852b6604a850895af109c2fa4ad5858e1daa516ca790be91dae3b58a2c95a7110c2914ad1812a0b7a567c4270bea21842834acd847a09042b48567021a0444239846f145510d61da873c874f103c2518434874b0e9c02283a4959706a418382f0873b080c11a439b873a0e6a35ec6bd040e1882564c4ad085d2ae655c8ac9122a18dc4cd4ac98c7618d448e4ab993d6268431c89229467163451947e995721fa2563c1fb061d20964428824958b19ac3034ac383c61892560c209061d2afe1dc8738957b078c3104abb8a9a1c7255cc89d0fa92ade38783b90e752ad65348522908b225c422484191422102559c3450e392ac615c8220955f219c42d48578886184225ec4bb09791e7e1c182ec8ef3215c02687790f3d2ab6206845495571c2c3598736955311b42b54aa786621c723eec7830fb91f5e44b87d6954b29bc42d4a6b94f2299200ec01d003629aa551c6a31543177430845fd8bba18522fcc5f90de617f254fc2030c412a761ea8368953721743ea4a99854e016a403ca97101d12f625e873686ff201c1bf4a97913a1fa254aca6f0e71217644e885c952728a43e947b390b21eca3f9c7f3114220323e7c7cf117d2a4639d84c30e712a3e3548736951b0e3c1b44a8b803a006428547d986620c323bfc77f0fb12a26349804a950f18fc30f4a8594de1f9a529ca53113d2a0e101830e9503151c53fc63f0e3929f651487e68ef71dec43447f18f061fc21cdc39b009529ee28587818f0220f2444c85b0f0b1e14444870294f3142c430c861110a20ea53bc83d14eb21643f74821904220de44e883694e70d0c38e4a7194961fb2537c8a1113d29b6220861094d717742fd47cf916a1d5446142e5912a1f3a16dc2db0dea0b923ffc7850ffd209e3c0882694d3211444b88a4903b225440e4a6786620c3a433c8a110cd299638284270bf5298e2ee85f68efb0b0444f88a50f0a1df43f3880d0fee0b7c1fa80e905f529863058609095e10ba52bc4d714ad297e36684d700b52976129866894b7177c336865894b307f4322862290e722844394a578556016a52ac69d13b5294e45087d294a3031c06281f0949f240404a8936949b1fe451bc88510d907c60f781f1143b28740004483890627744f1871f146d292e3bf88609477030417d4a3583da0be2241c8b711aa120c1298a35147529263bd88370a11291e30686070c96076a51ac4fd09f60052519c58b0095120e241836b11aa23a451a89e5149228cc33288b7148d292651a89e509060f641b64a4793c629161c98a24946b120c47488b713c629141b589e3072628d2522c667144a0e4c1b5448391d2235445b8483028a28ec0908a3f1466279451a89e3144a199a51fc6650cd20a04253804a8907120c0918a3a8907278445b88d511d20d9c0ba8a3f0cca19a42538483002a291408e84850096016c13f82a7035d29164e5872114872794520c74713c5120e47488d5090e120c4e5805b0e420f5c4f24a3f82ea23a446a88b70556016c36384d313ca199c39089e3139604745124a3d836206ba51dc9cb1473278c3908a37944e279251ac8e9116e1c844f189cb072212040254a338d921b1c02d478b808606243c5889b0f811e5e3cb876f80861dbc3c54a318d3a184a517c76b011e28b63b4800094570004021876911321e22514c8a10fe5289e3a389e0944b1a2c344804a94471c3c1df87389443109c4cc4a1f8e22184250ec04d0eda226c3cb4a1b8f2e013250cc40f0cc5285e0fe8622942b080c3114a1383920bc2508c1d70c15) (ReplayFast.packedGroup 6 0x1ed44384bcb8bd620625e4c1eb03ce28725e3c60b0c0e09fc0ed4bc5924a2a8c5024bc385720fca5e0c0d706192efe0f688b2977b281434f89fe977310640d8860a9737004c0d48a60971326ac29e899896ff29a439b4b6f8f0622aa5a6c5e515cb110c5a44acf8c8e1822551c2b906460fca52ac3bf05f525a640c88a30e6d1ea626b84528ee706e43c442b381361dcc3d4426d83760dcc159823d04d9239605a830c91c7044451548df896a1e52428c2b910a1236e161881891b326e438689a88ce727c438689bc84db19cc13648d7884e269a46ac7230e52275a468c7ab0f31233e44e88cd9032228a465c8c7115922161b88884918f1c8c3908968918b27944e5859f137522be16482f8915b22bc45648c184a62e3245ec42d0c1922ee15282a9035d22e61038624916717943858ae491630ed41df8948915f1cec44e8b7e915b258c55b89469143177c2fa489d8e1e0efc39d489b92de255c16483bf06ad171602a85c88b87171402b85c29133014c02785c88dd71bac3768662912f05ec070406594aa277200fc065003d225644a890f063e23ca44ac329063a23da449c0db06192236007888c912300d4019862490ab06ac42a488f8c52247a446c0a311170bc4177827d03b922161618323037a0b7243dc3af063a0fca42cc66304ea19a2428c71310a1215613881da90a30b241d7831d03da0be43f9c7f307e5213e3828ace909b18a45514015917a0052424c8b310f520be4578858905b22b442a480b918a2142274c8b7109d0a66460884c80d3231c424405d917620ba02dc8b1105900ee45c880a8047008c274402f853201a200fc01f005d009e00f803a802f01740138016801b003402d400b8016016a004c00900b5005646d801490f7234400a4859919a005242ac8cb002921464718014909f235400a484d91be0052424c8e5002920be46c8014905b233c00a480b91ae0052028c0510029013e0278014806b00d400a403380660052029c053002900c601880148087202c021400190160002026c85500991dd642a87748f1f21ec3c7477790f61dda3b9c87b0ee51dc644a87708f9322543e447ab912a1eaa3d3c8950f4d206e44d88508fbf226c3ef47c791361f1a3e5c8990f951e8644b87a090332274445440b913a102a03cc89d00f1201644e884e9003227440047e3914221320b4c81902d11e4e40c87928f7b206440247b590321ed23cdc8590f351eee42c8848898b2214262426d910a09b2381c8930e051e8e44887028f432234381479d911e1c0a262c82f0989127e416849e8817206c205426d8fc609b20b4c7bd02d11e6e3dd816880f31e8403c47938f4601e2026c79d00991e3e3cd804c80871e4c021478d8f1a010a3bbc78f008500063bb80008eeb1dd400047738ee600023b8c77100012b363938acc90d71c4c435477d86361df259cc7110a4d2cb638a8b38961318e45844b138e1e2c4a557c5dd155d2b3e3158ace94a300a452841f1805607c2564c6fb16591da600d8768955b1c545a64aa38e162a8a048c325012110d6391843494bf18a45c44a23806a2dba275c03514bd032e01480ca8577018415d418b80be062a0c4c05f0311026e00c809a89c71c8c51141c5803607120e0c01b0381070e00d81c2819b00a406641f5805607d20f9c02b03e507de01581f6889300b4224403980c6138a00bc0170071026600c809889d309c45cd44e7867e1e7a034c0691771115e01a8aac804b0094564406b80d613a2229c03508a5115601a8456886700d422a403d804a10ca017c02f00790af603584ea815b01ac2734021804202b2058c021016102be01080ae81670084059419580d20af2033c067032906660338198807700bc01d4a57806a295a06fc03101bd038601880e081c700c4071421180660842106c0330419039601880e4885f009421742bf80d20afa0f0c02303c1065e0338196842700cc109420f8066083a218c0250861077e01181de83bb008c0ee41db8046076a5cec02117392c162518b04874f00941d34bbb8c961c723b4c5dd0bce17a400081c30ed222643e24bb984de0afa5dbc04907552ed622886249767227c39c4bb1890a1b0c3314877910a21da5d7c1e3086e188a3f5c8970fd521d644e88748d0319fc340804a975b092c1b34bab88a2136a3cac79500992ea623d8662974f09d412b4b2188862c825d2c4a30c192e8e14b829505f11e4602188550f212e862cf85228edb1db4000428985120a1c17c4b9f84a20d9a5cec07d028602ca5cdc1ab03bd2e660d68366972f227c3714b95818223f25c9ca6915f92e463568736971f094c1b34b8d86da0d9c0a28a3e97171a0c3324b898bba1c2c3518612970f080c1854b858c6e2bea5c1c2c9077e0d625c0ca230e722dfe1da894896fb2df4387871513912df64a7870d12c12dee4fd870d137d2de61048312966f011c022869487c71bd437780c1166e2d321f0c3e300aa0f825bbc5a70e752dd65948a22969b03042a08526965b1bfc380886d969a1ce2435c61710d621b444b8885114a1fe4596873896e7246c4ef89e512d60ae41da83f296e303c448d803713312bfe1b3836b07a62bfa5b7c3d314ad2db62cc859700952dae2c985950095100e20183fd06152da6023804907452d9e0be83e496cb0bc4176814f015d298653080250c152b3e2ee8ace96c7)) (q (ReplayFast.packedGroup 6 0xc0254a3f800628fa512c003144929160018a4499ff12bc2184b4d8d3a2d3267ec7210b3e1cda67dc4a3091109e613c82be99f309c412a4cf7828e049a630c4bb18c133ce679829899eb0bbc179834303b933ce3aa84e89457169c1de873e897f149c25f8524851707ac1458612836b06ec0da8a2a99e302544044cb38d8a32ca677c17301c133b60b9812699d7167c57b48098e0e18e42138a79101133a60f180b506250ece50d857f0edd05a608783b302d1338e01b8ce299cf03741894aab8b4a2aaa662c20f05523312404c1bd10121c04532441d883a17842fd4ce58b3e1492671c43d08d13386390859f0e7505761018b8719be08b20adc15b02ba1cea66fc29d057d337602a80e099b70a9c10742938e320c2a143c293050d33660d1819d05b90a1e14383f299af2c1c2934cd5859a2062669c38f05e5334629f8afc999f0dec0dc82dc999b0dec16e8ccb84c20fca664c08f0f25331e128836c998b0a843324cc385ca07d2660c2ab07cd32fe12883d706d932be12b836a97ef1c541608317076e031c17d4bdb83722fda56ec70906fa2f6a56cc5a5087e148a45bc317075e2b72003c69f16950016322871c8007001c0028003116e0a6253bc73b152216a245bca77116d20f604a853f107a2b6253bc003000a001c6574809837a29da25ec20d0c4900e625e8038878b1c3c1e282fb02ca1cea3bbc777101132f617d8cbb94fa0b7a65cc7fd05f92cd631b8b34996f0e64179477b8d3a17943bd413787f204dc1f94495892a125c283413f827e0fd409c81350a1104fe09f813b0a1132d634d873e97470ac45d186e286ef16941bb4cb384a21992658c3b905f12cf63918b3c902b209c40a4caf8eaa202a656c5e10bc61daa655c233046e0a6c15f4a77884e1c2453b82e099531c5c2ed4ca7857221ea50fc4430bca287a652c53f165931ce0de8637057231cc40883f299471c845894ca18e2a28ea64fc107020605b40cb4c9d8e8e202a64dc4530c4910862148421145532662f28b48992f05c40cb4ad38e222b4a50fc69d143d325634386850095324e1a28c9181520bba647c7110a4e2d1c30a43ef83da030438884430c6600dc556884710961dfc3da87fd043e03cc1f782fe991b11142238a1c99170e7c1d0804a99131ff43814c8786da0d9c63fc27d18fd321629f8ade990714fc04a8c81907a142a63fc145075531f61b4827306d931ee1b4836b05462e9a63cc1d70c1131de31b85df0d3e17d463acb8510ba21fa59ac7070bbe222459a4c7390be1fac2fb8c718e020b72637c705084e31b644485f498d7120c4b54c6991d2002c00484e898cf178c16287a098cb0cc4185479f867a1e7a631c17301bd31860b38a1a98bf0bec14982fc98bb10ec293408981120b1c16f4a318bca28c262dc6010c0612ca62cc00b001a00c262bc5a11555315635b8620966315044e24ab5885a2cc21bbc6a9087e2ad20d0c1a10385026e088810d01350586148837702c21d544934c538a1631463c087a298970ac41f94ad1864a2b420b0c3770e460b0c1488c4b0ec61d5447088ef140e263c1da837106460582627ca9510191de631b8b348b531de42d44c4b86ee0a446258755140e30ec4c74c4d8826133c2294c3b864630ea625c37717871d8c1484b35837a2cd253bca770a150dde1bb892482c305845e14c4980c6018437343c18e460f04355873895131a445444c478846119a622c5e5103120ce01c80431065310e2b68567022204342be8a2a945f28bc3c44c41885219d45e94c3d8bbe19b42fa43778e460b0c1488c37178a30f41bb8a04987f15f42834c3d978a28144c68c3b8e460ed45e18b6f0e7530e624080ac978b0c8c4c6437797ca2374475898d178a0dc40b0c811101e20343f5880114de0ddc5aa835902c20d5a5e1c37117852f164c68371178930de3ae8a0a986b190c38e4291852224da619c2d106b130c633a86e883cf17a40f38612981b103c251843085230a444f24be783622f9a5b9c43b0a450a464f0829113c5295660681888523246c47388d30e460b0c1aa87570ea6260c4ef83b506e20c8c5b98811101e20343f5880114de0ddc5aa835906ae1cec0b0ca910e7206cc0b0829114361a7c52a4c2f89da13bc4624c2d908a14aa615c841103d30a608181050292065a592c0d70a9a2c92613c3b5184b0dc45514c238bba1e82610c3b50e75307e27689c6983b281c31d89a49837183460cc8550ccd305e31e868d0c1130564ff85df13d9304e270866f0dc13046402856c981f00dc2344c0d8f1e1f0a605c20b0c493026102830a980f20044074c0589de274a601c6830e6129563ef824491931a0c306482b8592295223ac14d020d000623a882b00862324000411582be01d408a4c018bba18b42fd4bff80160a625fec06f0a492fee35689f697f313b44e24bf7836628aa5faca370f392fce27a89c497e3024c07a4bef8bc617843b64bed93be1a7c4ee4beb835a09525f4c42f0c1923464c883af12c10a5641e850885170a2c14a821881970bec5d188d101952f9e20c860c97cb0ed44c64be3884e17e25f0c6a3130d2f7e4f5869f13d10dde1bb81b916a917ae2f587a097bb201c16f437985860de45edc09705bd2f66006800900652f5e343860c97ab00dc2354bd3837a17e23dec7bd11552f4631f8647179f276c35189de979b) (ReplayFast.packedGroup 6 0x144c6e2c7311b870e4c1c8804a9b8311bc3cb48bd80962a2445e4ccb94ba19945228281094e1a621a7c2ed069e0bca4cbc3c7061509ae221859f132d0996135826484cf099c6654dbf863a0b2c0f28cb0902f049c02581750722091c1b344b1902e12c2689c8171a25346640b8d189a2b205c68a4003902e000a544c8171511325640b8c949183205c460400b902e002a004c8170011003640b800c96db205c5b64a23902e288a5b5c81716d52e3640b8b8c8d03205c340439b902e0e6a519c817146513ae40b84ea804f205c0134a57902e295a025c817009528fe40b8a3e944b205c5124a45902e29126dec36b06ce33de0ba8cf69b7727546708a0e9b73052c6484db7828a049a6dac3371781022619280889b6709fc1794bff902e00345ff4db1902e075c63c860b095e344a6c7ca090772262a68bc95303da276a436c6f30dde1bc4351862f10d92a6e40b8d168983205c512866486ff205c1c9839106c2012c51984810af10a2e40b830f0c46363c310426387720efc4c784e712ed058e54d8c0082770c640f687130c5a177438381bd0bf6216c432886714521f743f88d5b0c2a0be417e828b04320b7417084c102c6098c1f6813b0f2a0dfa6d7c2a904191f3638586a30f9a297a6d6c3b90e7d36ae27e84fb10152d1e507872113a909563338663054a09523c9c1ed0c661852294c4430a821c4450f8b470a51042e3228620811b1dbc3b6808d02161e4a6d4c0db0625369e0e588ba9b4b00440704d9b82e6366a3e5c11d06d51f163e587c4838b1f240e24301877e0b241804821806e20826d1c2390cb136863568d509b3f109c221862b155d367649682c91255366e04081249b3318ac31489a098b3205c0048c58969f17745a74d97855a08ba6cacbf5164507fe0ff830a9b270ce41b681ad041d32ee65d8ca09b23205c005800d0012202a6c7c17914ad36361548bd9902e2f62621c72918852b0e1648ac28ef718c43bd4c738e0e31ca0b0c21502c10fbe2a083ee98ef19b463b4d638e66358a261c4ed098528ee18f8a3a96a70c6c5a947798e0e1de2576c70b15d91b4640b814300951b3e36780590da12b0e3878ac28ef71c4c3bd4c73864631ca0b0c73302c134ae3838d2a836b006c0da43ef863a0fba646c02d1919358e1698160979300ac5e44ae58d3a2b92693c7051ac528ee3868a3a907b1c2441e4c838e12320a5c0c7231701333e2ef8d26817f1c3405f4b198e122c62610c723184132c63878cb096a71c545a94ad98e1a2b62633c323199d2ad63838c668d1f1a3c55a4c418c6e3102691c72517952bb62f28aec943f18bc50f4ad78bbe2b5a672c6ad1a4533863868ce098c31c34672406380c6318262bc72118ad0de63848378913b1c8c44e48858e0e22125c1c72317052fae1508bea91d3133c4744cf9835633e2631c08118c533be0408cee9b17205c004800d001622426c4c925040627da54cc81715312f660058bd89b0f076c3064d858f6a20fa6c1c30b075a1ce26c0c3bf115d35fe00781d116c92c7618b8b1c9afb0ee40f68d049af71044276842e9af310442174ab38a9a2aca6bbc037065208826bac3d5061535ce06b832f061d008600780209ae32d9469c800f1a4935be0548d6d86820bc26b5c3b91a0932e665c88709ad306ac0ee4777871e1cc21c0c7770701359e12986649acb02a41794d63906e141a6b0c1fb06152bae1d78aea9abf003c0d48b649abb178c0ce85f68863147427884308f9b2c3439f41f78f9a07da6adc5dd0c2535660f081ae9aaf06a40ee4d558e0e0a426a9c6770f11354618e870f0772177431681ed0c2621c451b87fd114e32c437f873891e31a7c5d98b8483bf08dc11a81a903bd23a62098432902f23a440b88f09a9f167c5694b3988862ce26a6c00f0249352e39d81630a49352620c850c9a8f0cec38e4c8b8562322a6a2c0b50fb1350e1f381ad06d902fe05f85a70a49350631d8ab1806e0ca45584d3f8832181a562c4191589130e27c80af05e512ee25d84c30dc134f60d88a6294770ee451d4a158c82285269dc2e70c1610445304ae58c5e179457242258c4a187c11286549a730bc403d8b6484cb09941f946d98cd61b64398836f07e534de1898225061934d63d3809895af1c1431a8ad69a672c3439c4d3190321fd451d4d2f919a3382696cb99041934ae2fd870105c134a61c783669a4f19b432b4d25861e336c1864d238e162d2a690c151004a347e00880ae9a3b0ebc164887b180f301c1ab4d1b84a6199a689c2f105da053c6894d1985da345e1c5838d0095345617882ed0c12182c0a784af1a270a040254d118c8a29ca580c53f16012b962a08ae495af19b456b44b18962054c0254d0f8282049a686c6f30de219bc237865698e3217c3f58c710bf5080610086209a1717c46384ac3877e138c17c869b1585342605180ab024d341e04188969a0b0b0418b82f89a070c2c187817901c102c603f80b098e31bcc6384d0185e201fc5b24c8b856e1e5a001c003191531660018c589513000c5444c95800632525ecc00317b1230600188c080a3000c028489980062262027c003009d00c6001803080a7000c0294033800600ca01ac00300692246001889096db000c5b64b6b80062daa5c6c00317191a06001868096cb000c5b2439b80060e6a519c0031465291e0018a468097))) (q (q (ReplayFast.packedGroup 6 0x1d0e747842f009209521efc3e91cbe39f41ef8e4f1d1a1cc41c883930712012c251842b09fa384c01980310e860f9c18787191d290ff65868ce487bf0f7c1fe8e8c9d430eb47404e9f9402257c4fc8bbf124d39464db870912851dee7288b5d1ac625c44a3896f12221dec4b94e51927e24b4495893d121a394449d4e9d9c92283274dc76313c53a6615e84da9d2f1b4c6c54e3b92ea283471d89249d2b13f414c4e919d2225da742ce8513713a4e4bb8a0f1d23358c4a14e8f8946103c2174e8d87d236aa745c9df13b627744a98e6312350f7e73e83e907be393c1f24e8992ea250416183589d0f25dc4db8a0f12861c246b14e85934e14f44e44b4d9406269c50489c9169a27ea741cd39061d3a0650689ff134627144fb8ce5088639fe5868aec902b205423443df89de1d0c1ef4e7d80ae2c1471a4e7b85860dc41ac4e798e120a4273bca0f0e1627e21efc3e91cee13ec27e8e4f009e0f7a73bc3e907ba13ec27e8e750af20494023842e9cbf13bc72f4e75960a103c0294e73941e1c344e34e7188862aba737c9ef0e0e250a736c40d08a539ae50086ad13f139a61a082ee897b191425e4e6789fa202a732c0311a49398e0f68a309cc3257418b898c9cbf13ec01e4e5d89f613f40294e5b8e0a27b272cce590e461c7c4b84e5992f21c9c5014e559caa283272bc9f70e16283272ac70d1389394e4bb872714013946164877a9c9f13ec27e80509c9b011c02483a89c7338e44b0871313f50fa627783e88a53269450089f9138e281c484895f018214a2725c2b913093926387895c9c8f0a9c722c24d035d38be1eb83d900150fa61f48e2e9c871c8c4bb4e41979e1ce271fc6a313b538f615582a30cc938ee0b0894097f72fec5074e398e161c3c4ab4e3793de1c144db4e2f802600f42178603094638bc71ac17d02ea15e2717c00b15320a8c0d74e2d87ba0f6c0054d5593de35544a14ae7992e27244fd8ae7134d0fa6277801307d211e42174e27820604140a480b29c3717943094d179c4e27122dbcd1712350fa670d86030b6e016402b8013001e38b41f283e917d2011c09285790b5a38863ab89e29c2b26c46ee89ae87d316dc70d805700b238b41f486031c2a388426c86631c5d38ce1cd87309c5f004c2178dcd1c5d388602b800f0af204940a28e209c5f06bc02482589c2b015c2db80591c5a38541f24e2d9c36180c2db80570026003c2dd8125008e2fa2713c71113ed0ff61fe87308b7716ec2bc4e158eb6282a2dbc4ef0b6d38464f489bd13ce266c2218aec992f38b45bd89c897f71c7c50046bf97f627fa2dbcc97002616dc323803c8b6f325c00986271c36180c31e842f0946346c35f8e150b3a16dc505873106be06bc0f18e268d7f16ec35f84f51c21389e5068b7b13fe38bc4fb4c9789de325a712c3431bb538761a182ec827727bc47088ef13f2249c4af8943058204ea64bce251c3a004c00783ad0c4e386c301863f0c9610bc713801f008e128c2ce85b70b5a346c4f187570eee1cc464b80b306be1c5c38c8107035e38640f18c9913b62b945bd86a30e7e229458588b30c2e267c22189c095cb2b944e44c99938628244fa89fd1c621ab464c4e3193ea110c4d04ae5934e282450189fb15ca242a717c71f1bb92dee3858b7a96af2d5c4f485e513cd38b63888b7a9c57346c714c6cf09b5389e27a86031c3a004c2178e110946346c2bc86cf06ca186c0d74aa5954a17d2712ce1d1c2a16b45058e238e620e243b34e159c2a282a710c7311415387e3bb8a0a9c3b016400983d50b7638545058e1d0c0618fc325821109de06bc2178365094615e270ec4ef1c37004c01e4e19937626ac29f89009c2f385c38a8713137d385e4a7871112ad385670984791b89384e2bc83610e6138463018013085e128c254857909b60d9422a861d035d383e277803c97ff0e4c02541f183e20be2004c00917fd1a06332867f0d021f2e54d87ca9c1b05e40b9836c9c170a9c1f343018e1e0c02704c66d0bbe31b2703c1071776007a10ec1bd06460872358c1eb0d62184a6cac5e51b2928b63828a2c872f012c1ca83969c0b1904701c1cb14c138060e982f499cf190431048e3821a238a57cc6ef15f131d63bc866d18e914de105831319ce14dc45c45d781ba175a673cce7062636a42eb8e010061339e1ee8ce69447114451183d107a6362a700c44f0c4937fe1e383689bfb13640be82ab00152fc60c38bf09bf71b143618c589bf31f243c64df79b460d9a6fac32d170d019e0a580669be70cb45414277846a08cc13b82be9bdf011c0a48dee9be3052c0a98def815a176a6f6c04503b937ae26484528f8b074417845d78d961b3462c4557803e040c07f85d70aad09760ce828d04ba1f123d6c70d0f59065614d8194988f12546234397814a0bba1cac397072a012a6f4c4af00951f160fa87c50385379e334885917d5379627d84fd0075201e1f9880705b92eb61c88bac9bc70cb46894de19a0607ec0194ddf84e609626eec6ad168622ca6ecc4ed1bb2271a6edc1c905d9376627689c51baf1d544dd47a98c421ea43114dd58eae271a6e9c1d10c19093e127800a9ba308e40d74dcf839a0e7c1794dcd841207ec32948bd9b9a0e7c1d088bc9b9b0bcc1c385151b972a243984dc986d605d4093438781560bca1c2c387070a012a6e3c60d085a) (ReplayFast.packedGroup 6 0x25f277ec9fb1252269c4e4896113220fbc48544e989fa13a2733c29909de180c5f484a90092011c27a8efb08aa3a3c323811f04c60f7c7338eb70d9e278c1d3829d1c8a2e643b183aa9df718fc01e429989de0a6401e4caf995e249a779c2c116693a5e0288053009e3a5a6c7ca070d3e283a582cd8f12b516ee4c383b912ad0a665828a0b09fa0a6408f873109de10bc2548e8f0c7a180c27e83df1a3616ec71183a71de616b42bc8363035e187430d829c8b7716ec1b681af0aea186c3a24b05941613bc21784a909ea1154747860309fa047c4f087590e920e9c3298e750d9e0a7458282989df3094c1b6426389de098a77bc3b91319098e0128262960b002c0fc8e4484c7098c01e492d836217e22dec00b040a39121d3c1210b6215e2131c11f07be0e9c27e87770c0624b4323863f0c962fa402380490952397c13189e28b770d8c1268b050b7616f2131c4fd0eee1d3c73a82629de3283c4fe8bfb192e2b9e70f873884c713d422a874f0d9e0a7427384fd15ce16c42ba8ef106da098c0f18e451deb393c12b4ae789ce1d3c27a84550d9e0a7427e857902420d8c38c8ec704c6078c0d7880a84c7189c50789fd192e2b9c4af8e1f04c62d2a573c989133e27cc49089c112b2110c18e8ae69de713d43018e6d1de53916722800a9de722447718e968b7b16f40054e759a36014c4b14e1f914a2c2c74649638cc63b6436a492d9c3e047a1d3c4a3074e2a6c301836706d2286409186d10496091c73a411f89de047a488c29112e225cc4b68911125a258c34f8c749d7305ec07045c580b2171270ac04f1b2135463518d508417082c185411f823e00f23bdce4d05d9047e277811e824b256c4878c251291047e3bd811f0c9618fc32386031d720f7c20c862717d20094747804700921d5c09287310e321d541b783a309ea0bc475f8c97010e3854729896b13fa2e0476dc8a51da32c2c7454e5392f227ec5048929132221444b04e15992e39643ec8c65016a366c0f185790b3a2d344fe8e150e6e229441c88451616142c29286f30c2626fa573c3b910d51dee277811f0c7e191c3018eb907be2fa4012812509523a3c01286031d36011c7268ee11ca2191c31f86cf1ca6192c31384f509fa278c22a829d0ef61c5c7688edb1de11dee64b877b15cd3bc67638eeb0676341a770c4fd1cbd3ae675c8747023d3afe5c489ba9d73047c75bc74f13c5397e17982ed068a02ba08fce5f023d383e3c18c248a4314842834be18d462cf25b1c1ed16c5047e7078ee914161cc45f0863d0c82047c3b38e33073210b44ba89b512821c2414884f51ca9047e7078be11dd2047c505873107be1d7427786410c7a0dbc301842f09ea2da472a897513fe28345028925131a1a7c15c83b5167a22ac3c18ca707e6257418a830d05e20c2c6e6807a9d3f2dbc59e4be19dd2047c505862713c228343ae864989ea2f8208fce0f1dd2282c39883df0c9218f43208975124a281474f8e330eba0e642168941023e26d43848e9d05213a7e50689750e461cc41b7898d057213bc4ba8e8f023e199c4ae82391a3919267078ee91d3e1924277812493171c8c610898b0e6d3a7e32986eb09de3a3a740ce9f161a3afa573c979140627ec4948961059207b42f28ae70f392f964ed896b1d72260a5eccbc11ae103de18580f7062504e609c83fa8e871cec3a18eb686232f6462c83108e871ab43a1497392e6358c49f497192e2358c49e4081810200c2468c8d112f12f864ba8be51d012b9e51b8ae68e8725bc1da898682f705ec3a14bb18772258a3a1c1730af1047e5d88e8f0e863b843338b79023e05ec2bc498b97c2262a777c32d05d90496747842f0e86198c3338ed9008e003c09280570da93bb64ed885713313bae1898bd91dca00ca582c745160a15e2774ca0b1dcf1d244f04ee5840a0c4a771c8bb1c9d3b8674787431db2002a76fc7f710053b766fc81c09c971b8c725891c9b170b244ae48919b1622e4448407b80f600c276dc5b11da10496092824f09b215e276cc663054a199a76bc1f9035d3b560e381ae9da7015436a4ed18af2176c0b581249d9f074c1764ecd9cc22502582c4d316093b2e4f687071281251e4b183b9128d3b263de83569b3b0924333411f82e6047c18981ad009d2d765ae8d9c9d8f0c341858031040a3162762c3bf12993b0e58687409d8325dc1df895e9d7f25dc4fc8a0112be1ab42714ebd92da0ed44c24ebb92ee0ed44c74eb98d5a2cf275bc971076a2622657c1bd128527f64fe86a30d3e27ca4fec9f50d5a27f214ec5ad09b50a0e151829d050530f61e88cae87d326d472d83e913da27fc61e8a049d6b092c3334eb3938e250c4af8b5312113ac671e824b1d5f199433384850da93ab60bc8c589d4f251449f893b12623a9c49a4e5f9cbe0092755ce43141d39e64bc89b91cf22512754c58700950f7e27d83de9d4f110c4364ea585e60bb419780ae82a705440a982f287bf13bc1ef4ea3865a0bc2746ca01134a271c4fc8a1f140d0f7e01283de9cfb0cbc1784e5f8b12282a1f4c8630f02141c4da43df87be397c1f48e8d06bf300c1c8839306be012c251866694332a6c17943e989de397c1ef83e9074e38d427e8e7d1432198c26c800d1016199c1af873094330aac50c80509cfb15e41b286669cbf13bc1ef83e909f61d0a709c4fd009d)) (q (ReplayFast.packedGroup 6 0x3a4a3bdc4ef192e3da47a9864b0ef63dc47434bf597ea215a647c70115920eb44728c8e9ea713bc7b54d9f8e22367a4b9c97314113c1646188ef140e27bc4d289c71ce23b4e50386a3141d3abe02b8ed28ef713bc3bd4e1b96163c1470d4e8d93fa1a74501477b9ed23dc47b58f270c963abc4bb8a07136e26947bd84f51402271c74685e50e2214f4221886f0f76149c05a877b0ea23d4a3bdc3310ea234940e8860d0ef6344a7bdc64b124e269479386270ea2263c15c8f7f12be1c4c0f68b63063a1fe43bf8219043e06c401b860d12123dec64a4f7f8c960cc47bf42ff888607b417f4f7f9e4e3cb430684fd09f607447324eaf89ea3abc7b48f6b0c963dc43138c97140e26dc4e389a5141e280474689e30a7a110c2f2886f0f76149c05a8f7d0ec63d4a7beca670fb2078c1d683fd14613abe7b48f6b0c963c9c7b88eaf1c7213d47a789c7134a249c507895f192a110c0f68ec105fe24247bdc9e31ef30d142aa80a50322381a7a7c60d03b2074412a84851c9e1b547a74eaf8c963c9c1988f2d09fa13ec3068eaf03a23dde0188a669ed713d471b8f6913c626dc4e3874f13de3dc450388ef1186189c2af8a0f0d462694738c711084e14f47858e7110d219dc33a8f6a9eeb3abc5338c6502f238f41f24f738362021c1784f719ed23dbe3af89e285ff2ab4060832105fe212a7b6c587016529ae21382ef05da021c0d88a6a9d7b06a40194e7f933639fc22189bc9cff27a473f89e91d7a33927b5c8371ed6141a647cc8f03c60c2a762cec512cd3dae7b5850a9e0b1fdc5858f049ea725dc4d28927131e3d4c4af4f0590ae3c127b5c13d00853da65058ee7073115be519856f0d16367265ec0c5011e32f27b3c693039e18327b2c4d309153d8e3988a890c023d8a1d1ca890e62183413e83a29ec7050c1794f6183ae3a8a650c3af19413d7e7508f5d8902198a7adc9390bba24ea7acca330e5e3d5e0e98eee875328fc13983a89eab05bc0bc81049e973d2c4ad4f5388862d8c52687929ea338f47a7c6651e9b33e43064f4b859220627a4c99b13ce2b4c4de4f47935e26a4785899287af0f5c46080508c9f092c33240d181a200c20acc15903110e661cc8f1d0c9d2c0658089009e8b08e452d4f43816a041246dc72311b53d060fd822c90a7214c3984f3f871e1ddc429ce69014a2892021c04310a616026f0c4fb09fa378279ec253035d3cee56e879697c3281c4c78be112ed3ce60a4814b05dd19fe33f8eb48f9707740d587ca8ddb1bb43984c6985460da257acaf50af10bfe3fe82fe801b00346344b91801e02ba3c3c71f1721005e3c380169e6b25ac16189369e630b642854017802e11aa75ac4811a351f2e35984810ccd1ace3e5804a888f15bc75a40618d66111c308402d953600b202fc05f00c20fe25ffc02d175a2ffa750c0030e6100b61b48367023a00b2635c72318d53a560f586b51ab500b6125804a805700b401586149c6712042594d6984e235a21ccc3991419192679c8f3a8733282c7938e571e623a84324868309f618344fb8a050d460e64707c1cb1d290e664ba8683124a383c3ae83990522250442a87090cce26d424085891c65383e4ba8a050d06263479a8b3d076a3ce44558e0f12810e661cc8f3b83b228cc6014f3984fa1a0c0e8800309020952324ca0b0c923cde3ae89e08c933a843244f358e6216143b34f2180ae16c45ac4ea194163c845448393023a1a0c31384f51d413cce43b88a69b4721d46d146498c4e1922798ca0b0d1a3c82797c0cf00613cb630086851a253cae05282f49e53179c3084eaf998a3ca41028eae9e5306b46624f278bfe047a6ffc3851bfd3c9639d8737160a1a8c2dd4ea19d420da2733ce6714193c8e4d28443138d3c8608f860d1e42072c27d8e949e433c743294f1f87a60f440054f1d94163c6e3ac89e0977f07b45df82c1149a32c21cbc77703b228ca19ec33d072d3aa627d8e12973f38f45cf45838b063aa278cc06f01311ab63568b489d4b054c7524f1786d20dac15182569e2b09f41d54f139e2228ca458c8b111a1386e48c89bf1382253c0f68e1a9e2315c463e4f0f9536397a08fc4ef023e12b427d842e9e1b1b3c22a84db18d13c2e2ee88569e1300d401885389e0f38e47834973936624fc38489729e0f27ec4948a03132225844bc8e63149a2d8a488ce7912222d6e5ad89330e0a24e2739ca0f124e25dc4a18e7302c13c164b28915133a252c5b1897a9e07396c4da4f01848e0db208fc4fb023d3bfe19d8eb89df71c341484ef789b21b4a76dcc971939240e4cf8921138224f44d8890319e223ee29e853f11f53b4670f8c9c8e871d0c39b4e85888614f45a44e458e76391457b8b049ccf3bdc4ae4e4593122adc4ac4b4d9d0a2d32715c3630ccd32764fe8736993325641dc89888f3b04841b644e995ee1a7c5cb43df89aa136431242999c8a081c0054263848e06ba08fc4ef007a13bc14c8efb09fa047c3238e8f04c6346c64e8e7484c70a64277860317d212a402384f51df61154747864b0c8e13f408f826307be189c73387570e8e1c5c38c875509d2277449b8ebf192e02cc00f879d024205ec2bc8e27061a167477e8c991db62bda3cecc97032e381c070830d1dfa27f438f89db0bca3b444528ce50e6e2c142ce8e2b1c8a078c5188a3712a60b041dc879d0e12) (ReplayFast.packedGroup 6 0x1e4a687c70f1b5928ae3868a2a8f0f1c2c3c34d078a7a2b4a1ebc6c907ad33ee3078e8c96c71c4c5b1482b8e1e20aa458c355116133ce1f58f9e8a37146c6904b7b8e662dea611c16b1a1d14ce2998d06881f103c67d44b1850212c249dc6830c111a9e35382870c25226e50587698ed21d5427a89db1f561da444d8fa91276157c69e8de11bca25ac61183451f163d6467984fb10a600f43968003074238cc2408af500ae01aa73fc99b1b323d1a611cfab0ed2226c3ab8fa91276277c2af8d3d1bc237947da8c229bcb277c4ed8de393b236647c24de18d06181c7c986089847276c3518723192e2e0445287f711fa37844a789bd05921c146114de18d463e3a5f2c7231f6124ee7d489e48c931a0c3248608913713d46f087690eaa1d5c7d58fa91a7a226c19d89e51276378c4ed8be512d5378e65d8f9903ae349406784fb00612f964dd8c9713be260c4fe8b3d114a2c2c4ee8a1f133618a46f1493b9f563ea43b487570eaa378444d833b1a7a27944fe8c971cb224dc49d896f135e261c4fa82c31f662cf4451895717c924ee6f0889b06761da469e87551f563ea43ab89e5192e157c4ef893b12d6255c4c947bd876a2cf43de8e7a92af13f427d8f991d7a072c018830e9277277c4cc862f1f0a39fa44dcfa9192e37843b487550eae39647d58d3d11360d144f289fd127625bc4d7895717020b244518be5197637925f2cb5713ce1c1440c493b927634f43b48fa91f561d5c3aa889b13ca3e640eb8fa517c924ee3b48fab1f521d547c5489b8ed21d544b58fab1f521da43ab875513ca27f464b8e591f5a22c45c085ef114a228c3f587f710023a9c4d789871276255c384837102c2341458e825d11353a9e3b487570eaa3ea464b8fab13ca22c44fe8b81114a2d744d58e5913ba17943d087091d4d378627a87690eaa34f47dc8fbf1bc225aa7dfc3311f7d37863b487551f5226ac6f08fb89f7f156438e4de1992e37827dec70911b537866f083391f7a0a426f0cde11f7b1c2449b4de19bc20a427dcc7690eaa25ac3b487551f7226ea7ddc1d71c393ee67d48fab0ed21d5472c8c970eae22c44f28e41114a1fdc7dd8fb912013eee3aa89529f7332844c14f4b93d61c147a548fd935225f447e8ca112993d661a2872f14663d6438e82ed05de073407c8d249f17277c7c186291f153ede0ec86089f6b0cc45b24f8f970222943fb89831f1e254a7d9cc970522264c38489ae9f630b0c4c188cd16793ebe0ea86089f5b27f471c8b5b16ae2d7472c88cd17013eae3a987689f531d1c3b44fa793d2267c5848920972b2e544d4476989ea1da27d2cfa50c6618bc4914fa5934218c448a4fa3894e181a721c1d71ddd32ee0e88d148ed33a6c3b4431b812a0c6c65d47699a7a278c4bb89f9138e263c38887690e9e283c3af8ed3167a22943fb8e4312be0cc46a38b649c871c446508b631212249c2aa8a728ed327e44e38711131e26dc4bb89e31a7a39444a182c306e23dbc3b48d4712122b443f38a6f0e9e2f845074769931e25dc4a18371058639444db89f90e2223844af874f075e0c5c65e8a0f1c862f840b088a511561fac3d0878316aa33343b44f979f2e3e8a17fc98712fe252447c897b05fe244a6a3c5551a8d3e8e33d86070c123e867478c189f3f3e3418f88f49f3b0d0c6d84f9b8d361b9a7ccc4fb14c13e5e33d86070c123a3c0ea81cb04a93e560e88a609f273a3c7c8ced919f2199a7c7c90119430b2418f8ca099e30c9c6784f8d862e0c6c47c4f8b8c5e266a7c4c2c910321fd451d4f879842236c4514b6589fa13ec6818ebd16c93dee03e8143015d3da62ee842718a136864ec89e51236260c4ee8da112a534f6277877b9ed21dec3a38d3c88d72094235483d937620f44804f4f937a24d44bf891918ea2702783c939121a2e144974d3d9ed21dec3aa877b1ed234f427a8e1b8eae191c3258c971c3625cc78389af12761c247c34f079cf225ac4c9c29113263c1c49a870913513c1e221886d076a260a4c9c9930e1224c270dc7570c8e192c79386271cca3d3c4ef8f0713b62f964fe8c9713ba179470d88a517c93d3e3418f4e9ccb192c793833109fa13ec73281d11afe1f1430680a5151134f67b4877b0eaa13d44ec8f7b1a7a276c313855f13ca3e167c286a3135639c645a88e7133239c44dd4f87852225ba7bdcf690ef63dec3268f7098a331442834f858e0e1c144994d3d8ef63da431387551a7a13d47c189da9a7b3da43bd87551a7a276a7c1cf810eae1d544ec8e3913ca25ac7a3c6a30bba1c8c5c088a516163d1c382895305921e8269ecf690ef61d4c313875709ea3e0c69e87551bc73a3464b89d913ba27944c1896b167a229442f8b0b1e8e2b5c4cc4d3d9f063dec27a8f690ef61d5427d803d13b21dec7b487550c4e378c69e896a9bc71d544f24d3d8bba3d643aa8c970eae1d4c3518983167a229442f8b0b1e8e184c38281e314ce31940bc83e500b201ac719866b0d1234f46f14e339c663a827c1cf690ef63e063a98f709eff09fc1764f7b9ed21dec7bac7530ca13dc63aa89de9aa327644f2891b12a635444c14f6b863a2c4a679c7570ea613f427d8f7519e61a24512872d1a260bbc0d480a51a051dee3bd89f89a8b0eb46a2477b9ed23adc3bd47f38fe63412188c30d01a60c423bdc4f50ef53d4e7288e879cee)))) (q (q (q (ReplayFast.packedGroup 6 0x1efa521c4fd09f600cc7bb4957808e255a515c6090c1612bc7878957808a1a5a41ec1d11e7920c654d804b023a3c5a09cc0f9007204e44f147bf9c260f9a1fdc34503d50e5e3258f9c83d72a6c68c82ef03b202940254139871e1d1c08f813903d61cac2c683971dc107ae1c7877715121a44349811d0d662a3463d824d07ce05f402b8b588273047c1c783311cca32ec17683971512047463d411f8d060e5c306811f0c1100e64dd89db159603e401c89e30d361d4c3a381eb141227f4341813883d71d1c34d85ef0d3a1a8c67d8be50273198c3328e8f0496094c5234039930607ac4528881102226ac56589371486278c51580f909062aac46988e70e221ce41dd879510621efc50d881b0772254c45a855f0ea6277c4ab891b064618c457d82b90dce126401c84430a7a04e41fd837b06fa1dba1fdc71107f62ce441e8b010e0220d44338eec9673039c19d8189191e025c14a41398b020df409c49578c960ce44ab4ad998fa095a0f5c98303d624da0f8c701196107ae24381eb0c5e26620f5c9ab0e122904585884510461fac41c8711116a234c47389e503e2246c1918999088614f4683885715b2311c30b85a70e0207ac6338f3a83e3279447388b51616111442287f70e222664221853d16722b6430b80b503e2078c5798952888b1c442228f2896b718bc4d24acb93b2276c24389ab14822d6c4f286290abe1a8c73844878ef6277a0f8c2c107720c5c0f842b185621b8a1eccacb090e36441ec8d92890f121c0918cbe9b27048461bcef91d51121e364825107ae121c3344acb890a1b1c52e8e5c9327121435c84fb14ba014a4c5c30d1b260c4a467c73b0e6e0eb434d88c08ed3121c129804e8b5f383c3aa89f90ebe1da42ce88cf0b5e26dc4e38c9713161eb645288450f59233e3b485af141d225e3aa89428f9b1c8c16488ce8eb73c9c30640f981f22782109c23704660a6c10940f99c42276c07c85e50bba1d6c52087cd13c6276470d864913b91f364a18f5b1d1a24f207cc9db12d61da42ce875b0ef629042e28c9716ce30dc07c8935139225fc4e18c6518421a8c0f188a51616184c317899481f31da452085c516ce1dec64b89df0f9a264c1988c650fb2083c0078acb112e03e438e87651cca3dd24c9c99312891f363bd8a410ed217145b389df192e167419c893718ca1f640f180b513ca260c1da8c210f9a22944ec8845177614ec2924c3794821da42ce8c3713ca260c4a9891b0b6e1c8c1648f6a986f1d6c3bd8a41126e278c61b83430ed2171470d81d71976084c117827905d930de3b489ab0ef629044f18c970b3a30dc7c1862f1cfe269a61bcc9714121c8c7928f4b1145236e57e8b071941226e6048e4e81331e9404c477b8ea6278a3adc75b113630dc3ad877b113616bc1cc8975136a1c244fb8d170b3a236c2ee85e51cc627fa46dca0d1f0e263244dc9e10eb71dec3ad88db1c1e1d8c3aa889a97cb27c43418a02913727e42ce85af192e26dc16985dd0bca226c507898b114a21143d689c693f729a4683496f8bba27ba46dc77b0eb616bc64b859d1baa26bc4b789fb0e12236c4518be51842261a6eac75b1baa383e3aa89769bab1d6c3aa877b0eb616bc2ce82d31ca226dc4e38c97141e236c42187ad9a0e26923adc77b0f5a276c6ea8757138e29046ea85dd0bca1d6c2ce8ebf1bc71bf45078a07167626923adc75b05a6226e4f78647113537564b58a4105a61bcc37c8dd5052217942ee855f0eca378c3258de113b9378e4f88de313d5375652085e50bba1be4379875305a60a4432689ef11373e5c50047ad8ef61eb444d8be58eae27e244dc9af0e1225bc2ce8987113627ec64b8f8691371d1c4fc47ad8ef6226c6ea87ad0eae25da3d6c9ab0ea21d5c384859d1d7e0b0c50787230f5a110c4d2489b9136325c3888e0e913725ac44d89ab14822f92746ce1b1bc12f9638489e513be1a8c5f24e0f8e8e271a159c317163a0b7c0db82b29137226c3a9897691371dec44d859d0e9a1d4c384898f1f0e283a44dc753136d1dee3bd8e8d0ed230da3bdce8d0ed226d438489f71a2e1dec169889b1d4e17742f289ed13fe1d6449d84fb0e92383c71d4ea79d1a226c3b4898d12ea26d438489f71a2e1d645028749141a236c35188a316791f263a48a0c83871c243c4878d0ed61f2404782df05c60c8c0e14e958cee06fc5314e8d8ed22782731ca0b1bc227b2722c7231c8932f63848cbc9c0b1ccc70248f18cda23c21afc68306bd205e0078816977f1c845df431b85820c6a5b2c4f516c914de1ed85369bbb1c7c6ee4de58c5637926d6c70b1b5934f63188d3c990b1c246424cc9858e332267dc6d719f507c638882fb018e03140f84e458e2a3e225fac71117e932f638a8cbc9c831c2c7be4e338e663912702cc971c812cee3868b3a91e31c7c47847f3862e1fca14ac70905292f863858be09a5f1ccc76d4c478a7a311a40bc8170251058e3168162977f1c3469743778e1a0dda5bac72316e91ef639187bc86371c2418d46cd86462efa29bc6cd0a6d332e1298cca9bdf05446f74ddd8e163772638c70718e1338e3198ce282c30b4c0b04ad18e122b426cfc7051b3d0186386806096431c445904de58e223c2a58bc713162d36b63168e949a7b1c4c7314cf18a8633c2690c0131c091ac62f286b090af1c4442b47938e26) (ReplayFast.packedGroup 6 0x1a5e27e84fb1d7a3e62327c62109ae188a08fc0150c7e193c7898769023e1a5a3b4c4fd0ed2047454486090c0e245c736880b9d7a188a3b4c57916b2128c7d146978d0624ec7d086068c9f005431f8d2109fa13ec2e9c4530066188a00ac0390e9e0052071c1ff18b2038a0ffc33903fd005627a80148b9b18c457d43a797f627e45078a07131e249c4af8a01074e2c3469e45af941e27bc503898f124e23c4500458793f2283c503898f12be250c65f89271da626b416087f90c6207b451b86130dfa074a294c2c1119911f658889ee888f25fc4a48cd111f10ff64ab86b8802b00e43af801487df240c4f442ff95360d8425884a70af1048e1b48367023a048c6b48e5e853b04e41b6402d93922584016894482f7004c5e3413989fa093427d8050802b00e400a87630b5d005601c8763002a157c0bd8755007103ee37f871f13623e9c49e40e386722bcc54c830c805b0c6c485401580721d5400a85b10b3a00b407180fb0a51038e01c80150eaa038c5fd859d192e04e448f8ed1169904e619c85cd177500b601c8755002a155409c8df7003e00b42aa85b10b5a0cec2e7810518b20f4444d4139807200542d8875501c603ee27d84fd0aea15cc4058a5d19823be2071c039002a16c42d684fd09f615d42e9405d87de181c253804a802b00e43b18014805b271c4fc8a0f140e26944c78a010272257a00ac0390eaa157c0bd8015075a00e43aa802d1de1016e4fe8738802b00e400a8f110b050056016801500721d541d68ef0802b13ec22a84fd005a1b3c07180390eaa016c00a805d023a15dc07d8367048e0934025800b09ca0a7207dc4fb01f60eac78a86b900922fa207dc39700d3283c4fc8a010bca0ff202ec57918fa0db4747824d0356002c30684790d2d016e27d845509fa00e402d811d0aee0174034829d09ca012c2178247039e0d9c140860c80d33b1c775833b19dd017627d8e5d08f9016e27e80390af231f41b68ef5049a06ac0d6800b13163e6418584c701c203ec654403b8c5e2b1a00ac05d00b6005401d8849105e01a44168139888618bc580402d807200b42c38583192a111a016c4fd09f600b408e8577192a39d2016c039027213ec21784fd01c61d5464b8579090a02b42e9802d075a382c1f382511c7a393c63481af192a072c0a585db0aaa0bfa016cef9005a31f41b68661148d174e2e98f1f1015174e77c847d80623baa1f7c60b04fe181a071c0390eaa157c071817b9c6e05ec4db43a793fa2afa0eac16f00ae38d461c85da82f727e44f78d991e0a27e2071c0390eaa1da464b817b0c9e0fbc5fd80e3075a075477e89fd15cd038e09084fd01c605fc2e983a71e423a3c23e84a7009e0db40d5860c87df00e43aa876902f62e946c983ad192e0bfe17f89c713f22694484892707de257a5d2c4fb0c9629840e58e128c9f00e43aa876902f6325c3278bfb03aa3bf44fe8ba5075a2b9a5d2c7550ed2048427e80e302fe063427d836d18fa013c2c1804b03560e9c2538ba483ab192c6ea858303aa3e626eac121074e3c847478fa28c9f015c02a86d5027237540c68c950c9e012a0bdc057007215540c78dd51bee007c0bd8f5502f20d140808def09fa02ca0bdc0390aaa063c090817f18fa160c0bd85db09423c826fbc34b1775375602b80550daa04e405685db0b0e160c64a864e8ed3048402a83d313160db463e84fd06d2034c2c184fb1d72013c3b481ad1e42319402383aa8d33011c022869896c725ac4c1895316c6246a6bec977131e249c5b1895e98cf27e44f785dd18cd33ee3268be498d331a41b54cbf93f2250c4c789271afa257a1fec9f9131e249c4d28e6b1402257c3198b1707720ff264cc9b71212250c4f7892719e22692647c0dd18b1319e3158a6497630bec4158bb0988f25ac4d58983120224dc1b88ad097cb0d2c55d4b3993b2277c4cc8ad713b9247e7d289f5123e18ec4ce4b119402250c4c78a0718ea249a580c3b9158d2aae55589f2930f261c6ee898895c3279c6ee89e8959719ac3968df683ff0f440ff4ac787fa2bb2555c9f5123e290e3368b84935b0c5c18e890c92b324ac4ac894912b631d448749938e6212cc6e14681862e2b822ddc6810b761a043c38c98922f181c398842b1b8516362c68a3315123eba01cc4f5007120c613e81e08f7f09fc0f046b985020eaa33fc0d7158d0f660188033061d074e5888738827304e434284811cba258a09cc6851d6900e6710877b14821d9409c81d3007203e41c78e250d72074c01c80f9071e38941ec8c9702720cc417681ab1a520eb433f41d383a61d9235dc97d135a26cc4dc89b111e2245a33fc9e5130627644ef89dd11e2246a0e9c4fd01f200e41c783d90272074c33f811d1cbe077413f85710eed1ae64ed8d5113bd1a064fe873e8cff3c5c1b58049008a35a478741d381f20e3c70e81d3146620c478b8777094e12ac07c812109f6393c2ba8f0c87b303e401c83d90f7e094c35d86810d72002c090836b0cfe2a6a3dfc4fd01f20f643a987be8d771aec12886808f7f13ec4c980511c290f6607c87bf0e8e0f623dfc13901f200e43df876504a6003c1c78d291c4a0dac08e8a251cbe3ac43e547bf81f200e46d58a43071e2aac66982ed068a1efa555ca431556077413f8eb117592aae1c7834303a60bbc5198f3f0f7f3dec54684fb1c9e)) (q (ReplayFast.packedGroup 6 0x267c6f289e891e7007c07f41cf839e182246cca8900961cc413e860891330d046d8482f9346281431a89ec9017281c4938afb131d1f2e4a98b6113051e76209861e8e23080c13b46bd940e19ce737898f124e27bc4bb8943057206f41b885c98586201a2dcccef062515d619188f2888f154c6fb43ef88861c440f68321018232e43c942018d8a08021c5ca61178e076c024842e8517080c19c828b170d0dfe3b4841310590756223897c82fb1b14334411f9e72065a07dc0fb1482002a07dc74f001500b63fb8680801700b43b0800a805b00b407d812102fa30dc01680fb02fa04842dc8055001600541c580570026114c0ea40fb801600b400a80fb09f613f427a87631132047c2e440fb80161d5c016801509f613f427a85751d2e0fbc2d689e2801700b400a80fb0c861d4c26a837f0d7a002c2d889e286ff00541bf80fa89b3263c1dc895e89ab135426c861e81f700b400a80fb09fa19cc00984f50aea0fbc02a817d1df21b4c229879c8ce719cc27e802d09f613d43aa88988d2f28244f88635134d19ce07d802d002a13ec27a85751b560fbc02a817d06da3be40d686d319350fbe005824d06da0aac22988b887172b641b6429985420a9431040fb805a00541ef805900ae39742ba82091a8500b6016875f005a1d8c07d4139871624fa07dc015005a03ec33983ef0c7e191427a82990eaa04e414983ad138e283c38685ae852708241494139802a00b407d875505320fbc31f864509ea04e21f7c4f50ce6004c0078015005a03ec14c805900ae1d5432781fd041206a41f38b990272202c1fe8608871726cc4f58905124633c44d042ff91f6141a14cc11f1cb903ee016875f005a1d8c07d41d58026003c02a83cb0da61e7207dc4f501f6004c00a82ff08a6075401687550c7e19141c5829900aa1b4c5778138871713d407d8013002a0bfc229802d0eaa075431f8645001e06a43128a47122e04e217fc01509ea03ec00981d5131503ee0ea80fb0029048e507895f0246263a0eac0150ce6003c00984f508a6075400586c51121075600a802d0ce60fbc27a863f0c8a1d5434b82530026003c090836b1996186c0ea81af05fe0e2c3e543ef802a00b43aa86730d2e094c27a803302420dac1f7882f05fe3ad454d482f802a00cc009800f03ab05bc0bc80150ba6007c64c855503aa3db408043ef802a13d41f746fd88a6187a34bcd93105d19ce01687551b55162e0238bb6805b1dec01645719306254c682893686ff190c059402d805a278a08fc4850d862972016c757023e1a5c00a837f09ea003c016805900ae0eb41f382090c9e189c322863f003e3afc52b858b023a0d941b08571032e06bc39881b10e2e1c64335827f1a06078408380870ce6236437e89a7140627c421385df1459236646c86ba8dfb2f7c75f870513ba177c34f8a6b134119ce4f28ebf0dfa1bbc37c88d90e1a19cc53589948dfb3afc35d89d90e0a1bf439c88a510be17dc2ef89dc8dfb1c1437e871f14d6267a2c5c58b0af1295e26984cf15dd162e2c58a331b8628ae123836a8d2f397401643ef8026003c34b40fb89f613f474b402d805a278a059c4fb09fa00d2019c82d1532295c310402d823e0eb400a84fd0066004c78f84f516fa0dfc5238a2b0c8a18fc00f8453112218941e5812102f205bc0f181ad06d61aec1b78393071e02cc38b810107de260c4ef889501f600b2523c2ab0da528ae00a811f006613d4009837f1315272638f86571e662d2a1bfc37f0ade094c398836b023a2892019c4fd139213ec72780310066013c3ab83e70e320c3a08fc77b023d27f64f7850b084e26924e4c4fb006b00cc01a862293630a94369498b88a6240a08fce21023d26264f78a0712be249c779894292b318fc34b411f89ea047a241ccf3053904e6507895f131e2df4091c3b90b5d047e08f8f1313c5047e27d89e3002a04e44c484fd023e014c01e89591bd6133c4c9857909060e3c71281228907015c59b8197173a262c322861d003e1c5c38c81070616120c4e489369317193c3968b9892b313f409c8053023e005452c8959071e048a4acc13900ae13f400a898900a6262c072895914b2007c08f803d13621a6c26984cd0af2264c08e8b9d0cd6065c38b810107de120c37f8701159621d443f89df1e0e27261608952936304e402b84fd002a2624029898b01ca2df44ac8a59003e047c31281e317320dbc1c9819701661c5c08083ef13be260c44a80fb121726e44d389451252242c67889f081f71a7c07d498b84122bbc5bc830b09a63bfa4acc01509fa04e4029811f007a193c3b4861f17321334396899281f7260c4ec8959077203ec0e982c1126d03ee37e80fa931313f436184fb1182014a481c6230c3e0aa4369413982721d92417c8c10d8a002a09ccf1302711efe5f689e4853b0ee40e94139802a240c27e882f023e01ac27d8453007a3a5c3ce86d3053a04e47718577132634a43df479d8c4a22440d6879c922f08245778b7906161b4c19d8cdc87df262444a83ee8907260c44a83ef16fa120c4ef893712362cd44ec490397fe1a2424087311c5615e244dc68b0e61212619c8b86905f005427e84fb0ba520b63118d8d0c3d174e322845314b2174a08fc4f5023e1d92405c63f1456074474b469788a6202c530411f802a18fc08f86970c9d1da626984cf0c3d) (ReplayFast.packedGroup 6 0x3dec78b80131afe074438c8a60895b07ac1c78fbb08fe1ddc341802f01f61d4c3a387570eaa0bbc66983310e32074439f84f7082a23145be8da915ca16ec12bc8a5108a2c02017c47f0eee0e3c0178a890d2202ac6688cd30e3608d6302851c805f12b423f87770b8e00bc11a87770e8e1d5c3aa825709da13bc71284f1111a1c6455387a91b42276a12bca250d1202ac2184235871e0a840d68ba719ea02ac512402f8ea61d5c01781eb071e1c6c38b82ed19a2009c0d58d690d12095c15082348b8f11fc3bb838f1a520dac0ba85c705de13bc6844ad99b32184a2e3c36b02ea1c6c27884ef1a1233fc28e44ad88fe1ddc022827509de1cf223fc74703d60e3c39585c71b7a11fc5b682710a2a0bca23fc153035609c439f84ad02a211fc177871910a7104430344ad815e012c1778cf5095a1c6430345c78b12002a23fc04502a233d20f5c38f068a0bbc04e82ed192203ec052873d03561cfc138804b0eaa1d5c3a381eb07b2171c4628b7d10a6015412b8a2508fe198c34d8ad90e6e1bdc390895095b30e3c1a282ef014a324407d809d0e7a0bb40d582710eae1d1c0f5885300aa095c512873f00961ddc25680570ea611fc33186d5122e1c5c303857b0eaa171c0438ad8922f001453f8d6890a7049c63483e706d11cfe0298051009e00322e3c34505de027464880fb0a9a13dc029804f0b8e3c2239ec38f1b910f663aa822b8e8e27920f5c7470eaa27941c7834505de02941768c9101f602745bd8271009606ac1ec87550e8e1d5c11588c5171207ac6b481ff04ae2894429847f0cc61a6c48b8369075a1bde39f86f70e79245e67b8917024d2dee1c78d2906d60f4c09341eb871e0d14177809d014a324407d82ed03d63eec0e881d915120f643bb842b094a181c31f8b7b1a4a034c0938369187a0eb465a866297130d141c78c9101f61d543ab82ed05de02741158747118a02944528845171207ac0e88a8907b210ac303863f16012e26452885f0eaa0d141c78c910eae0bb4177822b0ea602940438ad90af61ddc5128ae695b327644d587051376229441c8b8915b108ae5598b250456007a73ac7570eaa260a446c38f05da0bbc4468d69015637266e48d289c4b0e3c1a18e251d9e0bbc66880a301561a2463d812700aa05d412b8d2897cf1ea420a86228c032a243008f2a97ab35dc5f38bd4844f2acc5928d73044e007a738c04903b539ae3928c4498371a0c60d4e658d123d72137c26f0461398e5128730801300340044e5d8f7614925bfc70d18c2167c5bf4d918e42167c59d400d9b220032651c59f194536463aa8d908983011412584c08047008c017822c9b5f28b42834a2f86460ae40de870f07722adc1608b13114a201c0f2885f0fd61e841bd837d18820b842f08a2e964b0d145928bc102de047a6d4ca871b4f36bc3114035942a113c10186410c9e2edc6d4803516f2369c6474e4f86722eea5a5c375169538ae4c18953120232844b546fd8f3a1da437e4e1d89f602cc70dc2090f51385627d84fd006a07f43d447278e4e25aa065c075019530ae4d58a211b62141a556c9a51212249c4af89b7138e27bc5168037155a18e46158468928f0dac1b38175198123461d68367116323444588946945b269421389ee9303109c516495192a20ee44c048f3868a047c4794e138ebe1dea539c64d14e522de1608371116d2f765a38a0f1da61cda016cab7077200b445248b797ba22da5c0cb81128e1ce2705c9371306254c1dc8680939f1c7c39089ce9bdf1c1c16f4d538cea354a6f5c0d71c4d10065928401178137560ec804a9b7306a43d44db383620b6a531c43d08822872130ca630dc6357413082171db92cae4ef89db139628e459589e49b6326642a189009b5717b440c4d938c8a0a2a6a1c0b5150529ae3828a6a9a333dcc2854d0395f6227c5c046bb93723b1435d448b8ed2122a673c4ad0b35337650289f7146227fa083c0ab068a154c6dc8106807313bc01c4cd793ca1d545074cd185de3464055827f0095332e277800a997f325430681d903a20954252804a99733cdc50548d79372235c4f84aa58bbe19b45528af6944f289c3a78ee89953217c56b4c9b863e241a63ec64118f1317e0ab812f14a931661618ad0972b06241fc4abd957a0be2092c1251255289e51389e282a7054c72f44138826114a393c9bb12a627744c1890113b21c54164872719421c142ef8c8891fb26a44b3894d172a23f438a8cd698931eec2934b6396c6276a61cc95312da0bea61bc1ad041912fe3c687890ee212fc0628c5e980f07440594bff84e2095a5fdc1d706820bb215bc2b70ce21b8a545cc4915161b8c370849519152fb61b882c30e4e0ec411f8c0718492ede1018ce6922f034c48b42b58ce20ad437144bf8f2a1dac06284be974b021c6694b9d83fa193a5acc9b5169b268c21389ec944326ac51089d892db25ac4a983af130525964b28ad712d90dce31789a280bf017c645876f06e60fca5a5c3730edd032631f882c805300a406442018c8a080259cc23906b91d6e341875b12752cd615c892696231f2c4b5477993ba276449b877912352c064ed89ab1332341c4dd4ae7967226aa56cc50913552afe4fc896f0c2127ce75080031b6527a650085df13dd26865b48730931707645eb497d937637944ec4917865e0c3247dc9f31382))) (q (q (ReplayFast.packedGroup 6 0x20c070411f960203fc3aa8fbe81ff1d5458087570662047c65d80ff014a0274544804f1da2181c215804a81ff0cc465d8f6105de007c39682eb0fb203fc0b788f285d7033c429804e823f2c043aa8757066218fc32582eb0f8a0f5c08f87171c0d0bae017875507b22c041988ebf0eae18fc32580150a4a0e84544800305d60274306842b09fe013a292c733118a1bbc37882ed1dbe18040ec81d1009e349405a8e950e862294422852513752c063ab8c490eaa0f643998f050dae1bc401788b11c0a22944228015118a2c02624cc49068a0f643998755005e18fc65d8ebf1e1236a421b8dd7016623126ebc6ef0de222b445288450a4626ea624c3d90eaa00bc7828e191bae1d5c39988b10dae1bbc37889831c5625ac62487f7086e22947028b3d1e1b1a6c5434f0b9f221da42074f0983ae31f4544872d1e55312637789011c56254c3fd80c11891141628280f09e0f294c5584f059de63bfe5028ef59ee2281a779cee91ede282a778c9bd13893ba63a98f1a9dc71bcc3788671047a1962770c3ad15193b6e0528eda9dbf027476dc32f05dd3b56305840d14c13b463498fb69d9f2f1c6d4838b089a39b2762c9bd09ee3e5275ac3311d053ac669089bc9d5318ec57d4ea7868a155453f49b5805626d26eacdd505d900ae01589b6959f19ec5674e978c8a2f9274ac013082e09525ecce51075a0ee44af833117b13a3637986ef10ae2c3467e405d8c7e017273fc6ef0de6272272fc0130f51389620784d30cc9372612986071b32103c68d4dbd971e051477c417b8c9e188c3d48e6d02f536860b7816d0625256e2ee85e303e92416482895b1386030429f859a83bb015c0ee441f8eda107c3b74c89859232244574d998cca134c3334bb58d862ed2273c4e700b209441b382ab1ac713dc27a85bf8cca19a4253848889cf139c6b182ec89cf139c19884cf04a626f2267c36706d60f9c0ba8c63001216fc363871b0a72133c33444e789ce0e0c19f8d639ad20bbc1b584ed1ef514a62948ab6937b13e44de4cc787a2331a684c553068a02a40814cf7835e084431f8a7f0c120d1454486b897ab0cc45b246a78fb218a602b805907c9108615c863b16a219ac5ea4261834618a42ee87050afa15fc130878d08420b942fd8edd05ae1a9a130c6291d2a19dc13046a783463b7416082d50d4e07ca00ec9d90bba27943858c6b0e0a1e84585883910be18a446988b5042a14045108999169e17ec00e86770cea358c615402b8eaa26aa00ec2150bba1c143d0885f0c520074585802b084e29942fa86770cea358c6848cf7126d358e0cf857f11ce279476e878d109a0b1c21e877095ab001431a8427042a1c142f787630e9e1d544c78b47141e39dc4e388c311de238448489f90d4617746b188a510be2c2c3d085f50bf62afc0cf86770cea10f46cc857f1aa62b5476e4d99884e33dc68489429ac71ce41d683b91782257a684c70510be20e42fd850d0362021c6b64cf78e12217c41c87a114ca0b6428643e786d60d9c0ba83e699eb1a8c67e4ced87721c3c5378a290e72341434d86a303c6042c4ed4bdd808e162c676836897a32f744fc452f866232ec0eb83d71a4a2a9c29780e087af0cc4692805502f2083c63241f19c420f5c4f28bd10c7e276c31d821516161fdc3eb8983057233d44a985b7063a07c458b4cf5930618fc10a801f19e90f5e31f8215003e18ec3eb86d70ea2260c15c83d712a633d65928331120235dc0d884ed1ae10f5e4c189db042a2c2c3fb87d705ee1c4c0f6831d16c63a2c10c81b109ee13e41eb804f04223cf2137c25306d5071e0e3826f1da933460b681549997081c45d8620996b27144838541134520b626a882c987b241c4da854313452fce4d48e9a975f26a474d8cb8974f191470a4b93934614f45f943cb87960d9a5c4c6c500112dee1e5800896573d5454c4ae5941a27145bf89d293e7188432786d2937b13dc02749a98eae3cda4cac4fd00a713ec027405189e2013e027805300a2002248cca0d120e274c4ae8975138a167c5c9889c922f1474276855c91ff1284331488d9dbe0d5a39fc7051ed11ab62cf89d48cc323fc48c8995135233c44de45c793b218dc48d45c193de18dc49345bb865e2f022cdcce114d23182256c5c10b7e002214bc737052e1cea23fc6430c8a358a1eec59f1d0909fe2cf86ac841b18ec3bf882516062ebc23440e387ba0022017c02f09e6038a0eec05907cd038e071802f00fe0832071c0e3005e003c3aa838f03ba11fc13f8c030d06004403f82ef0e320094303447f810a00ba13fc38f06d63c5c022804904ea166c3bb420d81c600bc0078755071e33d402480450b3627ca0f5c33105dd0776279802e81c71d1c665402f8ea61d1c3aa81eb071e11fc3bb802f01f612b40ee82ed05de02bc7bd8047166e0dac1b4865f04a619846b4873f041a0f4c07184f7082a170c74c420d81f609fc38b84f7082a187c106427f922e13dc106c9bb118a386471c890112a62e4c59541dd895a00bc07d847f0eee1d4c3a387570eaa07ac1c7834306621c640ee82f31cbe3dec59b836b18d20da432f8253041a0eb4310873f09ee3bf44ed88c51c72095c79286f70e421a8c4e841dd871e09fc6b481dd1a520dac4a3873d002605d40238b3707ce19a402c8488895b12b423f87770d261a0c1c7802f03d6) (ReplayFast.packedGroup 6 0x1b443c18d0d0c160bbc0eb8315124a0ae41f9825f070101e60678f05136a03fc384894114163c0c3a48a0d013a27fc34f86ef00f2181c30686270e0a075c0ec892516d6001c45188a71156200443a88830f063b8c3ae898d15f619bc5788f05057203fc45f88eb0dea1bc41ac83f307ee0ca409781570f1501e607f8a0b0e92283403c8559136a03fc38489411e06075c4928a0b151204b43358f0501fe282c3a48a0d013a27fc34f88bf11d61bcc37780071392228c453887511063b8c05b8afb057218ec24986e4816f03fc05b8a0a80f303fc5058f030cd6033c78289b50e1225043a48a0d013a27fc34f86ef0c16189c382807914ea249400388a711062bec05b407981fe282c382874913ee0e644e980ff14163c0c544866b1e0a1d24506809d13fe1a7c37986ef19ca272403c88a2819f03fc5058705019e03fc25b89d31416106405b8f05136a03fc5058749141a02744ff869f11ba22fc47586f30dde1bc459e89c9114619c4337880510ea196c11f810f0ada15ac2d185a10765043e07f809d13fe1bc43798f0514161d24506869f10ea196c11f824111ba22fc475810f021a238c3c4840b0f2a10e44d140cf81fe12dc4e98503013a27fc23784731416033c5b58f050e92283434f88dd117e23ac37a86ef0de21c1400388a3100221d4771851b0482238c57883588e0b1d245068559876a02da28dc0ff14161bd43788af106ad140e07f809d13fe3c145058f030e92283434f86ef0cd62a24302807911462cf405bc75d131901e609680ff136a02744ff846f08e211cc78287091282282c3a48a0d0d3e237445f88eb0dea1bcc378880510ea3b8c32c8789048208fc3b588e30f2a168c2b4850300f202dc061890712ba029473e44b781fe3c0c793851b0c0a1562249c493096e20ca2acc0ff1f323c0a28dc6ef1e0a26d407f87091282282c7818749141a02744ff869f0eba263459e88ab0f06228c40088a50fae0ed479380cf16d6237447586f50de21cc463c860906de24940d889a3172613d41ac8357057218ec55889c5047e0fdc1bb8c5e8a0b0d0428d40cf809235e204ec9b501fe1c244a08a0b1e0602746018b6b0b2607646bc8bd6813b03fc4da8a0b0eba263438489410e92283478286f50dde1bc41b7838f074225d41da809d120e033c49282b906520fcc407880d100229bc1ab8b3d04721a6c51f40cf936a03fc384894114160e3c4ba83b506de3c0c3418f050dea1bbc37881d718fa141204ec0ff136a282c3ae898d0e1225047818749141a0e3c4ba83b507420dbc3418f050dea1bbc378809d12ba033c49281d706823c24282c8c913ee3a3c3518667167a08e476440cf86de1bbc37882b9194e3474406823914de28fc34d8b3c813b03fc7818a0b136a1c244a0838f1e0a37841cf86830dae0cbc28289f718fa3a542ac89bd009e027406785568ab307446e6875b1ae613fa282c9b50e1203fc4a0832f1e06282c1c78f050e9228343ae898d1bc2268c4ba83b50dae183c43686530886271433f89bc81ff03fc4da87051c6e11d63aa89d881ff03fc72889b50e121d5449b42eb81820c8457e8b071055047e21b8f0c81ff0e5c23a811f0c0202cc23a80ff05d63a9c4f142eb936a03fc4ea89a51e0a249c31d847505d6271c29e811f0c0224242828331154e34542ac81b10e9e1d8c507898f15621f4c53788411b7635146304505936a249c01b8f050c7614f4377895f1b52030419084370a4e211c42588250f6a1414234447581fe0bac4e389a5136a00544ea89f90a7a3c146c8840084f70d0c0eb8c7d046e09ec3a143ef8e3a15243b242eb9d8a047e07f89a50c4e18fc325811f05d60fbc3a880ff0c96249c31f89f90c4e263c23a87d310ce03fc313863f13f2192c493898f08ea1f4c514890906521ff4429c33110a335fc4de47fd81fe249c78286f50de61bbc4af8d7d1a7a07b458b82f914021a6c1d688c1137911d64848329006e3c145588b030362078c0f68eb512bd0fbe484892713f23c1436b86f30dde1bc45078ed313c61d8c4c783ef0c262c5c0f1895f18ca0cc46b883ad03623c1c39c43ef93c61d8c51b88a710e21f744fc8f050dae3b4c50789270dde1bc44c78ab10e7206c45ec42eb81fe269408f89090c96249c31f89f90dea1bcc4e383ef12be0cc46bf82ea823f26d407f863f13f2189c4d28f050dae1bcc08f89c70a7a110c23a8847146e215c75b8ed288eb00544ea86ef1742100675b8a0e823f192c00f863f01fe189c7828475023e0f5c4af8e9b06de15341a2864b124e18fc4fc898f10a225dc1c68f2d137a0744129883d19ee0aa433243d78a9a0d14325863f01ae35cc2dd8f2d1a4a06b47aa8d991531047e1a289f91e0a280408f840107ae2c941c1c74f141d047e78286d70dde047c1c18eb7074d11d61a28a4d05d90f5e06b8e40823f280449389f91e0a257c7408d3d141e21c43a887fd1af903fe782802f01fe214c31f864b023e005400f83450a9a1d5c3aa8747164a0f5c4798c0308ea339c65f4475814a11d2479c6830dae0dbc0018e5311e6128c580c8c9149b07444de48f38dde1bc4331869b170222943fb8b6290a73b1407f474383ae32aa1ebcf050dae1bbc48f83d68c03004c7ca411f823e149638c8d7e87af2d8c5268e8a823f26f407fcb01066203fc6bf811f0c7e192c175c3d71a4a)) (q (ReplayFast.packedGroup 6 0x1a43af8755105a1c7402d81b91ea5016e27684f7137a380c19c805a80d3037c2d985b5001214cc4de80690c8a192c32681f915e60a62034c75f01be16cc2da86610192194403280688193037c2d985b5001214cc29884f909ee26f406488911bfa1b145bc815680d31984004853309da13e427b89bd0ca23d4c0a3806903730d3478f8eea828f13d427c89bd0c2a37f477c8db7171d01a67a9824d00d206bc1c08e47173101a675e830f00d1037e2a4866109da13d427c84f7137a06e40e38231057e1d7c3aa86511ea6037c29c88e90866132402b805909ae07741088a5d028e06bc35983e6828f21541c083691846049c0a385da8703162c1c040df81be318c0bc8e0d06d23be45ee885507030ff45f442bf8462071c0dc864b0c9a0a663aa805b8cc2283c4af8909128613b44db84f5168e01e402d42318cc206e40e3854909da01e427a84f7137a1d7c3aa871d168e0d347018cd7136e250c484895f00b70a644c783b9046238e44de805b0e72094c34d8d6303ba2e3214cc9b71212250c03c823105272f844fc4231934a150c04a88a5107227f20e3c1b90a92198427684f9137a0a4c1c0875f0eaa1c741a681fd0216335c34d81c7148e1b4c14c8ccb0a4a0d9c2ba41c7937a06e42a483810e3a0d340fe810b0d3613b43308cd7004e071c3aa875f09f20a4c10082bf046206ac29284cf0aeb23444c780791212250c4bb895f09c60dc4387877c8a4b162c6f88f14870313e42a481b9052619844de86430c7e19142ba87550b7a18640ab8d6304a614920abc7550cc213b44858157070219ce38781228b7b191433084ed0c7e242c32184f9052601e44de853901be318c02a81790b7a18940d6836d1ac622c44c7895f124e11f43878bdf12e623c44b845bd8aea1b4c77c852591621af2149c0570a4906e633089bd037208246c985bd0c8618fc14986731e3e11445da8aef0d361d5423e4293852626f2339c9bd041218a438c830f0a6a037457782ab001116f60dc8d930aea26f433084ed09ee1d7c3aa88ed0a6a2de41d68a23131e01e450389431d26249c33989770df60ae453083710ab306c440341b98a92009c2768079137a1d7c3aa81b9067207ec7278023035e26dc4a181b1121202544d28a2d0a8629e463341b9921213b42ba891f140e263c4a189b7134a249c04a855906f606e455887e905b5156627a86610aea13b44ea89b7134a150c4a1809500f2247c4c78927006e1b2436685090afa33c44fc8a0f140e1a8c73b88ef11862d1c3c4879110f216f42ac87390bca229c33c88830b9916f63308a0f11de23844c783ad07760ef446f85bc8d9b281c15c89f9141e1a8c73b88ef11c227544618b47106a20ec53788830efe2f4439c8c570dce2ac42d183bb0f2a13843b946c997e215fc52487ae8b7b198427684f909ee26f4219853901ba16f476345758d9223e42ba88f48d931b24193832512251b264978329121916f600483051ea616f41268c868d6731fc1b646618e9e290232dc72513a918564de824f1ac5181636386c9001117a60fe810a8ad738b42288aee8a4b114406f8538832b24fc0ca893880cb26f427685250eaa18fc31383a309261d4c3ab871909da276c03c89df1202260c4d589dd00ca266449b89e5123631ac6d885e5012a0c9438586cd12a615641d6830d061602d40f18b71179a28c22acc2b9064a1ce445288ab0fae1e843c18ab105ae0fca1d1c4930ea61a0c28d863f09da00542ac87470eae26f427b84f90ad63a3c46488551b32199424486d5008e129402a82ab024e3be41d1456b89ee26f43418c1b1a3635ec0128b6918051566276851b0e32214228dc49309da1416341860712763784747802f1831124e27b8492896f254c49b82c1096e311c53e8b108a07192c70144b799e63e34497449389da192c27c8e03009d117e2388dc088270a8c605841302f910e638382c30f45102e2a08b2c87670efc6444399937e37744e0421d8e0e1fe451b877f0fea21742ee81ed0f2606f410e845f18010e06495890f129a23dc678894a85bb198449a4147828e0da206cc97905862512018c0d90061097e4958955121e06f438382dc84b70e3c669836b00fa050c39e419592622b5c49941578caa1d544f7412f832a0c2a087c5e91032068c30a40ff80f2145439840cf9b4e187a05bc3411e55027619081ed03a501e607f89e101fe26d4505870912823c0c03c89750eba26341c78f050e92283404e89ff0d3e22fc47580b70eee16145b589d304b6076430682f305da0c5428289250572033c45188ab10ea1e0c686810f07e604dc1c0410f871e0bcc1d68e67151a01f475240cf936a1c2407f8941141601e44ba838f1e0602dc3bb8b6b03b20bb42c289d30b2a1d7404e89ff0e92283478286ef000e33ac73389c5065e130a05bc0ff141626d438489411e0601e44ba838f1e0a1d24506809d13fe1a7c37986ef0de219ac3488693016e181417986d1151a0dac1d68239000e3ccc32c40b781fe282c4da870912823c0c03c89750e562a241c7809d13fe1d245068f050dde02dc43b88a7000e0eb4546811d1ec6274c3058ceb03a23bc205bc0ff14163c0c544812d136a1c244a0807912ea1cac34986910cd61d744c6838f1e0a1d24506809d13fe1a7c45f88eb0de61bbc3788acb0cb20eb411c80070d660dac45589d31ec6) (ReplayFast.packedGroup 6 0xd2c002403d89fa13ec27a80150c8a013c5ce85d2801713bc01e8a3301b2002c1cf810a81b300f451984ef002a18fc34981cf0165002e2778015144e002c0a9864501b20a2c5ae4195944e335a06cc757007a161406c8a270ea613bc00589d913be27744d5899915ae29c462341538eae00f42c2829d01b31d5c01e8a3301b20e7c277810b89f613f40a981cd009d036601e85850af61d4c2778015144e002c115810b09ea036431f8e1c81b326ac4ee8ebf01b206544ec8ebf1332177c03c84271e6a31420cac70d137503664dc8a031412269c06c89f115ae0a044308af8821711fc01e85850ea613bc00a860f144e002c115810b042a3a5c322858d057e289c4ee89df16fa2d744588007114a217c0ca825d12ca259a12ec8b116fa254c4c18007114a1fdc68288a310021fac03c8371163a0d5c1c0825c8217042c5be854d14fe11e45018383141111fe01e8585144e13bc00580790ea60c541a4834b06760d144588b5d02161cac38c8479140626445048979125225141c182b906e2156430444798e1e254a085c079052225aa01ec75509de00f408584f506761d4c00a8a27001613ec27e804f04120c3c18580d308f21d5c314447988a6291c448410b89ea042a1c1cae71162216c53789e512a61c3c003438191622df403c89df0bbe233414c42bf96fa280c4bc896105920a02085c4ef002a2e9c0854281941201e434b838282171d5c5138b7d0ea613bc00a800b00f20e04085863f12d60afc148410b93b22df435d88b113be0a640858281114a32a44904281850227721c0ca2716fa13bc00580790ea608ac5018a0912f224a44b089a70c760b241c0838393e2235c7044381944e002c5be8e79002a18fc15fc60101650a6600389dc850323c44c1410b92f6266c4cf894b122a1c3c478405d8672001201ec4fd0eae13bc00a8a27001600f431f805d151223643988609180e2da202ec4ef002a00f431f805d144e002c08580130502135432787550af2078c1048ebd09ea050c0a28b7d05e612da140c4f509de005401e810b00262562085c63f016502be0098e02807b1d4c277801500ba289c005803d0eaa02bc59b8731028a15e429984f509f617140278ef716ce2de45be85e9122102be51384ef00161d4c01e8755002a017427a80af1d720a0427d8911009e2df45bc8e3507c902be3a984ef002a1914513800b09ea0a040598b9d03fa1b4c085403d8ea600f4035c047166e3a8201ec05309de02bc00a84f5007a0bbc17987190352397a01ec4ef015e01746e7804b09de004c01e806a8503289c02a85c515e901ae396875309de289c0058755096601ac02b84cb15e901763a984ef002a289c15f8299008e128c02e828086ff0d0c50942818ea6289c2778015057e0a6423c8903086e0a043aa873100161d5c5b484f51c322f5439388fc857f1c643a984ef002a18fc3228a270eaa1d5c005829d09ea2d945be87270d750a063a984ef002a289c25382990c8a18fc34a82810eaa1c647bf8757053b1d4c2778a2700162444485870d09ea0b7214cc2990f3a122a14cc4d30da63d9402a837e805b1c3c016422b8456289c72c823189de03ea115c22b0e8e196c500422b939e280c39289d6803b2fcc00e8f81003a07e64f1875f140d055e06a85b50a71037e01189bd0676055c33f801e803b008c00e80df003e055c03440df937a0d2c33f806992a61d544af401d80d213b427a84f7137a1c4c06f81f90a061d543a389ab1396260c4f2801d14721a8c1dc88a50e7107e606f806909ea1d5417b860f139624dc4c185b714720b0418b874713ca071e38986a30539037e03489e309ea1d3c4de84f709da037c36b8a0f131e1c4c17b860f0772161a06fc0790a061d3c5a38943141e0b04389898f0d460ee439c88a512de1e82034c0230a9a039c27684f509ee26f428f806919f6140c74b834b13ce276c4e689af13ea2b544ce406980d21d540348bf31286249c011801f02ae257c3af8a07070627e44c787330e1e0c64011801f02ae13b403c84f909ee26f415c83b91d26071c0dc836f03f2037c2d741f98c7e298475e81ab128e2cfa0e3c1b1037a27bc31f8a6082af153427684f9067637aa034cbf313b6278c011801f123601a419d8953126e260c19184ed00f213e427b89bd0ea6277c15c81570c7e146c530874703623af40d589e5167e193c38781b9148e0a441b7836712d5055e4c1875313be0ae44a9832309da01e451089d9037a055c11581b985820ee440341578ea6277c4c184ed00f226f41b7837112d61d1c4f28c7713ba037e1378b8f04a605d466080c983ba358a034c93713060c8c011854d09da01e427c89bd186a2aec7138a7f13be035406b85351442276415c8953037a0b044f1874713ca31dc38783b913ba11fc4038dfb12d60dbc45c825307cd008e0348e21004501964de8a590a5a0012011c069126e0324034866109da01e427b8983120226ac4cc89df012a36c44f18023123618ec15c8cf113b20e8c3df806514c206c455887d50fae20dc440850b158a1b8a032c66100c9008e03484ed019219844c189ab13ca31ac48080951b620c944ef8999004e01e44de849313b2288431a850b106a20ec41f8ced14961fc44a98d2b067207ec0d88023035d03263bd80698ec6016e2a4866109da13e427b89bd01be14c429985b50b66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x147c065895f06ea2384477870f0b5e0f143fb8811114a0fe454883c102b629521e2c2c9196220ac0f180b5176a04142e7818f0a72186430a40cb87e62044407880d0fee200453788e111de257c38782c910562e0c1e284e31522032a3d6c2ab1d591e763a989ee80ff222c680807f1bda347a3c5c7151a6110e62ee842714f610e23bdce6f0e6639ca3b9c645153d1d6e65980511a36094c52b8f1f001238345bc475195f61d0e44f81288e7b0cbc64845f9859636aa24bca1713790f3e2d38d4a879b0f341e78008883f107c0b984f2883f02040b9801080831e246a981bf0bf1005e020849d092e107c5e980168e571acc4ba47278b460ef439d46858d0a18221dbc3b7030a0fe2202c33101b2154c05484c91926007c081827d020e2c9c069804b080a065c3aa8e4c8e271b44028470586620c2c53381791b491b4619882090616299c366c17901c1146e28d817a83b706a40ed46c98c7e3782106c329006e1dfc1068bb91a811b0628080790d8102ee28080790176022c360c50b1b0a03c22d2c5a5151d1af6318852f0e022c5a35dc1b11a811ace707896a8d2f154c38e469592ee1d544ba41bb8c6a19dc0dd8be28d0f22f4342c1d100a1196e1de8b768bd31aac1dd87388bbf289c72c45d3858e023c17041f58fa207d220fc70717de17dc2fa81b7083d172e22c84610a0d17161048050897f1c5425f42b38e0e0aca2dec0930d9114a638785288b231ccc792438b80a20e2a0dcc317037109fe2f2827e8b1b01e461541d38e1e074a10ec6390439161e3878bb08b070c5c45b45758bba2b622b9cf35188d15be38787cc8ab30b0465e45338e1633d2281c0130a0514be3898a3489fb1c3467544fb8e1a2e8227cc4f51c39133e27a8e148147028c26741298e1a33f2093c6c10cc5028e2b78994809f028c027411b8236013a06dc0db009d027e04f804e810b0214027407f80fe013a03ec07d009d020e041804e80db01b402740118022049a007c00f025113ce00781268257003c09540e1801e0382072c00f01c913465038927131e2ac44d244c7992a366223cc4791b31120e5a38a0f1da60fec39c44798d06282c01cc00d0d0619ec1e380390142325c4fc89d5136e271c5078ed30b3e1eb467e40398d06278c097864b17ca0f1c03c8039001a1a0c33d874f0ec615245a38e4f19ae26f40e58e39128627e44af8ed3131e24241fd82c109061ce40f1877d035e0dc41298976878f1a0c75b812f088e13b400686830cf60bae5038a0f13f227544d28909138e05062a08d90825f13f4097867b0d061a1464a80a105d60f1c27c800d0cd6247c0a089f91da62f8444f880a8283153c2c884f109da13cc027814108f2176c05684c7099a297223cc25309a2051408b83670b9637f423c44d19df213ec2688f1e8283052c0a0826e89fb04bc33d868301421d92097c67b0d061a1464a80a105d60f1c27c8039001a1a1c48f812f09da27e44ea8ed31d0e2694203ce8d138d0f1e03c84f905d61a0c00680a1168e00e43438c950d0a19ec3358a071cee27e44ea89271da63a1c318812f101621f45378cfd0e72271c1d68dbd137904be19a83c71bfe0e140a0812f080d13e634180a1141d0e5e4ea895f136e3acc48489c70ff6030429f859f1cb90bae175839689b30fec2c3439781421a0c1cb83fb89b2283a0a9c15312550e5e33d86830072028471c8586872b36c44d5438b871610445e3433d810e02d40814235912a23e44898321129108464b589531306240446d89ba83ab074441e88c11c8e0842050c74f072900e6341803913c502760e881ae80731d3c01c405189e6014201ccc950d0a027454d83fb00720cc45748f2d05de0284297403985d602741cb868507f62a6c0068c950d0619ec335833d137a0e5411a80391dfa25440ea83ef8b3e253c1dc897e83ab00e458289f90d4638e45a38f25114a229c422888303aa173449340399c722d1c01c8a0f13f21a8c39c88a71106249c318880a807300e45044235815616442a7823514310e5634189e2867b094c0e88b8f1c8e0f9a175c6831d350276341800d168e1a1c64a86850cf60e5c1758f2d1a260fbc1ca833d05de02842978e39141e25dc4fc892712123b044af82c91da602721f7c39705d61c7429d83ef140e283c4e389f913aa36444d242eb867e0cc40594293941e25dc4af89c7124e0bac48440b3941e27e46be8b0f052500e64d9890513a1003600684f9007213e427e863f0a660cfc65d80b28a67289c341867b001a1d9227ec4ef09f914964a982bf137513f627e86830cf6149403c8a2709ea39ca27ec6830216282a157c8931ac2013a08cc3c1055e2e5a029c1cb1dad003627c84fd00a614cc2928c95023213bc00a863f0aee00343618de70c9d14ce343858309de13d400a863f0a6615e432e86fc8a6716c42d68573001b00340bec24f02f9149611884f889f73be46fe8a5c89f31a0c505427186de36ca0a8c15116da162405182710e7913562cf89fb19c1133e278859716da1a2c6ce82491b321222265c01f1a120d142a98b2702da13cc27680e4899302a473e44b7985a2292253c7210a51122e1d082ee88ff029c731447989a229721c1cecf173605ea1c0c51b00150afe19d80d7158226f214ec20913790a06277801484bb02a464f4153925e0ee44a2410b89de00f206cc553000b) (ReplayFast.packedGroup 6 0x335c13b86b308ea18dc3ab84470dde39d43a989af0d061efc59e8999114a2114276800b118a009c108859106720a7c4ed49af84ee1acc03c85190eaa11d431b87571246335c73a844709da1d4c377879f118a308445287f7108a26644a980791c9e14ec2c889db0a1e131a2c8c62f15a6270a13bc0790a32189c23a86370eae111c01387530b2207fc19c827703f601422c8c5190c4e11d449180790eaa18dc276879f118a1d5c66b84470dde16424d3c0790d06346c02845918b2222943fb89528b231d5c03c84ed0ea61bbc37889910b21254e48089bb12a603047054211918a0842491c7470a31223e28e8b6d1ece014231bc5190eaa1d4c4cd44758a3211d431b8f1b0a3118de23a882e8c6b18d431b888e8c6b248c31689f488eb1d543a98475133218d44ef499f84122f9a1f1c44307c518ce31989989337266448d863b13bd18ce31989da8a33282c28c89f91ede2d6c503454780f2153c4f14519941614644f789a50c6a07e228cca0b0c4e14641a3c0791416151c4d2834700ba257c22389091336283c1fd8971138e03044cec5410b3613bc4ea499b9d6e282a2a3c0790a8e2646028897f83fa397a28ccf6f0a3125ee028807892e71ea40d4805092e313b403c4519983a249a1edc1d71a220d0c53a851905e1038e1ed80e280430084028445788ae181a489c801100a244c1ab496f885a1a44259496b8d0e01e24b3c7bf17790d860ba814506c23532474c70b061e0c340f188e88f3f13bc03c41d183a21e7a3e8c0c1130626641dc87d092cb335c46282570b2123a61d688e890d71dac3c4479d8f3a27aa213c42714ca17d4134893e8d7b098452f426b8d4607b418e886b04d6343c45287f716161af24b0c0b5115604143c1818107f125664fc89c707f627544d284d5136d23a67618d5a91cf2d1c4fc86ad0d6e3c8c5a18abe91a7239c47441a191ce068215ac8d311ce0ad200bc8d311ce005a020c8e70081255646988e714ed117e47388d308bd25464738b4a84c3234c4738260929f239c6a9494d91ce234c5ed494b91a6239c531494991ce234c517494591a6239c62f493f91ce3b7225fc8d311ce12fa02fc8d300bd24e64698a8a8053239c01441c391a6239c0e142b391a60aca49ac8d311ce322a021c8e7008516a647388d30b51238e46988e711c524ce4698cac811b234c473808c836b234c47381b480c7234c031493191a6239c621492b91ce3232494c8d317dd1dd646987748edb234c3b6477191a61dc23b5c8d30ed5248646988e714351e6646988e70f311e5647388d30f291e3e46988e70f1d013646988e700991e4647387908f1b239c3c6476f91ce1dba3c4c8e70f1124564738bc89227234c4738acc9223239c528490f93de26dc4f48a2d0bf5129668d84a5117523860ba812a8d9b0c3c366830a86bb362c4ba4133976a2e2208ac35706ba04cc08a48dd8b6616d400448998c7e226233fc3370cfd0ea651f8253075112de25b853291a72374469875511c1104e31483e50556104a485c98313be246c2db8b02920b015402b889107cd23f61f780fb170123e64de81a90c1123be6b781c900a123ae00f875704b919ee1988d148c9319ec1eb451b8a361a0c303893b005e1924785451b927622e428d81a91329239e47588ef0eaa239a47bc6251bf60c3a47ac60903960142479c4190a3923a646e88bf143906861348df90341237e11c81ad16820d5a1a3c347177506862f881a091b335cc66d8bc0859f178c167878491af035c466cb7913790c461058310917b2cf45298d409177004c44a453f8182166a1f7c73707de1ce20adcb7d0d6226dc4c7890907f6257c4e38739018214fc4528b7f0fee2754650815a8f2f36b435a83bb1a651ac65a380fb1d550fbe1f78950856b18c445288a71616220c35882b50f2d22e649d868310aa181c7128666916f190c62a489f8646227a282c63f0a09227e37c8b08912713c40288253112a3664449407f86621b4403f489782ea13ca44ac6650cce134c24448938b162242356c6ad138d1d0e3a186e6854f0d9c4a383e7054e1882448c36710ef0f4c1e880088ee731a4004439d86862eea14fc773073a0a7c388487189da13c470d8050904b150c4124861841a1fe2425c33b0d2d20ce30581a9178d20b61a48696904b02544c047fd8e1a196c53480be8fd32a4c58147cd90ba20dc68c85fa8f7f1f343a387cd0eaa1efa3e8c5410b351f364f1874f1b1e280212ec3450aa6041c12e46b79da627e2339c95313ca1efc27144c78c7e181a1ebc6b70cc90f1638f869f199d0f062998b0d14bd0e9e02486911b0d0756065894082b703ec359415780f2153c53f87551cdd032e44b8936816713b400e85490eaa1d8c3a780cb1bee3a9c7bc801f02ae02cc1a280d70fb235cc3148b2a82af3a9c2a48df71566189c3aa8ef50e9e055c06b83d7141e27e47208a0082af38e41d389bd03a2094c0ea88bb098e1b52065c01d15661d543b1874f0196056c32282bf02ae283c339895e82af0afc55985490e9e032436286c30c32055c00440c9937a094c06488c08197032c0adc01d0eaa0d145598651136e005477a80e7134a1d542a4851f13de2b544ea40cb8eaa1d3c507801d15661d541a28763131e0afc322801f0eaa032c4af831d124d032e15f86450d661d5477a85490e9e2cd44588eab01ce)) (q (ReplayFast.packedGroup 6 0x55e3a380ec81ef03dc28e412796163372076ca0b1dce01e427689c50f3e274c02489f7039e283478e8a050d463a344d140cb8d461d42024c07901da301403c805101da282c79b80ed141601e427689c503363b9c07680cb00923b2c31e8a050c8224944c682b902ae049c4ff846f08e6250450581cf08da01e4506827712ce1d0c4ba875109ba19ac4b78dc482af01240768ecb141601e45b680510a263d9a093c0ed01960124765863d140a19044928941141611b403c86ef0d06306c0938663085a283434d81570a26300a0abc39b1b8626344ba83b51d3e3092076c049019618fc07681570249096605384308093032c024871700f213b412c8049019601e4505896b00a21444173827505d3072475142e7809201e42888051141625ac4e28259120e032c37a86f112ba0b9c3ac875d0caa26340e481fd19a60bcc0d7897506de08e465083af11190b9e12c855d009109d62ae87590ca909660248079046b154c23a40ff86823802024c0cb046a0bf44b5804900f223bc78d8654809308d403c8bf9046a147c65a82750a3e0bf411a80cb00f21bc4024838f04b217143cf89d301fe1bb41738a0d15ca166c4b383ad171e0142173c3d50b722a7207fc0ff00f1096611a82fd04ea3cdc03c8ee7141a399c2cd8c048093147c11a890705fa25d43cf89d30092257412c898d11b627842cf87c884b31d2c48c4049846a0bf428f8079009203fe2c789e0809301246fa8df302f20caa024c23505fa11b43cf80cb00f2171412c80ff06260c2c19580551b42012402881af05d20b9c0e6851d0e6205546f4432b865601e207fc07901fe05e4195c0e100a103fe06580790b8a0bf411a80fe84b333bc12c831284eb08d448382fd019601e405a80c112ba17146f9831301ff0c3c07f896b00f201440d782e7039a2db4376865484b301e4470805081ff08d4195898d075a249423682fd12d627b406580790dde35a41518049071e334c1ea80ab141a03fc5b686ed1cc6281447889fe81ff0e3c07f404992d635a403c833f05e602ac024804b01ff09d407f404980f201242cb8e6304b10cfe6ef86eb0ca90bf611a8a0a853f078c5b0425f8152097a136c0a9065e097e3e28050846b032c23680790dde18fc322864301da097c13680a9099613240f584050b8a35a4201830b00a235d41d68f1f046a16ba136c07909da01e438989e30ec60bf212fc0cb0c8a01e400f86ef0de200bc3ab87470eaa097466b89710e261e7c462826d115903b638c80cb81da032c12f829f0e3a2a9c19f834505fb01e427689c709de1bd44f1874f19ae2694484895f0d5a102c4c7429f8196151c076425f819603b403c86f50de239bc4f1874f0ec6335c12f8157062a0d1c4c7817b03c6014410484ef12be1ab4589425f803a03b211ac6c30cd1054e335892c819701e443880ca824b27643838936819703b4092875502a6032c38389d882a701e427680ed02a601445f381a90a221c6c1784211846a277c4cc87cb1202260c48d80370fd1054e03c84ef024a03b43aa86ef0e8e1c7466b8c2f0eae097c1088153005e0d14465826d9bb222943fb8e2a82a7097c38e83150eae01e43aa8747185e0d344ec87531dea335c03c80510dde1bc4383892f02a6243439d88f1057222ac49e878301460fcc28e836f08fd097e03c825b89da2642108c0790a2603b438e83150eae1d543a38c2f19ae13b402881250ea611b437786f104221cc41b78be703c606b433387bf1c6622943f587f704b600bc588425b8dea1bc412f81d31962054c3838984842301e42788cfe824b03b43a980790dea1bbc378896b0f3e0844438805109da143c5f38991040e06b43a3871d03c606a445c8cd70eae0c5430487bf07de1cb445588d107ce1e0c0e981250d65084603c826d0c1503b603c887101da01e45058cb9131a250437a895d1cc213bc2768be713a627140f18ca31dce2832076ca0b00f2014414f80ed00060bcc1c380ff009609d40d781fd04123cdc1a740ed853e084403c84ed138a13bc4e980511416073c37a86ef0de2165c1b981e303fa06b4104892504b625744ba84910a3a02a448380c106420bf43fa87f90ff61fdc400877f0f7620444f087590eba28144c6834f05722c0c1d7836f07e203b41ac856515f9124603c8511196e0bc41a884758aa227821b9c07909da13c43d4429f80f209b627684f112e5084603c84ed09e201446dc80790a2e13bc4e98051033613b42368a0b12d627b445f86f50dde1bc465b82f319a60bc44c6836f000625d418a8491095e21c472f899112ba078c0d68925075e2d8433387f50ff227fc400826d08e6238c1ac41cf842211d428c81cf0d1a281403c89a30c7624944bd837313ee189c276897e84ef263450289ff117e1bbc5068967167a1ef445188e310ea3b8a0e7c0790c4e11d428c827716da073c028427788ea1464313807904ee1cc46e1842d0c0d09de23a85190c4e11b413b8f91127509de03c8519042227fc398836f12ea09dc4a088bf08ea189c37a86ef0de2181c216839b131a13bc4e989e10e9213b43ac8a0d138a28144b383b50b3e13f43de88a30ac6244a13bc47512d61462108c4750a3225ac28c84750c6e1d5c03c844709da1d543a986ef1cea248c66b82770d6626bc34187bf167a22943fb82110a76393c4a9421180f2146431387551246) (ReplayFast.packedGroup 6 0x22944228523086e229c503812f0c7e278c4c78d47142a24241068926823f3a6c7b78a07134a01b44e389b70a7a04bc31f89e3131e3adc507870d075a3aec1fd88490462351c493814b0d5a24241068847114e047c291412f9d6e3a6c0978a0f00da097c00a895884bf13bc4d289f913c61d7c503862f1d363adc09783fb12be263c03689c7141e0bac1358447124d04be03689f91e46278c74d8eb7141e271c38689a5025e3aec141875f0a9e281c727886d1d26097c14082ea85073adc5078e9b025e3aec03689f9138e26944db801509aa052a097c9f913c63a6c03689c7134a3adc507828102960a0c29d853d0a82393c3af89b71212281c12f8533025e387a141c06d1d6e0a0450786ad00da27e479189e31d6e283c4e3870d134a148c4238a370506351c31386470d6e378c42b42839d6e278c0368283002a1d7c175428393c601b475b875f09de0baa08fc11f025101b67b789e31d6e13b435889b7140e269450788c3016615244848543050618fc27b8a7f0ec6298418a898f03623ac4493863b006e0ae41068d410ff2204c45387db104e008c553860112be0fec067806d0e1e36fc1db8a91086e17a4490846908361db2141c4ed0506140c4de428389da26dc75b8015029626944fc86b71cee02cc484854300f217bc493803705060b4c3b1898f065216f41508927140e263c15c89a50c5e230c45288a70fae2c2c441804503ce202c3738269093207143c642a18ec63adc276801513f239dc059885309050a6e19487b10fae03c40798b030116061448a42838166008a13fc5431042142a07ec909136e257c75b8a0f138e1c344c783fb01fa250c1cb831b01f60dc4359427b854230da13bc7bf08f909d63ef892084bb051420f40fd87b603f211bc08f012e21aa119c0391cfd07d63ba81f4842726644be89da83e72354463897883a3165c5b685891b86205c51541cf8b2e2db42c48249117501f6008807c82331aac08c414b829627520cbc405099505b6354892082af00bc3ad80510d1608241298d58829b0d2c34b414b8eaa272a07ec50303ae0e740a5802701fa35b2097c12f1125052e0eb864b068608cc11b829b04f609e4574821282171e6417281f281cb042c3ae80e4821703943ab89e081cb1a0c072810b0c7e131c13a876909de103a072c7590eaa13bc4e98a0501ca2832085ca0b0ece305c32481ab00a103b66dc860881cb25c44e2859f01ca27dc4d186a30c5e3a32072c0ed120e157c39980790dde1bc402884ed138a042c129814b1416250434180a31176371c60180e5119e10b40d881cb06de0e242a888a5124a2f1428e87eb010e0b6a0a5c0790dea09b405481d1107a25743e2898d03c60c54651410b941601e427686870216264445c410b80f21a1c4a089750dde18f43208a05124a30ec79b898c81db157c399807901ce282c4b5805109da028c65a8c0301da246410488710d9a100c320835281db01e402880a318061a0c4d186ef0de2371c6e488cf071206c40e5863d114a26344928a050fae3502072c68300f2388c601868f1b850386190852e813f110c13f4049847e08f422f404589a2242201cc15713c600e40ab809f12be012473780ed039e01e4377874f0a9e1d7c66b8aa709da194408588e68073027c0ab895f008a055c076804908da01e44bd84ed01ca00e468d8d9d0cc63b643338f91035a2b3c306842d0a2e144c025814b0d9a0cd41d2814d062633bc66880e0829b0cac36380e282970cc43e240e580f203b427684ef008a055c02481cf121227e44d28a01138e3c8c4ea854104fe100204fc0ed00f2055c02489f904ee0bdc0228909131e269418f80e50e9e13b41fd83e3138d011602480ed02ae097403c85531bee097c022833b069203943a7875f013d011603c80ed0aa601240ab825d1bee007c13b80450a2a381c081814d02da17540cb409f8dde1362022c04901da055c12e807909e2011404f846d0a2e0cfc0ab807901da073c024825d04be1a5c07284ef13aa1d3c66b8647003a1efc4d2840713f103960ab89e2808b0124076815704ba01e42a984f104ee1a5c3238df7003e097c2368e07020613b428e816d08aa0144277842d0bfe180c072814b008a012c0c889e2808b040c0b680451b3a327c3a785d90b9e1b3c26d8009050630220a5c16d074a052c1d584f304c60c24780433f8072199c68d8ed91e9909de07681571d35097e1a2825e84bb01e473780a904ee39bc03c833f140e1d7c3b0801f04b90cfe03c8e6f068a2c5434b427786fe01420abc0ed0ea61d544ef80ed0eaa055c13b8757024a260c01786b30e8e0ed466b427780f203b43aa8049039e1bbc378874719ae0cfc3518739114a2c2c2768276867f1d544ed432b9d5e0f9217ec79110f219e2173c66d11f5055e076815705ce1d4c4b8846d0f3e1d5417e80790d06300c3338b6d0492014217ec0ed118a335c02481cf0de20bf2173c36f12e2055c23680ed0f3e01e43aa88c519ae25ac37a86ef0de21cb4195864b05ce1d5c60d86630cce1c64216869b04721cdc6e1805111461acc40088df11620d5a173c0ed12e2055c3cf8755118a01240e787530eaa1efc66b86f105cd0cae076872d12e2055c236879f0eaa231466b87530092073c378827505fb1efc173cd2f114a2c2c13bc6f30dde3bb44dd42759db2199c49d89a719f1))) (q (q (ReplayFast.packedGroup 6 0x3ce03689b71212257c0708927064200144f185490a76003451689a5006e271c06086c101263adc50780bb13de1ac403c88c301f605343598ec105260fac164882b0f16169c3fd89290f661f040c580f281c3278c07080050a7601b42a4811f007a275208fc90912be271c0608eb7141e1d8c1fd859a81c3001402dc55513c5001602d80e1023e0014493411f9d6e283c4af800d00da26dc358807913de230c08f82d3024603ec74d898f13c61d7c5038949003a1ab209dc07913d222244874123823e08540708eb7141e257c387806d00f21acc091898f0d660b4c5e14123801a27bc0de83190582269431c8eb7141e1c3c03689b7145a0dc44428b0918e21f9c4f488111452309c6c08a0703c622da08fc05b12be01b475b8a0f1286047c4ea80fb1d8201b407d86b305923adc7098a07068a085400f80e7141e1c3c00689b7145a2694358807909ea271c29e837713c61d8c4c7831d0572065c0918811114a0fe409b865b01fb03f40c4412390721fdc285833d15d5047e4f1855f00b6250c75b806d1c26281c1a28215003e257c4d289b7141e1d8c059898f07f6271c18e82b90a7a36ec4b0859a81c3269403689b701c214f44e389e300b61d7c05940e192be0384493811f128629cc74d8122823f01b44db8eb7002a052c00689ef13f21774507870f145a2694358807911860b0408388190e7e1e1443489e30afa216c3af8c67140e06fc0db884d087a08da070c06d136e3adc00689ef13f2177402d8a0f12be1c3c51686b100f208540f680e1128604ec18c83b281c300341a2811f0e39016e4af800d00da26dc51689a500f227bc75b89090a863a6c4c783fb063e016c4fc80150bba18ac0a580e1059a056c01b81ed02c605a42de81b50afa141c427883b093211aa0b4cce3087a207c433879282b7003403689b7145a257c48489a50a86016c0ad89431d36249c539812281c3003403689b7145a26942a1815b1d6e00540a589ef13f218ac2ee831f141e1c3c35880791186041c40c873f0f0a024c3fa857d10b632c407081ef084d056e75b8a0f0e1e01b44db80950582041a091c06d136e3adc00a814b001a27bc4fc85dd131e283c4af870f0d6201e44618a070d6e120c45288a3114e22ac42f883916161e8466a88830f061af46d7405b92be242474d898f063e3adc1fd89a500da26dc2a18a0f0e1e003451686b100f227bc461860f00b6250c7098d11140e048c49385c1057205340a580bd12ee056c29f89c682b7139c4de836f071a0ea41f9869b189d02f62a18037063e16f438782c902b6065c0f2817b0b461c9c0c280bd02d222aa0f2c70f0b421aa426f856f117a17c45ba41978d5607a40e9417b92421e543cc894f103a31bc2f089290892022c13f415b8b3e32920a6c909134a249c01b8eb7141e257c006806d1c26281c4c7831f136e150c51686b100f227bc46180fb09ea1acc4e3815b1c8a0ddc3fe80bb0d5624a4490405b9d6e257c4848e9b07f6263c507870f00da1ac44db8079012a016c2af80fb0d663dbc1b88a0706361df42f48583030a255202dc06d12be0b4c74d8eb707f6278c507870f00b60e5a083ceb700da1ac44db8079001a27bc4fc85dd18a501b67b784ed13c61d8c03640fd8f1e1f0a036c14d020e01b40bd871301f905ee75b8a0f138e01b4484895f07f603044ce89a4829b278c2a789c7020e01b44848eb71a2201743b1894312be0fec5a987f7114a13bc6dd412f91820142083ceb709de01b427682ea80db278c75b806d01b239dc0a6864d0c4e003450780b309de239a036c10700da212c006811f9ede1942083ce9b00da0cec4258553001a3adc5078643057e007c3b289c70e1a03f42778197015213246848107164e222c6b4841f0baa13c41b6851d075a3c7c67f8d990b5d03f60068eb7141e1dec13b875b0d321ae4028823104a62bfa036ce9b00da132c4c7892712be27e40f68eb7141e1c3c00689ef128635ac10e89a480db01b475b8a0f12be1c3c493800d13de132c32189431cde32bc50384ef00a213c45a3898914023a6c4c782b91d2206e4129836f128e2e3c0ee85be80db307c34b8345062a20b40fc851f12be250c160800d13de32bc7378eb707f6263c507870f124e230c36b82b909b206e41be84ef02961ab45a38dbb19462efc01688a5114e07942f080c50fee2af4441876b0d36253c5c2400d9d6e283c03689c70e1a3a6c4c789e3025e18fc07e875f0a9e281c53f8315001a3a9c6a38447128605ec4af83fb124e0b040f182b919461fcc4ea8371046225da006c12f01fa18fc438812f13c603f43af8a0700da271c4d289090a823a6c4c7863f023e249c10688a70a9e29fc75b8a0f0e1a0fec1a68dbb000e0034342411f80da271c4d289090a8204bc4f180fd0a9e29fc74d875f140e18fc75b8a0f0e1a23d419c83db12be0fec75980c10fee166c45289d5000e00360068a0081fb04bc31f811f09f2097c484811f01f61acc7b78a07134a01b44e389b70a7a04bc31f8e9b131e257c07e8ca110c2249a12fc11f01f63dbc03c812f13c601b475b8ea70aaa37dc739411f823e3a6c4d2806d138e26dc29e812f0c7e278c4c78eb7141e1c343568dbb114a1fdc4228523086e188c54381e30d36097c4af815b1a0a3a9c4a1425f934a01b44e389b70a7a3adc507870d0d5a3a6c7b7811f1b76) (ReplayFast.packedGroup 6 0x105420b817901a623dc6fd83090cc60c443448e9882f302d439082dd19de36945bf81790d360da45228662852f1d4c14580b30ca10a2e06f802f016603ec27f88b90d061c6431f8cc5061e020c20b8411183509e61af8606816700140458d930e8e03ec66b8753029602cc06fc02f01bd02ce05989de83bf277c4c189d9126e0a2c4ee40238a0200140ef802f04f20afc011428b98ea246a13cc0050ea61efc0458501029626ec09481ff914a217c57341df805e18fc14580df09fe0e2a091c12306cd055e3a382930ea6022c2af807d09da325c4628721179e1cdc4528b0b042501f66c9815680431d4c77a82930e42157c3a98757011600bc03e802109da0aa2010c7310726370c1c887530f7e0a4c0458757005e229445188a7052e2c2c43a888309da07fc4ee86e1118a09e426e802101b22d5c64b8e11126e195c3838aa508da1064259402186720a4c0138d9303be325c0108e11126e1c5c38388f3154901f63a987bf05261c8404587570abe00bc27682a9114a228c14b8b0b10ea277403e8d9316ae2b2c1d682a080fb022c27688c50e5a1d4c59b87bf052600bc06c855316ae325c70889370cb22b2c3838aa504720f4c20c836b0a3a225c03e42a98abe1efc149872102521efc14988c51a5e364c7a742a1914e220c3df86e3055a2294585885f0526009c4ee8233052e364c19c8b571c2217dc0d88f4100a10a5e452885f0ef10a4e66b8a0c850711cc237886a850306c4464414d973e199c33283e709a62242066c6a1056102461be82de81130df40488089019901ce039814c84ff0cbc0018edb1ba909de69c8d3684d726f41298d9883a316640e84177971e3be40bb814509e5052e0a589d284d31a8c37f8701058a0b1c2f4894b0c21097e4de820904a62ed4448425d8ba21dda07fc08701fd096632088708463011c2a88258845b12ac47f422387922dea10ecaef137907e6661879883df357416582f883db0a941548cc706ce097418941e58dce1b8c13484990edd073e33386651d5e134c6c641bf80d225720dbc731039e01420c9c0791cd5062e0028a0a8313075c5448003016d05ee4fb808b13b5029e54480a7111d05a6237857d0acd058e33f89bc82b7094c5c7858b1175053e53484fa829b01bc17d413b8c7e0e0a098c60d010e3522091c89706d5047e3f18568820f14dc25640f38d96175c07188cc81c315ac4de407180e204c408940bb9442142a059c9db0127266475f8d911375022e3aa800480db18fc10640458afa108c270846f093d00f62148c3e801b228c40288a5107215fc28481310ad1001675b806d0d6226dc03c800d13de283c46189a5145a001417b803d02960114073833b0176022c493801f0c723dbc50389e30aaa1d8c059898f138e1ab4386853d06ee024c0dd80e10afa15fc3b7878901e622944518839108a1f342858bfd126503ce3938297124103863868507106a29bc42087e30e4e0a5c630856900ea00a205dc943001a27bc0458caf1ede00344f789a5124e18e400f8005008a0cec03689b71d6e00f40a58a2d00f2283c4618a0713c6155405d82bf138e14f40498c410bf610740dd85e3046e20242858323106a263c42081931e863182049c85b0126218a05dc045001a278c00286511a8d022e00280451d6e00f40a589a500da26dc00689ef141e364c4fc85dd0c563dbc35b89e307ba02cc4e3404580da26dc75b8005001a28b44d286b100f227bc50788c31212009c2a180451286326467880950a1620d441d883f10ce292c3c18d931cee27e40838c670bba18ac21c82c5058e06c40df82d705aa25dc04581e314be17f43098a07087a1ad43b0876d1296263c3f28185077a0aec1f8408b86720c2c1168997075a0ab41f9898e80b707ec79e4045934a01b44db89090a8600f40a58005001a28b403c89ef11860cc402d8e131b26281c4f18ab9124e00dc05d81b10ec6263c02283290b7a1f5442e88370f9a2f8c20e850b0bc6253c045876a817700140068eb700da269401e8331136e24242a18a2d00f22ba41788d39010e053c5c887d90a160eb441a8a6f137a36ec4e3405b800a0cc40368d0100b63adc01e814b141e269403689b71212150c4fc800500f200344f7862b066228b42ee87cd1086353c4e388a31cee1ac44f18549154e29cc11186b71b05016e4d2806d136e24242a189f9000a01e400689ef0c560cc451685dd0f9a1f546b881b100b5024e420878118c20cf4285405b9c26047c4f1403d800a269475b806d0d6226dc03c800d13de283c00a80fb0d66016c4a182c3007a249c65786390126243c43287f101760afc4848327163102ee4e3870d0275024e00689ef134a3adc036803d124e18e402d8caf01f61acc4a182c3002a26dc51686b1141e024c4c78ebb06460dc44428c710fda200c4088a4b06ae309c5e98239140e19ac1eb40938ec601b400a8eb7001a001401e805b01f61acc5078c99057e271c3868d5480b701b401e84f500da0054002805b0da2265202dceb7141e271c386801f13c60014198806d002a384c07d800d0aaa1d8c75d85af132a08241858f5508250016002805b001a27bc4d280e1124e18e4002853b1d6e283c4af806d136e28b403c8909064200dc4f18549138e2ab406080bb08761b040498e1301e6052c6308843108e20dc3bf82ff0afa06d408fc7630089)) (q (ReplayFast.packedGroup 6 0x3bd401780690056049431f851b0e8e19cc5b78ca68057022c002801d0d661d1c015402f8aa6007435982bf067626ec53f8747024a3bec66b402b99ae1c3c148401d800a007473a402383562ffa010c275048500760ca802100d2001404580df062e008c00e89da80470084034802304560014005814b003a00ac70b808b07721d4c70288a301be0b043df802f13ba08cc735402f805e24dc33580230016052c015801d0456008403483b90ea638144558783114620144528b0b1dea1ccc46287bf1c2e0d5401c857b0e620dbc1f986dd016500ae0198004803b01d431f801d010a00ac010805109da2f9c1038833085a143c38e807d070a0ffc696407d80ea18fc00e8085005613b45f38833085a008413d84f100a203b403e8e130116008c048874712ae0ff40914091854e370c3b2407d89de007203ace1300e901c616082b28073159c01c807080eb001401187bf01160214015875703bd011e5d98afa80570074322825a803b00143a380050eae022c4c180050ea600840348cd70e1e008c3df822b07721ce445280050ea600bc04589df10be00ac01180210ef2007409d402b804201a466b870f004600ac00287530f7e00bc04580fb029601e41158757008e124c47e88c5114a228c04887f71306044c2be857f1376277445a89371c1603142fc82c106f617ac4354047800a1d5c0458983000a0084034870f00461d4c3df808b04560ee40ff87388047022c0028047137a01f43ab802f0ea6008c07d814b004201a405080750af61cc41b7874719ae1c844c183b9156e3bd44558783022626b41f982b91235044e66b814b0e4201a44c18ab711561e0c45287f70fd60ee44dd871500f224dc4a98571163a0c5c4b2834b03c606c41f986451b2d024607d814b00f200840348355130601c449b40758e8e037c050802301f6052c03c802100d20d5466b8b7d00e21d5c4c140718e420b0418b8ab7005a129c58988a511461f3c0d287eb100a15a42b3807502be10243b887b700e2024408940df805e24da050c02301f61d1c462407d8eae1d1c522802100fa197c4a3407d808e26f43ab87470ea6008c07d80210142016403e40a1808e008c05082510eae1d1c3a980fb004226f403eccd70296037c034807d086e3afc4dd80b10772260a06fc14b19ae1c84034870f12c9028601180fb0b7e105c334407d897a187a023c02301f613fc019c02f0039008e0108023008e1a6c27684ef029601445c78ef9028a042401980050eae1d1c5128cd716fa30bc68d872107de11b460888a28067008c0288ef909de2e3c0a284f302d604e40bb854f0eaa176c3b18033153612ac2508d1a80673be45c781450065011e097802380a22fcc03e836509de13c444b8047112a05d401080230b7e07743a68747014101f61d6802109de052c042805104a609bc276813902ae22ec68d8d671c7a366425184a10d3637f400482231c5e05bc2c58cd716fa01f43a98721118a1b543a084c7114a1fdc276802112a615c406c81e301bd055e028826f148a0012050c0a10d3104e612984b109490216017800480fb153c2ed40238c0a3302010c02309de0082019c6b902b50086330802300a200143a9808b0296335c3908023010a008461784ed00fa055c09c825308f200cc5c54139800a1d4c04587bf0271055e19c84470d9904e63a98cd71a5e22945858c97123e02ce4ee89db13761794776407d8c7e21c2010c023000a1d5c01787530116008403e87bf1b261d4c0ef4021810a008c00281d10ea6022c0a58cd70e4204e42768339192e231436680b310963bd445286271616055c002875319ae008c3df802105ce384209cc085004600140e88757005e1d4c04580df0f7e077a06fcf3d1062226c0f040b3919e3272042c0050eae1d4c045814b19ae1c8401181e3041206b40fd8c2f09da325c04280b301be233c0e788a3114e19ac522880511062e3c1378309060604242b6846d0cd21a6c0bd88e91c961e7206fc0b3000a1d4c66b87210f7e34bc4c38ae11dfe0e6445383c111062aaa059c0050ea618d43ce89e70c622472042c08b0046001427685c3035a06a410480130ea602146e386cf08aa1cb43488891057a123426d408580460f1c0288253039d00ce04286d48047001407d814b0116037c7c089ab00461d1c4ed809319ad008e01980fb0e8e008c66b403381f6037c145803309fe0664045875301f6052c75f80b3075a0f540bc8cd7137602c471f8e3081671d4c059808b005e03ec3a38cd7118a325c0f6820f06160cec71f8138841f02cc1078251171907b60a589bb0e423afc5bf8737016a22941868313108a0cec0f18f4902720f044ed419981f6037c27f80330ea602cc34d8085041e05e4189830b06761d1c0418eaf1b4905e604580fb075a0f5466b88c504ae1bda042c3d103d900ce14580df00661d1c66b808b01f613fc01787530166052c39985c313b2021419d89371356246c4cc8cf1120102160bc830c806703ec06f80850116052c1d683d307aa00cc66b86c31d7e187c21b89bb0163053c67040858516037c14b80b3003e03ec27f808b0eae00bc3a9814b0e8e1c6438b8cd7118a170c3908179061e0c3430d861d075a0f4c54c84c118520b74058819919c2228c4028085144a2ea40254085808e0e4c15e84db08da105c2b380850af605520bccebf0106) (ReplayFast.packedGroup 6 0x1c3c02684ed00ba078c02f8b3d114a229c45587f70f060bec1fc80eb1332266c036802a80bf277c34d8b3f133600aa02ec08b002a00047098069003a1acc38780e713360842026c9db0b6e071a019c08b090e022c02689d90cc2335c01989bb0e1a00743598983076a1c8c000801512360ca445a82b90b8e01742f48a910cb624843ca80611022220409b805f129e2d44270899880c300cc045866119ae0074359872313060ed44dd870d00ba1cec4628015123601344ec86d71c0a000407387eb0fee2214715893709de01fa02ec015009a022c2e3898312360074359866119ae0ae44ec803313760ed4000832901ce229445587d70fd61fdc3c188851c560fcc49b836f03d62ba40d8821903c6299c38286cd00f501363308cd7011600cc4dd870d003a1acc4c183b50e46000400a891b065222d42f7804d13b6384c4ef8bcf1c0a0ae431888a5114e22ac58588830f06173437383f9026e099424c818505fa179403082b4809b022c2438a7f0a7618fc3308cd7011600cc4dd870d003a1acc4c183b5002a246c00086d70eca146c4cc8299041a229a019c01d0116260c00080151236039c0198999009a2a0431f8395000a1d4c4ef820d0fda21442b9404d8116005448d80010066266401b866119ae260c194801d0d66276c70986330e16277c5e7802f167a22f449b88a503621f5c0f8867b121500ce00e86b30116260c3308cd7076a1c8c000801512360ca445a89d90066276c385862d0f2e384c4ef8bcf05722cf445288a711562c2c4418783109a173437383f9026e253c25c81850f2900ce04589d9003a1acc4c1866119ae0ed4000801512360ca40198f35126e04941b881bd100e0ae424340338116260c3308cd7002a000470989df133600cc03484ed0057246c4ec801d0d660ed44cc860f0e4622d403c89ab144213d401540338116384c4ef800101ce27643308cd7002a246c4c184ed00f2288463b89dd09ea26f427b8d011abe35a45da8c6514ce1eb42df402b817a052a00ac08b1306000401580e7042a00cc4b8866119ae01342768065135600143a989df003a1acc39189d9116a276c00a8bcf0bba1c2c0a58b3d114a229c455885f10722c2c3d088830f06163452f82d104c10136019802b0002039c045801d0686049427689ab0ae6293c3f78781072a02ea019c4930057384c330802b003a022c019814b09de03e2019c02b19ae022c4ef89db137600040a0899880571984002808b1376335c386801d0d66260c1da800101ce1d4c4ef802b00160a640a588a50fee38ac19c805d0a76350c2cd402b84021d4c04589bb19ae191400080e7004e00ac03487d100e900ae32283390e2100060458983003a1acc0028001005626ec01986450e8e335c1da804d114a338403ac4cf02950136002808b1202000401980d9009a28844ec802b13761d1c4c18ebf135601e4322834b116a20e43fb88450a0e142c09e84cf19ae1c3400e86b3076a19140a588c50162166c5fe8437016a2a0c311806903c615bc6b5893301310136045802b13760014480800100661d1c66b870d003a1acc4c183b50e46036475f89ab00f21d4c77a88b50bde1b2444c800b13ba0a6479a89370296231445288a3001a0dc47de87eb0bd6200440283570bda05a411e81c28067022c01589bb000a240400089990ea63bd44c1801d0d66276c3a3862f0886335c39183b5179e381456388a513ba2c2c109864b088e3782015c001000a1d4c0458901130600743598e9709da124c4ed801500f21d1c4ec81f319ae17745e7870b167a22943d082c91e6a089c0344001800a1d1c0458001126e00ac03c891b000a1d4c77a8901130600743598cd7052200bc387870d0a4a276a000c08b005626ac03c80050ea63bd44c1891b0572240445a801d0d660d140008999003e198466b8723076a00cc2a68b25156629fc03489d914420b2418e81970e1e23c44ee84f5029600e442f88390fee1e840dd8cb11b7e30e42f081e3016a2ed408181051852021c0c081710a1a0fe429c84f70afa203c30c85bf11c6200459c40399022229409b83f915221c9c07e4033803a1acc04589830cc2335c1da80050ea62404000899b068a00ac48d8ef513763afc01985050c7e002c65d814b0b3602c405a843712061a9c6d440338e4626641bb870d076a0b4c4d58079057222d44ec8a2111e22774019814b00ea20d441d883f14de1ffc1678a4b1106196c59e85e9037601343c7869b12421f843dc8e65048a000c53587010bc2045401c808c80eb052c38682b90a0e142c2bd813d010e01d459e869b1ebe1cb41774075914a229c42f88830376010c01cc4e1186100ce3868ce10b3e2294006885f107221140dd803d0a161e345fe8d34800300143a3808b005624040028001133200540a589db12361d4c77a8983003a1acc66b870b0d462cf404988a503e22aca000c08b005626ac00a814b003a1acc39480050ea63bd448d89db0c6224041a2807913060ae445a89d90e8e177466b8d510e160ed43518b3d11e21e5c11388a5114622a44dd88c516161e84402874301962d14474844503ce018416884990cee02d44718931125600040c1879a80570014045890111d6022c48d80050ea63bd44c1801d0d6624dc01589db07b200be3858c270d463a7a015c01d0d66022c4c1893706e2240448d80050ea6)))) (q (q (q (ReplayFast.packedGroup 6 0x93430e830f038a35cc12d41c5862a01fc03a807d0a021f3c0328113010a00dc60782d310521ed43ee8bf11aee087c3c6819d0389093647c8620842f01d477f807f0c760ae421b803b02f6140403c860d0c0e06c430e830f062a2bc4102c3f310221f5c3f58d7716aa01946b981d483873bfc03e807f057201e45b580250c1a06c40ec81d506e202442e44183937a093477282051812035c02941698b6a14b42ed4159827a010a029c09d00a6021205cc04904d201240c181bf02b2075416081570172289c07e807d00f60a4c38f80f904ca26d403c80490f9e19ac2f7818b03ba1d6408f8eff12ce001c338866f03a622943f585eb15ba070a0acc0b902b2012433580c3031504c621584b2818707743bb40b982b209944da8079037e012403d87cf0cd6062c5d7807d1de6084c77f8749052603e407e8007114a20e405c81d50eee15ec5b5859303b204c450c40b9800e22ac3c18725114617e445287f70fd619bc33882c101e605ac34088191a462b7400c82370ede0b843b587c102d2085c06180b9172905665d7812f0e56177c13289b500f206fc024807b0f9e01f41d7815903aa055c1b88ef304263bfc2f7818b0ce219bc13a87490526259c00381d3114a1fac2f58379038733640e142758e9203e20acc0490306012413a81bf0e5601f41d7812f0bbe099403c804900f619ac77f818b0ce219bc3a4829301f2001c45288a311561fdc2f5878302b231f4622817a82b306fc395807d075e04bc3e7807f04020ae46df858710f604dc1fc89510f121f043b580b902b10996024826504eb1d640c54265975e01f413281bf009201ec3358eff03161d242c7829301f203f400388a50fd61fdc13a8271085a3a84132866b175e062c024858f00f61d241498eff01f203f400388a50fd606fc03e87f704ea09c421688ab0f06228c40088a712ce01d40ea815702d61a0403d866b00921d24149871f0b1e19c400e805109da1cc40cd806d06de370c060859f07ea0fcc14380df0dbe2514015843f098909c628e80870d0e183439881d502ae09c213ac58f0a8a1544036806519422d4c395877703a909a63ae818a84cb01240c1c18b0eb2084a045c2ef05e6075c04540e3865e32ec0c140318c822d7c5db8203142a181c365840d09d6038c018831284b710bc01289a084af26f4476853516f1091610189f284870dbc1b88e4303a90086147802084771e5411b411f86de047a11bc6710cde1e2208fc7310315015608f883480470154011818084570e3c6948a8d1ef60bbc179832d1ad1036604a85ef01b20c9458c85f30a15089e14e8d72844b07540df8157058237ba111c38f0e79086618a83f281c3038c36580e0842701ec77f866d00bd084634386070822009404187311a760c32107c6cd01060c3a106c795129d081e2f286af14d908060df831d00fd07fe4268b0d0a6500fe3178268802f00fc00b41f7802626f20d4c0fb0351032e31880ca83e713dc072400f8abe003a0f8c55f09e504ae2af812a8023157c00841ed8abe13fa0f5c55f0911052e2af848e823b04740a541218242052a0f3c577029507962d8814a83c316b40a541df8b56052a0eec58502950746242814a838f12040a541bb932a052a0d9c4f50295033e009844f019d005e24d801680171c9400541a987d6340a0cbc3c3032d03b600980ec834f1c341e741a181f62e02022c66f0089066638685a4832b0aac1954019803208da0c1c32f11b106061e5890482f31c84393401b803625320bbc3411e1105d63908b7e82e3006c49f416f87420e1a0b5c70f1ad505a600d81a082bf1c242e940a3814601420adc5790295000600086be82af0004766413b80023b2a09cc001122d04be000835c824f0004469412580023052091c001105d04560008cb48227000461e410780023372082c00116b1040e0008b4c81fb000473340fb8002392207cc0011d3903ce0008e6081df00041f440eb8002395a072c0011ca9037e0008e8881b3000472d40bb800238ea059c0011a2d02860008556813300046c4409380020892048c001178902360008b30811700041a8408580020d4a03fc001124901f6000898c80f700044ff40758002268a036c001138901a6000855a80cb000448340618002194a02fc00113d901760008654809b0374560404980022782019c00112ba326c4c6402f8002049a015c001117e25d44ff8111021a0a0a000cbf300010076277814a802b0294245400b8cb2012432b400585921ca45c18357034e1dc4471823b0f31000600287470066002c19880690116384c00e86b30002039c01589bb1c561fdc45287fb0f76030438a896d19ae1c8c44e84e31c0a231438c84ef01de3864571400b811600ac4dd8e1313be005448d8983003a1acc49b866119ae1c3401789e3052230ec4ed8079024a039400588c48057013400a802b0116384c4ef898312360074359893713b600bc0ca404d8066005400080e700560d3417b808b126e246c4c18e1313be0ae419488b5003a1acc307804d19ae1c8c1da8c271022203c40987d70fd6200444188851cf600144ec863f070226644cd83a3029600dc6a089dd0f7e043458181b303ca2fb40fb404d8066005400080e700560d3408380f301c21d12015c195003a1acc019833100d20b24045896d002a246c4c18e1313be0ae400083290e46) (ReplayFast.packedGroup 6 0x341c03a401b831601243a4866b009202e477982130316014c00d80751dfe015c03f863b00da0394012859300621d74398807d057201640dd801308a6019e30682930a7a3bfc03d871f06ee259c0cd8dd315de06ac0ea8b690da6291c1b682851dca04240f380b509661374373888110fa221c4228a6f199231740d3812680b339b448186030376082457789b1035d00c60248ef303160a4c4b3805301ca19ac05c82130036015c03f806d00ea01ec77f866f0ce200c430684190eba0a4c2cf871f1dfe18ec29e850100f21f3c03e82b9025205d43a188a5001a20e43eb8845046e142c27d8b7300de118c3b585ed0f42068c0cf821a80af28543208e6d0c0d00c60d8829300da167c4b3807b0e3e14f428080791dfe1f3c31d875d00fa0ae409481750e86229400688390fae21143c68d4109f61e9c23184590442142c1918f18804b3bcc149896700a60394036866b009202e4109818b00ea14f42808079004a183430381b10c4e190403f82931dfe1d7403e803103ba1cc47508dc3017500c615c81290e8622943eb88451a8213ec032846304fe088419181d4804b14046bc401b831601243a4866b01723bcc109805900920bdc77f818b00a6019c018805700da140403d829301ca259c012801b14ae08241ef806903da07740ad8731028a3532034c20907be295c0f681dd02b61cc41b18dc3035e139462d401b85261c7c03a8eff00fe18ec29e850100f219bc335807700d21d740dd843b025205d403e859f114a003415c88390fae1d0c2e5846308b215ec285877700de075400d8323044101de03a853d0a0201e433580770c1a06c4395829300fe3bfc3ae807d0c522cf445e80bb114a0194422832f0376239463040778e560a4c03f85011dfe19ac3ae807d0c520ae459e83b511561e0c20881c301061cc4186836f0431015628080790afe043402a8506804b039477f805905ee019c018850100f203b43048607004a1d743148211017500962088025085e1ddc73840698376053c094403180621904122406780da01d429e84b500ae140403c807b02f602cc2f2869d143e110c317886f146e2d243dd88a70b3a1d241498d4f00520774073875d0e6201a403e8067167a176c39584e51b8500a634e85e50c5e110c5a48a1f10de1eec2938165146e229c38f8d9500ee1d7401485e900f9014e2808ef30426062c05c804900f619ac029808901b628542d989bd0396183474781c51af5036e03f807b009202e477982130316014c04480590a023bfc337866b00ea03840fb80f10832036c0ea80e3016a035c0328037040e025408986c081c716cc46684110409036e3a4829312ce140403c807b0eba1ddc06d807d0e56233407142078652087a06dc0d70a021d24149896700f201ec3ae877700fa1cac07182071a720c1c39880031bbe10ac0d780da840f180c12b40f180ea01fc280866b0c1a181c0d88061119a02d406b8065006e044c0788a4d03a903c6193809501e21ebc54b8af105b507de5b581f71ece26f20fbc5931af503860fb807f1de601d4109804900a616cc05c807b03160224280866b040a038410e84d3099a081c30d820b016a035c18280db00ca044c6bf803703aa0c9c04a80f10f5e20dc10b823b08321b0211dc9930eba18a210bc50100f215ec284420b8b6614e4187854b0eba18a412e8084840f23b44de420580c2181c747842f038b12a43a48e288113140477f843708a2112c0bd874900ea18bc1498089075a2b1a044ceff00ea05ec317829315da21bc41380eb096a19ac044807f00c2081c03281131a7e303a044ceff00ea18bc1498aed146e229c43787b310d22a5c38f851f00f20bdc3e7816300ca044c1578333065a01f40ea85e900760ef43ca8799046e1eac04440539de6084c05c866b038a014c102820b082a10ca105c61d0a6a0c4a102c25708ad018e105821680a7071477980490172062c3a4829312ce084c77f807b0cd601d4102807f0eba01f4029806100c60194103c0d711f20c4a031c04901723bcc0c5874901d605ec77f82b90c76071414989670a3e140403c807b0cde19c43e78543065200dc12183bb077a081c44088a50dce1e1c26f80630b5216f43b742078a861ec45858bf1040e08ea121c0370a8618ec5638ce5088210f4452802f19d20a6a071c29306aa0ed40714053809202e47798213031607143a4875d11ae26f41048aef06161b4c1528052840b1d241498a1502c603ac102821f8eba01f210bcc8f0619081603a8a1502f618bc28083eb040a229459e872b137a060c057800901ba34da102c3eb00ca14043f58b0b1166078c09b81d5040a1cac18980dd03060022102c24318b1071677980490172062c3a4829312ce140403c807b1dfe19bc10983ad10ee0f34523872b00fa071403a821d02f6339445287eb1616038c31788b302c6090c0f18065026e31640ea413783ae0cb474140e3852605ec67288ab0f0601d477f803b088203ac3e7807f0572018405d80e300ca0ca41fc8137030a0ad20e2ceff0cde19c433584370e920f3403e88770e560eb4149850100f23bfc03a803b02f62edc227807f057218ec0e280dd01ae0c2418280db001201946bf82a3065207540d78371036208120e2c501075a0f3443b872b0e923bfc149843700ea00ec0bd8bb7089e070c03f863b00fa0ae42f782170832)) (q (ReplayFast.packedGroup 6 0x14043e7807d05263bfc0ea806d003a0144390859f00621cac1618371076a308461d88a5114601fc3f5880103f6037c1ab8111047206bc0d881cb0276017c5df8b5505c624cc19287a5013500c6028801d00da00040ea8eff00ea01f4016858f018222944558b0b0f06016c0558551015201fc048863b0572029c0bd80610d46110c0188a1f0196185c05a807b0cd6078c13c8312814f01444388209014e047c6e383f30c060eb407b40ab80da01d4016800102ca02ac0bd405b803a01b477f80750276017c02d80c502f6110c0ff40c580be048c00e805101822294422859f1dfe01d4438820900ba0cdc5c38a8307a602d4630852b086e116c47b8aa500f503062cf87210252233c4b3405b80a2004c036801d0b3e1c8477f8075022a36440bd887104120174107822900b606bc00d807b024a259c11c86591e662bda055c1151b220072053c5ff014d02a6028833703f6072c1858dc704c6337c05385ff045d028e08e8a88811b034c209402d8e921d64016407194de1a6c0d0402d9bb200040ea807d011a03f4149814b01f206fc05180710e560dc439182c11dfe00b400e805119c2328c2cf88a303c630ec400807f06ae072c6e8402d83aa1cac1b8872305823bfc3e7813b0246017c0b0801d00a23384651859f177e066c45288a7005a02bc2f087eb0fee220c06281f51a162e8a038cdd9037e01f42a880010296163c0388c030d06370c00e842d19c22a1413840718b1e075416087cf01ce140409d805f0462398c1b7801d0e4233842cf8bbf114a22ac01685e10fd61e0c062807105be04d41fa40a3858213b477f807b000e22943fb82fb114e220c585871f12ce074c0f188a3003608cc03a806d1796287c0bd80a317ce189c3208afb00fd028e77f8007114e220c45287f710be1c7c03a812300be02cc06681ef0171023607e808d00c901ae6cc81ea8043008452d404f835a073a013c3f307ea008e0c281568023091c515818103e1000603e80010022008c1c7872f0d0e1cb4513872b05260ed4024875909da009c26480a90aa214746068f90804f01b477f807500ca045400e859b028202d40bd8df302a5008e000873d00ca004403e807500463bfc013858f0e92398c6018293015613b417982ef00da06c4196807f00ba35043e9887114de0074299817a804f1cf434384f101461cc47318cff015604e2011c67d036d0046008858f00910046000804900221324111873d04da23bc276827d0e56017c092875900ea048c00f8022802301f4000804900ca3ba40088687024a017c1c7872b073e01d4013812309da008e3a4806d1dfe006c03d807d052603944b383b5167a08cc47888a500fe217c585832d0bee05f40d8815c802305bc092805f0e920a4c4b38eff003601ec09184ed01ca004439583b5167a08cc47888a5018201fa008c05f0e920a4c4b3807b0e3e3bfc035801100fe290c478887f075a21d47a28d2880231d2419681511dde0724177804f1e2e008c008801c82df1d2414989671dfe006c721807f00ea18ec57d88810fae35040d8816f1b95054e02e88708183217c5978eee800301f4000868700be3ba477f80490b1e1d2414980fd018202a42a888ef09da147400e807f157201b420c8ce105722294455885f0f060fcc1b7873102a63592060c06500921d2407e808d837e01d43a4829309da01b404680c10b36007200ac3b50b3500060cc8687062a000405a801509921cf413e81751aae0c3a0bac199062a05d200ac315033201f40328329033d00060cc8315000200540cfc07f02eb13b402888ef03f61b3200ac07d03320c5410a8329003e019426480a90e7a005413e8b6d02ea08d428e41758a1e1d2464f4001800237620a8c39f1ead0006149805f00fa066418a851f0e1a00742cf80010a76012408a858f11de132405482230e7a147403f8d690e56000c6068c21095e1d6445386671dfe220c03d89671485000628f81750b360eb41da872b071e088c1b48d2905de0bb467781431ad205446f98e630001066601988ef030f080403e417d800237940bd416d8bba1a94536416584b2014404282090d99055e0c3893480570efc44e856f114a17843fb88af105607a405c400b8e5601ec00d8659047e195c3e7800b08e200ac1ba8c33024d013e6ed804e829f071c333414b831601243ae8156828b359c4de410d9a3606ea078c6ab02d90096361802481c7198c0e3804a81c32ed40fe89bc81b705f400440b9818e031409340b389be1aa45948198815f177435189688133047413781ba811312ac056407788a2125a029c0af037500c62cf8443096d00960e88662803719ac02480b91de6084c0c5801b136a01ec77f802502f61d24149896709da01b400e8031025100963a4875d00fa163c14989671dfe13b4307829300da0394012807f013219043278056804b01d4398863b05720144343801d10e2004c0ea859f0e8630ec26e872b1b8e370c62d8a570295006e335804901723bcc0c5807b1dfe014c036801b01661d243ae807d05261c7c0bd869d0bca140403c82f7004a01dc39580c303aa01d429e8a1f088618bc1bb8029967621a401d8bf50052169c41b83bb058a0b1c642841b024d01de0bd869d016601b459e8031914a2c2c50f8074804b0124779818b00f63bfc029806d00361d24149817b0d3a167c09488a5108a) (ReplayFast.packedGroup 6 0x754011872119c2167c05888a5001a10ec42f8839108a2ad4285803d17fa00fe3b5804080470774011803f03ca0784260802f00120e4c08e8c6880a714f41c7807719c2229442f88390a0e142c2bd80870e62014c1794077871e07740118e6303ca078408e877280d3152c747842b0cc63b644b18d1b01a2237426b853880cf138424e86e880c7077c011405b871e097a02cc32d03ae09da028c05b0eed011e36286c300c6002446b808501ba2b6a022c38f04563b6c731403f8d8a1b0c01f81e50011008e0ee803f0982008a01fc6c50d860024090815b038e19746e240358e461a52018c5a718421a52017ca2501c5008e01181c71b860264025402984d626f40c186d51acd008e52e81ba80431a0c00d810d038e370a003c07b000e0a4a00dc1dd0e61002e197827f06220c342c9869109ca3cbc23b8130800f00840038eff0bbe1a7c01180290df203ec075807d003601d43958031076a01fc31d8afb10fe21f4400887514de195c32c8435047a09040d985a308e6002a014c0230042001c77f869f000201f403a872b167a229445188a70fd62c2c441802f0c5e18ec0bd807f006200a2017c72b00362bec03f8029006205ec083802f03c60b0c0b1813703a900c63208bb7006a0aac12240298e5601e4097802f02f600a40d881d703aa052c58f402f832606ca014c64100ee3b5448140238042001c77f869f0bbe0004072807d003601d439589b500da2cf429e88a706ee220c0118ea900fd008e03a806d01ca1a7c03e872b167a22945858a1f02f600044da853d076a34840118a15086e02c40dd40238c821a7c03e872b167a22943fb8001136a01e409781bf008e28ec5088c7d00ca12bc0c440078042177c000807902463bfc03e801b00ea0a4c39589b50062040c02f83b512ce31dc450807f10b6218c53788730f02001c0d08435199e058c0898af90ac206ca010c0010052006c03d807505263bfc4b380210366008c017862f0c7605ec758807e805f075403d82930e3e259c4da8eff003601f43e78079005e1be437d80fb01d626f4758803b0336082403f83ad01222bec440887f110e1fac43a878315ba333432b8659050608e451e815e805f075403d82930e3e259c77f8075003601f43e78045005e220443f887d161629bc39c8179075a00ec0bd803f032500ee4de8035041200ec5bc402f92ce3bfc03a807b0036304c37086e3056e2bec03f8eb1005e0c940b18064805f05ec03a8eff09be26d403d871f12ce01e402888a5114620e4585802f03262c8c0d1843d08b2118400c850a80a326d403a87cf00f21ce40bc83ad07da24d401a8db50afe025c0bd8113052a142458d803e808b07544da82930e3e01f43e78079029603f40df80070582229445188a7115629bc0c981d30fd61fdc2fc88830f06011456e8ccd17462bec661878c8047000401186271d89008e1c782930e3e01f401186f901f603ac72189bd00fe082457d809d1b4621fa011c38f05261c7c03a807d0002008c721807f15f6220443e87d714de1ce41d683690b763dec03286bb19a5008e4da829300ea01f43e7807901fa001c45288a714de20e43d88883008a1b843718afb09be01fc5fd8113006601940458023010e03d4232850a80430a4c4b38001136a3bfc03a807b003601f4014835500f2048c081805f024a31dc450807f10ba21fc15b805103aa2094032802102c603ea010c8a110ba21fc42d887314de1c7c63682c50041014603d8eff00be0a4c38f89670036048c0008079136a040c450885b10e6296c11c83c510c61e04537807d18ee01fc01480511a520eb400386f701f615840b181130a0d014e33581b117c500463988b6b0b2a0042028c1b3005100ee18580d7010900a6000807901ca014401d807d003601ec03a829300da3bfc4da871f0d3e14f41bb80470052364427e817b114a211427d8437142a01fc31d87508053000477f807500a200a4313863b00a601fa023c2930d3e1c7c0ea807d0f9e052c07e81bf0e720b0445288a3114e22ac5e588390fd61fdc42285f911061e0c09f8ccd17ee1a0425f80b9092a0a24372402985263bfc03a806d000226d429e807b0e3e0ddc00d803b03aa039403c80290296026a014c2931dfe01d40368001136a14f403d871f06ee1a7c01d81d500fa039403c82f7008e05ec2f28b21088600a2023c1dd000226d477f806d00ea01f402880e5008e06ec39880131a4203b40348dc308a601fc02c82b900cd026e149869f0e3e01f407e81bf0e720b0445288a3114e2f2c3fb85f911061a045d180b8808f06ec0ee8a890e5a04741b48f1f03c2295c0ad403b80a20394000838f00fa01d4149806d1dfe259c01d86270c5e18ec300817b00fe05dc7218c7d01162a240a18c7a807701d44da853d00f6011c0bd809f0886026c770803a808f01d44da807b0e3e14f41bb801b0f9e01e402381290b3e1d444528a6f001a13a403f8845008a24d40bb80bf00c9011e03d871f00360e3c061809b0d263c5c5468d21075a011c03f409b8146030a02dcb6b042e07645d24051800200c2010caf7000e1a7c25d8167004100c609180e500f201f402f801b00f601d4149812500da3bfc4da81050e3e2b5c4b380b30a7a2a94077886310ba26042d3813d0f0221fc49c402d8762312a00ec6750849000602487490eb213b4072802d0002))) (q (q (ReplayFast.packedGroup 6 0x532007c6a30cd62d3c0d9885b0e422a52001c00500be00044da810302463bfc149807500fa001c03c860f00221cac00181d505860dc400c81b3003e0854007853b022603840b180f9037e052c4de819b03fa00ac3f38b1d036206bc1248b6b0e620dc4161803516d202b4016823904e60d5c0258803100206443fb88a30bb614c4561402d8cce105c0f5401f8e5607541b882c30176227c03f401980221cac03e800303aa0dc41618293006a183c002805f000226d408181231dfe01d43e7800700f219ac3458a2518e62dac03f81b3001e14ec08980e10322058c04480f9037e052c2ed8c6f0b3a23742f185e116260a1401581f50fce023c112400f83aa00640b18065012a0c946404003802200140038001036600b429d8113003e004c00183a1073e164c017800f044e0f82017c5b30d8611ec2728baa802706cc3988b6b0b2626f40098d9d049201aa00fc1b30d1628945b583a11db602940c881551cd2007c02e80cf020205cc0958080805b0044002805f000226d408181231dfe01d403e8007005e00b44de82091ae60194018836f07422e44174805d00fe23b415c8207006e10dc40a83f2806326f43988b6b0b2a0734261402d83661cac1498035000226d403e87cf00f203e409781bf07c200c43988ea106de0e841cf802d00fe061c15c887b007201c4406402d806a0854016803301c2003e01e86c511ba00240c780d5137a003c0bf403d8cca08b45f586250c2a063c0b4402d8c1e00e434d81d30342229445588390fee1e843c1850b0bc61784016807303e900e6332823917d60d5c3128803100210dc411880f1146119c1f986db0e7100c62bd8b6b0a0e314441a85e30bc229bc3f18739152217a40bc869b024e21640888aa8805f001c00281b3002200044da80790d1628943448b6b074200c44de802f041201745da86230c420224298852d026606342ed40318cd61cac14980350c1e017c08181231dfe01d403e87cf01f204bc0df802f00ba01fc0c382b90352065c05e80390d361fdc14f8620805f26f40fe81c9176a06bc1798d130112197c127814902d2024a008c0070c1e001402f8001136a040c0918eff052601d403e807900c600540ea801701f206fc0a580190a76044c2a1802f002201fc4de82b9037a094c0dc836f029900460318721028a1a6c4de873904a600440fe88a5035e0dbc0d88c70805f0b0403187211dfe19ac5128191005e01fc15c8bd3032e217c01c402f8d162dac07080890bb616d40a34017805e005c0238144805f21dc3618451043900660ea82930e421f3c07c81bf02960b0400c8c6d0a521c0c3d187a118a219d42d185a10fe21e04452857f01b224d42f4803880330b0439085e30bc200645378a2900562a442f481790d0220240378126803317842f18835101a1f9c285803d199a0062015c72114de28a454885e902f207e40b54015871e016c06489bd04a6251a002c05f000226d408181231dfe0a4c03a807d0f9e001c03c80e500da14f400283ad01fa0ef41da83bb0e562eb45b5804503aa00540bd86a30bba379474288690e6a217441b881900473cc453240158a7a048c01187210b3e0ddc3ca8017005604a434d8663189a005437e402b914a003442f8839007a010200bca25148a2e3c1b48367022e046c32f82510012113430f801581262e1c02e4005800226d403a806d0a7a017c0818eff05261f3c03c800502f61a8c26a8de51b3e21a433b8675106e141c0ac850a800b00044da807500da14f4072805f0206048c77f829300fa1f3c003807900a600d43958377002e338400a859f0162229402a843b10be20e4285803d00de00140ea8ab5007d0016395806d136a14f400a807919c2229441c850b00de021c283857b00be00f4455878310be02c421d80b500561cc41b780051be607b403f888b05720862002cce11146200439587cf025e06fc5df80c7000900ae169866b0e5a17d45f185e3036206d40b882f5062a099a00bc00100f2001c03a82931dfe26d4091810300be039403680530e5600ac0ea80bb02c200bc01886750cee000403c8075052626d4072806d00a61cac03e81d506e20b0c01a853d0f9e320400b809700863142018c00100f201d414989b501ca01b4029872b03aa0b0c01a8c6d005e005e000807900ea0a4c4da80e500da014c00b402f80fa0c5419280f315062e1c0468064802f1cac03e81d506e20b0c03a806d0a7a03941498c831902019404b801704060cdc541808d0615005e2f085e30e5607541b8853d006a0ddc3e781bf02960c6c018855910b620d440f876b0a0e005c020402b83ba000403c80751dfe26d4091810300be01b4029872b006a01f4015836f0e5a000c1d0839f004a071c0a7802f1db208e434d8009167a0794451815b100204241ad402b83ba000403c80751dfe26d4091810300be01b402980350036398c335812d00ee0174015899f037500ae395807f023201f415c853d06ee04bc0df8187035231b42f185e1005602e42d3882b01e21fd43fc881b1a4e220c033858080ef01dc77781c9037501de10a853d006a0ddc395807d025e06fc63685e30062216c4068be3036201dc05b803304cd00c62f085e30e5600d45378a29006217a43cc80b905ca256c1804077842a04b416981b102e2070405b84e10f8e01945ba87fd01e1014e29e87cf00a6) (ReplayFast.packedGroup 5 0x20e44da868300f2300c6e1800d083201a40898adf00c9003634188c90c0e01840e589bc80170e3c00c40099dfe05ec35180750c5e1a0c4da87cf00f214f46c884430042006c01a8de10e560dbc1bb8b3b00c20ed459e85a7042a2b2445288a317ea21145858801021e179c293861706ae2444146810a800b001c001868300023bfc149807d00f200140058de10e5619041da807f057200240ea80bb05860dc41918807036223240f9825a80133784320807f006a1a0c5808e8f00263b6433186c30012199c11c869b0e560ed41b7839f1a3a09540df804d062a0fcc407880d100229bc1ab86fb0e71002e1498001002a0034747800a801b1a0c68d89bc8017008434188c91666306c42a8d990016164c27b81ea80171a0c4648b3310aa36640ea807d00fe0ae40d8800100f2047c0dc89bd037e3c7c01d4005800e000c341829300fa000400283ad01fa0ed4395802103da2eb45b58c030eee370c0058e8f0856198c04186c30626015c30d81db1275002e59983a6800b26d403a806d0a7a03943418eff052601e400280351bc2189c32080bb00fe0ae40068ce10162166c45288a7115602d441c87d71046220c3c1800b0a42142c2bd808718060dbc1fb83f301d20c540508064801701fc15c8683083211646e9898b16a21b9c2108b6b0d361b640328f5100160802006c72b03ba009400d8ea106de0e841cf81c7029e095406d823903ca34740ad81bf1b360d845bc40058a7a1a0c010872119c2167c058859b114a229c455800d086e10ec41c88830f0601440ea80050a4215ec2be811f001e2854551807e801f075467088ab0f06229442287f70fd6166c2cf87210f9e06fc0a582c10a5234140638ccd034a12fa002c6830832117422c88c91666215403f866505723e6a001c001136a3bfc149807500fa1f3c00380790246040c02f800500060eb407e83bd076a0eec3958bad16d606cc022872103aa005c075817b0d46003c335801d0226035c189804f137900763518721003a02bc39f85a10afe083200ec5dd058a0b1c4a58aa110d2217441b8022801f17745578c6f088210f416282c7024d000e002805f000226d408181231dfe0a4c03a807d0f9e01e400180eb02f6003c0ea81b30bba1a8c3908739114a229c455885f10722c2c3d088830f0629942ba82c705b206f4130850c801f017c001817b0bba3bfc14986a301d6001400089b50206048c03a807d0f9e001c03c800f006a1cac39c88a51156217c5858783169e299400e8575109a05b433b81b1033a078c21e87a1025e0b446b98e830ee2019418a878d06ea009a007c0eb000201e41c7800f00331ddc5b580118496)) (q (ReplayFast.packedGroup 3 0x1243a480490eb2000403c800700fa0a4c77f89b500061a0c00280eb02f61a8c004806d001600d46f0872b00c20ed459e88a511461fac400800d03aa0b0c1b88ad106ae019411c81630cce06fc74782811639003600280eb1dfe0a4c0bd86a300fa002c3958b3d114620044528839076a000c00080071bc2018401a800900da1a0c4da807903ae232420c8e8f0cc606540068c030af62dac283850d01fe044a006c6830cce08e4395836f073e0d5c12a812f0cfe0162005c001000e01f41498003000a03ac004806d1dfe05ec351868300421c8400581d5001e00344528739075a00a407e400f8d062dac3978010801b) (ReplayFast.packedGroup 0 0x18b1352))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h48 h60 h62 h100 h105 h122 h123 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,(R Z4160 u62 62),Z931,Z931⟩,(R u128 Z1623 128),Z2580⟩,⟨⟨(R u65 Z405 65),Z3828,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),Z1886,Z2783⟩,⟨⟨Z575,(R Z4024 u48 48),Z575,Z575⟩,Z1348,Z2117,(R u57 Z2927 57)⟩,⟨⟨Z739,Z4093,Z739,Z739⟩,(R Z1506 u62 62),(R (R Z2353 u48 48) u62 62),Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3653,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z977,Z1701,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z453,Z3881,Z453,Z453⟩,(R u71 Z1148 71),(R u70 Z1935 70),Z2810⟩,⟨⟨Z622,Z4043,Z622,Z622⟩,Z1383,Z2179,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z802 1),(R Z4109 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1526,Z2396,Z3403⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3716,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1022,Z1752,Z2677⟩,⟨⟨Z484,(R Z3934 u60 60),Z484,Z484⟩,(R u57 Z1220 57),(R u7 Z1977 7),Z2843⟩,⟨⟨(R u70 Z661 70),(R Z4060 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,Z2232,Z3237⟩,⟨⟨Z866,Z4127,Z866,Z866⟩,Z1549,Z2427,Z3470⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3780,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1069 6),Z1804,Z2736⟩,⟨⟨Z522,(R Z3975 u62 62),Z522,Z522⟩,Z1293,Z2023,(R Z2880 u64 64)⟩,⟨⟨(R u7 Z701 7),Z4076,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,Z2278,(R u128 Z3308 128)⟩,⟨⟨Z897,(R (R Z4144 u48 48) u60 60),Z897,Z897⟩,Z1582,(R u57 Z2496 57),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z4164,Z939,Z939⟩,(R u1 Z1659 1),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z424,Z3833,Z424,Z424⟩,(R u7 Z1118 7),(R Z1900 u69 69),Z2787⟩,⟨⟨Z580,(R Z4030 u62 62),Z580,Z580⟩,Z1365,(R Z2140 u41 41),(R u57 Z2956 57)⟩,⟨⟨(R Z761 u48 48),Z4097,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1511,Z2361,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3660,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z992,Z1710,Z2648⟩,⟨⟨Z463,Z3885,Z463,Z463⟩,(R u71 Z1155 71),(R u70 Z1944 70),Z2814⟩,⟨⟨(R Z631 u69 69),Z4047,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1392,Z2195,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z821 65),Z4113,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,(R Z2404 u48 48),Z3417⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3722,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1037,Z1772,Z2686⟩,⟨⟨Z495,Z3939,Z495,Z495⟩,(R u57 Z1229 57),(R u71 Z1991 71),Z2847⟩,⟨⟨(R u70 Z670 70),Z4064,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1420,Z2255,(R u128 Z3293 128)⟩,⟨⟨Z873,Z4131,Z873,Z873⟩,Z1562,Z2433,Z3491⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3786,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1076 6),Z1823,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z528,(R Z4000 u48 48),Z528,Z528⟩,Z1309,(R Z2062 u100 100),(R Z2885 u64 64)⟩,⟨⟨Z709,Z4081,Z709,Z709⟩,(R (R Z1477 u89 89) u125 125),(R Z2299 u41 41),Z3317⟩,⟨⟨Z903,Z4148,Z903,Z903⟩,Z1586,(R u57 Z2503 57),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,Z949,(R u105 (R u65 Z1675 65) 105),Z2615⟩,⟨⟨Z433,Z3840,Z433,Z433⟩,(R u7 Z1126 7),Z1905,Z2796⟩,⟨⟨Z599,Z4034,Z599,Z599⟩,(R Z1373 u123 123),(R u105 Z2147 105),(R u57 Z3013 57)⟩,⟨⟨Z778,Z4101,Z778,Z778⟩,Z1516,Z2368,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1000,(R Z1742 u100 100),Z2654⟩,⟨⟨Z471,(R Z3916 u100 100),Z471,Z471⟩,Z1172,(R u70 Z1951 70),Z2819⟩,⟨⟨(R u6 Z638 6),(R Z4051 u100 100),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1405,(R u105 Z2207 105),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z845,Z4118,Z845,Z845⟩,Z1536,Z2412,Z3434⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3743,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1045,Z1789,(R Z2696 u100 100)⟩,⟨⟨Z504,Z3960,Z504,Z504⟩,(R u57 Z1235 57),(R u71 Z1999 71),Z2854⟩,⟨⟨(R u70 Z677 70),Z4068,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1426,Z2262,(R u128 Z3297 128)⟩,⟨⟨Z880,Z4136,Z880,Z880⟩,Z1571,(R u128 Z2473 128),Z3505⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3792,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1089 70),Z1866,Z2757⟩,⟨⟨Z551,(R Z4012 u62 62),Z551,Z551⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2098 105) 121),(R u57 Z2915 57)⟩,⟨⟨(R u71 Z721 71),Z4085,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,(R u105 Z2309 105),Z3321⟩,⟨⟨Z916,Z4152,Z916,Z916⟩,Z1608,Z2548,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3620,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z973,Z1693,Z2626⟩,⟨⟨Z442,Z3866,Z442,Z442⟩,(R u71 Z1139 71),(R u6 Z1921 6),Z2805⟩,⟨⟨Z610,Z4038,Z610,Z610⟩,Z1377,Z2158,(R u128 Z3096 128)⟩,⟨⟨Z790,(R (R Z4105 u48 48) u100 100),Z790,Z790⟩,Z1520,Z2374,Z3385⟩⟩,⟨⟨⟨Z162,Z3710,Z162,Z162⟩,Z1004,Z1747,Z2663⟩,⟨⟨Z477,Z3928,Z477,Z477⟩,Z1181,(R u7 Z1965 7),Z2835⟩,⟨⟨(R u6 Z648 6),Z4056,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1410,(R Z2221 u123 123),(R Z3233 u64 64)⟩,⟨⟨Z856,Z4122,Z856,Z856⟩,Z1541,Z2421,Z3446⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3763,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1054 u69 69),Z1800,Z2722⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,Z1277,(R u71 Z2004 71),Z2863⟩,⟨⟨(R u7 Z691 7),Z4072,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1451,(R Z2271 u100 100),(R u128 Z3304 128)⟩,⟨⟨Z889,(R Z4140 u48 48),Z889,Z889⟩,Z1576,(R u128 Z2481 128),Z3512⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3816,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u70 Z1097 70),Z1880,(R Z2778 u62 62)⟩,⟨⟨Z557,Z4019,Z557,Z557⟩,Z1344,(R u121 (R u105 Z2106 105) 121),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z729 71),Z4089,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R Z2326 u125 125),Z3328⟩,⟨⟨Z925,(R Z4156 u62 62),Z925,Z925⟩,(R Z1612 u64 64),Z2564,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4161,Z933,Z933⟩,(R u128 Z1626 128),Z2583⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3829,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1105,Z1890,Z2784⟩,⟨⟨Z577,Z4027,Z577,Z577⟩,Z1353,Z2136,(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨Z742,(R Z4094 u48 48),Z742,Z742⟩,Z1508,Z2357,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3654,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z981,Z1704,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z457,Z3882,Z457,Z457⟩,(R u71 Z1150 71),(R u70 Z1938 70),Z2811⟩,⟨⟨Z625,Z4044,Z625,Z625⟩,Z1386,(R Z2191 u41 41),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z806 1),(R (R Z4110 u60 60) u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1528,Z2398,Z3410⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3718,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1025 u5 5),Z1754,Z2678⟩,⟨⟨Z486,(R Z3935 u62 62),Z486,Z486⟩,(R u57 Z1223 57),(R u7 Z1978 7),Z2844⟩,⟨⟨(R u70 Z664 70),(R Z4061 u62 62),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,Z2238,(R u128 Z3247 128)⟩,⟨⟨Z868,Z4128,Z868,Z868⟩,Z1552,Z2429,Z3472⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3782,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1071 6),Z1806,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z524,(R Z3976 u62 62),Z524,Z524⟩,Z1294,(R Z2033 u48 48),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z703 7),Z4077,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,Z2285,(R u128 Z3309 128)⟩,⟨⟨Z898,(R (R Z4145 u48 48) u62 62),Z898,Z898⟩,Z1583,(R u57 Z2497 57),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,(R (R Z4165 u60 60) u62 62),Z942,Z942⟩,(R Z1661 u41 41),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z425,Z3835,Z425,Z425⟩,(R u7 Z1120 7),(R Z1901 u69 69),Z2788⟩,⟨⟨Z586,Z4031,Z586,Z586⟩,(R (R Z1370 u89 89) u123 123),(R Z2141 u41 41),(R u57 Z3010 57)⟩,⟨⟨(R Z763 u48 48),Z4098,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1512,Z2363,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z993,Z1725,Z2650⟩,⟨⟨Z466,Z3886,Z466,Z466⟩,(R u71 Z1156 71),(R u70 Z1947 70),Z2815⟩,⟨⟨(R Z632 u69 69),Z4048,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1402,(R Z2196 u41 41),(R u128 Z3198 128)⟩,⟨⟨(R u65 Z824 65),(R Z4115 u48 48),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,Z2409,Z3425⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3724,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1039,Z1783,Z2688⟩,⟨⟨Z496,Z3950,Z496,Z496⟩,(R u57 Z1231 57),(R u71 Z1993 71),Z2849⟩,⟨⟨(R u70 Z673 70),(R Z4065 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,Z2256,(R u128 Z3294 128)⟩,⟨⟨Z875,(R Z4132 u48 48),Z875,Z875⟩,Z1563,Z2434,Z3498⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3787,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1077 6),Z1825,Z2753⟩,⟨⟨Z534,(R Z4009 u60 60),Z534,Z534⟩,Z1312,(R Z2063 u100 100),(R u128 Z2890 128)⟩,⟨⟨(R u71 Z714 71),(R Z4082 u48 48),(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1479 u89 89) u125 125),(R Z2301 u41 41),Z3318⟩,⟨⟨Z905,Z4149,Z905,Z905⟩,Z1587,(R u57 Z2505 57),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3617,(R u65 Z33 65),(R u65 Z33 65)⟩,Z950,(R u65 Z1679 65),Z2616⟩,⟨⟨Z434,Z3841,Z434,Z434⟩,(R u7 Z1127 7),(R u6 Z1909 6),Z2797⟩,⟨⟨(R Z601 u5 5),Z4035,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2148 105),(R u57 Z3014 57)⟩,⟨⟨Z784,(R Z4102 u100 100),Z784,Z784⟩,Z1517,Z2369,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1001,(R Z1743 u100 100),Z2657⟩,⟨⟨Z472,Z3920,Z472,Z472⟩,Z1174,Z1952,Z2823⟩,⟨⟨(R u6 Z641 6),Z4052,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1406,(R u105 Z2209 105),Z3211⟩,⟨⟨Z847,Z4119,Z847,Z847⟩,Z1537,Z2413,Z3437⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3749,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1048,(R Z1794 u100 100),(R Z2698 u100 100)⟩,⟨⟨Z506,(R Z3963 u48 48),Z506,Z506⟩,Z1269,(R u71 Z2000 71),Z2856⟩,⟨⟨(R u70 Z679 70),(R Z4069 u48 48),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1427,Z2265,(R u128 Z3301 128)⟩,⟨⟨Z882,(R Z4137 u60 60),Z882,Z882⟩,Z1572,Z2474,Z3508⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3801,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1091 70),Z1869,Z2760⟩,⟨⟨Z552,Z4015,Z552,Z552⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2100 105) 121),(R u57 Z2916 57)⟩,⟨⟨(R u71 Z723 71),Z4086,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1483,(R u105 Z2313 105),Z3323⟩,⟨⟨Z919,Z4153,Z919,Z919⟩,(R Z1609 u64 64),Z2560,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3623,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z974,Z1695,Z2627⟩,⟨⟨Z443,Z3868,Z443,Z443⟩,(R u71 Z1142 71),(R u6 Z1923 6),Z2806⟩,⟨⟨Z612,(R Z4040 u48 48),Z612,Z612⟩,Z1378,Z2161,(R u128 Z3097 128)⟩,⟨⟨Z792,(R Z4106 u100 100),Z792,Z792⟩,Z1522,Z2377,Z3386⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3712,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1006,Z1748,Z2666⟩,⟨⟨Z478,Z3930,Z478,Z478⟩,Z1186,(R u7 Z1967 7),Z2836⟩,⟨⟨(R u6 Z650 6),Z4057,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1411,Z2223,(R Z3234 u64 64)⟩,⟨⟨Z858,(R Z4124 u48 48),Z858,Z858⟩,Z1543,Z2422,Z3465⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3775,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1057,Z1801,Z2726⟩,⟨⟨Z516,Z3972,Z516,Z516⟩,Z1290,Z2005,Z2869⟩,⟨⟨(R u7 Z694 7),Z4073,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1452,(R Z2273 u100 100),(R u128 Z3305 128)⟩,⟨⟨Z892,(R Z4141 u48 48),Z892,Z892⟩,Z1578,Z2483,Z3514⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3823,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),Z1881,Z2780⟩,⟨⟨Z559,(R Z4020 u100 100),Z559,Z559⟩,Z1345,(R u121 (R u105 Z2107 105) 121),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z730 71),(R Z4090 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,Z2329,Z3331⟩,⟨⟨Z926,Z4157,Z926,Z926⟩,(R Z1613 u64 64),Z2565,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z4162 u60 60),Z935,Z935⟩,(R u128 Z1629 128),Z2586⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3830,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1110,Z1892,Z2785⟩,⟨⟨Z578,Z4028,Z578,Z578⟩,Z1354,Z2137,(R u57 Z2954 57)⟩,⟨⟨Z745,Z4095,Z745,Z745⟩,Z1509,Z2358,Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z986,Z1705,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,(R u71 Z1152 71),(R u70 Z1940 70),Z2812⟩,⟨⟨(R Z627 u69 69),(R Z4045 u60 60),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1387,(R Z2193 u41 41),(R u57 Z3122 57)⟩,⟨⟨(R u1 Z808 1),(R (R Z4111 u62 62) u100 100),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1529,Z2399,Z3412⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3719,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1027 u5 5),Z1760,Z2682⟩,⟨⟨Z490,(R Z3936 u62 62),Z490,Z490⟩,(R u57 Z1225 57),Z1979,Z2845⟩,⟨⟨(R u70 Z667 70),Z4062,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,Z2250,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z870,(R Z4129 u60 60),Z870,Z870⟩,Z1553,Z2431,Z3488⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3783,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1073 6),Z1812,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z526,Z3978,Z526,Z526⟩,Z1295,Z2039,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z704 7),(R Z4078 u100 100),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,Z2291,(R u128 Z3314 128)⟩,⟨⟨Z900,(R Z4146 u48 48),Z900,Z900⟩,Z1584,(R u57 Z2499 57),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,(R Z4166 u60 60),Z945,Z945⟩,(R u65 Z1670 65),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z428,Z3837,Z428,Z428⟩,(R u7 Z1122 7),(R Z1903 u69 69),Z2790⟩,⟨⟨Z590,Z4032,Z590,Z590⟩,(R (R Z1371 u89 89) u123 123),(R Z2142 u41 41),(R u57 Z3011 57)⟩,⟨⟨Z769,(R Z4099 u60 60),Z769,Z769⟩,Z1513,Z2365,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3671,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z998,Z1736,Z2651⟩,⟨⟨Z468,Z3910,Z468,Z468⟩,Z1163,(R u70 Z1949 70),Z2817⟩,⟨⟨Z633,Z4049,Z633,Z633⟩,Z1403,(R u105 Z2198 105),(R u128 Z3199 128)⟩,⟨⟨(R u65 Z830 65),Z4116,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2410,Z3427⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3733,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1041,Z1784,Z2691⟩,⟨⟨Z500,Z3954,Z500,Z500⟩,(R u57 Z1232 57),(R u71 Z1994 71),Z2850⟩,⟨⟨(R u70 Z674 70),Z4066,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1422,Z2259,(R u128 Z3295 128)⟩,⟨⟨Z876,Z4134,Z876,Z876⟩,Z1565,(R u128 Z2467 128),Z3500⟩⟩,⟨⟨⟨Z368,Z3789,Z368,Z368⟩,Z1079,Z1852,Z2754⟩,⟨⟨Z545,(R Z4010 u60 60),Z545,Z545⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2093 105) 121),(R u128 Z2896 128)⟩,⟨⟨(R u71 Z717 71),Z4083,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1480 u89 89) u125 125),(R Z2302 u41 41),Z3319⟩,⟨⟨Z907,(R Z4150 u60 60),Z907,Z907⟩,Z1589,(R u57 Z2506 57),Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3618,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z951,(R u105 (R u65 Z1681 65) 105),Z2618⟩,⟨⟨Z437,Z3854,Z437,Z437⟩,(R u7 Z1129 7),(R u6 Z1918 6),Z2802⟩,⟨⟨(R Z602 u5 5),(R Z4036 u100 100),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R u105 Z2150 105),(R u57 Z3015 57)⟩,⟨⟨Z786,(R Z4103 u100 100),Z786,Z786⟩,Z1518,Z2371,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1002,Z1744,Z2659⟩,⟨⟨Z474,(R Z3923 u48 48),Z474,Z474⟩,Z1176,Z1958,Z2824⟩,⟨⟨(R u6 Z644 6),Z4053,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1408,(R u105 Z2211 105),Z3227⟩,⟨⟨Z849,(R Z4120 u60 60),Z849,Z849⟩,Z1538,Z2415,Z3439⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3756,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1051 u69 69),(R Z1795 u100 100),(R Z2699 u100 100)⟩,⟨⟨Z507,(R Z3964 u48 48),Z507,Z507⟩,Z1271,(R u71 Z2002 71),Z2857⟩,⟨⟨Z682,Z4070,Z682,Z682⟩,Z1428,Z2268,(R u128 Z3302 128)⟩,⟨⟨Z884,(R Z4138 u62 62),Z884,Z884⟩,Z1573,(R u128 Z2477 128),Z3509⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3803,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),(R Z1875 u5 5),Z2765⟩,⟨⟨Z553,Z4016,Z553,Z553⟩,(R Z1321 u122 122),(R u121 (R u105 Z2102 105) 121),(R u57 Z2918 57)⟩,⟨⟨(R u71 Z726 71),(R Z4087 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1484,(R u105 Z2315 105),Z3325⟩,⟨⟨Z921,Z4154,Z921,Z921⟩,(R Z1610 u64 64),Z2562,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3645,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z975,Z1696,Z2630⟩,⟨⟨Z450,Z3875,Z450,Z450⟩,(R u71 Z1144 71),(R u6 Z1925 6),Z2807⟩,⟨⟨Z616,Z4041,Z616,Z616⟩,Z1380,(R Z2169 u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),(R Z4107 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2382,Z3388⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3713,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1013,Z1749,Z2674⟩,⟨⟨Z480,Z3932,Z480,Z480⟩,Z1212,(R u7 Z1968 7),Z2839⟩,⟨⟨(R u6 Z651 6),Z4058,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1413,Z2225,(R Z3235 u64 64)⟩,⟨⟨Z860,Z4125,Z860,Z860⟩,Z1544,Z2424,Z3467⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3776,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1063 6),Z1802,Z2729⟩,⟨⟨Z519,(R Z3973 u60 60),Z519,Z519⟩,Z1291,Z2011,Z2872⟩,⟨⟨(R u7 Z695 7),(R Z4074 u60 60),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1454,(R Z2274 u100 100),(R u128 Z3306 128)⟩,⟨⟨Z894,(R Z4142 u48 48),Z894,Z894⟩,Z1579,(R u57 Z2490 57),Z3515⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3826,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),Z1883,Z2781⟩,⟨⟨Z568,Z4021,Z568,Z568⟩,Z1346,(R u121 (R u105 Z2109 105) 121),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z732 71),Z4091,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1493,Z2334,Z3333⟩,⟨⟨Z928,Z4158,Z928,Z928⟩,(R u128 Z1617 128),Z2567,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3598,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,(R Z4163 u62 62),Z937,Z937⟩,Z1634,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z421,Z3832,Z421,Z421⟩,(R u7 Z1116 7),Z1895,Z2786⟩,⟨⟨Z579,(R Z4029 u60 60),Z579,Z579⟩,Z1356,(R Z2138 u41 41),(R u57 Z2955 57)⟩,⟨⟨Z751,Z4096,Z751,Z751⟩,Z1510,Z2359,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3658,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z987,Z1707,Z2647⟩,⟨⟨Z460,Z3884,Z460,Z460⟩,(R u71 Z1153 71),(R u70 Z1941 70),Z2813⟩,⟨⟨(R Z628 u69 69),(R Z4046 u62 62),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,(R Z2194 u41 41),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z811 1),(R Z4112 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1530,Z2401,Z3415⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3721,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1035,Z1763,Z2684⟩,⟨⟨Z493,Z3938,Z493,Z493⟩,(R u57 Z1226 57),(R u71 Z1988 71),Z2846⟩,⟨⟨(R u70 Z668 70),Z4063,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1419,Z2252,(R u128 Z3291 128)⟩,⟨⟨Z872,(R Z4130 u62 62),Z872,Z872⟩,Z1561,Z2432,Z3489⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3784,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1074 6),Z1820,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z527,(R Z3999 u48 48),Z527,Z527⟩,Z1306,(R Z2060 u100 100),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z706 7),Z4079,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2297 u41 41),(R u128 Z3315 128)⟩,⟨⟨Z902,Z4147,Z902,Z902⟩,Z1585,(R u57 Z2502 57),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,(R Z4167 u62 62),Z947,Z947⟩,(R u65 Z1673 65),Z2594⟩,⟨⟨Z431,Z3839,Z431,Z431⟩,(R u7 Z1124 7),(R Z1904 u69 69),Z2791⟩,⟨⟨Z596,Z4033,Z596,Z596⟩,(R (R Z1372 u89 89) u123 123),(R u105 Z2145 105),(R u57 Z3012 57)⟩,⟨⟨Z772,(R Z4100 u62 62),Z772,Z772⟩,Z1514,Z2367,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3684,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z999,(R Z1741 u100 100),Z2653⟩,⟨⟨Z469,Z3914,Z469,Z469⟩,Z1170,(R u70 Z1950 70),Z2818⟩,⟨⟨(R u6 Z635 6),Z4050,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,(R u105 Z2200 105),(R u128 Z3200 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4117,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1535,Z2411,Z3433⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3735,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1043,Z1786,(R Z2694 u100 100)⟩,⟨⟨Z503,(R Z3956 u100 100),Z503,Z503⟩,(R u57 Z1234 57),(R u71 Z1997 71),Z2853⟩,⟨⟨(R u70 Z676 70),Z4067,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1423,Z2261,(R u128 Z3296 128)⟩,⟨⟨Z878,Z4135,Z878,Z878⟩,Z1566,(R u128 Z2471 128),Z3501⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3791,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1086 70),Z1860,Z2756⟩,⟨⟨Z550,(R Z4011 u62 62),Z550,Z550⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2096 105) 121),(R u57 Z2914 57)⟩,⟨⟨(R u71 Z720 71),Z4084,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,(R u105 Z2307 105),Z3320⟩,⟨⟨Z913,(R Z4151 u62 62),Z913,Z913⟩,Z1595,Z2541,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3619,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z952,(R u105 (R u65 Z1684 65) 105),Z2619⟩,⟨⟨Z440,Z3861,Z440,Z440⟩,(R u7 Z1130 7),(R u6 Z1920 6),Z2803⟩,⟨⟨Z609,Z4037,Z609,Z609⟩,Z1376,(R u105 Z2152 105),(R u128 Z3095 128)⟩,⟨⟨Z789,(R Z4104 u100 100),Z789,Z789⟩,Z1519,Z2372,Z3384⟩⟩,⟨⟨⟨Z161,Z3708,Z161,Z161⟩,Z1003,Z1746,Z2660⟩,⟨⟨Z475,(R Z3924 u48 48),Z475,Z475⟩,Z1178,(R u7 Z1962 7),Z2833⟩,⟨⟨(R u6 Z647 6),(R Z4055 u48 48),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1409,Z2214,(R Z3232 u64 64)⟩,⟨⟨Z854,(R Z4121 u62 62),Z854,Z854⟩,Z1540,Z2419,Z3445⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3757,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1053 u69 69),(R Z1796 u100 100),Z2721⟩,⟨⟨Z510,Z3968,Z510,Z510⟩,Z1274,(R u71 Z2003 71),Z2859⟩,⟨⟨(R u7 Z688 7),Z4071,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1450,(R Z2270 u100 100),(R u128 Z3303 128)⟩,⟨⟨Z886,Z4139,Z886,Z886⟩,Z1575,(R u128 Z2480 128),Z3510⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3806,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1095 70),Z1879,Z2766⟩,⟨⟨Z556,Z4017,Z556,Z556⟩,Z1322,(R u121 (R u105 Z2104 105) 121),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z727 71),(R Z4088 u62 62),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,(R u105 Z2320 105),Z3327⟩,⟨⟨Z924,(R Z4155 u60 60),Z924,Z924⟩,(R Z1611 u64 64),Z2563,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3652,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z976,Z1699,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z451,Z3880,Z451,Z451⟩,(R u71 Z1146 71),Z1926,Z2808⟩,⟨⟨Z619,Z4042,Z619,Z619⟩,Z1381,Z2170,(R u57 Z3116 57)⟩,⟨⟨(R u1 Z800 1),(R Z4108 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,Z2394,Z3390⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3715,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1019,Z1751,Z2675⟩,⟨⟨Z481,(R Z3933 u60 60),Z481,Z481⟩,Z1213,(R u7 Z1976 7),Z2840⟩,⟨⟨(R u6 Z653 6),Z4059,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1414,Z2227,(R Z3236 u64 64)⟩,⟨⟨Z863,Z4126,Z863,Z863⟩,Z1547,Z2425,Z3469⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3778,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1065 6),Z1803,Z2730⟩,⟨⟨Z521,(R Z3974 u60 60),Z521,Z521⟩,Z1292,Z2017,Z2875⟩,⟨⟨(R u7 Z697 7),(R Z4075 u62 62),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,Z2276,(R u128 Z3307 128)⟩,⟨⟨Z896,(R Z4143 u48 48),Z896,Z896⟩,Z1581,(R u57 Z2493 57),Z3519⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3827,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u70 Z1102 70),Z1884,Z2782⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,Z1347,(R u105 Z2112 105),(R u57 Z2925 57)⟩,⟨⟨Z735,Z4092,Z735,Z735⟩,(R Z1505 u62 62),Z2336,Z3335⟩,⟨⟨Z929,(R Z4159 u60 60),Z929,Z929⟩,(R u128 Z1620 128),Z2579,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
