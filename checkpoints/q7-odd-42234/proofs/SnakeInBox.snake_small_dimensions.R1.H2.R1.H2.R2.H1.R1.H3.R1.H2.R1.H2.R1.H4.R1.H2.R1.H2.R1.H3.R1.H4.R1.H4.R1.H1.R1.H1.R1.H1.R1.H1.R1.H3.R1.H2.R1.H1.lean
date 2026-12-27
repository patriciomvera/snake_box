import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2439571 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3293453) (lf 286739) (lf 286739)) (lf 4228243499) (lf 58829979623499) (lf 6913040483)) (node (node (lf 47832447049751) (lf 3473749) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 131955422773452) (lf 8121032805)) (node (node (lf 14832607389) (lf 116558433779736) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 5973401625) (lf 8855504637150434525356)) (node (node (lf 56628540203047) (lf 131956025983066) (lf 56628540203047) (lf 56628540203047)) (lf 106115691323553) (lf 53332555767837) (lf 1693419987324829752))) (node (node (node (lf 647215) (lf 3277083) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 1053955576194228418) (lf 15772442819)) (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (lf 9076653869361651925158) (lf 14698602707) (lf 109411845445267746617638954)) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 123709622509721) (lf 131407411994831)) (node (node (lf 15637733541) (lf 128658296356966) (lf 15637733541) (lf 15637733541)) (lf 13624729795) (lf 139103322218701) (lf 8255135803))) (node (node (node (lf 12013723795) (lf 3506485) (lf 12013723795) (lf 12013723795)) (lf 3691405347) (lf 14832771277) (lf 1062977070778040516)) (node (node (lf 7969822190145161576596) (lf 3285391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719541) (lf 121510330671253) (lf 1941613)) (node (node (lf 1008911880453062808) (lf 117660227125306) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139100905971885) (lf 104576584825608357357961242) (lf 132506789224625)) (node (lf 58827831877675) (lf 125908377182403) (lf 12913153249393756454942) (lf 1139548160517701820))) (node (node (node (lf 99516339658901) (lf 3359043) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834789) (lf 16040730831) (lf 131407143297191)) (node (node (lf 981871590655615122) (lf 3473785) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526425) (lf 122609976533143) (lf 132507057873101)) (node (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372719) (lf 9224371956933029675162) (lf 2023603)) (node (lf 1053944579064422562) (lf 127008023044291) (lf 123710025212113) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 12175328513094859710530) (lf 7181492323)) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (lf 30239992635415) (lf 6107603027) (lf 15638257893)) (node (node (lf 2080595991) (lf 128653061865496) (lf 2080595991) (lf 2080595991)) (lf 9224227824150619963546) (lf 53332287332377) (lf 62129856929895)) (node (node (lf 12282290339) (lf 126458870415456) (lf 12282290339) (lf 12282290339)) (lf 7121298999747529801888) (lf 123709890978005) (lf 136904835801273))) (node (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (lf 132504104607919) (lf 7315497035) (lf 59930162520101)) (node (node (lf 84628054252200188107210772) (lf 3506533) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9076653868811560468630) (lf 14698569875) (lf 138004750246123)) (node (node (lf 35736342749209) (lf 102266795671606) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 136903762026649) (lf 1080995317913600174)) (node (node (lf 12416589989) (lf 1884262) (lf 12416589989) (lf 12416589989)) (lf 15235375299) (lf 9298167940976811344076) (lf 16846250203))) (node (node (node (lf 1220629) (lf 3424567) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 15906611405) (lf 1062977070777794724)) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (lf 12953526455) (lf 972894631594852500) (lf 62129722712109)) (node (node (lf 3422871587) (lf 136351925076026) (lf 3422871587) (lf 3422871587)) (lf 9298010295745849426076) (lf 122610379350219) (lf 1085498367919390896)) (node (lf 102816082665643) (lf 125358554259650) (lf 123710025162959) (lf 8389599297))) (node (node (node (lf 810733705035423890) (lf 3408201) (lf 810733705035423890) (lf 810733705035423890)) (lf 11363464596172608782372) (lf 14966972615) (lf 9076843046387410583718)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 9150449853405433594008) (lf 9076770979996205891734) (lf 130307900350637)) (node (node (lf 12148056227) (lf 138552693194836) (lf 12148056227) (lf 12148056227)) (lf 864796144299327662) (lf 1810525) (lf 1859795)) (node (lf 7315365933) (lf 126458200121538) (lf 123710025113761) (lf 3416479)))) (node (node (node (node (lf 1245321) (lf 3391763) (lf 1245321) (lf 1245321)) (lf 12819226795) (lf 120410282221763) (lf 7181459491)) (node (node (lf 100615985488019) (lf 3391835) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091763) (lf 5839151171) (lf 136905372803301)) (node (node (lf 10805829787) (lf 1245208) (lf 10805829787) (lf 10805829787)) (lf 35738222026805) (lf 8120967257) (lf 61030076833839)) (node (node (lf 15503646887) (lf 138553498501216) (lf 15503646887) (lf 15503646887)) (lf 869299194036617376) (lf 121510733455565) (lf 1121531562716496056))) (node (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (lf 16174817457) (lf 6241755205) (lf 13134550210374361710628)) (node (node (lf 84122774184073) (lf 3424615) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136309) (lf 12544200349672429731908) (lf 138004750229675)) (node (node (lf 123705863954589) (lf 125356540198966) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021045) (lf 1117012018962530456) (lf 62129856946257)) (node (node (lf 15637815433) (lf 1917034) (lf 15637815433) (lf 15637815433)) (lf 55530505150531) (lf 9298167940976408625308) (lf 8389501021))) (node (node (node (lf 29139004497941) (lf 3359035) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 7449731147) (lf 13208364209916567371846)) (node (node (lf 102814874558611) (lf 3473779) (lf 102814874558611) (lf 102814874558611)) (lf 16711622839) (lf 12617996333166656897094) (lf 68727060930661)) (node (node (lf 12013838499) (lf 128655746220096) (lf 12013838499) (lf 12013838499)) (lf 35738356244527) (lf 121510733439131) (lf 1007699)) (node (lf 129205167038635) (lf 5839052867) (lf 1008928926708973774) (lf 8121098337))) (node (node (node (lf 954862087519273109) (lf 3244363) (lf 954862087519273109) (lf 954862087519273109)) (lf 11363464596172608667668) (lf 1712209) (lf 62129454243941)) (node (node (lf 10537361557) (lf 3441021) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550665754) (lf 53332287348821) (lf 132507057823949)) (node (node (lf 125906229436579) (lf 125358687682646) (lf 125906229436579) (lf 125906229436579)) (lf 860289795624386718) (lf 53332555816989) (lf 16712130791)) (node (lf 15906218155) (lf 5436383241) (lf 123709622460577) (lf 3547567)))) (node (node (node (node (lf 1679517) (lf 3408153) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 129206509461699) (lf 15369789603)) (node (node (lf 819742003801809042) (lf 3318163) (lf 819742003801809042) (lf 819742003801809042)) (lf 105015642841255) (lf 14430150867) (lf 1117024664621465828)) (node (node (lf 10671579287) (lf 116560312827956) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 123709622509781) (lf 132507192090831)) (node (node (lf 127005875364007) (lf 131956697071716) (lf 127005875364007) (lf 127005875364007)) (lf 97322144410151951708749891) (lf 139103053766813) (lf 8389615707))) (node (node (node (lf 82814444134824463330082835) (lf 3375413) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959857203) (lf 13758980293) (lf 130307497681093)) (node (node (lf 101715631349909) (lf 3359083) (lf 101715631349909) (lf 101715631349909)) (lf 35737953542169) (lf 12544200349672429617172) (lf 8781713157805590528170)) (node (node (lf 123708011454621) (lf 138550679928886) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 51133398278171) (lf 132507192074449)) (node (node (lf 1044936279761125512) (lf 138555109113976) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 6778691653) (lf 53332690034719) (lf 139105067049149))) (node (node (node (lf 117108257235091) (lf 3309885) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 100949364644900102929465414) (lf 131407277777095)) (node (node (lf 120407194820755) (lf 3375481) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184565) (lf 12617996332616565440534) (lf 68726792429613)) (node (node (lf 8338730055520019054755) (lf 117661971955796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638576148511) (lf 122610245001371) (lf 1666398938913718322)) (node (lf 129205167022243) (lf 56630687883331) (lf 1004422578034032798) (lf 1729450434148171840))) (node (node (node (lf 30238650343447) (lf 3342673) (lf 30238650343447) (lf 30238650343447)) (lf 103915996881045) (lf 123709085573325) (lf 7584161895)) (node (node (lf 12684894365) (lf 3211649) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 6510288983) (lf 139104127590605)) (node (node (lf 125906229502117) (lf 138552827412566) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421881) (lf 68725718605901) (lf 16577781943)) (node (lf 12684992677) (lf 12101532535098593296392) (lf 1013431976714698912) (lf 3178765))))) (node (node (node (node (node (lf 141841429446674) (lf 3326221) (lf 141841429446674) (lf 141841429446674)) (lf 4228243495) (lf 50033081278531) (lf 7181475939)) (node (node (lf 10256632915856673923090) (lf 3490133) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 846777897163456660) (lf 131956429430988) (lf 8121098345)) (node (node (lf 8117414157133615939732) (lf 117657945423896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7010609527555859234970) (lf 66526426882073) (lf 9298226494919463764140)) (node (node (lf 1324087980348203042) (lf 136354072559706) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 106115557171377) (lf 68725718556749) (lf 136905775456473))) (node (node (node (lf 148439304618014) (lf 3440925) (lf 148439304618014) (lf 148439304618014)) (lf 132503030849709) (lf 1053962173398221003) (lf 15772442787)) (node (node (lf 31337759301653) (lf 3391845) (lf 31337759301653) (lf 31337759301653)) (lf 9076653869361651925142) (lf 14430134467) (lf 109412288176133265261412394)) (node (node (lf 14966841503) (lf 136351522422836) (lf 14966841503) (lf 14966841503)) (lf 95509714830349899919622172) (lf 136903762043033) (lf 131407411994799)) (node (node (lf 12416589991) (lf 131956831289446) (lf 12416589991) (lf 12416589991)) (lf 14161600707) (lf 139103322218653) (lf 16980599019))) (node (node (node (lf 12013756563) (lf 3522869) (lf 12013756563) (lf 12013756563)) (lf 3691405331) (lf 15906513101) (lf 1062977070778040484)) (node (node (lf 7969822190145161560200) (lf 3309935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639157) (lf 990910679573217476) (lf 62129722712165)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 104576584825608357357895706) (lf 1085498367919587536)) (node (lf 58827831894059) (lf 125908377247941) (lf 123710025195735) (lf 139104060407996))) (node (node (node (lf 117108525703317) (lf 3457347) (lf 117108525703317) (lf 117108525703317)) (lf 29140480991253) (lf 13893198023) (lf 9076870068535266394310)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 16711688377) (lf 9076798002144061571270) (lf 132507057873069)) (node (node (lf 1315079681447600162) (lf 128657088397396) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 106115691372703) (lf 9224371956933029609626) (lf 2056419)) (node (lf 1417261) (lf 127008023109831) (lf 123710025212065) (lf 3227907)))) (node (node (node (node (lf 13020446866) (lf 3260687) (lf 13020446866) (lf 13020446866)) (lf 12819243183) (lf 12175328519692063703115) (lf 6913024067)) (node (node (lf 100615985504407) (lf 3473751) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947558) (lf 5704933443) (lf 136905372803303)) (node (node (lf 6375596055) (lf 131951596797976) (lf 6375596055) (lf 6375596055)) (lf 9224218816401005428890) (lf 8120901717) (lf 62129856929871)) (node (node (lf 15503515811) (lf 128657893703776) (lf 15503515811) (lf 15503515811)) (lf 869299194305118384) (lf 123709890977997) (lf 136905708339416))) (node (node (node (lf 13825851550) (lf 3195173) (lf 13825851550) (lf 13825851550)) (lf 12953460909) (lf 5436448837) (lf 59930430971941)) (node (node (lf 84628054252196339615170568) (lf 3539301) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1515577) (lf 1744981) (lf 131407546245323)) (node (node (lf 35736342732825) (lf 105565330604086) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 136904298930329) (lf 1080995317645164718)) (node (node (lf 11879620745) (lf 131957099724906) (lf 11879620745) (lf 11879620745)) (lf 8338874188302428700867) (lf 8265136760400524181660) (lf 16846250171))) (node (node (node (lf 29138736029715) (lf 3473719) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 8707854109071898132676) (lf 1892455)) (node (node (lf 50031738707987) (lf 3359091) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719513) (lf 990909030104334484) (lf 68726792478821)) (node (node (lf 87650737709102135901454371) (lf 1523770) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808193998979228) (lf 138003676373211) (lf 1085498367650955440)) (node (lf 129204361732267) (lf 1026937276964839618) (lf 123710025162911) (lf 8389533793))) (node (node (node (lf 954848893111279762) (lf 3424585) (lf 954848893111279762) (lf 954848893111279762)) (lf 11363464596172608782356) (lf 16040714439) (lf 9076870068535266164902)) (node (node (lf 6241624093) (lf 3375485) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 9076798002144061472918) (lf 139104127639757)) (node (node (lf 15369281699) (lf 1736788) (lf 15369281699) (lf 15369281699)) (lf 864796144299327646) (lf 53332555817045) (lf 1859763)) (node (lf 11879686315) (lf 126458200178887) (lf 123709890961617) (lf 3449251)))) (node (node (node (node (lf 630829) (lf 3490067) (lf 630829) (lf 630829)) (lf 16040452267) (lf 129206375243971) (lf 15504023779)) (node (node (lf 118208171532435) (lf 3277149) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091751) (lf 5839151123) (lf 16175145189)) (node (node (lf 10805829783) (lf 100067638165556) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 6510288921) (lf 13503521126143666798638)) (node (node (lf 100617059360931) (lf 1835104) (lf 100617059360931) (lf 100617059360931)) (lf 869298094524989600) (lf 139103053766869) (lf 136904768684216))) (node (node (node (lf 1812127763) (lf 3309863) (lf 1812127763) (lf 1812127763)) (lf 1080969475564880044) (lf 7315497029) (lf 13134568224772871192612)) (node (node (lf 119307817394327) (lf 3457383) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558553) (lf 12544200349672429731860) (lf 131407411765419)) (node (node (lf 106113677910169) (lf 128655075131446) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021037) (lf 1117015867454570648) (lf 111225344864161882050265136)) (node (node (lf 828759099600830600) (lf 136355548954736) (lf 828759099600830600) (lf 828759099600830600)) (lf 55531042021443) (lf 1826911) (lf 8389369917))) (node (node (node (lf 46732801155093) (lf 3391803) (lf 46732801155093) (lf 46732801155093)) (lf 12282388643) (lf 6375989319) (lf 13208364209916567371814)) (node (node (lf 120407060603027) (lf 3506547) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297241) (lf 12617996333166656897046) (lf 62129722662989)) (node (node (lf 11476983971) (lf 136352327729216) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 121510733373595) (lf 811091)) (node (lf 102816082649251) (lf 6912794691) (lf 1008928926708973726) (lf 8121098305))) (node (node (node (lf 1237015) (lf 3342667) (lf 1237015) (lf 1237015)) (lf 99517816152213) (lf 7583965263) (lf 66527500755045)) (node (node (lf 12684861595) (lf 3473789) (lf 12684861595) (lf 12684861595)) (lf 94905178115550791936065562) (lf 5973401685) (lf 132507057823917)) (node (node (lf 12148121765) (lf 128657222615126) (lf 12148121765) (lf 12148121765)) (lf 1581121) (lf 51133398294605) (lf 16712130775)) (node (lf 11879686309) (lf 7047094281) (lf 1013431976714764496) (lf 3383707)))) (node (node (node (node (lf 1679533) (lf 3490073) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 129207314800843) (lf 15772475619)) (node (node (lf 963857191877664914) (lf 3342687) (lf 963857191877664914) (lf 963857191877664914)) (lf 105015642742935) (lf 14698586323) (lf 1925227)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (lf 35738221977645) (lf 136903762043093) (lf 132507192090799)) (node (node (lf 1035927981531652258) (lf 136354743648356) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 13356277955) (lf 123709890928845) (lf 8389615675))) (node (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 14832738507) (lf 130307766132933)) (node (node (lf 119307817394325) (lf 3391851) (lf 119307817394325) (lf 119307817394325)) (lf 66524816023605) (lf 121510330785941) (lf 9224444023324234301610)) (node (node (lf 123708011454617) (lf 1490998) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 52232909905947) (lf 132507192074417)) (node (node (lf 1044936280432230536) (lf 2031736) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 55531042086981) (lf 53332690001999) (lf 139105000063196))) (node (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (lf 6863008549520194945170) (lf 14027448523) (lf 131407277777063)) (node (node (lf 120409073901723) (lf 3408249) (lf 120409073901723) (lf 120409073901723)) (lf 12416622745) (lf 122610110881991) (lf 110016824881924623630434348)) (node (node (lf 1351717) (lf 119860995244116) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 120410684874907) (lf 2056439)) (node (lf 837765199746654370) (lf 56630687948871) (lf 1843297) (lf 3162371))) (node (node (node (lf 47830836387863) (lf 3375445) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163571364) (lf 132506252353743) (lf 8121032807)) (node (node (lf 14832378013) (lf 100065759117336) (lf 14832378013) (lf 14832378013)) (lf 103916399648923) (lf 66526963769431) (lf 139104127590573)) (node (node (lf 1026919682631049378) (lf 1753174) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115691421857) (lf 68725718605853) (lf 16577650871)) (node (lf 15906218149) (lf 12101532535098593280008) (lf 1013431976446263456) (lf 3195149))))) (node (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 58829979639883) (lf 6778806339)) (node (node (lf 10256777031044749778962) (lf 3539285) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1499191) (lf 1728595) (lf 132506789404901)) (node (node (lf 1302559) (lf 123155503644696) (lf 1302559) (lf 1302559)) (lf 9224227824150620029098) (lf 6510288981) (lf 9298240007367613317292)) (node (node (lf 1324114368627269666) (lf 1785946) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115557171361) (lf 105180088500219139439820828) (lf 136905775456441))) (node (node (node (lf 1433759) (lf 3522847) (lf 1433759) (lf 1433759)) (lf 12953460911) (lf 1679437) (lf 8634112179769926238370)) (node (node (lf 31337759301641) (lf 3424613) (lf 31337759301641) (lf 31337759301641)) (lf 9076626847213796245654) (lf 14430134419) (lf 109412288167125515646877738)) (node (node (lf 8191210140627843104918) (lf 138550545711156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 136904298930389) (lf 1080995317913796814)) (node (node (lf 15637815463) (lf 136354877866086) (lf 15637815463) (lf 15637815463)) (lf 15235342531) (lf 139103053717709) (lf 16980599003))) (node (node (node (lf 14161240211) (lf 3359031) (lf 14161240211) (lf 14161240211)) (lf 3959840803) (lf 14832738501) (lf 1044961022799544484)) (node (node (lf 1269787) (lf 3342703) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 8117540287063797563540) (lf 68727060930667)) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (lf 7084401006900703232156) (lf 104576584816600607743361050) (lf 1085498367919587504)) (node (lf 58827831861283) (lf 116561924366530) (lf 123710025195727) (lf 8389599345))) (node (node (node (lf 117110136316053) (lf 3490115) (lf 117110136316053) (lf 117110136316053)) (lf 31339638464533) (lf 14966972619) (lf 9076870068535266394278)) (node (node (lf 1946378261) (lf 3539321) (lf 1946378261) (lf 1946378261)) (lf 136902151184537) (lf 8191327264458147414166) (lf 139104127639781)) (node (node (lf 1315106069726666786) (lf 131955623329876) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 105015911309487) (lf 9224362949183415074970) (lf 2056403)) (node (lf 3020251173) (lf 117661570228418) (lf 123710025179345) (lf 3293443)))) (node (node (node (node (lf 1122313) (lf 3293455) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 113813212455107) (lf 6913024035)) (node (node (lf 118208171548823) (lf 3490135) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835947542) (lf 5704933395) (lf 16175145191)) (node (node (lf 6375858207) (lf 136349643374616) (lf 6375858207) (lf 6375858207)) (lf 9224227823600260169882) (lf 5973385241) (lf 62129856929839)) (node (node (lf 12282355879) (lf 131956428636256) (lf 12282355879) (lf 12282355879)) (lf 869299194305118368) (lf 139103322218715) (lf 136905708339384))) (node (node (node (lf 1204243) (lf 3227941) (lf 1204243) (lf 1204243)) (lf 16174686381) (lf 6241787981) (lf 13134568226422340206660)) (node (node (lf 84628054252200188107194376) (lf 3359079) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558581) (lf 48933972369429) (lf 131407546245291)) (node (node (lf 53330676293657) (lf 116560447045686) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665325) (lf 1117015867454570708) (lf 1076488969238724782)) (node (node (lf 15637815461) (lf 136355146301546) (lf 15637815461) (lf 15637815461)) (lf 1613893) (lf 9298167940976811344028) (lf 16846119099))) (node (node (node (lf 46730922074131) (lf 3506487) (lf 46730922074131) (lf 46730922074131)) (lf 12148170915) (lf 7449747535) (lf 57731273252903)) (node (node (lf 10404368998033204142098) (lf 3391859) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184567) (lf 990910679573102740) (lf 59930565189709)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 122610379350171) (lf 1085497268139327664)) (node (lf 102815948431523) (lf 125358554316997) (lf 122610245099727) (lf 8389533761))) (node (node (node (lf 954862087250813074) (lf 3457353) (lf 954862087250813074) (lf 954862087250813074)) (lf 11363446580124630417428) (lf 16040845519) (lf 9076870067985174806694)) (node (node (lf 85837127663781805736280084) (lf 3391869) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638576115755) (lf 9076798001593970114710) (lf 139104127639725)) (node (node (lf 99517413499043) (lf 119861129461846) (lf 99517413499043) (lf 99517413499043)) (lf 864796144299262110) (lf 53332555817037) (lf 1728691)) (node (lf 11611234469) (lf 4765294601) (lf 123709890961569) (lf 3482023)))) (node (node (node (node (lf 147339658756124) (lf 3211543) (lf 147339658756124) (lf 147339658756124)) (lf 12819226791) (lf 129207314784459) (lf 15772459235)) (node (node (lf 118209782145171) (lf 3342685) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 6107586627) (lf 16712016101)) (node (node (lf 12819112095) (lf 102266661453876) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 66526963769369) (lf 13503521126143398363182)) (node (node (lf 127005338427555) (lf 126459138850916) (lf 127005338427555) (lf 127005338427555)) (lf 5570601027) (lf 121510733455517) (lf 2056315))) (node (node (node (lf 3422740499) (lf 3244331) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 7315628109) (lf 13134568226422339960868)) (node (node (lf 119307280507017) (lf 3506535) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023607) (lf 12544182333624451366932) (lf 9224444023324234498250)) (node (node (lf 123708011454623) (lf 131953610063926) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021021) (lf 1794139) (lf 132507192107217)) (node (node (lf 1044936280432230564) (lf 138554572243056) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 5704884293) (lf 53332690034775) (lf 14020088513050138345532))) (node (node (node (lf 46732801187861) (lf 3440955) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 7449731143) (lf 13208337187768711561254)) (node (node (lf 120409073885339) (lf 3539315) (lf 120409073885339) (lf 120409073885339)) (lf 12953526453) (lf 12617969311018801217558) (lf 62129722662957)) (node (node (lf 12013854883) (lf 138551351017536) (lf 12013854883) (lf 12013854883)) (lf 35738356211743) (lf 122610245066955) (lf 811059)) (node (lf 129204361715875) (lf 6912860231) (lf 1008928926708908190) (lf 8120967233))) (node (node (node (lf 30238247673875) (lf 3408207) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447589) (lf 7584096337) (lf 7047274597)) (node (node (lf 14832345243) (lf 3506557) (lf 14832345243) (lf 14832345243)) (lf 94905178124557991190806554) (lf 66526426882133) (lf 139104396091597)) (node (node (lf 15369347237) (lf 131955757547606) (lf 15369347237) (lf 15369347237)) (lf 35738356260897) (lf 68725718605909) (lf 16712130743)) (node (lf 12685025453) (lf 12101532535098593296452) (lf 8302034753247350751392) (lf 3178761)))) (node (node (node (node (lf 13691617436) (lf 3522841) (lf 13691617436) (lf 13691617436)) (lf 1450033) (lf 129207314768067) (lf 15504007363)) (node (node (lf 963870386017198226) (lf 3408225) (lf 963870386017198226) (lf 963870386017198226)) (lf 135802505322663) (lf 14295916739) (lf 109412288176133265261609034)) (node (node (lf 14966579355) (lf 126455917625396) (lf 14966579355) (lf 14966579355)) (lf 35738221977629) (lf 119311441764505) (lf 132507192058063)) (node (node (lf 11879637157) (lf 138553766936676) (lf 11879637157) (lf 11879637157)) (lf 13624713411) (lf 139103322218709) (lf 8255266907))) (node (node (node (lf 10403094675) (lf 3424565) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 15906480331) (lf 128108474179749)) (node (node (lf 119307280490633) (lf 3457387) (lf 119307280490633) (lf 119307280490633)) (lf 66524279119897) (lf 121510599237829) (lf 9224435015574619766954)) (node (node (lf 864779649745649816) (lf 105565599039546) (lf 864779649745649816) (lf 864779649745649816)) (lf 139101174472877) (lf 50033349713947) (lf 132507191877809)) (node (node (lf 1044936280432214152) (lf 2064508) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 117111747289283) (lf 52232909938767) (lf 139105000063164))) (node (node (node (lf 117108525670547) (lf 3522881) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 14027448519) (lf 135805324288199)) (node (node (lf 120409073868947) (lf 3424633) (lf 120409073868947) (lf 120409073868947)) (lf 16711622837) (lf 135804653084887) (lf 132507057873125)) (node (node (lf 29140078338083) (lf 123159530176596) (lf 29140078338083) (lf 29140078338083)) (lf 106115691405487) (lf 9224371956933029675210) (lf 2023651)) (node (lf 1053937981860438178) (lf 118211393151171) (lf 6510321745) (lf 3187075))) (node (node (node (lf 47832447000599) (lf 3391829) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571348) (lf 132506252353741) (lf 66528037642341)) (node (node (lf 12684861589) (lf 102264782405656) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 53332287348761) (lf 9298240007368016167116)) (node (node (lf 1368103) (lf 123159932829786) (lf 1368103) (lf 1368103)) (lf 106115691389105) (lf 53332555767885) (lf 1117028512710705334)) (node (lf 15906349229) (lf 1663051) (lf 1013430876934635680) (lf 3244301))))) (node (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 58829979607107) (lf 6778806307)) (node (node (lf 100615582834835) (lf 3359063) (lf 100615582834835) (lf 100615582834835)) (lf 31339772698647) (lf 5839167571) (lf 136904835916005)) (node (node (lf 6375612447) (lf 125354526933016) (lf 6375612447) (lf 6375612447)) (lf 9224227824150620029082) (lf 66526963769429) (lf 1957999)) (node (node (lf 11745419427) (lf 125359358771296) (lf 11745419427) (lf 11745419427)) (lf 106115288670369) (lf 105181121531399715726917660) (lf 136905775325369))) (node (node (node (lf 1695903) (lf 3522851) (lf 1695903) (lf 1695903)) (lf 16174686383) (lf 6241755211) (lf 1876069)) (node (node (lf 31338296188937) (lf 3457381) (lf 31338296188937) (lf 31338296188937)) (lf 9076653869361651826838) (lf 14698569923) (lf 109412288176132714901618730)) (node (node (lf 1318945) (lf 1474612) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 123709622493337) (lf 1080995317913796782)) (node (node (lf 15637880999) (lf 138553901154406) (lf 15637880999) (lf 15637880999)) (lf 14161633475) (lf 139103053717661) (lf 16980598971))) (node (node (node (lf 7748434236364146507923) (lf 3408183) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840787) (lf 15906480325) (lf 1062975421309026468)) (node (node (lf 50031738724379) (lf 3457393) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297269) (lf 990910679573217428) (lf 62129722712141)) (node (node (lf 6644080675) (lf 131953878499386) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401632412) (lf 104576584825607806998102042) (lf 8892402629997261095088)) (node (lf 10994736874783114616866) (lf 125358017388738) (lf 123710025195679) (lf 8389599329))) (node (node (node (lf 117110136348821) (lf 3375433) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 16040714443) (lf 8781695141208057757862)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (lf 16711622809) (lf 9076798002144061571222) (lf 130307900350669)) (node (node (lf 11611185315) (lf 136353669906516) (lf 11611185315) (lf 11611185315)) (lf 105015911309471) (lf 9224371956382669815962) (lf 2056371)) (node (lf 7315234853) (lf 126457663250626) (lf 123710025179297) (lf 3350935)))) (node (node (node (node (lf 17716936713) (lf 3326223) (lf 17716936713) (lf 17716936713)) (lf 11745452199) (lf 120410416455883) (lf 7181459523)) (node (node (lf 118209782161559) (lf 3359067) (lf 118209782161559) (lf 118209782161559)) (lf 11437233557518980268054) (lf 6107619411) (lf 16712016103)) (node (node (lf 86441664369572614550798358) (lf 138548666662936) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 66526426865689) (lf 61030076833871)) (node (node (lf 15503581351) (lf 136354475212896) (lf 15503581351) (lf 15503581351)) (lf 869299194305052832) (lf 123709890977949) (lf 136905708208312))) (node (node (node (lf 1543675923) (lf 3309861) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 7315529805) (lf 13134568226422340206628)) (node (node (lf 88520954929301) (lf 3408231) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813337) (lf 46734814781461) (lf 130307900137643)) (node (node (lf 106113677910173) (lf 119858981978166) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665309) (lf 1008925627905638552) (lf 1974385)) (node (node (lf 15637880997) (lf 138554169589866) (lf 15637880997) (lf 15637880997)) (lf 6778560579) (lf 9298154428528259072156) (lf 2072701))) (node (node (node (lf 46732801122323) (lf 3522871) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 6375989323) (lf 56631493189671)) (node (node (lf 120407194837147) (lf 3424627) (lf 120407194837147) (lf 120407194837147)) (lf 12416639129) (lf 1761367) (lf 59930565189677)) (node (node (lf 11476967587) (lf 125357211287616) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 121510733439179) (lf 1007715)) (node (lf 129204227498147) (lf 1630279) (lf 122610245099679) (lf 8389402689))) (node (node (node (lf 954862087519248530) (lf 3490121) (lf 954862087519248530) (lf 954862087519248530)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 1908841)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (lf 94905178124558541550665770) (lf 1777753) (lf 139104396091621)) (node (node (lf 125905692565667) (lf 123159664394326) (lf 125905692565667) (lf 125905692565667)) (lf 864796144030826654) (lf 68725987057755) (lf 1126035161941164210)) (node (lf 12684992683) (lf 7047012361) (lf 123709890896033) (lf 3514795)))) (node (node (node (node (lf 1417373) (lf 3277079) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 120410416439491) (lf 15369789635)) (node (node (lf 118209782210711) (lf 3277151) (lf 118209782210711) (lf 118209782210711)) (lf 135802505339063) (lf 6107586579) (lf 16712081641)) (node (node (lf 14966595743) (lf 105565196386356) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 8120901657) (lf 132507192090855)) (node (node (lf 127005875298467) (lf 128658162139236) (lf 127005875298467) (lf 127005875298467)) (lf 6644342851) (lf 139103053766861) (lf 8389615723))) (node (node (node (lf 5570224147) (lf 3309873) (lf 5570224147) (lf 5570224147)) (lf 3691421747) (lf 14027432139) (lf 128108474425541)) (node (node (lf 88520954912905) (lf 3539303) (lf 88520954912905) (lf 88520954912905)) (lf 66524279136281) (lf 12544200348022960848916) (lf 9224444023324234498218)) (node (node (lf 106113677893785) (lf 136351656640566) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138605) (lf 52233044189259) (lf 132507192107185)) (node (node (lf 1044931881714614408) (lf 1966192) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 6778626117) (lf 53332690034767) (lf 139105067180221))) (node (node (node (lf 99516071190675) (lf 3522875) (lf 99516071190675) (lf 99516071190675)) (lf 12550824099) (lf 7449862223) (lf 135805726957799)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703129) (lf 12617996333166656798742) (lf 68726792429645)) (node (node (lf 12013887651) (lf 1572928) (lf 12013887651) (lf 12013887651)) (lf 34638576148527) (lf 122610245066907) (lf 679987)) (node (lf 129205167055019) (lf 6912925767) (lf 1008928926440472734) (lf 7584096321))) (node (node (node (lf 47830433718291) (lf 3211601) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 12396716473473078771788) (lf 66528037642343)) (node (node (lf 10805813397) (lf 3383707) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 48934106603545) (lf 139104396091565)) (node (node (lf 15369412773) (lf 136353804124246) (lf 15369412773) (lf 15369412773)) (lf 96716463925156082222497824) (lf 51133398294557) (lf 16577781975)) (node (lf 15906250925) (lf 12101532535097922191368) (lf 1013431976714764448) (lf 3211529)))) (node (node (node (node (lf 385055) (lf 3244315) (lf 385055) (lf 385055)) (lf 1369129474381430828) (lf 981897982156300482) (lf 15504007331)) (node (node (lf 963870386419859607) (lf 3514795) (lf 963870386419859607) (lf 963870386419859607)) (lf 7010591510958326464662) (lf 14295916691) (lf 109412288176133265261609002)) (node (node (lf 12819095703) (lf 128654940913716) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 136904298930391) (lf 132507192058031)) (node (node (lf 12416508069) (lf 1867876) (lf 12416508069) (lf 12416508069)) (lf 15235326147) (lf 123709890928797) (lf 8255266875))) (node (node (node (lf 10403111059) (lf 3473717) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 14027432133) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 3342701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023577) (lf 119311307415701) (lf 9224444022773874507946)) (node (node (lf 1008894837821505688) (lf 116560715481146) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139101174472861) (lf 104576584825608357357961290) (lf 132507057856721)) (node (lf 1400875) (lf 125907840311491) (lf 52232909938719) (lf 139104999932092))) (node (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (lf 31339638579237) (lf 14966989007) (lf 128108608413863)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280857) (lf 122610110881943) (lf 139104396091627)) (node (node (lf 55528894275619) (lf 125358553464916) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405471) (lf 8191345281055680184474) (lf 2023635)) (node (lf 1053944579064430763) (lf 127007486173379) (lf 106389051217826615441096736) (lf 3195139))) (node (node (node (lf 47832446984211) (lf 3424597) (lf 47832446984211) (lf 47832446984211)) (lf 828761849185206420) (lf 123159329751244) (lf 7584161893)) (node (node (lf 14832345237) (lf 105563317338136) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 8120901719) (lf 9298240007368016167084)) (node (node (lf 56628540137507) (lf 126458467762266) (lf 56628540137507) (lf 56628540137507)) (lf 106115691389089) (lf 68725987057749) (lf 2039929)) (node (lf 8707709976289488486564) (lf 50032947060803) (lf 1859683) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p2439571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c6a5c9c3b909712e461708388971f0f5c5c6c4d10ca22e2e459888a9713096c3b74b8785c60e4a436c8c910da0fda5c2c6150f561dba463c8c9118d28e63b88a389707107c35e4b818932138a528c61302ee1a24322488391062944135487d90fa23bc5bfc8db0f012df6347866296f7180c31748099012008a5bcc3d709a92dde342864090bb001c06e885c96eb056c3174b738d2e1e2a5b8c72b0d692dbe125830696db1c245b5c6090ca12da611b826896cf01241d684c88c4b18943b74b658d0e1caa5b1c6c10c592d86029826c9093237c42448b191be22c25afc68f0f152c5e2878053162e1e025aec88d113e2132312c005000e18925adc88911de23325acc48707ae0ee426889f5096129d63ba8a7496af221c46c4b5580fa134a5a7cb4f04d52d4e1dc84b096a3121c2584b4f910e20e25a6c4a901bd2d2e3b8878c96930b441524b47890e12ca4e7c759139e1e025a2c7630eb62d0e0cb866c96831e942c687be90bb10842b347f18fe2217259fc23f05192cf61eb8654876f0edc3164b3b80fa2ce61a7828c966f0eb42654b35891612344ef4b338c061b341dd862c96631e7c11f8758965f1e943dd4b2d8c061b0c33e862c87db13541f680aa825704ac02880a88fbf23a43ef47fb8ff6008a595c23705192ca6028826a950b014c5424b27857608e41888268964b12242b584b08ff31fe400a4b238b6617e2590c487163f014c2594b1d8d022c6e1dc862c93cf295431647dd8fba279a58cc3d709a12c5e47187ef09652c56029826a96270ee43168b11914e12c2541c7a909422a0a587c39d08720f2a586c49b0ac129de5858a590dea29da585c7bf0f7a169c54f4aa388fa2a8a584c2c9160f06440dd4a59867e2962582c443087e1902581c4a1093216ba580c71f032a199257fc2c905412bee57d85a10df21eea57dca7f15f52bf609c85a30bed2bee3dd87bd0b462962569c3e315a52be6224801d0b461c0a57bc44507892bd64c3851f12e12bce22283ca95e31c7c3a54aeb95ce1be437d8aea95df184c3224aed95ce1bdc37a8aeb93e20074574c33f0f7d2b9e3dd87bd067a27c2572c113023e0e3a4f8c59913e12b8e233845b0e952b8619d827c94e714745394adf8b9217ca533c13b14cd2a3e07d8449151d2b76118838a95b7089c3a54ad9845606f256bc18905492b56464886c95a71c743314ad19496236a567c1f900392b3616f878e9597292c25c488791ee221a564c27d03f209fa563c5230f1d2b1645688a0958705dc349864295831bdc1a087bc957f0f5c3284abd85aa29e255dc33b15730b545334ab784960c9413d480f85aa08c41c447e780461f9c4074ab58eea1e3a559c31905e12a462508a9095631d5c25a4aaf87360f9a556c3310f812aae06e830c95531bc400e4aa786761efa552ca55144d2a8e378874c95431d6c1834a9f8dea2a3a4e8c9d110792a763008654951b0d6c5464a9b8322199254cc46b0e952a5e10a802a952b0b643c7483b91de20ea549c67b0f012a462e184e6914723bc4514a8f8dee0072510c2e30f1d206e44f881a91bb1dcc51047eb8fd62372546c25105452a2e2618a898eca1eea543c3c300392a1624384b49507173420d856695030ef42614a7f8df6007253ec68f149d29ee118838e94f308c41c84a778b4a1eea476c8ef11d929d6163878e94e712642744a718d1e29be16e878c94db211441c4a6b84920b041514a698b9e13b2533c2310725297e24d8a5e94cb0b44531c7750f19298620e856694bf16242b048438fe2210a52ec2e3046206ea52dc51f0f15296619e801c94af12d43f7c7ef1105295625a88a7914e23244404a539106294644f8840949f0b8c3c64a4d90d2292e477887c94931dcc3c64a478fda20fa522c51f14871dcc3c54a41915a236251fca050f0128f61ea865090a31dd44284a3b8a4a1e2a418c8d710612146166878c8fe71fcc4284a398d0e1e2a437c7ef10dd28de37287a30f7928d61ed84d108ae1942519c2d90f1928c63048758945f123c2de83db09a128b64708780945723643c04a03940620ea514c239063209a2456c8f71159289e1dc8630944b18043174a238f3a12243ac4a0b8876282a510c4990a36139a50fc6450c86111c379801c943b191432184470789286e2358a0e9433076435f4a178c061b0c34f4a1583161a3c3344a138e2e1afa508c7710edd22e647b88b8941f086401546a78c061a9a506c7091311282e21e87ba94131db417d8560940f07241844a059146280e47788da9403020403f89fe9167232445949ff82fe06044eac9d5000527f602484b293f70c1c091856093f303742b047ed8fda229a4fbc07d051927d64fa88868fd31fa441d826a93eb1fcc43d49f38d2a19024eec00302c227724f8c597003927be19a89d893db0cd4199801c93d71adc35f81fd13d310f400e4807842a05623fdc8070fc300543f087fa93cf1f6c00149e58c42107435e49e3809e278602a89df8006277600a87db11ce1fe2422c8f71089276e33e862e93b31bb4375801c93af092c192830693ab008c3ef88e9100d274e403802293a31fac47849cf919623dc46c49cd873e0e7435a49cb831619a24e4c08f09d1271e0c88668938b05a413f49c380ca13224e0c4ff0a2225ba4dfc9bf1336269433889b2937f26fc4ca8677133126fe339867d1345) (q (ReplayFast.packedGroup 6 0xc5c644c05504d5321e30986850c85320e19f8a591416111c2b28c8309950dae3d287bf0f760dac2b04bc193b21ef25adc7a50b261efc3dd81fd09362f045ad86e50df2007407980fd0aca132c642c46517412d6e3d285930f7e1eec0fe849b17822d6c07e801d14161594641c03d16b12d6e0fe849b0b261e942658447078e00741ce8b5a99031c5c33144af8b0215f43f0426d84da1d4c257863098ff122c24687dc98fb023c0604b1f8a122c7a45fc4970fc51b6e36d8015117d27263bd89c89487146c5214b67914620ec3188b6704d931ee24c851d18f3023c2734c778c1e31d624a886298e714742614c71960a11fa637cbbb0f7531b624b849501922752635c6150f461b9432187bb0f7a07e45dd4c6985ca1e4a633c46b07c93196309864098c71dd4169878e98c3032c4ef4c5b8a52316a62fc9b112ae31763d18c550b4e16944ec8a590f7921c6438840898b70b943c74c5985a61e3262bc7a1130931563d187bb0f7e314e19f89d898a3282c1d58447088a1eea627c57d077612c2626c60110c5312e24784d29893264c4bd85b51309311e11f828a988b072c35d4c4389920e6c2744c4180ce0ce413e4c3f80fa135a61ec75b0ebe13041ce85648adf264c2b789849877045c09f4c398786191a61bc213042e056261ac1950cd930ce0ec8bff0d6d30c60148465185f1afc44681da983b2bb45d5c9b10d96267a5acc11d01bd2bb64d88a0d133d28564d086cb0c592836301862c91a7234c4d586cb1331262e01285d68ba7188c126876e8ba3174c01385d091ef1e6c4a548ef893a18843b748e98242026a46fc8df0a22145c48248df931e144c48648d78c3a198a46aca0d1315234e36286d1132d234626480ff0985233e127849f0edd22462c888909197025415148c983d61ada460c39d077a226244fc01901bd226635a888d0e0922462a48595111a0072447c41d0755223635a81f10d7d21763d6885c90eb13cc5ac48658f4a2bb242dc7711429005642d80148047226401140039132000a3ffc8c10ffd1f9646087e48fc7235c3f1482d91ae20b2415c8e91055208e46f882290c723bc5d5403991de00e2430c8ef1121214e4778852902723dc409480b91ee202a42fc8f7111d052e42f814a821f217c087485790be215a40ec85f1039203644f880c9007227c4014827913e22321ccc8c907311d6646a8758904b234c3ac4823919e1d62409c8cb0eb12046468875888b321d422c439990c60e62406c8650731202e43083988297209c0a5410f904a043a076c82301d900e640880389007204c01c4023901a008a3ffc80b0045005640180148ffb1ff400a47e58ffe0052001c7e500051f8e3f180029433188c3d58a1896271e9c60e4a238c06288a37fc7ab0dfd2b163008ac4808b19d45894043808601125cac67917292c5e15e8b1690bb12a442e412b857204aa616c7a70f7d293e34a8a4e984f1de46134bc58ef22f125d8c2cb17612c0630f8b0094fb1dc453e4a138c36284a50ac61f142928263b38a0897c707b45f14c2b85b22ada5ebc2d517ad30a63e889ba93cb1ea44f24ba188722e82473c6950f211f6e300860b0c1a000c0b287db11ce20a2613c2511789309608085b11847006c1a54c218836157260fc41b0d7930761958c1b951e0e4a518c5f90be604ec29848cd91de23345184bcd85c62f3260cc6df0f79305e09b8392982b11b422f874a98271d14230874c97cb1e9c5f24c118836186c39086b4981f106c2374c0d855e27da45ec8c911792b4e3bb8ad298171d6c5274c098d5e159241ec8df107922ee47788ba980f03bc1c64c05823a0c1a601c48f12b1300623e85f8951f1ef454787be97ff1b84371801c900b20140114bfd83e207725b5c3d716d52fee01e827c97f30144190826a9003005444c880097ef1db4183495b8ade256a5fac5f10e992fce3a284430e952fc608b839097df1e9c19587bd0f7e0e2c1c681f708922fb607d801c97d704e41c747df8fbe000a5f4c30f17cf01241354be586561ef25eac15b17a92f8e0a7817a97c305540a9830497bf07b41824bdd82fe18343294bdb8eca1d6c2734bd983b20c12272c75f09c92f5e0bb8ab697ab05f40d94bd389421dba5e8c11101de04fa5e7c13501b604925e6c6970f192f2e34a878c979310641d54aa9891e256a37fc30d060a03cc4f546fd8de62aa2312c6fd00361bfa022c0450c492f1e3d486b6978b06441504bc38032005c3804bc18936164c3df8b0d06d715740fe836981e6282c00e42a786d600941b4429f854e1d8414f4a9b8ef22a6a5dfc07d0a0213525dec36714352eee2d385a500392ee62d085a300392ede00c801b06892ed62788b50976709fc13d80fd00d52ec61b1808b05452ebe221847e962718045894bad8d2e29ba5d5c8cd0eb12ea60b5864296a714142448b52974f1a443244ba5847208dc4944ba38932146c2634a238772288c31687ed11a12e26003800917110e9e2b08563074e10824d0c6010c0626825adc0f30ac92cc65988b5b16a92016473880497430e742104ac58ca22b143164b9f81fa2a7a40bc75916b61342041c0230106202c4608816973b08e413448a78962229c3184a4d8ce20ee41fa8a4d09612e6e338862c9733153c3b7487f91be21fa452c8df114921ae46f886a909f217c4274b978086037a5cac6010da2) (ReplayFast.packedGroup 6 0x24ec3b9897b0f0a1e1c3ad876105560b8c4ab807d075a08dc228864d12d6121c27b8053073212d443d8885108a20741468375015119364cf8601075a13644c2848f0c9a252c2dd87bd0f7e2c2c3608bbb136e1bb433889b115da1e7467a45bb86660cd42dd464d869e315c146862b909e1d622ddcbbb003a111c3dd44d996b6164c3df87bb06660cd4223801c88a301f41d6823708a225ac63583c3136218241eb850109b2123c4c28b5b13da329a26cc4d5111220ec431879d130a329c5f48ccc88a301f411b848709ee014c1cc84b5061e0c4443d87bd0f7e252c4228a7f01ea0a341a6830687ff12242b58b1e825720643ba877113521dcc4bd87850f0e1d7c3ae89bd0256267c1ff86c10c860b9c171891102b60eb449d82370556255c18f816b02ea0e64134896b10720f0c1e08887003a002c1eb8bbf00ba123c263844f8b2a2612205c48709ee33721ffc9bd10320eb43ba893b0ee226a43b9897b0f0e1d6c3af82ab05c6255c173831f07ae08dc12e891100fa14041cc896b07fe211c444828f04060a3426a83d1187e05fc24784930fbe16cc4c28893132633fc2c48cbf16190ffe18f88ed107620346594399890e13dc0298355910612d2095c9bd10320eb43ba893b046e1dc44d4877312f61e1c3af82ab0c020b8c173895712220c7c69f835504d620fc3f6812b0cea18b2095c9bd05561dd43b8877312f620641d682e312ae24ec173891100fa08dc18f875f0f0e26a469f835504d620e4420881b110e05840af83d70a022efc0958493089d0d560b0815f00fa0c7c30082370092014c028804b12d6131c1ff88f5109a22d44068203051a1b5c31583550ffa1f843f189d309220f64328845108ae0e6444584d887ff01f43008827089e203447888f3114a2124316828f04060a34326835507fe102c4c98cff130a1e642478822881713f42dd8c3e87ff209c03e840b0ffe27fc44b84910732136426a83ff09fa1702406c5690f6a1e643e789850b12264a205c0150ffa1fe443987e31a7212441ec8847101a218c3cb87990815113e41386010d961b5c00a87fd0ff221cc3f1849107b21364406844f1a72102c423879910c534fe4de8957063e26a430083ad046e0aac134883f0fda19d4318481990320b9c6a448198ee226a43ba893b0ee625ec3c3875b0ec21d7c15582e305ce255c11b825d122201f469f8d4f1296354440c8847051a0d346a1896b09ee3514054837504d535464888d3f04ba292c41d826b061e1ef43df85691aa225ac6a9c4f7164135462648bbb197e07c41854d4f846e0d3c1888d4d851a1fa63f488469a931d7c3c389111a7e1dcc4bd8775127601f411b825d0ee226a415589bd1a9220e46a2884512d60a3426488d1069a32fc1718d4b12ae0d3c4a54d4b8eb61d84183830d03de0d2a6a4c775127608dc155826b063e351e17189569a8b13dc2438839110e2de26a1c4c9098632fc5dd8d41860e07bc1864d3f8092014c264896a9a7b2dbc185821117f934ee0bb86429a730a3410183551009341e2ce87bb0f7e07f4683801d088617cc2fe83851a6f045c09e4d0781f203f46834d3587721224699ccf50c5927760af89dc9903186c6404d318c0e08ec4314d2f863215d4696c26b14a612ca695c2d7156d34a608c809884070a34101828e87a312441e884d49a4f064416881b89a4b012c11e826a950f131c2648101150d30be3b3876b185d348e38b866495bf11ec56f4d2189d211a45574d1f8a2e14044bb4d1d88d62aba68dc6150e59346629282cc9a2f0f0c5bb4d1588fa17f22a0c4890a81344e01d80689a2308bc3a44a03940609aa687c4f5191934360a381648157014c0554c7d82760b2c63e4d0b8fde2092684c13b0bed2c5615c8b149a0f167426685fd0bee117c21f84809a0b07f41a24d03974613242cd8d0187360f1a67fc49b0b12131a67ec5a30f7d33ee2fb85fd08be1202677cc550b4633ba67cc5cb19ef17240154cf58fda204253fc6f914fd33ce2ce8cf18932131a677cc55178233b619e8bb899d7122411c804f0196200a5e0c7a3178133a63d28aea99cf151c29f80cb018e15cc4ef4ce58f4628dc671c33f15f5338609a838e99bf1b043e04cdd80a612d266dc6510ea6134266cc39d19af10e41e34cd587ae0fd2433c86707e9334e30787e299970f446654cd18092132a042c02f0109333e28e84c6999b126c2c984c6997b1e8c65e4ccb89221342433c88710cd332623184209987330c2ae4cc78dba1902662c6850c261bbc3214cc3823a1592660c1990cd932fe078803d00d132f637287c0965308e418b8b28997710dc23f44fb89f625ea4adc57f12b532e6047877b05451026204801510e5224e08685bb13a516162c287e511252ad63488850859b0b3455a4c7b8ef631ea65bc4930066134a65ac3c1098532ce5f384c698f31dd4250852318f132c6246804f096532be4598810995b11542684c838f4a164c3dd87bf0936320c1b54cab8ee219b2654c603123d329e3d287bf0f7a1bec4f84ca58c0e18143ef4c598eea3162651c15303b5328664889d915cd327e3b889a8993b121c4bd4c9b92ae0d3c49d4c998c06204c450862e992f094c12a800a872f0e5c4314c958ef631e2573c7a515cd324e1dc863499231e942cc8ae8958f0b943b98ac6991f188c0e78bc6991b121c2694c8b8472))) (q (q (ReplayFast.packedGroup 6 0x163c06785609c8f1dc434786649c8b02541544e43804a00a41f280070135247608c891c9c8303dc09e4e3f8d0a199271ec50b0d020ee41fa4e3b81aa0c2a71cc17f02c538de09d85fa9c6b08bc1c94e33824617e2718ca590f85024e049800a9977116c65d4e2f8242048c1514e2d8bd204e45ff87489c57063457f4e29831606e2713c51f09c5386e1dc8e1a9c4b06643324807883a105406a80dd003a201c0054e23877213cc243860116322224710c8a3149618b43d884b09c3f0ee470ec3d71c3719d45624df5890e13cc0224b9b922a08fc4894b3988761082156c2ad1671248600b85b0923b00fc06f4919924224645ca891c92fb18045cd495b92b625742ba897c9bd302342734d6f831a0a8215cc053057235ba433c4f1090e19c41eb83b908ea219c58c4b23846e121c03e805309ee0abc4fb8847109a292c40d8827096615a459147e98fd227da6efc11f1435339e10b802a942b025c27348f58f42339a206c6210819232e11b88f490331a6c50a47278d9e2062392c255119519ae078801c8ccf19ac33345ad8e4a00a439345a98b5200642d64ce78912339a6ecc7091bd110362068dd89a5f08e469748f5855e23d2460c39f1181310e24e8c429ba3180c6e84d178de2345a63bc79d18ed30c62368c309123152c4484acf8cf22b3a58dc603163536a638f8da8986b187c61a48cb8ef6232a6e6c6231b9930463d48c109acf1dec6b34d4585923512679c51919e5328e1078ca28c73118c6fa41ed8c72377a0a7c14f03d934a601f8d289aeb00fc6ba4c2d865630b270cc23f051d385e2bf8bb497a71e945e94e15858e1e325b4c2ad16d1384e12b876e9c2321bc1fa4e0f84921dec04782c50549383600280689c171a445194e0980a60abc1354e0780ca0b6c13f4d5182ee0b5413d48b7846e354445b4e0582aa066a701c049050538060ec86b69bff0624150406f800a01ba59fc34f167d37f611b828e981b08dc6064c5b98b62a540344dfb800e01a26fcc2cd158e02626fbc6d50ff137d61d083e69be71b7c3dd48c1878223022c1c583076a12c2169c2d30f21226e343878c8b831f9c44d85c09be30b245e24cad88ae32b26f7c4a901ba1eb42b04ded80d60a026f5c41d0ab9271e34489c69bd319e43048b8e834f0aa40d382a29bcf037418546cb8d9618ba1e5c39f07952c6e33f8b1a9bcb03742b24de3873e0f1a6f0c8a31111377e1cf8d929bbb218c42389f68cd71d743354ddb80ca131a6ecc6e7077e1ad423583aa9baf0b0413e4dd584621d126cdc6891b35374e3ba869705a21e326e8c6c30d39335e4e68cd69b9f03fc57b800700d537363d581d90d79371613f827b01fa37126e5c24b04f60cbe196832f0039372612686191b8f09fc13d86430c8a03f42238dc583fa0072403c6230d5607ec40386fe9b871d6c3b08307061a04040f7801c99b722b44438cda9b8308641b880270e512e3e2808b8e96371b0c58d4dbf8932146c2614dbd895236ee253800a9b731124080801c917f125445f4db78aba157c3d6811101de037a6dacdb10f4e168c5dc8a9f1b670ccc3de4db18f4e1efc3dd8335153d36be244850b139d36b63d189d906861efa6d5c7bf0f861d943b384cb0c7e0a026d4c68d1b4f063c33243b78dae0eda666c77319993696118874c9b4716244244da1937a367e3e489569b3b093c30d8761049a002c1258c2f087a0e741d0866314a2366e346870490e7126c4398b0c9b331db43af82a1054a047c04d4d9781fa01a26cac3c70995364e22383c69b231d9c3dd402f805e1f726c7c0f301bd07860f081fe9b1b16743dd41ed83da076a1bfc33b06fe03ec07b87bf1b171d9c13e4d8981ee0e3a6c3c7a706e1361607d813e9b0703d40704d8185ba09f24eec3bb076627726bfc61b0e2e199a229c4d508a6134a591c4d3164602a2613c2c906b6309a6bec2c9053d35ee03e80a89af31e04568cad1096935de34b87929a871eac30d87231a8535d608c809a89a31cd42fc432187ae123c2da84d084e3173c273410f81920d4c0874051864201441384d7384120e426b8c47b0e8535be09680a88feb1fd40074d278d1e349a6b6c55d1ad711b435a4d698cc213b2119c20b04652a36165808f1519359e04785211521359628f852b0135358e0a4814304d10a361468b5d09a9090e121848d10c52c8e0938b229ac31e5c4664d5f891215d42594d5d8ee62fa26adc21906dd32262b485f6863b0c746444b218d1e1e421f6c48709ee014c1cc826b10722104443881b07d9220e02984f711062c825c9c50d1725356624d84ca9aaf213c47287809aab1d6c5104d51909e0a3a697c48900a634ba6a7c32506092d1e27a8b4681cf03ac0738b469a93122458b4d45831a0d8414f431b82c20c6c1344d4383ae1ada69fc593099534e609d839099eb048c08e830899e3047c05f4cdd846206f2666c51f152932ce30286070fb931ae2918be985ce1e3a5bdc6050c0e277a5b6c52305ce1e425a7c825104e2efa567c3d716d923d624384f700a62d3c5aa48f38dbe1ad244bc3bb0766277a449c721185d21ce232856490931464678481982c22dea406c6e90dce00723ffc06504f9193600c80170e050f6e26a8b8b0ca90f661ec83db13a911461a08343003904ae09582e712210dd63de87bb0c860404567412b825620643b889a90eea) (ReplayFast.packedGroup 6 0x3c364ab87cd136d3c2e47b89bc9d7f1d243e845078a0e25aa5a2c00907920f1430c863d003210e40cbc1971687048c08d855f8abe1d942b1419780562a5c0cb8211131f1d9c0ac4197800a00ac54b80df042215943b68158816b03c406f40b1804e263c014836d1e1a3ccc31e83c31e5602c42e28f251e3102c624d80b10f523082058c49b004e00a41b88619032e094c00280b110e61dbc06f87750ef6005c0ef8f0a8163126c013802906e218641b6875b04a606245a182c9054a004405880b5098d2d0e12981890592056475f81b2832f094c0148027000a30443bc81970ede05645a281df002e037c2af846308ce2d0a799c027131e3c3424d8009000a0f1c00c843901be21cc2af87a50b8a3c6478fc6971e292cf64bd8b3d13512ace11c8ab29e1b00247868f1e9e6312843bd84e29e5f18243294f2d92ca121c4ba4f258d223c5278fc98f1322009c01483710c7a1864792846d1cd23c7a795c7a514b21f02794ce991e4f0b0413d493f9282121c49f4f1f84a600241e281891e3d3c960138009000a3c9c79285629e4f009c00480050eca157c792c0df00320f1278fc1590036077a78dc8651e31263e4c786970f5a3c6c43982f90f823c7c791c5c51e313c8616b87fe9e3f263c78d87ad10e60be406a849b0aba103c233845b003a1f046888e4c9e3b281460e4f1b931e1a4c4c84e4d9dce393278cc99313761f1c4de4f0b8ede056414e877c9e13264c3e389ba931f263c34a87ad1e1221cc17c87c11e163c5e2e28f159e0e26f2789c2dd1d113c2e3d68f0909360024785855c9e23187c5084f09931e1a544c849a1934225ea6ecc3d7134526864db89b11352376448849979342265c30489949e0f1f2c4db4f05932625ac278897a8f971f2c4c94e179c2e25ea3cbc7971361263e12b87ad004e3c1c30c863d131e21cc1e1830105f203540ac801d03123c2477d498f8f5a3c144c78f069c2f264c70b896a9e1f37342d6846e931f3c3c31e861904ae1eb400483c5131e10e46e685630b5a0c0432d81589e1f1eb400484a10aba3c3620783c49e0f00247838f0b881e0f1a784c22b03fd3c1e3d6899110e60be43e0849b0aba17143e844fb932613ec4dd4f058b8a1eec3e8499180120f2227ec9911e0a240427e895c9e0b13c427b8904932325bc4ac85091205263e31e861904ae1eb400483c5087210fc2b1846f06020fa432f81588fa3263c4da89b90fa22642781c43f07893c063bb84e88b0b109c2c24eff81aa03f41854efd889239a271dc32f1c753bee10a836e9df31b0c3018d328d770f5c24383f510de209235cc6bb0ec61ae2619c7ab1865141e28384f51326170c4bd4deb8f52129c6f549f9895227e277bc35706b2274a67ec17705aa0a0a57dccfd15f53bd615e8a929de710fc22285fc9de30894777c36107213bb6118868d03753bae3458b4a9dd3126c4398ba10ac91f4e3e987c512ae33a44de4ee79b3e26ea772cb51096212244b64e9b803a3a6474d4ee3848e204a770c76b04fd3b7e30986891dbb05ac50e4edb82e60a0a76cc6130d121992630c0c718c1391612a802b0332391276bc08f05960a7a034c4c911a201a276ac18d053d022e045829e9da70f8400549c78c26271a768c3e10cd93b3e2fe85c909013b3616484ea9d970d6c1834ec783220b243468ec69d9312042fe4ec79bbe37c2762c7c5136d3b0e06580389d8311b40918a0e894b025425284ec9d7f08ac0ef4ebd86c60d840154ebb894a128c0054eb98e3a1c7c0154eb792ae1f4c4db482d905a1ff275ac24905862f12759c3e300553ac612482c309d53abe07f806a9d5b09241618d6e9d5700741e184c29d53187c30e800a9d4f11741f24ea58a4e396c2634e498b8e3922751c2e102760302750c24f049a002a74fc67305621e025f6c2e307160e341158bec9d3b1a346d24e9b80c209f2275c1910ef20a92272c4e509d53a6619c833700393a5e2b0855d01aa105400e4e958eca1da435f888d19453a4e254800a9d231dcc28d8b8091f73a4447f82b511f53a4615f82b7125534de2fe8d370be536666cc818900153a0e5858e831d1f1ef43dd85a508a13a363d3876e9d170cec3b0875b04f61ef455381fb08921c02744c16904f53a1e3df87bb1d071bd42284c678cca319c33441d583aa00aa61cc3e50cd912ee25d8341068630e225dc76d0eca0a0474184bb14fe1f02742c49912f53a0e3b6806705013a061948327003939fe3df87bb066a29fa3fdc4010ff530e63b4801d14fe30e273ec3d7102d39ee38c871b0055360e18583050236360a0f4c67302c228940f482689cf31804339862c9cef1e8c36f86ba9ceb16542c8801c96f313fc5bc4e738f4a2612365c6030d9539c60fc817a9cdf00440d94e6d88a21ef4735c1fb05012d16234846d168939a63d486b49ccf111c22484ca9b8f05dc6e34e658bee17ec22084809cc707f40fd82829bbf1de415286691bbe1992730c0f51239263e4c787c50f8e26324c7c98f0f9626ca72fce5d09ce1264252806a9cbb00ec04c4c058246301272dc59b0b3e007272cc4f916311e664de87991309395e35e86b50426076a72ac09d0249394e35a86bb0c4608440ed4e518b2e16642288bc09c9f36b43dd4e4d9b4226e2590c771164135de1718d7697170f5c2808acf1716135a725c4630742107a724c415003a)) (q (ReplayFast.packedGroup 6 0xf0479e8cbd1eba002a65ec7a9186327e400542f7997a0ccc19a82f7003a10e435e4b659862048c1e581970f52335c31b8f2b1e8a3d8c2368b65171530c60cb83cb1e8a30c27b3c32f0501335e1e58cd7032e33647608f6299af335c24d81970f523d9a66bc3cb032e1ea40588b0f168637946188cd71ec63d96236802a9ec71ea473486b90ed20c042b24cd7843227340054c318f5215742af876906021af21e5c3cb19ae0f040588f3d032e1ea431b8f2b18621ea47958c2100152d963488b6499af065c3d483cb0c6e3cac0588cd7024630c6618802a99af065c3d483cb0c6e02c46f58cd698431ea42548c210055394e08d800b0952158266bcf451eca0f121e5cf630162065c1e58f3d0f523da47298007005611b466b4e538162065c1e58f3d09361ea466c856501be006400b8de31cad335e66b8e53078d3da624d8f6799b215727b1c1970f52086466b8f62940708e450143cb8f522c3c5a18f63005636f42ae8c3108da0f2c729c01b1ca53d9600d8e569ec708646228e529ec32e2c7afc7ad13f235542ae4f5d805611946f2c7ad095237920cbcb2f032d3d6e3ad8ee89eb3344400e4f5789da138c2918d289e972e842af8f0b075a19bc5578f4b1e3228c4238843f078a001c6db85f709de252c4d8896b124e26a44bd82390c121aea7a5c4ed09c634a42908f18832f065c34a8f4a9eab1a144da4f519e8625aa7a5cf4b13693d1621c839d07893cc62738f451e613d2e34981969e93342c5a84f4389e625ea79cc9b1136e25ec4d483d7090e18243848b8c870308e418882f0832f02c40cb849b1e7a0e043d68ee901ba0be406a87c11aaa157479c835d1e863d2c2eb800b08da117c1de801d1a223c527a1c5cd00553ce60cb83810f5a3ba417c87c11e8535561ce800a87032cbc0cb8f3d09363d0c1c08f15136a149426380b51aaa3ba266ac24904fd1f4624d8f510abd0e0634b81971e7a0e041b880290432085466a8f4904163cfc2e18f430e923ce42f48471075a19bc7aa83930fa226ec7a989a49eab0aac4d24f5392760ac449349a592f626ec4c884ff13493ce624d8f391dd23d4605a84c687033d247a181971e7a0d841c08f4b8b8a00aa1c0c1971e863d241b08f3d075a19bc66c855f016a368c1c082311e963d3e3a487071e9b267c4de897b175626a4562c3d715890e067a585f9070200ac38e87489e9711ec0154f498d2e3c627a3c77b09ce2e040158f45812a0f740054f439e4a1a5c7264f3f8bca1d2279cc75b0ec63ce279ec0271e7d33560cb849b0052009410c8215174215742af87630eb602d42638cd51e2a149428c86991e7319b479ac39b07c93c8e01f809a99ab065c24d8025016a131c277875b0ec6082c10a821900520eb43378f351e46149428c874908e210fc2f883c7000e0e6c06f866d01e60e4c1558991134b22a43f6886f11c21e044bb8cd513493cd60cb849b004a02d4263820b043200a479185251c993c8e26f87489e2f0b6c13e44df887e11fa0cbc4df032e269e3d687ba832f065c26f8b0f168602c479189a71e2e00aa791c0b109be065c34b8b0f16862e2c4d3c7ad161e27e46dd855c832f137c3d68b0f0162086410a835d041636f42b2855d01ba0be400587c3073e263c0cb83ad0cde1d244d38e4d19563b164d889b7132225ec4d48d65914222b456744df89be359275fc24915c130a64db8c29132535965878b43113e2c3c2b284a70791137e3d284df0236227a26fc4df161e157c0918d650056171478f4d6582462e2e791802a968b252c3cf89b0965b267c4d889b7165a26ea26fc025161e137c0588dbd113e159205ac03d0169269e2e18f1489bf085410c8025032e1d8c3ad87a50cda2d144d384df06c22e2c2d98f150b8624e678a866f05c61e3c2958939133e25ac4d48e2312f5137e3ad8767004a0a9c5c58215004a0f2400382d1054a1e3c6b284de97172c3c44f855e89bf00940148f3d09be175a5a2c7a5134e26d64de89b39d8a26ea4d3c2190416263c3a44991983a26f244fc3c9079a001c44f498f887e0f323e8c20b04323a6421f8748832f0e6c1e440b18162264479f802b032e1eb44c78b450fa1263e30c863d1e711f460cb80b113223cfc01587ad1dd20be43e0835d041608640048f250e9210fc1e341978162264479f802b0422086454b849b0fa2186431e83c3178e263c79a8ba11dd215740cb80f30f821a544d94939935e269c4bc89b5121e2e2c49c49b3952e00ac108861902b21d8410c80091e8230d42d98253178e082c75f85c30a4e17943a489b31d8a26f275fc47f1d7d26ce4d989a5135a24dc4bb890d171701f45c54f4189b60f9279fc12302362c342af87a917411f463e886230f523caa79ec2950f1d3cd624d80051e6a263e3b1898e8fa31f440588ba1004a26440048005078e006421f80df1dd2157c3b1875b032e3cf40d7878f0a3614942eb4f3d841608643a486989e6b131c05a8ee88fa302c45d08219004a26440048005078e006421f80df1dd2157c3ad8c3507ca170c34787d091a7234c79a899c8fa31e943e88f3b841608643a44b458c463caa4c8c0b100122d144c886190c7a3ce401580db0246157c5d0841507893ce612b82151e6f074c0ac4f35935e1b0c4da4f33937a267c4b58bab13cd1e5e3cb89bc968b02c45a24f2b8432084435b4f25937a) (ReplayFast.packedGroup 6 0x3cdc5188e4c9857126c7a28c2b069d37b66f68d559aaa3d526f6c63d095235546f6800b069e126c7a28d2b078a10fc00d801909421db43b4878501623c3c78f834b1e6e28c278fc76d0f5a0c1c2ab85f29e1f126c7a2834f1a560f1421f8c2b89420fa461585c51e1d37b678c8d55934e0d3a615c76d0ed237b25efc1d906191e161a787ad0162092c6158785088a130473a832f17be3d9a3c2cd55069e1eb45568f1f185635542928cff00be019c058849b1f9e0d3c3d6878519b20f1c2378cc3087e1714005824b0056074c18283251a6d1e1612586370c7a0f0c3b787851b953556615834f0f5a355425f8f61049633646f28aad001605a47d88e4c9ec318f41e18f669aab0d3c3d68aad1e3202c41a78c2b0f5a2ab47ef849b098e3d8402f8cd908de330c2e2800b0496187c0b4818b1aa93f7e24d84c71ec2017c6ed87ad1fbe3364008846f19861714005824b02d200ac0e98187044e0c1413b81b29fbf1a647b0c0670936092c3d683c3065e00741828b6f0392073406d8f6098572bdc6154fdd8d0e3d5279bc5c5186d37b601581871aa930ae61583c8986f00ac6aa8c3704121d220c9c02b03263552695c0db0b8e157a615c34f0c7a34ac3488c2b0f5a2ab47924d559e6e00aa695c34f016235543d68aad0c7a0f1400c8de51c9a092c1928d2b1bd93f6e6e6800a9edf39a47d7872a9aab092c3d68439161e0cbc31e830516de3d9c06e866b039a35521a7cfd11ede0d3a1e5c68b1e290d3e1e58697069d262e014898a972f1d9c5cb4fd98936131c3c7875b1f150d3e1a78f149fab1d843c28fd503f209f27ebca951e490d3e1e5869707963f5c2928cff1fa20d3c24d8cd91f161d6c5108f249faf3f441e44f399e7225aa7eac7610f0a09fa7e9c49b1f163ba45d0802701692dc63d48faf1ada2dc27e8c69507952e5e3b6856519862e5a1e5cfd10796164c57b4fd1965e0f2a68fc4a10b861572481cd1f12053f3e2938dda9b4711a41f347d19b46170c28c80b50fa23ba45d084630eb62e021e5c3cb1f9b1a4c4da4c9b9936252a534c4a114d13f2e09081190abd327664e896a9f8f171c7e3855e9f931ea42e38b0d1f06044439c85f89f8f04442fc4d6d8f5235b27e2c0631d4935b620d8d6c8397072c7e1c22103fd35ae3d4841b1ad53f064938fbf8576255a7dec249058609ea7ddc0f3172d3ee6164802b031a351411280871cdd3ede3d4841b0b8a15727b6cf6d12ee259c27b890c9edb3db44ac85031201071e17982f10402071a7dac6b3039e158c067801c9f471e6c7d14c0781e6301a72cc23f102d25864b089591cb225726c4c0fd1b11058e41681629f6700ac61a800a87973dbc1e54fb185aa09fa7d7c6b504261af27d6c1cb0016061c0ac4fab82ce05627d4c0d900153e9e0c682a105520b3c7914f9582e609ea579c1a70eb61d9c16182a103420624005803b1ee90f2e1e589b4939b119c5d043cb939a1ea457983cb1be52bce7b98af3139a1ea47ca8fa599b2330a7cace4d139a1ea47ca823108720f242378f8b098e39ec79f8f189f470c641794fa189d23e7e01d800a9f3b188c0ea8bc69f37188c0e786bc9f07033c06c8f8300393e2e2ae811d0ac93e0e647800a97372e945cd49cd939a3dce24d83c8823b047405a49cd939a3dbe1e58b2e939b273478c85c30b8a171c1d6866f078e10fc3468f4c920713fc4814f4d9e9a00ac38382270e913cf638f82290e912d963bd84e8834f1d6c3b381a6939b11bc4e68af3869e3c624e6c0b1075a19bc78c8cd9078e0f244e6843f15e613bc2938a2d937624ec4c889110fda0adc5164af38abe17d408887d0939b1d6c3b38cd9078e157c00c891d034d11be66c83c7088a15721e5c59315e50d3e2c48af286030d3c4a740b181621a541e542f98d220f1a058cf7301623cf47c589b51e7a18f47b987ad1ede129c4e68b6507360e7405884451e32163c00e8f83094e1eb42b3830105f207fc3a0846e939b0e7c1ce84a70f5a1af479589cd06023d962b381231ec93e6657387d69f2f1ddc271473b83a21af2237c1ff1e761cec237802a9f2b1a4c1e34b6582462d927c9cd2909c93d9e1258f669f231eb479581d1178e1af47c7c41b0e553e3608f802a9f1727c41998ca69f131524734846d0e553e1e78c8f8595d61f5a7c0c27b0506093c0354f7387961a547b947d7932626dc3eb89569ee70f2c7b981230162152c7c08f850b1a175c0148aeb06d93e164da81231e323e0e2e285e11e7600aa7c0cf73024617342e1802b09be3cec6144f7f8b1e00727bec1230eee173454b802b043219b27b7c0b119ae3dba7bcc969090e25e27b9c3cb01623dcc00384a7073a3de434a8f7c98c714ac6314f7d832e159c7bdc7a513693de634983ca9407252c4d48911124e25ac02982bd14063bd27b9c0b11ede3dcc7bbc5930b123c5265ec02719793dd61618cd49ee702c47b78593079616243488f189ee33a6467e4f6f95ee02c2794c2491e513db628784f512053dae43e8b509ec70b1466a4c1f8f52073c0158623183d095608f811b00160954023431386320c4c48b4f5d9d3209f21e5cf3d01620f2c2c985891e3d3cf605883cb19af164c2c48f18997b00a41b84b65804e046c5d08566879702c422283cc85ef08fc699419781ea046c06f40b18162065c3d483cb19ae18dc79582f716ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1e947e64fc38a16145c4804f999d7a0a8a79ecfcd13761f4c67489b71e7a16b27c3c05f1ab13dfe01385c7074d3cf63778f3c9ef7018414149c38936270a79bc49b00ce3cda1fbc7e710f20fda215c31904720bba1fbc3f707f210ac23b4f73893616247e74f678c7602c27b0ce811d953d7e74b855f0eda1abc1854ecb84a23b2a7aacd111e313d3e73a8b0c9e9b29045b54f4b8842379217fc2ff082e159a79ec58d0f753ce61b383650055379e12c8de69e6f39d42654f1f894e15842ae80d50822007274dc0dd13f2350418385671cea3444080843b0b61399616b8e9a9bf3121c5bc4db38eda0c326b6c71b03ae2f1a688c58b1efd335e2908e3698b7106c38c8e6898870d7462d49398986132c0328532924307e473a489f80362482288c50b0a2118f62908d08879707e41a541938162227c0c98445035e16242c983ca8c6f129c01580db0acd0e7e6d989f081630e7c0c98445079a1a5405841e18f063992058c9391fa2001c0c98fcd0b320e7425380b10f4a159c06f8025004e16344f880090c7a18dc22285ad0f4a219452c8f6f0456078261ec7ad0eda15446a04a6983d60e2a49cc695127127363b98e2692731a4c3d681931f9a16347c3454b8bde0e3a1cfc1930b12045c34b839e89bf180455f42f9845e3a040ff41af8d0e0f32058c193088a02c41e68695113d045e7cc8f148163227c0c98445097a13042c98589079602c43b985cf17623c5417c80071bf2310a058c1930b12164c73a85490a9611140588bb11e2a06bc4c5822f1bc6117c26f85d71a22045c396838f03de1af21a7ce81061106be0c9854d0a9602c41e08e75069e06bc6158d40913f064c49c858d113e3e624d2c333140d24e64da889f832611141cf869307990e7e66b8192835f095c0e6830c832702c40c980070012129c1ce81af165e0e7c34b8f151ebe157c6db85f9087e120401380df1e4a301c3c485f6873f26945348193073a0e7c61e81af01623c544e68d6d0b660e7425385c30d2a009444f85650eb61a3c7928c371271384616c827a939b3c546b68029077a12040128525139a17f26b6cf151aab17142e3802a934b29a478a8193073a129c3d6856501aa330c53485b3073e30f40d780b10cde17142e1802b1e4a26943478b0e99a704ec4884cc1860a081c1c549a5800e14941de84c7134a072400e4c5b84520e3a61ec7a905f92ec64de89930f9e255a534c697035d27361ce84a7000e131c7ec80f7016a30f462d80b9027926967408c5b0ec20c123a0c7a91f5d06be0c981af0e820e742538f7b0ab91d060c9839d094e06bc2ae87a50eb600246f58f5f0abe001c6db839b01620eb478c8e4d0bf22734238843f0e82363c74c83911f9629a45d8868d055619bc4d24bb1873a129c2ae875b07363f2c53487a51e32001c6db85f908f617dc7268767001237ac7af83c10d0a14c45d88f4a96b31d9c161827c939b0e3c3a085f8835f064c1ce84a7000e06bc4e687a50aca330c6c787c2939b27344da87a91e32170c34985c70b8a0eb4346866f137626f44bd89a9183a3d341eb84ff115211c470849cd936a06bc0c9839d094e001c058856519862d646c780ef1e32273472645118a22257261bc75b0ece38aa618c7ed14190c06180894297171de466049cd8b8a0e3c4c7c229005506be0d787c3065617a43c2ceb7137517a66da85ad93760efe4c987d512ad06be0c9839d073e1eb417e84a70aca035466180b1136a3c647268b8b045206bc79e843f0bd23a041c741af877e3c642e18b8b136a393411483ad0cde06bc4c78f4e835f2e2c4da8e4d045202c41de801d1d0216b40d7838a877f18f41df801d0b5b39345c58e8103923f0a296c48716310bf62538cc31ada3ebc0154193869e1eb4296819305fa157434a8cd885fb0d3c3d6852d03261eec17e8c8519863794058800b04ae3c443c28f251e2a16b42e2802b03a608944e64b0f9ea23ce23c2c69703250bf6058834f186e0bf45878f0e85fb02c41a78c371e1e3364058834f186e064c29687ad0f0a18dc17e8f45185610e42ac830d170a3a040e887831a9603f45434b0f8f5a334a0c9c1930a5a0d3c3d680b118622c3c74b8d55064e3932587c0b1069e064c6188c371e3e3c3c3d68439161e16ec7408e4c9e3f02c41a7852d032630c43d686370f760bf472684391d0130c63d68bd918621eb45ec8f0f0f5a2f64669c55918560c1a61bc7ad1b9a15645ef4bd984ae2f62615c25900150bf63d6856505fa1af25efc25717bd2e86106872a83270d3c3d687bb069e1eb42968ba1190a159406a8cc31856334c78f8257032602c41d6866f1e3239342e285c30056074c1148305064e007421f8f4e9743064c296834f0f5a11ba4e6c1870435064e1a787ad0f76334c31b863d1e3e30ac1a787ad0a5a095c3b780b1139a32142b28cc31742073418281f5186e1df40c9845f88be11b43a44c3784ae1eb468f85cd186d2e8606a8257003a10fc79b8f18939b1eb412b855d1eaa2e844e681cd08b60c140fa8748986f137c61b4f558f5a15742b0843901aa007278fc52d069e3d7c6428f0f9bca002a6f6c0db06193556296834f0f5a3a5c19987c099a71a34615c34f0f5a1eec4da452d89360f2434a8f731aaa14b24d3ccd3101114b6254800b069e18f46f6849b1e063d14250852d134e34ac3b687691856) (ReplayFast.packedGroup 6 0x86c47b894b1c9a0be43c082ab098a249c7a9829d19a63bc2262c589093617142e3802b0b863f3c48882b712760d846a28c37200e23a47918ee91f0d0be62c4849b0b8a171c01582271352170c4bd83d709fe16cc300866f11b62364451883b110e336c0588b1909ae1c1c3ab807305f235144938f5306320a7413589110092149c751421b834e17142e3802b044e26ec2e1897b09fe16cc79e899f135218043378e4d06ba086c3c082ab07220e2c09d832512220af4493421b86ba26a44bd83d711c22364459888719b62cf466584d70e0e05f4039821b1afa075c49d89b10e1e280217cc97b1f9e130c48880111e7e01f4360893b058618f20d3cff510ca069a0e5c7c3072604dc54f41a79e32072c17c894b137a23dc7fa8f3d133e26ec2c481a7124e0a745ed8910853b08e418c8589093626a4300866f057a145c3c088db114620ec43180b1076e07a46928b29145209ac3fc815f00921f7426284910a3225ea0d3c2310b12126c4de899f0cde3dcc16a89110022145c14e8e990672308423e8bab0fa217e409a837b0c7a1e0415b893b034e001c7c38af308dd069e06f81a68c7b26a430088db11c2228c459862f17aa2cf214ecf731222145c16a82310b1219bc7fb8ab9071604e414e87ed11c21e0415b893b04920d847ca827d0056007405a840f0abd0a762c4899f1352180433780b11f0e037c52f87670f5209ec5d58b7483973c6414e896b05f2252c4de88f71fea3cf44cf89a90c0226ec337850b0772072c4938239132218f4808897a9323252c493831912d6142c50141cb92d63cf44cf8ff505f20a741dc89bb0a1626a4300866f05aa072c3f688e10f02264474c8fe708fa17e4518813b026a0dec2508a2d0e4a1dec6db8ead1b2926467fa82d5046226ec7fb8ab91ffa0e2c09c8911056e24ec1b0802b08f628c42508fb717f61ce600e81731e51072e4b5899f077219bc58e89910d823f9c0e58e99003a04e455c445588aa1fe214ec96b05f2252c4de88f71fea3cf44cf89a90c0226ec2b4829d124e08e428583b9159624444f28f190462267c4d4866f1a2204ec7fe81ef03fa359c39c893b1322281474f49e592d625ec64e8f48853b0a7478c445598fe3b8c3ee429d92d63fd479e899f135218044dd866f0b1e162c6888e99045e3fdc16a8ab9200a05cc7fe85ed050600447e183b9009201ac8009003145a3ccc00284a91f720a747988c9c85f33fd479e89bb135219bc3d68f1905f227e44d88d3909362c342ae845519b208c44bd84ff1f92249c80d8e8113ca11f421e813b0e9224443838f4d1de9406e7e48ffd20353f2606d832505aa0e2c6ac832d06ba19ac6cac40f005534e64de8f3d1fea0be44fc8bab1e32267c4d48601137619bc4b58d95124e08c42858b1d0fda23843c08ef505563d4c488835b1a7136564b58f3d1fea0be44fc8f19133e26ec337832504620b547fe8d9507150be678c8ff51e7a267c4dd89a90ad2162c68885891d0208bc4b582f9124e3ff44888fc307722b2a17ccf3d1fea3c642c58d1105f216244b5822f1d02267c4dd866f1f923ff46cac35b1f860ee451649f98f5a27e46ca8deb1d02002c3708ff285f30c9c3d686e303a235b46f382f902ce002a7face4d0f4a3fd48128e4c9b2b1eb44fc8deb0016076412b8bd90616046c06a8bff1b2940a63d68d950056002c0eb8de6a04f095c1854ff58b5a16343dd873f8e7e3fd454f4b698c62291c5b45025968216b2811c211060d408611c881293cb0c9c7408d1118011ce64f2823105c21ce41c84b4d8aba2d342b1501f83920c12800c2310b1e2ffc8008ab8a03b1e94684c593161637cc3dd8a9f173e03cc7748d5897b7149c68447d18b12115428c8bdb0bee044c3e841a78136069c52f4c218f523f9c52f8e811d3203cc1a48bff18411f462c4849b0a321f44261501b997e356280cce991571405e37b9015867a1f0a809c91d09d92fee250813904620b541c59013087a157c6db8b9717f5404e23e819308961d2479d840f0e59404651884710d7531165ff871b1889403e740835d071d1ce625085211ace38dc65e873907ce2f1c3ae84e284db228c41d826d10c54036002806a95973bd40298acb11b5400e16a817303653f2e24d84c29c7b1fdc8014dff84a637fa22ac5891a3e33642c4849b1f95113622a844d1c79402e1db87530b05402613184b4a00f3f9c8024fc9845a3f22802c23105aa3a641c54fe788fa3f9a7e4c2d5066e0e2a7cec4b90962015459a432d865a05cc125827a9b2b188c62d8d950055380e0ad8e029b2b1c6c7ce4c218936006c3d4858914be37ac7e480b51b29072e0b9822d002e006c16a8e991fee3ff40e58283184201aa801c00f07f5400609a85ef1fff39ec3a44ffd85c23fee09d83929ff3188420e888c9fef04d455c4ff581f217e27f9c4151b993fc63d48e3b082a1af26b6c7a90c42107462d8d6d0c6d3fbe06a85669c77092c71d801c9fc311f47f04fed8f5237345ec84151d013a6e12c8e9a951b1dec5464fe384960cbc7f14feb88a21f027f1c7a91fc53fa638d822906ba38b41c74fe3860e0c1406a8fe29fcf1b840c98fe0911f18844474fe5886a18b27f1c1d100393f8637084150b16112a058c66f075a2d8c0584fdf87761b5c3164fd98f4a16347434fd182223f36077813c9f9714642614f3d9e7a)) (q (ReplayFast.packedGroup 6 0x165c5738a59045607ec50281b3094b0e4c65e8115152d0a6e0d380710f4a0b4414d81a7094a1cbc03884c5094231e41b587d713e216642cb82d114b208ac502839306c604fa262c99f094a0d1c4d4872f00e219bc3eb860119422d144938709129625ec64e8239022112960d38697136d0a6e2c68a910535105e68584b087d30ee4453434780e2069c17b8299112a02f43eb42f78f4a16345a087bb08a210f42218fc712f102f616e82990f4a2b9c55388e913ca3a2c4f88acd017a398a14dcc63098a0daa14cc7a5158227c4743407180e226a20f0c04f16f501c60d3869500e1073e3048111995e2afa038c1a700e23da40e78f6900e2069c0888f14839f1ea476241118936162469c8fa51ab1036603e83ec80e3069c7b480710ee612847dc8a911c4e1ea41e788d3133e26dc3848e1b12d501c606c8f690cde3c5406f87a903c2162c03840d99f72069c7b4866f0222037c28f80d882233ee43d481110532073c68842999f721ea40888fd900e30f3403841e185ee3da40d38151137a2e6c33789b702af23dc4cf86010da225ac64e83b91a6505463b984a10ac2157431c8f56822337ac0d38f69192e054478a8f2505a21dd463184c51fb215847db84810222009431e41518eea37ac250855d0ede18e431184a5001501c67b481a70cde01c47dc8a9101bf24d44cf40d9859a3c92038cf69034e3c9417182991f7234447b482f7034e2a44792822b0b1e055c20b80710eba188c3c7852b0bda00441c983911402027e10a819a80e3163c0d38a911a223da411581510ec2036420d855303c204d409d802b013e01c4023800b02ce3eb206cc58f0b1634442b380d9068e07f406f41519a2208ac3b7878f0a5617b40088393072207f45008f2b02a2066a0abcd110ed21db425484a71cd2153c00581671f363eb40fb81fd0e5632f41c58f2482a3055c0a88b9902aa1af42338ba103650a667b482991e49073e3b4876d0952129c0058189039e3eaa14cc1a705a21dd42b482f71ed219bc7dc8d111522163c115878f18c617ac2f68011098a01c477883910726105c1a6836303fa28041f4802b183e05f414c829b181e002c3b780470e0e17fc0628653115e228c52588530ba623dc4a58ab31232246a2e9c969121d065e224870481bf065c67080de88df25ac4bd8883122103662b3889901b20d1c0fb81fd071608641b843479ede1af465e81ef14d10bde7b4834705ee3d9c6ec81a6868f069c17b8f691d8a069c16e849b1ed21ea41a38cd908de064c2ae83bd0e0a13047314347834e1ea47d382dd09363da466584171592002c311824d0ba605a478987830986164473a8e991b8a3eb47cd8f8f068d2b267c3824f00be2b2473a44178f52223c20b83ea8e131c244d84ec58c4a064c6eccf151a73126c2c48ccd8a4a130a562ce9904360e324bac5f308b610dc24042f7834e1a5417b8f69034e3ee46668f2485ef0bdc4de4947890e0ee427984df158a22bc36a86d31e7d0bde4cf82f71ed219bc49ac96b07723b1217bc2f7133d242e4a389751e5a376448589350f362efc69c888885ef3da47928f691296069c7dc866f1fca23dc30089b70da225ac64e893b07720bda7f2c2dd0f521dd41248c63098a174c3b7862100163f647948e9b02e6016c00e4fd98f52006400d84150b163ba45a64fc982b6012466a4fb99ed23c527d3c7730a3639825a7c23f169d3e0641388249c070ee455282351026228443d8a271c0612d2552c3b904fa09ec024815b15493dce0a6800a9cc3128473084e69e7f292c79f8b509ed31a5c0d34f5d800e026279fcf3f09692a463b9851f09422a44730c4e30c7239827a6c1f303f20e3a43ec4f510fa2d1a7a4c6f90b2e1eea79fc0e90b0d3cf623e8e989cc3157473085668d33015434c4d4d80fe013c6a64e698ed2153c73488989e6f1bec0b786469e67119c210497392e627dc4844417804e001c20b80df0acd3cc62188fe49e4711ac23383ab00153bf668885609dd33444724855c9dc7106c44649eb883622621a3c9eb03de0d1a756c2d502d20a0a74dc2d51eb934e67968d39126939a620a8efc9ab33da46ac4979803211245a6496992d225e46a989249ca312a474d4c5b8c2a316a088c5610bf204440154db78876159a215c79b0855356658680b51ab136665ff8c5a9b2b1e7c8104d39847e218a684c6550512204a66dc1390bf1334e170839085fb188420e82fc9733188c5e38e6902ae2e62665c0171e6d320e3b0827c98431d840308f16911f129c4474c098112002a5fdc30f065609ac11c894a8d33013c4ee41a79e7a069c34c4bd5985a320a5bac59309361e943df87bb06621144223843d1f163562579c60115e52cae4ec85990f4a27bc3df4af3944a27743164a5f861e1f0a516c1d11bcd28164f8822b0715280e06e800a940307e40fa81b293f3018c67f49e585aa0cec2cb89f102e608ac8018f2904f609340cd82150715264606a8c091c7523a616a833b0b2627c42cc81731f0122563d28e511c9d1f467318e748c7b0d847d34587802a22542c344c5894e12a46cc42f985622caa10dc0f701f209f20d3c21b10ca086c3d28d090436069c4d489bb0cde16b4283896b0b663f642e18fc112f61e045ab852c853b2e7c3dd421b9e3226f40d385b31e7a267c4dd89a90cde170c2e285c712f600ac27f8e2312d6) (ReplayFast.packedGroup 6 0x34f600d8e6c9a2f092c69e46378f5a18da685c4c11fa5338630e8f7c9997048c7294caf8ef2391263ec0091dbd31e628b8ef498b71eac74b4c598f52392215cc50905710ab611b82ac89b31e9426c49f98a4e27e2622c017188930de3d48ee28a5b13cc2964a2d8f5628b2619c22b20051cee3d5873a983f1eb471d49a58f4e2692607c2391f452ace3cd8ab2980f1e8c6f94bf58f5a3bfa5efc2c91de12f6633987809743148463e432189f20c822ddc7a70b752e663118c3296f7186479b4b4f8b263f2a5a6c7a51e912cee1b08c36963f1eb46f34aeb8f562f62571c7ab17bd2b261608ebe92071dfc4814aad88d23d024e3c779138d2a463d38aac950b13046e74a698c26345a17dc2fb1f75153e0fe8db8898b1c440c08f2e85ef1bbc3dd41518dba316a038c1510a9e01c465087d719421e942c682f716821eec5db89d901e603e4262855e93fb1da42538a1c894b25ec4a5891112ae327449d823f0c56245222dc43d0e010dae4b589fd136d01c62a7815100e20a6c1b588510fad0a6e3d2858d05ee2d043dd81fd05362edc22d834486d7153c0a887a5094a3e140a8807106d61d7c3c5878d0f4a1eec3df81fd0942153c3808a69176e0b7c2974a6985ca14ba4fec99f12f626a44c98c9d0ac512960a8807113fa27c457381f703f6165c52c82e3140a12940da49fd8fae153e0a887a500e227f42a74a638f4a27f66f988eb8b1a298a2a7c15110ca0a643d2854f0b1a2d043dd8bb7153e03e407985f908f60e9a2a7c15100e20c4c534854e86271e9465386ef06261eec30b89f103f207d45d38f030e99153e0a8807113fa1dd43c682ab18b20a643d288eb0ad2165c2cc89f1153e1ef418781f50e8a304c396854f004a086410b809b055208d423749fd82a201c44fe8a6306d61d7c39549fd82a201c44fe8a6989420dac531c5970b3227c41168a9f14931d34609847e93fb054414c8b9b00e20a643d288eb0ad216644f88a9f0f7a0c3c0fa81f90e8a304c3968217036a0aac237c46f124d23ae1b5875f0a5e1e2a469c26b1b2a20e2189c7a51e921bbc1ba415180e205443b98a5b06260b8c5d8431391a605420abc88302ee06f40dc8225033505460ab8071062623ac16c815111fa28cc3ae875f0ec21d6c4fe8e990b1615747a28a01887a19024fec27b04fa05e40788efc82a3054478a488382e237220a8c07102ae0c4c47582d91466220c3ae81510dfa16c4222864091d70c4c0388851062623ac4de897b1296249c038896b17360c6447e893b13fa24423f4c053055e1fa2475c9bd1e2a055c038893511d626a24a6c93b051a2442475c94b12f601c40ab8313173623dc4b5848711d5250631e855d0ac23d14571864118e21bf43a58c0704321cb2475c9931e0a249c4d8857f0632182420b8813075a21ec4758b1f0f6a244436082e50c821d743c64313937a055c5d883131e4a01c449ec929122e00440bb82dd1b9206f40dc82270335245e29582df0f250c4e1898f2485a71dd429582d291ff17e47e6855e86272ec40ab8dd300e225ec4d48b9b126a27944a0893d129a23fc4958917062627f603e82af07d92796295894585ce1e4a4a1c75b0ebe1d742b085671a223d14379864092832e6c4a5831312d624ec2438911122a211c41d8d61162a247a49fc7a90c2a1b7432086431e8a05e40b88e56926b1ea430a86dd0c82190c7a2817502d6395a485cfaf029e1af2395c2e70f19055e4de872b00e229144cf894b02ae26a247ec52b18d10a3611f8319055e0e620abc8fd00e22144300872b11fa0a340388675126a1e4c16c82e51736055c48549358c021e6c295893492531dd470a4915847e0acc59d48fd9e4a0a363958071148a0a34168828d12d627944a1893f12520b9c4a0894511fa13dc1dc83d7177e222416e8a4b150a24524f2c9a9133e0a3417386010f3624d24bcc74d0e961b8c396428d851a252a487c17d1146243c0dc428d8e5601c414688510f2614ac008891892d308c40dd81bd029a39c40bd839303f62fd248cc231037606f40a6819b042e08543a585f107210a363958071123226a43c9852b09de176c4b4895f129e2bd44988907090e01f411f830105660f5c14649698f361e4c295851f0c0224d664e897b122224ec1eb8b4e923301c4531490f82b6289a395cf1517620b8c4c988d30e5626a2469c07114911cae038872b1106234c3ba890f112b22544de490f8f2613bc4de8b9b11ee25ac4cf8c9d0e7d234e038878c912b15fc4b5488380e228cc16c875f0eb61dcc3c985610aba14bc4418e99082a10f421b840f0e861d34106872c81e300f4078806a9107320c05d80b502360e323c4c2350eae27f413e472b8e562ec239fc6010772105a395c2e300e208c431ec5d30c7a16c22e9c4490ba518f608080fb0725174e220874c82a30ce407f8c8280e301c45ad81508ac70f5c23a8a4c8a9f010c2a740bf8f1e02fc297454f800e12a4799856682a301c43d281510a9e16345a08f490f761b9453f845b81e603e41d3856308b617e22a7c0710f4a069c0a88aeb0d221f5a1a3c7a5194e3d24228415180e21e941a381510b1a2d043dd873f03fa0a6c5db83450e0203cc07c8563098b17e420d848085372d042c687a51922296450584431f8e2d320a8c29b00e21e940d384c50ee61a5c0a88e610f12148c00887d713e2))) (q (q (ReplayFast.packedGroup 6 0x8dc7044a018086226430a840d140237ac1e28a05083612042fc85f3149e04e43c188e7003928166f58def1fb63b7c2af4a01881a18543d6858f1a2220340e88f910e76154c1a748998086223e0a88f2487d7344462d43cd8016188420e8deb0b160f3444c888f1e460faa4f9c9a912f6387c4cf48eb8d5e27ca473c64503f6190206fc9a901be19d44cf439f81b61eb41cf8d2a8beb173c06d8dcf15c6002a2e7c025004e398221bc0db0f5a34ac2b08f7f1e8a1da4500439f8bea10dc7bf436b85ce239a0a8c7ad0b1a2d041cf8c2d066a27b42218a0b0bf217cc695852b0279010e0a8825b0ee62f34475815106d601c42e7825b0ee612845028f1515ce32445638c3b008627c42a781f7170d010e3d287bf067a116c0214a059b8a096a4a0c9b70da2267a475c25b02a21dcc5e6894104b515261578b6086d705443b9825b179a0dac78a43a98f5a009c01280db001618dc0ee843b069d0dae1718ae7065630b456389f1140a08ac1b5425b8fae2d740a88ac500e217343eb87731dc62ec42a4825b0d2e23aa12dc7a509421efc3dd8bb7153e03cc2b28421000e00241d4825b17a515263d48151158a01c42e785cd0fae301c4f88549188a00aa771cdd30fad384e30c8e129c9f408c1854ac5958a1f5a6b9c39f1b62166454f4d6f812e00aa663c227037532860bd8cc6920314142898900927b128427184e70c7224f25f8c6fd0c8112b6256826a96e320a40b24b398d2a0b747274b2b85a22f2a56bc567167215824c6c25106ca35ba4c3c1750c91251e2cc89f114fe05d4321493d9a52159a1a5c1fd069523560478ad690cb2cac1cf47418c2a1eb45b88edf0ac905460a8897a8c7b1d7c3c6436b87260d7c6c24151935218f46b9836b10ca05444b58993090e13c44de857f133e2eac022463d86d635cc3bf874110ca1eb4118869705c62fc43c6863d1bd61d743af893d18b61584371832701b640a21b5cf151942054429a87af06d626244ae8987131a23544a3436b92d635cc3bf8741185a15a40a884f106d532866b9894199423c520a8cd731dc605446b9869119d21dfc3a087ad04620b8c5278bf10eba1d7c4a041518c2a054436e869104623bc6638874c9dc735cc6e2cce91e2910366e2840c9dbf0354406440d9b7a10326e2c6e71fe5103630a87ad0dce10547d78dc516e23e24206856701ba3f6a76ac69505ba371a60fc6e7183d3b1632381930c853afe6a081dc9d2f1a444f04d739ae61f5a5a4c77504a22d221cfc7ad073e1eea730c41d0c6d35ce3bf8741158b1eb45d88db10b2e16644f68a9f0f7924fe34c8268927b1eb420d8fef1b3119c620e81d900150d1e03885c70b8a129416c86910f2624fc2f385e5068e08a41c882190e950d1e3968371158902f603885c70b8a12942d989a9017a39844bd8c9d068d129616c8775059a092475e82a10bce35cc0154347933e3d4449d86011b1d0a664a5892705320d1c792869112790a664d4892700e216cc25282990b1a338c4cf89b70ce22c3a252ce61094a18044cf4e618f3626f2252cf251ba6129434b89168e831d044dd4e4f82ee220c663c1bd037208240cd49e18c2a331a3a0c74113c2249c05e8e4f1e292b1634882d914661d0c3b086f1158a1bf2727c69717e201c205ecce9194202f26c7c23f1cf92d7614c8bb093c31d044f087d696ab2d545ae891493c32ec414c8926926b08a436e871b0e891d0618989ba87030b3c76a431387020c4c6c7894b0b8a171c2d98e611352393c4b5860d0c161824300875312f626f4015899f13620c6449a8f510a5a2224525858313c21d04373880d090204e42fe852b1222232c5ef893a8e8317fc3a08f4513e5398673087a50b1a1eec4d486010c1239b64cf86e5136139864d486010c1224d47924d8f9b1e26a271dc52b128b1a5c4a24d8f92960e0418985c50b6608e47308e3b1942363a71dc7a50b1a1eec3df81fd061e08e412e8bb7068a03e4736896b090217f4295897b1c76389a729ce530f1539b63d2858d0f7608e436f8d8f968a363c4b54e61870216cc7304d8f92f6121c6c74e698d2e23f24b4c2e312d235da730c96b12f626f424382390f36363a729c12b0f25389e4ab8b151221253e4a78b15120d298e1138e268627298c4d483131c9e18043048f15126b267c348893513612fc61718231182a175c0918bf086271f5c3008bb10626267a727cce91942265a5d7c74b175e1d12531c9a90702298c4bd894b12d6121c72785b304723c546508b451b1f218c444852c808715940218d8e9c9f252c43285b312d63c144bd89bd090e08e43cd8e7c9c93354c4884e4592222d5449d4a638fae252c1c085b312d62ec44bd8f05090e08e434b8a63168a39f271dc839110e14b2189c69106251cae34b872a996332c45794e278d2e1d12711c011037927862b48d11096632c40f189e0870301c44dd435386a60e0270dc0550b0212ca70ac055096537ce36a8161144926463d489908ac7121c2b14acb8a162b2a6f3c6751c451fa611b87e889bf19d426f4dd98f5a3c7a6e7c7ad1ca133861f08ce099c71e8c7274ac195822ee47434afb99c62bea4a3c67f128d1aee27986ba9323264400e45638a0a158a6e4c7ab1ebd37163d48f6e8d631ac47da4d078a4a341a502c54f140933061ae8cc09b7313d47b54d5989323d1a403c6af100d) (ReplayFast.packedGroup 6 0x1a2c3d687710bea002412b8b010056036c186815307ca19a22facd731b9e01c434587ad0ee210dc00584a70c7a17d41d086370ace1c7c06a86650b62082422484410e8d18f63d6855d0ac2036c1e483a1001510de6e787ad086e2ffc00580d51b7a29822facd73113e01c434587ad0ee219a4331800b0e3e339c25381dd01b6129461283088be301c42f1ca7d0fad12961258a1088e3187c005446b923608dc49844378bea350c01543cd8cd2198c10b872887971eb43b88cab1f66054c6f643c98cd2339c331434b87ca216c00542998c260f9414c8a1c868f119c231866286271994235866885333dcc334420b80560b444c64071808602f43b985c30a3e01c43d6820b158e0b3449e420b808602f42e1807102a23c943b9851f16e5037e3d680de830f356c105836e826325ac4bd89571276249c488831f0fd1037e12c8aaa817b010c3bf80df02620c4c14c8927068e02f2098c04301be1eb4098834b04960c9416c827d07920d6c73480110d2e061a1e4c32513ae0e3409d80f0874f2fac37e4387845e34442fc855d070e18f21a5c0df008604c41a5839f8d2e25a44f280108697010c55a869111fa00440c3c2e3123235da098c0df00861a5c4f28011026217142e3802b044e061c16e87930376179410b874a830f037c0218dd30d2e279409885b30b8a171c015822700220e9c3d681871ab63bec1088a630e962fcc0db85e503f61e2c00e876101aa0c2c1878436830f089c2e385c50d2e36d40c3878b0bca1d2c3a68ce7073e06dc12b81c983f605ea0c3c2270d2e1eb43b0839f14c62fcc1e687611a960c340eb864c8263010c06f869713ca00446e98db50262009411381c905ba06ec0de8efb030e05cc6e783c8846b34446ec41c981be04c4113802500861a5c4f280111ba60e9c6da81c91ab63bec5318bf3036e056c0fd8d11003a1c0c06a8dc9061e26a44b58957133e24ec49383b90cea18045b441c981be04c411380250052010c34b89e500220e9c6da83cb0f16129406a8fd10bc62ffc1a581c919ce13440db81fb1a2107263d6874b08e217ac0e48305046a25ac3cb8997135225ec4cf83b90cea1aea2f1ca630e0e1c6c4b589bd175627ca252c7ad094a178c688854f140d178e3d681c91b661582252c2270d2e1eb4531874d04260e7c2f58a0906110f2e11386970f5a1d841cf8a6317e60f2c1e6c0d5003a0d2c80f43cb8ebe1eb46e18560873f009401487ad0426339c1868305036e03541e541318086037c34b89e51ba636d4098824b175a0b743af8793073e0dbc6e78bb302e605a41e4cd1109490e7e3d6802701b6158468885eb045a25e2098c04301be1a5c4f280111ba636d43d6813106de00ac23d87410b1e34441168c1303e207ec1a581b71c0a0c12098c0df0d2e1eb4021802701b604c408a83c90e5a0e7c1e685f90e861d2c0fb8d10879b11f42f58f7e873f036c34b8db50f5a0e7c3c5858f1a221d84116874503e20d2c18543c98086037c098834d01b61a5c4f28dd307921b8c68883cd1b910f2602180df0262036c01386970f5a0f243af85611dd208b44bc85eb0f26173e09589268793173c02180df0d2e27946e983a70f5a1e2c3c683c9045a06a40d18d111dd237bc6958ccb0ed21db433881588793010c2e783c91fc20d3406d87ad0e8a1d342f5856119961ac43b6830b079b0c3c4b5897b12760f34493413181b6009c34b89e51ba636d43d68dcf0bea027439681250262352c3c585ed0be23f1c7bf843d0e85082e105874a874f010c1d385c70b8a103406f86910f5a27940088b390056089c55185e30b1e0354432830f1c9e1d8412c878b00da179c081486581be010c20683a70d2227940088b390b6610de4b5897b1276249c4658910874f103406f8043086e0e9c014836f08f61a444f287410b1e344437e822d18251d063d685f91fa204f42b080f917ed0e9e06f8437074d07266f781d3039212966ec800a874f010c25286910f5a2794008802b044e2a8c2f1858f01aa0e9a2f1c2270d221bf400e8a6302ea339c0db44a59d2e1b747a28d6d15ee0f1423e85f30a5623fa21bc691008636d4013802501b6250c3c584a5086e1cb42c785eb0dfa1d0a252ce970b9e17d47a28af7168510363ba8b2a81bf010c3bf80df062601c414c85c50b8e249c252840d017b02f44a5440d80861dfc1898299124e1d04110c0111671037e02180df0b8a171c432840d0bc6162c688802b0442403a206c0df10ca16cc616840d12d627a44de440d81be16cc20689748e831a5447e440d90ca037c527840d1d0218543d6875f0ec21d047a2855911d60c2a500c58d1e4927ae30a81d1101a1af2432c0df0b6621944ba49e9935225ec64e8f43136e267c58c8de1172921964328f2492eb26a43c1c9b70cf22c3a1e6c7e91221037e0218151079a1e0c06f48e785b2320a44cc52b17d11e0e021889913d61e0c68882e30d2a08ac0ba88fd1c451e0e3af875d0f5a15842ae80d51e8a239c3c1897491cf239c4f4864093d7293c44c43cd9132010c0a88a0116ba1eb42c58d111d0228b4575835f06ba00ac4f587690c460f324f5c96b0f5a3e4456289ea95d7344451687ad15d630f41e64b5d940225ac44c8def1bd6002c5ae835f06ba00ac20d8fdb158a28625aecdef1bd6002c0ec862304ae25ac7f686ff158b1b0438389f2940b)) (q (ReplayFast.packedGroup 6 0x18bc599872709a60ecc34c815f005e039c13549798b1a2f524bac96b0772267a159c2b31219232637188c90e8900be2c387f9005e2d1a4b8c6891a7525be2c78d1112d305d450f495f8eba3b124aec13319a5253e1d083e49287209c26a47478de61d1a49fca4b107624fc258481f829a066a179c7dd0fc61fe440f81c1062a0334179493d890a218a48cc1711b7915f62be87f88b63187c2d849078c2638fa47fc8c30e2523ae50f81750039232e3098c38913f186c347820e911f0e2c1c88e811d3207f407c834890cb19ec340899490bb180c59845ed8f7e17b43dd485b8cf61a0c4d147e993122574296896e8fa308bc3a2474f8ce606dc0de817d0556194c5208bd88d471a8c2b342e982ce06dc0dc822b05d10c06180891a8e83153c73546a388c60e8456b45e58bca1a8a1f5c9af0c062672180c93106020faa38fcdeb0aba158420a80cf17fe3e0a38dc17d15391a861168173037919c600881b682df18640b786428c7b29fc00e87c103f2190a31bc22d037a07ec3a345ed978634122ddc5bb0f7d17963a786a08ab318ec0c945578c260f047098c2b0edd15460998b9089b70e8446b44d987ca198a252c61d0edd11ae294836a8823126c20842df8a52126c6ed806505be1f4429482df1386064c3c844119f16131a1e5ccd90d7207b666c81ed0d7d0d962948be8865b0b74196427789b22d3a12cc49b0b262dd43df84d91b2e132a107c7231b4d082e1f283c8840f06441688ddf178907761a383a1079104c639186be81bf077448d40dd8f5a01c408b81310c3a187c30d80dd01b6048c12c40dd81be03741e580710d1604c408b82070b9a3aa40158365195d081e2eb846908da061e0c8866681bf037403881170ee2171410540dd80e20f2c3b88bcd01be0f2c6b980710d1604c430d861f0c3a1dac3b481170f5a1dc475480dd082200a438f898b1c9e061c1038667152e083a103c4e109b6011c13b8790830f15446128f4a81bf01c41e58771179a01c43b8811707961a2c14a85c5030e11ac01580df040e2bc2235c0711d5204c21e5c1d307961f5a208c36f05fd0f2e08b85c500e204c43b587ad1d5203740158e4f1e4a1eb42c689ed0753282c6f2420f841e037a12cc0250016096417f4387960200aa098c07114fa04c20e9ca7d00e104c608b80710ee204c43458d73035e074c58083870055074e03881170262074c6b983878b8e2ec20e9c7710d1606bc2fa81d3001600ac0a880de83a71dc434581af000e00ac1c3871f041a0a543a541af88d211b43314131822e1eb4038877102623c941d481af0012095c7888bd30aae074c012812315c61ca41f283ca835f01c43b88f25075236ec7928131022e06bc2e387d685f726dc33f899e835f01c43d681170ee20ea474684a5001600ac17d85d71da6338423581af134a0c244f8841113d906be038854d0ab22cbc1d58447035d0bee3d6858d168227b417d841188221592252c77100160e1c1e4858d07422d0417d856483a71dc401581d3061a08641f28c3488d7083c1098caa870f175c76983c885ff3afc186420d841a082433242958bca1e2a0a9c96b136e26c458d899e82a3083c10986648263045c038877108d211b45be411780e21dc408b813102a62f343b8868b0f1a186c30f861d0ed2054417f800a82a305443d680270052002c728836f05260a545a44131822e1eb403887710262054c345871d08f60d1c3a5874303ee34442fc85f30abe14ac1c38fd087d725c44988c0d120d0d2e4bd892712763034488422392d639244bd41dd92be11ac4a74131822e1eb4038877102a61a2c1f58131000a0024580802b01b62b5c250834a826301c408b815307d61a2c3b88dbd05fe002c31e82350b1604c4740822f03ba00ac1af8ae5179d04c608b80710ee2054c34583eb1b7a0bfc00582350c7a077431b83a1026107763458771044619c4578413180e21dc40a9868b1b7a045c1f582ff0c7a07740a887ad094a0f2406d876f04a21e2c71d85ed137a0274092834d026119c62f5878a87d71a2c3d687710e2e32042f883eb046a12841f245f183a21b8c35b415380e229f40a941dd9da627320a9c88f022f1eb403881171ae6054c3b4861f0c363aa406e8def05fe159c44f8029081e077217fc7ad01ba19c46f7415380e2045c345877105fe054c2d8c18b0625154600c8c2285ff01c408b868b0f5a1dc46de81530e3a0d1c331856707be280a0a9c1171ae6054c03887710d1617d41af8bb0822f1eb403885f100520bfc3b4861d0c3e186c00580dd1bde159c21d8117113e07762d881dd02022c7a08bc5f10f5a0bfc3b480710c3e187400580dd0ace37bc21d861b005227b458f8bfd022d0bfe78a82ff04ae01c43b88e8d0fae30b42a882570f5a165c4f889ed0d63073418542ff80e21dc40a985f11e2a36f43d683a91d1a0bfc00546719b6e21722fac3c9152e286c33245f182a61f5c21bc35f06ba00aa1d4c4a904b23a320a9c7ad00e217c43458d731b9e054c2508ea915a60ea412b8f1087530ea42fa41538be235cc6e780710d161eb43b88ea902a61c74189866307be11740058be117621d2c1c1878c82a735cc6e780710d161eb43b881530752095c580802b01b60c1c428878d05ca0e1472a43a99ae6373c038868b0ee210dc00584a70c7a227c1d4802b04521c7c5d7415380e2) (ReplayFast.packedGroup 6 0x3f5472d492f8c2a1b943d187bb0c8224ae22283748cff33bc5d9830f0f462d3c5d2892b10821fbc41f87ed00a624bc3b884ab0f460ee45c9850d16c615a425a866f0cfe301c52d8f2c925f12ac038892e92572c54502892a925f14341dc80530f462e4c2b484b5180e1eec24486c1125e26044bf8a05148e25f25b1c3b9172614342b484b50f761d4c5b14bb38f461efc2d18bc09723111c2614b8780520dba163c2c7127507c603389d8807b0cc43d387bf007a07c45bec59301b900f619887a70f7a1efc224824b000a2df45e0801d1a2e00f469e41f186621e9c3de87bf0892092c6c181f1003a2df607f8d80935f1e8c4d748cd8f3a23325bac6890c2619a25a7cb4f16612dce0f581b695a331e40298ad096af2de45ab8c7896d31a346bf4b4f93de2d3a401c239091e032c03b804b1a4a200c4204b61977e08dc7c04a5d8d2e29725afc59d180d2d762ce84c6903f124430788628613207c0de430386121d9c1814b55953e019c6794b498492371a5a1c08d01120e1c00542938eee138409083c885230a4c148885310760d3459383110472056c177826b037e012412a861f02b12c9649d897b12d624444ab894b09ee2d52578ce85098d2ac6202870f0d392aa62a781010c42191c3218445073a064c00e85af03de1e8c35e49e785fa3c3a47ccc2d177205cc55b48dd89861eec3df844714b121ae2928cfe907b070c17744d989b611c41a384d88adf15bc4de46b18c0624ca243c6b1090e25623fbcbab13791fae1dc899c8fb30ee44f346b1890e2aa2302c68b0ee229ba106c20d15e1177628f8bb086cb0d9455780271cb916063d3859d0b75026624c84e909c6048404c457f84ae1ac22becf9500390d9628d84990ee615f2133c51b09321dcc521878f06ca1a5434782dd05a20784133857d9a422372133c51b093202640138121155e3a4204cce5d0132131c00385a5078d099634b8a4283c312643b984c900d200ec00388dd1b4613a2007c99f04ba1fac43f88a512d625d40f089bb0d02142c3c08f53057a244413384b5001e099402a804f0c62324c659839f8da637da133c96b10fe22943a98c9d0912289c4c2815f02c209946b38c7f0972264c2c08f310ff1003e28587eb0d021e0415e8b4906e621ac43f88a5096a12c4132804f0c62324c65287b10fee23e400787d90bba0fea0f0c97512d6267c43f8b2503c2099c4c9839f02be058434b857d096212bc2b5877100e226122bec96b193a31fc4c485231222014c5c985810af90e7e43f899f12d625d459281e104ce264c1cf883d114a289c337867513521dc42578757193a2624291891116c20aac77544af896a014c3958910873f1d4c30184b1136215a42bf8c071379099e0f0825d16860e7c4ab41e1964a25d44b5899f10fe22944db82fb03c2264c13389bd20161b4431686350ea6181c302816113c612d20f0c8a512d62c6c4d8886b10fe11d455883fb135212bc6498a270da61b543a98e1b03c212d2257c00d10fe22940ad815f02c2349c49d84af0c5a1d4c70d84b5189e0782257c83d10fe1b0436886d3137a3e743d18569095e1f043fb830f140a003a558c96b10fe2294325860112fa37cc0388a270da626140af856b1f39099e452896b133e2c6c4d887a3164a25d443f8cef12ae099c558852b1ca635744bd8b510ad21a3c3dd89a90d8225f2592c96b0a1a24447a884ef1ab9099e3f5899f12d60dcc5a489bb12ea2294187831f062226f44a587a701ba2c944c289b705f6122458d89b104ce14144c98b31169f1efc3768bb884cf0c3c43f88a5096a12c4133856919be324a5a4c25d0d02142c7e08780964b0c444a5831f137a25d44b5887f168635cc4c989850a0a2c925a1cb4312ea25ac1b98e3b156320f443f89111c4e014c2868ab096870c7c18889bd1b6a252a59cc1a90f1924161e983d513a92406480850d12090ac615882370d0236ba598c7a70f7a1eec1998bb8965f18444314b2b8a9e3a3a58fc7710d1e1e32580cfc909692bae1e283e5097e2122572c3a115af0d1c2104a1b837606e4115817a938f184c54d89c706c6286a566c76b0eda0eaa562c1ad0725015e02b800a92db30cc00e44878912121c4b64ab5831e08940dd4aab9d323b6c00e4a638ece1d8c5e281911bbd29064cf8c9d12d625d47a189e6943b056c48585ff0c6128263dd84430bf9281e29389748bf7118423685fa93e736845608eb685b3019c00b82d913e6282450e828102e2290472d8a06945b12745164a41899a131c1e08a2d893e002a50ec9f31412019c00b8a870ed23b52504c2d90a4a281e033801700322ec42288bbb1b5527ce16c8067002e1db475083c109962eec72d8bb085b327a4033801705b2382c620876d1d420f042658bbb1cb63c524f4c75d0ec23b524ebcc131de1270e2448984935f0cec3de49a58f7a1eec4d1c5a108a126564b584ef0a1614347a889bb12221dcc566498d8ee22d7a4c5c4e7011a00aa4c4c79302570b74493812b0f15232e125827d1b96019c283c1fb00390ece3b886130d0e0c4c465415582aa1d9c3b0876d0ed60c4c33287230d56330c015402f805e26ea073c34d0276334a017c9b7136a3adc6748c2912f21e942c68aa70b86176c2d98535127626c44cf896b0a0e32744bd8f53124e180c361867d0f0208dc46d88d91146292c41d8887165a))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c3944533822a32f42fa441987260e340ce8dc10cc90f7e1c4833b05aa0f7c7318d8b154e11245dc8aab01f62ae461443df867600bc0358eaf01ee36b41ef8ab90d122f0a1efc33b05aa36b455387630ece362c6e3806b1786086c55c41ed8f4a0e240bb815b06760b5433781ad07160d340f6899f1f860f7c46d88a312ea18d21efc781056f244415b893a83db09744cd890d126e26b44c1896712921434301823f0d9d04be30d802b03ba224a017c2d50d8200bc0778447087a110c2248a51083204bc375833b04f61ffc0b4800b0c3a12741d584c300220f7c76981f10a662ad4015857d03da24e22bec1351c660e32299c2d5067609ec0ad87ff0cde1a3c32e85330ede23e45a08795133e261449d894b136225ec247823f193104be01780ef088e112420c8a5105aa04bc0c581690c3e056421186250d5a391c4da44238d1a08c40da441980be127c265412f825e00bc16a800b093a19b4032827900220e244da868d19b90e263b8868f146507c675e8eb4825f00bc16a827d04f6017c0b4800b025e1a3434789b4825f04bc0f6c771146504be017849d01de111c16a87ff087a187422484c304fa017c13d816907563b4c0088ab507be00ac4da82d51dd63fdc29940ef85aa310474c857c805f0b54126824f005e002c09780ef03da0f04223864d15560194139866083db03bc017812f0eda0b545288625046207b422484cb00ca09cc71141ed81de00bc0978a510c4a193416a8aab003a01940d9c0110d4103be017812f049e0934005876705aa29dc0778a51178607b43808aab03f601940d941ed88920e220d9c1ed0e0103be16a83c1088e2f0c3808aab03f60194330402f8ece0b543468689005e111c0d980ef17862aac0328a85154d03be0f880ee83671a2422383c70d1a18946cd88c101de196c0328011186500be127824d0eda00bc00d843d0892132c032827300220e240d98acd001506ce344868d0c4a0b5432f8659036608946ce43898ece2a9a017c6890d1e1a341278249049609343b387610eda0b5474c83890c4a2f0c38087af00162aac1158065002230cc32f8acd0832108c4bc802f11d224e48098b0c883332f41c543899d32093c12682d501de019c03289d9003a00441158c33031e197c0058acd083200ac1c98115111d04be0778273049a019c4ec806500be0b540058661025e0e22330c447071300740f6c01115b104be3b0861b041e1db400d843d1b3a0eac3308011037103be30d80ef071219b43b0820f025e399c0f6466d85aa09f474d854f0caf111c26543898eda127c42541ed85aa398c7b88e9b0e0a1c5c6ce412f81de0b54731861b0f461b944ec8c530dd62eec570828319063ab4465876d049e002c0a784cb073607b43348721033a339c097810302360e22077c2d51cc619b4077865713b2314c3758bbb15920a0c08188cb035a0e2408d83708caf19b4344868d05aa398c30d81970e0a21c422386a90cae132c467876d109712747d88169001519b6344868d05aa398c30d80290e46063c33681970e0a111c265875f093a126461c466d9cc6186c62986eb17762b84641876d0cda340426540ef8d1a1a3c344884b05aa00ac39088710f462764629837f15c203bc7568b6f049e002c20c8c2e90e31a2434682d51cc6065c3828d9d088e3ec4265886d82d228b2425c2d51cc604d4097813313b22aac0cb8447099a132c24c85328e3f00642288c208c1b1ea438f43798c36183478c89b51c9a1c5c34682311baa2fcc3a586dd17fe1b8c23d813906f22da4332875b0eee0f9400483a11426212c015821112fe2af40088be3036d212e01288c903b50de630689b51c9a3c6438b89bb0d1a375436e899f0d022ffc09c82310e9611ec3718bf30a8226f430d817d031e00ac464894b19462f5419c854f01fa3d4c1bc875f0eb61ddc0f686bf12f6132c62c896b12ea2f3c6dc43798a821c5c3468dd517fe0ce47a9892701fa153c0c586dd1ce21b8c1188bf302721d2c23d818f00562324651894b02fa267c340893b0c36198c1e7887114263a543d4898506f225fc48885171a5e25ac4248f3509950de61a683790246311c0de85f71096003400884ef140e21b25eac93b04623fdc7fe838f1ea624441a685171aae311a438ce4b1b7a21c2464ce8106be0e3a438cc591c95183630d89bb0f46183438b868d0dbe23246ea83bf1772301a306c9bb1d6e33bc61445418ef206443468ba48a7f0cec5d943098d2e14a46e98011061206ea282c6010c4e26142b58489095625d42828045082e1b045f28798885312ac3d78993112a08e418c879b12f632747828e1710f621fc443885f11e21ed478c8a7d00e226a420b89851892182c3048a2f0c1a14fc2a08cb70fc610a4438468b8d161dc4172878c97a732744bd822313ea39125e7c96b0aea2612298c5310bed2a0e52c838c8b9b2a0c20d87a90b9a12842ae80f50e42186c608888d1b3227640cb4ba58c36348a5b1c75b0eca37a2598c2c519710e1e3b18ad30eb61d945c084e7011202341c38ed280d31d941f38aaf000e01a2561c6ef158529e613c87c2948f01942938b5c8d9f1d9c3ca848914462a941dc881110461b34367830f082e1fb442a82ef0aee289c0a28162930316743df497f85c229e24bec48f02210cd63d38b3114fe168c19a87be922f1d7c48b8fcf00ca) (q (ReplayFast.packedGroup 6 0xcf471a43e584523bba1b6c13b15750d9e2ce87c285b70b6c7bd42ff86761f0a148c77114e109566248b0e8233269408c834314fd089e34a8a6e83bf1b7c4d7419f83be089c348875b0f1a1bbc3b186410c861e9c3e18bb7078a0e6c0cf8b74844f1a4460541df8d221bbc3dd87bd03be29642208da483bf1bbc3de87bb03be36d407d41df8dde1eec0808691176e0d141ba81f90c2e2bdc5d341598c262dda08cc7bd0f7e1bec5dc40978ee22f3204ac75d13ad02461f28ea7153100fe346899f0ef215040c889b10c06046464b8551124e021c16882cf059226ec4888159055201cc04b8ea9012a02444bd8eb90a06199c1e7803f12962d1411c8e4d02ce3274247901d130900fe0c8868d0232325c3bc8159055215042a88087059e025c75480911d72199c04a803f0c3e1d8c72182fe812f325c3bc82a90cca3ae404b8c6682cf250c41241598232325c2a880870592255c16889bb059e0aac4cf89270a8226c430181910ef21a341a682270cd219941898da90bea1c1c5de8ec10236252c5a2823906220a441b3836d085e2c9c135815b009209540ac81df0022059a217c3cf1362180c41f8839117a1fcc17882ef0f9207140e081c3137a10bc4c28e730d4510be63684950a7614f422c8c61085e1a721b6c31104720d34411881310aa20e41778b2704d606fc0ad804902b209521b3c957062208e424288231026215441c82ef164e389c0df815b12d60564516429184720aac49e8290844f1da408c8c970aa2021c1648957059e244416889bb0556267c49385410a2e1a043c088db044e0d9c4a58b450521089e2a88119192e021c16782d113760b246cf89bd0022187c0c8868d1d7218dc0db82270bd20db231bc68d039206a43a2408783221a345e284eb023e377c75c8ea90c3e199c04a80871d4e004431b817b0371154608c8c9703221a341618eb11d6a3bac5318ddf13763aa404383a300223bb21d1c9570faa27cc4c9411983221a3430e8119058609246ef8eb482331a343bc81910c3a19a41f0897b0cca3ae41cd83a31b5200242a0899f124e15444ab8dd3137613fc4dd86810231022e167808a8aa3064434682310592286c1b18423002239c42a8411992f626c430183730576367c3c089bd11b6236441d8119129608e46ca8311193a123c1358985009234fa08cc7a704a22ef4154811905fd16a6004861f18cd15f615e82af1376374c49d44f189e2264c57d875b149d13c62be8ce90656252c62b8a590df226142da84f10912293c3ae875b0ee21dd43dd8a0b135224ec22283d71cb2191c304890b136115f667489850b6a133c2558a4f146e1d6c3b887bd13521bbc3c14549822a044c1544533804e2e1a1d8c7df07621f82284c23f0c56311a282c6b708ce1af227ec12300550ffe0318101098d0fce2948c6887e3009c014836c857315ac4c2421b99c6268c5d941a3936e267c4d886c3148104b6185830502360dba07dc0dd0ad216a43d3803d01f6086c15c80ad1ba604b406e85a9007a249c27e856917a504b64b580dd0ad216a43d3803d01f6086c15c80ad090e1a5c6e982e7163e3c1449d8985124e25ec4d48237163221d4444899f119a24bc4d840ad92d61a5c3b9878b09de1e3415581a31ba6264c4ab893b124e2444029812d130a0ffc440888514961fb440e8843113a02b450285df07e20fcc18787bd0d821b7c3778aec8a03228c5258cb0857303ec3eb421b92d616cc07d80dd0b5200f43d38c49083226144c989270912068c488804707fd068e3b98c6a808f2214421881d1326255c2b4891100220ae403987d71ba624ec10d8a0502b60c3c3de8a9f01fe03d436087730d2e1bbc3c6899f008a26a40238ad30a02068c0c58baf1d7635a2280c1b70e6e1992023c7690ed6011c75444198ee613bc5f4890081f703744c280fb13250c860228af481f703742d4803d12d629f45f2844906562fb41ad82e3135203ec624893b124e1dcc11b832081f725ac07d8509014203742b485a9007a29f45f2844906562fb41ad82e3135224ec493823717a61dcc190c5051796267a07dc91112d603742b485a914fa2f94224832b05c616ac07d8393046226a45638c4912f60c8444588b310ea39b456789b687bf14940e584c7196a0174005421b846e152209fc21b027d0f262538a6085271eac0ec90268507182c63a416782ce2dcc7d5424f8c3a0f84112cf970b923c041498f9683db240c4bb85011219072e72d8eaa8357019c2cf84c6826f2ee42fe412f835e0f22030cfc3121a14344b3405b86be0c1201dc2d5067600ec0e5805b0dd6276437681370e3e018473282831d5a092c127800b07260e3411281ad035633c409741cb86760b541188a9f157203ec0e5405b85aa00ec0f6833b00b609240c88eb11d6a2b247de80af158a377a02dc03b06760b5402d868917860f7c3b3824b154e1124555801d04560e4c1c580b7026632f454b8c3287bf0e2402d82d500760cec13d81ad1ffa30a20f6c76b0c3a187c02b8ae080b700ec16a81ed03f605dc3808e8b0892016c3b18aa683db0cec16a828304f601843b38aa70892007411581bd016e0e4a02dc33b05aa07ec0bb84190e021124616403b867600bc16a86c107be093c570827b00b600ec0fd817713b22a7c00e8ecd1d1611245538c2d0ec607b420cc4190a660e2c112819d0cca) (ReplayFast.packedGroup 6 0x123c0e7454180ca3d8a26dccd91182364c35a43338f4e12bc19989ef18dd12be3df85a71781127e3b8889a8113022475442718ee6148c1b5807104e2127c2e6889f0055096624f869704b214943c982590a4a127c34b82e705ba21ac69c8589197e3d6c3c544a58d2e0b8c6bb8231061200a45d742df85ba126c16f852900ca376c3b08f17124209fa24fc25900d61894238cf151e4a149469c82e303261e4a1c1ca7d04b22634292838283933ae4333417b839205ec00d8a4886031a3c1688300854f0a9c092429b8a520b9c59042598536096403584711c762ec2138c4a10a460234138447184b201c434789e505210a6e0358259075201c434788fd1e290966038877105362f3412c43a9812e01c21c1c06b1761096603882590d1e1dc40358a5b17610c066938383160d096612c80710d1e1dc406e806b00220c0416881911a4e2c1c2d4838383e605ea180c96b124e252c48889bd12ea25ec146893a853701c4035829994fa3c92148c06b1e290966148807080d706bc03541a987260e2c08a8d8480d701ac2c681a880d701ac12c842100e107764db82fb133e25d477c406b80d6001c12c80710ee21e943dd81dd0d0e184c5a68a7f15ae0c020eec04704b201c43b881af01ba1e9453885ec835f09640e9406b84b201c453e825900e23aa40ee877101ba1e940358687035e29fc5cb863d0f82190c3b78919176d06be023825900e201ac3438ea90ee2037414c81af05361f5a14cc04704b20774035838300121f5c03886870ee21e9468f829887071e941c1430184b201c43d28301070736f42b280f3194d0c063438009060101ae023825901ba1e942f681dd008e0964038877101ba1e94238806b172e0e0c1d4447180322f0c7f543a98016129c252438385ba27120eec7a50f76011c12c80710ee21e9421e81dd0d0e1c040fe87be83bb077426d847115ad077623387291e66009475481dc84b309645ad434581fa07e413c834484b31e9412c42778f2a0e0c3cb8b4504b32df406e82770f7e14a44f683a904b110861738b1e853b0cd414e438393621e744c242b9857225aa1bacecf0bed0c0630c8edc853b03ec3d38e7e852b047c272425b8ee6293c3b9869514b606a602387d6833f10143fd4121808e1494683878e808f1a5c02341018472209204cc4e309d202640908e5d099103e64bd848f1309037e585859d053a2d72023c19f008e1d6c3d2878b09de037c28d85250a5231246e987a30f4e39cc4cf897b1362252c488893b091e217206fc0470eb61cac023875b175a011c3d387a5033e1d6c3c584ef1816374c5cd8927129607d44ab8311093d02f601380250e59011e08086df008e36c406f8b451d0e374c5cd819f0dee1efc5cf80f90ee2265c3b980bd090e209441381a9128a27942778c4912c21fa415c83748353040436f80471b62037c5a28e871ba62e6c0cf86f70f7e2e7c07c8771132e1dcc05e84870eb2213c54f833f19360d2a07cc7710ebe131c26587870a5200446c980091941037e6e98101008e1efc5cf8e871b621bd40cf80df090a06a407c80df090a040454f80470f7e0cfc6d88dd30dbe3a1c07986f503ea096c2b2856108ca108430e8b8881f3037c3c580471b62040436f851f0a4a121c14d85c700e2171414a8eb915b600aa06fc101153e011c3df833f1b62374c64d86df168a1e2c3c682ab0e563a1c5cd830f033e03e428f852501be20e4422881307061ac418040df968a326c5cd80df0a810e0e5cd884510260e0c18040f982022a7c02387bf067e36c46e9878b09de1cac7438b9b061e067c07c849e81bf02b406f860312a2242458a8962893f249c4b589751c4e294c25740f982022a7c02387bf067e36c46e98c9b054e1b7c5a2872b1d0e2e6c07c80f3173e1bd40cf901d04ca06a42e88769093a127c005809d024a15444cb85408aa316c410545418eb2213c1a541a98996364c6f18b88815b32a448d404782021bdc5dd89f1033e1b7c57c856903521e343c584ef175a1cac07d82d1179a150405685b3124e25ac0fa8975008e12ba2a0c48718922c9229ec94b0472249a1c1c60312e507d64e1896a8353040437b8bbb13e21dcc243819f0dbe2be43b887750ad23c1407d8374820306a43b987750ee21eec3de8569033e07d400d85d30b42165c2d28487020200f416e879309de0dd64a5899f12d626a449d8c57047e1cfa080c231020203ec1a241f583521dd43b883750f761ef4080801d03de07e40fa8745182629242c683831c7619c21c1c20903361cb40048b8283531eec3de810103510dd63dd87bd02021d740d4c78b035200740fa874d0bd629220d4c78d0202006c2e985a10b4a0e0c07d8bad0689067e34886ef033e0dd43ae87630f1a1eec3de810103ea007422281a9174d0dd637786910c820dd429dc92b0f750dd60cf86910dde190c3ad8b38833f1bbc348874d0e8a067c0128219042e14ec3208643160a056c1ba87670eb61e9c561878d0f160aac4eb8a5b0a4a14ac2f58f030f86001c1878a5901360aa464d8b9b124e09a441c8845069514ee37786910e9a1d743b1878b0f7617ac2e98a48833f1bbc3488c130e8a24bc0cf86130e59067e377869118261d143a6892f160a0dd43ad8ac30f161cb44eb85250bd6067a104c21704121d1222ccef31a0107ee22481fb17fe1bf4381442f9772))) (q (q (ReplayFast.packedGroup 6 0x24ea14ec6590ee21ab43c682dd0466255c289897b0d5a19643b889bd0cd6244403e878d055628ec4b5870301f226c413b8927046e0fb40ee8311053a252a381c06b137908ce2c087d683e71dc4693870303220b44583876b054207cc119472b801609f2289c5130b030b8c3568b4b0cb1144e35686590ee2144c3c8851f0fad144e79282dd0d5a19642c0877114b601ac4d889b7124e24444c9825b133e1b0c30182fb0a26290c4b581f50e53014c3ec45818cb21dc43568b6c817314943c7859d0f4e16044c08121099a02e44f647099146292c5808630821f01ec08746ad8d1e19664db8709135118fe3d18b4e8bd71a1c632451b8a36147c4ad87af1e0e0ea45d845a78efe19cc274c379135113062608e4f0ac21594232802a8983036c4fd4365811e1bac63d8d4519ed0d062de85bf10110b36166828197760d0414042cd82e20b3453f80670686132c31f83c10bd50b361b282cd08b229e432344598c3219621b2c17109960b361e184510f850a062d38bbb14fe05e416682810ed63a841e08646859b2eec0bc85a714fe13043238b7b0cb1078624c872b0a3e1dcc0f089cd09d2172c16687371cba1ab2166c49903c227342e582cd0e520d9214bcdfb1c1a0a5a1b2c72b0a3e1dcc6df88491c8217f4779848083c3147c24c872b06ca078416686eb1c821ca422c8dbe86cb126428f8d0283c3290c39581e10d1e0d920f0c51f14861d3c395868f03c11d3e28f87730e7b0b743c747378932147c3b989cd09d2172c72e8f5d078e1322395c77311310dae3b9851f06d51ca62ce8f248e4b007472d85f3087e130a390c2191f1902e605c8a08820318041dc8a5702011c7e5d585751be90c862778bab06410b3628f82cc8e071a3c54d46ed8a4a1e4a269c48f0b7e01ec26946eb8ef6172c50a42058caa081432846e9858a1ffa222c01908fa111469b4193832634e2373ce5b17b51b9624784ff139d18d63bb86348d9f04d439e847d1191118e23484630ab9061e34681868d633ae454b86668d5f1d14609872c8d5b166c5d146ab845e396a120ceb91ae23ae401582290e8904be1208b2e81131ddc3558f0109c60234044812e8d571ddc3b489cb1d751aa6220847e87c70f841f1877716851a8e1248f988d433a641c6838b02721a46117801c8ce31d7c66646358a320f8c271439f8ff20e7c0b08634885b1e8c53b43b1802610d421683b11c7919b629089c886031a346ea42d3827625fa103c61b0d1e081c169825304920044180466b8a561e2a332c11f01351986292898c8cbf180c552465d8d221e2a32cc6170015193e2578b2b19c518f62ce85250ebe1d6c46e46378ad6158a147c7550c9e0a3a136c15f04da34c2165c13b05960e422f5cea1050117a675d8e0f0946063467c45d78a3217da2e8c7c302ea2ee225dca4702e312ec0b88a2c8b9b1a244e38df084db1d443a9875704d916c6419818487633294317862d02be0ec22d0c5e50d4a1c3438589a68ab704d42fc4555847e1f8c3ef88091dee20f2299cb5d0b3a018c02f8a7f039605bc02c44dd8592298a26cc527098e017c02c44a9859e298a240c48108ba17245c044a38a423252179c79f05e51276300874e890f143c56843df945a0f7a1d9c2371a990dd63048ab08627094c46a42979d763e82127c4a3049d03861248b3080bf127465a400b80be002a068c0d10015035e06b800a80b3016400540418082002a016c02d0015001e00380e0813b001c04e4005800a038204dc005013506562cf884901ee0dd2040c5bf0102343a0aac6dd0dca04c40aa8195052e3c5434a840d13ca121c4d48985137a25ac4bd8575124e24ec488822307ae21ec4438bbe852f1b9436e824d8ee6293c792420b80a614346af4195832a1b9440686e70dba3c542cf852503ab04e467d41958dca1b7479241558dca1b7479289e90d2a28ca0a8c895132504c637286dd00da3c52069c77b0e4a37fc005406d8dca1b744da805d8dd234443d4880d0c2a017400280070952034c2b08fb707be170c2e380710ee21a1c105405d8dd234443d4861500ba002c2538deb083a35541ef80710ee21a1c0a8813080bb203402e806d02aa01c4033886a82ab05c412687a90c2a2844343849b13f901763748d1100ba1ea440686e70c2a19ac067886b00e21dc434381550ede156c0ca87211d2a0c4a036c6e91a221854036875f09361284038868703aa157c35584d883ab1ea42e385c50aaa065601581d5026101b63748d110f5220342b285611f6e316435585c30056065403889f900da21aa0cac009032a0eca036c80d01ee1ba46888fb70dce1b7403685251d91045e729892680bb1ba440680d5052e137406e849b1cea045c4fc886b07be01746cb829289bb1b9436e89b4865f2b8c7608a18822f045c40680d50f521ba424d8e750aca21cc20e86af04ae0c341858bf5170a048c54384dd0bad045e40680d50f521ba437286dd1e9e045c4da4297901a03543d486e90dce0cbc29982930d5e0a5c2b383c91d250a5e374880d01aa1b9c19782930f52092c7278c0500562f5c14b45338c2a307c7f842978c2a092c6de8d6b170a1b9c406832f1fc6264407f8c83052e14ca12bc257185514b61ad8bee85130cec01d87bc806b1d5427983d709122224457852d145e135455f86550b7e00d41448205010515463838e1c839f) (ReplayFast.packedGroup 6 0x6ca119c2dd0b9d069e2c48047179a2ec2098cdd314ca1a3c7bb807080db23bc00540438086103403689b5034e34444dd813100da26f402186f3045a367c609874d05923af42f78390834f01b478c413180da3f740d3406d8b1a16641198a7f00da069c2f58685185101b64f8859914fe1e9412681f90f79010e03681a7026226f42c685930b3229fc021413180da04c43ae86190c2a096c038800f1cea16442c4846b02ea08b400881b7033600a410b847f0e8d096e09886150c2e01b44dd89b30f5e3c646cf8d110b12162c11786f30e8a1d3435785ef04320f147a686488263096c03689b300e2003c0988e7484b701b412d87af12de3c6212dc25b00e10956807802a80db095403689bb077e0954036858d1c9901b6309869504ce34444b78175001e01b476242678c261a544a38bb084b739d42ca896884ab184c12a868512de095404b8f1a84ab26dc3e98a7d137504c60ba81311d89069e34a81a6849b08cc53f8648846716342c989f10df608cc3098043808626ec57383be846715644f886fb0f4a24aa113c68d034d071e18b81c684430924793420b8f8636ac0338a7e83e71e8c32741dd8c0e0914409405980b2132207fc1f901fa007205fc79901ba3c2a037c96b132625ec27c89b7001e1f5c78a847505ca13c40d78c550f46267c4c28c490572158c5a989a910f6292c3b8861b110e227464685df00e6049c05f80ff0b562f044ec801b08760cac19d806f1cad00f601e88f680d701ac3eb41b18362003a0e9c00f0fae06c662e8f1481b311f406c4117933e1a1c08b4193875a189c007875d0eb61dc426d8551135105e609a88c882430eb43d5862703ae0f2c38387231c3a26a206cc59b1a6d030e023863f001d02e662b87990666252a03dcf39060901ae0238bb0807b03743cc400f82f200f447888b1136226dc007825b00d625ec5278acf193d003e0bc80c3124e00f447888a5136226dc4cf800f0d862c6c03d8121017214945f4406b82f200f447888b1136226dc34a825b12f62b3c4d487710fae05e403580d9147625aa0bcc17912f600f447888b1136226dc5678299135105e678a8179049a07820bccf15137a030c01e88f102f226144b5892710fe003c1b5820b122105e64938071001e1a1c52240c3818605e411340c3807a23c445289b1136e267c0618b1b12d6099c0f08192818726c401e89b705ba23c44588b1f0185064e3e589bc82f300f447888b1136226dc3b88773018726a4567897a807b00f44b580c30a4a064c0e9875f03561dcc3b8876102f2096407c81b101de245c4d0801b0b661c920e9c1d3032506c60d88f24832706c44de89b7007a25ac06185250f9a255c51081790362189401e896b0186149449389bd136e26c43e689571ca6064c4c2866f1a3224ec11b899f0c0607cc13b87710ee626a44be897a836326c44db8179133e1b0c01e896b018614940ee892702422fa405c41218b3a1d6c31e86710b7617b205cc5251ca619bc2ce878f0172048415581b112961d945ae84c300920eb450688ab108609ac1888d4683bb030c01e896b03a616743ad867113022694223845083a700f44b580c30a4a1cf20bcc03d12d6030c29281791472074c25d8a750441074e01e896b018614940e94179807a25ac061852502f2074e49381a38d2a394a0bcc9bd007a25ac061852502f22a547864179807a25ac16c80c30a4a1d7c3b081cb1e4a0cdc0bc8e10818700f478a807b932625ac4d889b703e601ac2f189a90c12099c4bd80f9189219e41eb84f9171901de03d807713a900f6255803d0186068c3eb8a7d136e26a4171878d0cf21dcc12a41a3807a0a42061c03d052200f42558993057207d44d889b70d2a267c361866f0d1e26a412a8419008900f625580c30e0626f44c281f501b21a5433784ab136226dc0f98277133e1b0c301803d124e04644888c63127608dc0ee41198a1a1ca201ec9b104ee00f44a5860309562c6c1dc8995114222a445c87ef142e374425881c1038a109c203857708a9036625581f5130a26c44db81f304ee29144bd81a3066a03643ad8771023226a429e86090cf225f206cc335129612ac06c8a451ea225ec4ab89b104ee1e3433582ab122206c4206893b1936245403e8ddd109a17fc3048827135213541e78663079a29c42308b23124d06c64a5823f058e14f20d1c97b1362267c30189b70d8612ac0fa898503e609dc4ba82fb03463d4458d8e1f114222a44d488b9110e1fbc3b88dd11dca19ac29b89111c8a014c494892681b326c44db81f301b229144bd84f1133e1b0c53e81b081b326c44db81f30d2a267c36180d912f61a3c0d8ce1f135103663b9851f1441030e25589b1136e09dc3628f0d01b21ed418781d301861a5425581f5148a06c443d88ad148a25ec4d889b7159e29f44d441b191fa24444bd84f70956088c25989270092239c51940c389563c340e981f501b226c44db899f018623f448889751636143458840c389563c340e981f5130a0c3c06c89b713621a3c4d4899f0d8a176c255897505c61c7c5ca8045064222a428687ef122212dc09d8ffd009206c406140d99e1a12ac2ba87b3130a01c406e877104661a1c24f8a4510a223f451982ab12f624ec5cd891101b2249a119c57504b226120f9c1f30b023c320f9c2330cb21dc435687070cd6004453e829d03e6)) (q (ReplayFast.packedGroup 6 0x1bf43798fc4801b003401880131dcd00c60068f088027069c4db8231018e00344dd81b310a61e6c11c825d00260aac15e8f53122206ec75e834d045a10ac5598227028a07944c280cb041d004e0d389b7046200344dd81b302b620ec18c823904d6012403c899f0d260284488801100a606dc06e896b1276004c67f898500622bc4263807d091e28b45ab818b135100c634982311cb6167c3798a1f1baa08246098c871a35004e03c899f10760c6411c826b01422444029896b034e26dc0d9815b0f3623b400689bb0022037449d8693046206dc0be80e50bb6031c45d851912f601f46fe884f11ca31e44d48379190e26c436087b5002605740a3814510c61a9429c8584802706cc0ad81a7136e01e44cf869304620c643cd88ed001a26ec41d823904d6028400881b7122205f406e893b00a625ac28c897b00fa37f442788e518f226a40c78613143e04e407280c515de12f40248103040e00ac0828c870d821ed41bc89b10a2e213441383d10062031c42980e70aaa004c229853905e502860d389b700f2267c34983190366056c41d823904d6012411880c710a6292c09d82e105a608b40da834d152e10ac08f814503ca03040b284ef0a4e1484417896b193a160c400407986321e6c0d9815b001a26ec0d389b7107608e413580e50062012411880c702c2057c340820f00f2244409d82e105a608b40da834d152e3af40be811f1276030414584ef1aad01e611c879b001a06cc0d389b7018e057c41d831904d603940188161041e23b40ad89bb0d0208c405080530a2e00444b58781037a06dc46c82c902fa211449d8dfd0516033403c835712f63a140588519049a1ed409a85cb1911039641d8319047209ac06381a7136e00344dd81b310a61e6c1788c0f069a06fc0a2820103ca0b4c4888d2500a625ac072820f027204d41a682d3122208c40ad80110a2e06f40db82c9070a24ec1ac80cd12f63a1428c824d133e072c37e81fe849b05f4340878111c2236445988451bfa01cc12689a9031e3acc780424d920a2a72107c8a30cde089c349868d041e2612072c83b04d60b4c488805312d63494024823111da228c1c8838f059224ec072898501ce19bc349868d041f267c4d487db05060edc4ef40e7846226ec0ad80e7019a25ea073c231040e24444dd80110a2e06dc42485690b3e153c3da8dd50e0e339c073899f143e321c30a80bc81cf26ec313849d09d22eaa072c2311376089c2c480cd12f6170c2eb40cd922201f4281815b002206dc0be8dfd109a213c41388e507a21e043ee868116e1031e0d389b7001a214c41d879b06321ebc11c8ee71e3208c4063826b1652039448880e705e1031e0d389b7001a3b9c11887af1e3226ec429825d05560af47a9891103760d3475e8ab3045a031c113898481631b5c3f287fd016220843f18863092a03320d9c00d04721e6c18c883b173a09bc02481b3041e26ea116c13b040e3fea107c7af1e323b9c155825d057a3d4c4888231174206ec09d8ffb1d7a081c11386930d1a03e44cf8c4d1351081e23d8c130e9630542a784d0837708c416541b3801a26ca0d3c00d0f5e1cbc4da41418c2a3b12098c6931ba903763498231059206f2058c1e7105a0372006c0b1001a04c43cd87af047205044cf8e530d2e1a3c78a81e1135203e462640b1801a04c4476879b063202c44cf898512d615d43da86d1136e068e34b8988816300340988a4b09de26144b581f50aea25d4258400d826223b405887710d1e0e0c0d18989034e2e94006818b1b79069e4b5899f0f360c644db86d10f6a3c1c28d852b040e25ec4ba894c801b0e0c3d48771113e1a3c00687171902118c0158cc30c1a107455641a381621a3c3b8800d10760c6411c849b0282069a058c131133e003445189a900e2180424d8141098602c4729414190761ebc0a0413190761ebc0d181b3026201c40a0c5250a52264c4888f150afa28a43e7815b0282255a098c1a3026220ec18c87af04721dc40dd852513261f3c53e8956837725ac0a8852b149e389a098c1b3001a068c41d88ed0f360c643d7823905d61ed4360813100e225ac2108a7d1c4d04c634a8525093604c42388bb1099608c41e18a488367068c3cd831911da292c3d789850d2a06cc2b787b51e0e2ec43608095846202545e641b38a4a147c295896b0aea088a0d3c791098e0aac5f341419aee1a5c17182310a52388a098c04904de056c76286490ec6185468540dd8c523432037c395072d010e114813b1ff60e442a78f3a808309246eb400d80823ddc02081311276010c03880dd0d1e1dc44a58989001a244403781af137a3c544b5851f146625d44bd828d124d01be0208a010fad0036038868f131213bc021804112d626dc2b482710a5625ec4c9897505f611d45da888115aa0fec006806e808304c449d80430ad2011c34b89bd008225ac038860501ba2624493894b028214ac291897508522ec20a0c927008e26f406e894b063214f434b898912220abc23783a90bb9010634b81310086126c73a85950b12069c1c18717012e0a6c3b887a90dc6323c30d888d186e22447fc8141041e1dbc2f885530056010415341a78086267c4d48601026239d41168589008e1a5c49d82650cea069c11981b3124e06ec1f98bb0837725ec4888011055e01f40dd817d116e2cf20d9c69705be) (ReplayFast.packedGroup 6 0x59c4578287153906ee1ee8bc883730cec01d87c080b31da402c41b5945a131a0bcc74908f611f40bc802a8367092c6a74183901220c40c140798d0a01e20d8cb5506cd06be37a87c2833f070c0e0819e82271d6c3b38e41022a044c15141a788d2397a0cdc027004a0f9c004819a8243094c09041a38932333a0cbc2490dd1064e00584c682f713342648bbb16f628b204bc76d012d058e19d803b05121f0c3b385a501dd05763af8a2d031616a20aac3450c8d05465698eb91c4a00aa0a6c6230d79051e0b4803c828b151c2a188bf0ae21ff20a0cc0909cd04b646c888711c222cc68484d482570ee4513862d03ce058a090c2a50cca0a8208bc1170985046672d8848822f11141e3406b80d616b2081c12316c5040611f841681f73aec05bc77b059e0c4a04fc17705aa08c43498883037a06d407c8cfd1f7a027c00880b7101d03e616a869302ee08c40de88830672287c30b8ee100ae004202cc6190c2e0162076c4ff0a16256203dc025004e01ec09640e78dbe1e8c3de87170dbe186c3d186b514162962023c047137503965d7845d0e9503761188afb0dde2a8c3b18a590ba2190a066c47d1d39031e30f8058818b166c68a40c38a4e14ca05fc459099502e63af85271d4a018c0e540b18d021e02053c71d03e102863498aa2812f21b4703409584920cec79340798dba278430d87170d6e2f1c35c875b0872392c640407183de2ee202ec4cb075a287201ec2d5156d00c6115801c801f017400789bd007a1a5404a896b006226244f2840d09de147c488893b12f601e45e5849f13d226a4038892707ae26140298bbf13ea357a03cc05d081a24ec018869513ca244401e89890a3e25ec03e800f137a25ac15582dd05c6249c4ab8237063e0fb2007c695008e24bc007405d807a25ac018897500f21a3c02e82ab05ba0b9c09582e305a2249c488851f12ae24ec11b897b07320c7c18889bd0186252a02ec0790d1e01743c640958062291464e407980ba267c01e8031135201c433a860103ea01e44bd851f034626dc007878f007a25ac01882dd05ce0b444938911023219fc36889bc80f300f403881f5130a267c4d486010cea01744ba896b006213cc1eb8079008e38ec34b8bad137a02fc4888011124e15d404a840b114e21ec0ad88ad0e3606e203cc9a9007a25ac279807103ea261402e899f006226dc0078079137a18fc10d88991296249c4888c5700a6040202ec03d12ea267c4b580310ee61dc44bd8c9d135201c433a8601130a017434b89b7001e01e44de863f0436252c29e8c570d7604443988d3480f315d43688df480bb267c3b889a9007a1dcc7a88c9d12f61dd449d823312d600c44f286010cea0f5c488801100fa2efc1ed890f111100f601e803100f2003c05c852500ba1e3c3c582dd0d2a1a3c493899f03c226a4300897b01f20f5c04a405d807a00c403c800f017201744db85250eba1d7c3ad87750ee61dc4119893b12f603e44d4879307ae19e434a899f0c02028449382370222209438388270d6a1adc5df8cd91222130c2ce8e5b137a07bc0f5809681431dc44d4899f0c0201e44db86790ee625ec1eb803d01f21dd449d875b0ebe00c400780b900ba14944d289bd0da2029c0c9823f0986252c1968e5a80f300c429281a280bb00f405c8079007a26dc02e862705f600c40f0897b01f2028449389a90a4a02c453a893a8163017430083d70c4e1b040188525014e08fc4a580c3065a065c38284470ce23f5a053c8131a66209445083ad104e18bc5df815b12220194703876d0991028602e89a90c020f5c36080310a4a02543c78775127608dc6998825075a209c3388bbf0b3a396c2a78911137a07dc04bc7cd1ffa255a04ac2e705a224445b0893a80f31984018405d806214944cf805d001e20340aa82d9022d017634a80310a4a025201ec0310a4a00f44cf869500f2017400780958cba08cc37640798062162403c85250282257c32e800e80f305ac0ba83de807b00c469c849b0b121494313825919b23edc3d484111986347c015897b02421b046e689e6806300c401e81d2806325ac03c897b006202546248989007a26dc4c986950d1e267c43389a8812b263403840798ee600f40188a210fad00f60188d7700d500c60358a7d006214a4008806b05c600f41188a5d094a085c184403d80d606c4018c96b00d600f4291897b00f213c44de8031149e27a44934079807a148c4bd806b12d6267c03c80470752054462488750d1626a203cc97b12d6264c4db8f15035e29f44c28637135100f6035896b09de264c488852f0ee600f452781af008e267c4ba898503ea0ae44db800f05f629f45a984750d361e8c62a89a910f62204442887f01f618040228a4d07a60f5442f8ad51086252c45386c10da61b541fd8c57135e1ef4493853d061e014c0af826b18c2029c2a280ed081100f62978773002201ac1718bcb1e2a0b8c118869714ba2eb40de814d02f500c63d78695081a394c49d8237007a3c1c5d88031012e08c45e682e302aa1bc444789a90ee61e5c4d8860912f626a4171823109de0f5c03c84a504320c2203cc97b00e232746248816807b103449d82370d2a394c3d789e50a4a147c488896b007a25ec64e82af00fa0fb43d9831f0446255c43d8a7d108a221c40989a9051e2efa018c7af0d2a3c1c04a8bb08027)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c118813515462322230ce9908fa335a1d0c3a11991108e30889e2860b03f40a843038c120f5c0b34131841e1a4c118813100221abc10b81b685670364228416b84620acc21140938eee184c344866907c20f8c049801102d606da109c693077e1d3435787450432084c181830501aa1dac582815088bb18645d443c18c2e0f043204415893231ca207c415081d116636486c70ff11156739811c881f103c00e445386560c0474e87c30e3a1aa2224ce730f7a1eec2078a588297180c0e2815f02fe052a08ec421023a109a222c8bf0ff910ee304870f14790a263048d8e81830b841c980fd0181079e54b8288811f1d6c3b38765011e27240f38c94874708e446942779ce62b020c1c3131ce60e8a041ce0f042a0382000c655040a060c000808281f733e407d409989320262094c68d04ed043e094810e80f7187403d43898eee0e221c2c5c9070907fe3d184ae802f005c0ff44398a6a1762218c5350ba910a629a85ae800b14d400240078a6a001a20fc535083d109e2b28984884315744c2441d8ac2261220dcfa9130910665018984882f16444c244158b322612208c5531309033e067898481ab03544c240db81b62612207c597130910362e38984881317144c244018b8626121fdc58f13090fde2c6898487e7162c4c243df8b1226121eec41b13090f6e207898487ab10744c243cd882a26121e5cdbd13090f262508984878b126c4c243bf8f5a26121d8c7a913090ea621883b0837f19d40df43a78f3e15520cfc79d033d0e9649f8d2c84ef0b5413b409b85aa026a087c5bf021d036600c80d883ab00640ea439d8902120a1c3c51d070d0e661cd8aea82a31a4c47540c78ef2054203dc769018d016e02d807a872f0d8471541bb8c4206ea0aec49902b90e563d188f2871318747684385893218d21c1c2c10d4502de05b85e886eb1e741ba438185aa2aaa1bec56b16a50b3e3d585f084a70b3c12943798b4e0b7a0fdca9f03f50dbe309897086d73d4c16f43659f820b7a15dc39b1e05021e75c808684a7023c05b8ebb04a50a7e2af898484a71dec0c884eb053e1dac64b83e11da23b0427642118ace26120c3c08f016e3aec251866d19f206341c08253042208643b58767192e0e8435f40878d1a06443bc81871db22a6c1d2876b010d0a96492830b05762552129c77b011e0b3c152400f801e094a1a3c00f0f090cde00785308667003c1bc41ed801e07b2030c00f00c10ba600782e8865f003c518432d801e30a2190c00f16590c7e0078f6c8637003c27d4313801e3932186c00f11bd0c2e00789b88613003c4b342fd801e248a179c00f12190bae007877c85a3003c4df42b3836e0b840084293801e3c620fac1f50cc506fe300848f0dca13fc1eb81be825b13fc1eb812c837f218c0df4235801e23ec49b82b312a505360a6879681af095c06b41d98e261f9c462414d8f321e54785814d01b608d412b8a0303b2188c14986bf0dfe0b44403841b086e3ce41b74293801e3c2c175814c846b3c2c0a680db0f2a0a4c00786211e3226d411a8e7b0be10a4e0078f0b029a03543ca854d05fa2ffc4da414d9e161e540a68293079210741794293801e05343ca84a7083a3d542b2414d801e3c2c3ca8257029a0c2c14981d11b7a3d54260414d801e3c2c0a68e4d001e3a0420a8f191432162c787414d801e3c2c12b8795029a106c359830d086e39320a6cf0b0f2a0c242b3855f1b7a07640a6854f05250c2600787951e16095c184832f1eaa3c3a184c1d11a820c2c10c81fd0d7a1da47b242f39ff211b431081d10e7607f41818cf5141d0bae06d8e7b13690b9e00789b4850308fc3158b3e84170a04105427383521f0a036c27300d905160a2856d0a85067e34f819f0d390b960068846817702ec09f42e388922e4216fc00f13750b76203840113bd0b6615d831a85a3188c70040bf8ed20a041e180be859708f43f142c7864a092c16a827c85731e8c60c42af8582092415040fb81f6128a153c8050fea0fda0b2c82b02c90a765608763158503360668e308537300471840a184620282018ca5915060e2c09c8030825b04b43c0429984620b541c5409b849203bc2cd821b052234542f9813505320dec0c98dff03121dec04d829e832728b45408192836b05a413c81b4853309240778231071609ec75e816908be28b45c842918276149c0629018851f149c24c8364851b2224525883b1aa61ecc5024287831605ac143837d036d0a2675c890682af0b540ab428782d61a247144195803214640ca4193945a064a13bc23107162ae46ea81151d7105264438cad115a008c46187150cf60f5c32a88130292060a138c0a507ed09be33d8b6a84cf32b438689d284cb180c372425b8c022a74102818284b30ebc31642539d061d9452385ac837311ec23e90051d322ae408a8139152e25b20abc1771a762d246e38645088e1d9c7b88011150a055c0de81b904620e244da424d845e2322119c237040505ee53f806302f5089e1708c1684370b0423e847b1d7a1a82107c2311ff908263498231074e3752100c17d07b507fe3d589ea83ef247c029890883eb0d1c4a741f19bf6364a0f5c8b910261a7434f8245080e10040e089de81af035c18341e788d20a940918a9683cb185c1ce864083c30ee452a8c9283a7000c2d840e584621a340728662837f) (ReplayFast.packedGroup 6 0x1ebc0aa836b01da255c4b5899f12ea32744bd893b1362249c34086031b7208dc3c088db114620ec431872716660c743ce858682ab0d1c56082771b6a1e544ab84c70311046658b891082130f2420084e280af10cc21a8b50800f180c4ed40058662092c3d38bb907ee1d04002800700ae018a07ec8a31496218c8048a2681bf122424340d99ce60ff405ec40107ee0f242104033806604242d04063a01a03c468b400f801e0d1c5af806a801f018c16f8957001e01ac1a38db50dde0d9c5db859d071239cc3b18b4506ca26c429e80bd135219ec30486e512f60c1467940bd80d60d1c6da894b001e249c2ce86ef15120d9c66286850232056c1a280c3164e33cc536815480c70b7c4ab806310ca265c007806b068e36d45a2859d124e0d944d8894b0a7a12cc18880bd06ce36345db875b1ce61b944bd8cf30a32012407e84c304d60f1c1cd88391bf629cc240884500e60ab449d40bd933e16743608a9f01b21b944bd8cf30a320124261826b075a30c441f406380c60b7a041ca9f0b3a037c5ae84c30eb603dc6c985fd07361cd446b406380d60d1c0318d8d1ce61d6c3b1836708fe1674544800f1b6a2d141b2899f136214f434086030dca25ec28c8083017a36a424e4063868e2a7c007806b1b6a2d141b2899f13621a0430184b3007e03640c48cf300c602f206cc59d1ce603644c040239012008c47f849e832708ec16540c98f4203241a94183847222fc6308835038e1ff20bdc86504b104f631084130d6904861e68427022f106406d8e7a80cb01944ec80fd03fd043e340826481ff18ec0bd40d981fa03cc2658cd9084d02fe3d0894a817b1674007849919e6146406c80df0eb602f437787c301fa03fc69b8297198a11ec03440bd8932146406f875b0b3a130c08b839b013101965e181f080b70f1407e80f300b6132a007c2df068e01ac0c980b308a211f4007812103da2b043db8343061e1d6c3ca82771b6a02fc2ce81f300ca255c1a3872f050a267c488894b136225ec34087810c06123c46d88d911ca1b940ee88bb110e1fc408780bd06a205240c140bd891e092405e85f90b66312c58c80731d6226a205ec127027a0ddc2a4821d0e921d3432d80bc832702fc0f9806b00ca0d1c5608db504ee003c3ca818905bd02fe035859d017e082a0c4c99f129626c449d897b0d02180c11f86e4801f003c0358519056606c20c1c24705da1a9c203840513a905564ab891102aa24ea0b8c681133d05564a5891512f5016e2138c85083900163d381cd0afe016c00241138b6a25ea004c43f0739001e0048d17000e00945fe805a817f114419881710df20f0c05f81550995031e0c9801c81672b041b38a9f00ce2d62032c23504920aac0f9818908a21694035806519aa05a451684cb088e10fc3dd83470906031c059872d0e8606b43a44065868e062413c806500d611442d282df030608d412482ab0225062611a8249055609f4033818900d5044e560847d0dea03643ad81130a3212fc2fc827508ca112a0c4c59d0f862a7c1a341218b3a15040cb852702d2064c22840978ebe126451680970312048211ac235012e291c00787d6898f0ad449d44c185be24444cf892713621fdc34082bd147e283225ec13b0a4e031225dc3c50f3a28b474284850c06110c25b8813046e24ec1ad876d0ebe062457f44b785be236427f878088871e7430182df04ba110a259c2df1d0a0f141a3831300d636d4221c53d0dc904de09b8a5883ef16e44e941a7921207dc15e8d78804f009c0d341378036264c2d28527027604dc22184a086d339cc3dd87bf03fa10841b4841c80173a84744800a895f1dac31186210e5512ae3b68e891459106606a84a717321062099c13304621d34524897f0882048c08d829e894f0ec41ea86210d69058636c81610c5d0a8634682310276299c1698dd5045a3ae439085cb05410a6e14d82d2894b0dec65e83710f861aa479d441183a21cec21b8411069d128e1ee84368943149c7798a8a893f2f740c0860b0fc506065ee86530ca2060448241418a4233e475d82a30eee05021f8c7ab07ba005c6e683f0859f0ec435a82cf079a007224eccf91315126e2ce852715160f0c718446d8eee02241f184e680f71474346877700f62b4c2fa41a584620692115c13b0c4a08ac3808443026d08ae11581fd1ff9117e3098ad287e311d41e5833f87ba10242104327864e0ca40e542a38a42093a14dca59067e0cac54f8ced08fa32f479d84fd05350a861188cd70eee148423e84e70bee030452c8b02844f08c46d281a58dea2a7c52c822683430fdc7398afb071102ce6c88ac115220fc43ad847b00520b0c15082a3034a1abc22f81a101650696161847b034a067423680b39eea17e42f980b30225120e0c68ac108a20b0c3ad847d1e760a82240ccf301fa14645b2866d0566344a1c4c7bb0625046634286130ef229a41e08c8703f203fc08c819118cd09d613f81130bf238bc21c40c784ea1a3453140838a32130c375802b1d72031c0cc8b8b0712045c6808083176d11fe23d871d0d1a1d0a063c6130d0a031a23ac3f307f60072236c47b08da1d0a233c47b08ce336c7ac422987b600aa10bc229042e1d22238c3f307f61a44609874d086e152a19bc3bf01b6103409a841d07920cda237c47b081217e2211c60f084511ae621802a88c7)) (q (ReplayFast.packedGroup 6 0x3c1b987af06d6012c2b483f7177201940f1896b136e24ec4bd899f124e19f411b878110fa36e446d8055009e0eec44b83a5100234c442c87a10645019e677800e80cb1224601404b806a0dac004800f0bb61ebc17d878111b623844518a4b15aa25ac4db893b12f632744cf892712ea08dc5a884b5081603a402783a9073e32cc431862d0d821b543e18587065602fa01ac00f0a7e0cec00482fb006a2b2404a82c1049201240ad804b12d626c464e899f0d860782025c2fb12ca26644d58f2d0cbd00d6007853f0012012c2b48005168a25ac4d8894b127632744cf89750c060402002c5a3001e14fc00280348097003c01d82fe8013003c2ce800915f61d940258519032a072c53f90148097003c0048afb0ece0b34025807118ba16746168b4506e6173442d8c5f0a7a25ec4d48659039d0026025800f0b3a0214679877b00ca019c28c84990986065400485f30bfa172409d8aaf052d019e28c8cf30932167400782ff012a019c171850680cb003c1c28ebd0a321264375802b03323b5c3bd82af0b3a130c679819500ca344c6c882a8810b02142ce800f18ba176c05b8927057a244409b852704561f0a05bc2fb010a01c40078c5d0b3a30b45a2837318be14f44bd8265133d0216025800f0b3a0dcc17f80950d82056c04289b718be25ec4cf89a91aca001a025c59d001e012c24c8519098602dc1e18195018729fc71840b78b3a012c24c85190986003c62e80c3075a0dac17d80b68187167402584990a32003c55382ff0ece0b8c07740b7947e0c82025c071009602dc16680c3127625ec49389111352123c03e8b56816f012c038800f18ba16746168b4505a2265c05b836b1736032205bc00f18ba012c4cb82d100e216746168aa706761d9c790894b016e0adc5a280c992f6123c4e740b7847e24ea025c071001e31742ce8c2d168a02dc1668b9b018626dc4a589b10096123c4bd404b86d624ec4bd892712221a0c03e87810dca236c46c860f0c22211444382031c8a0d043f1804b1d85030e0078afb0eca126c29380ff018502de038800f0b3a30b462e8085136e26c44a5836b12f6267c493848f0c0619f46ca8a2a810b058c0074071801e16746168c5d1ce60f142248afb130207f422d8a5908aa195a035c5b703ed003e007806a80af115c0ec40358f4e0cc43de400f85be003c4b5850b006a0d1c038899f06f21e8c560892706ca003c4b589570dbe1a6c042872f0f5e1e0446d8a4b1076065c4a5853d0622322c71382d9007e061c4d4897b016e015c36d40b78c0220ec451862f0c5a2bcc2808699047a15a452f826a80e31b7c03881a0806b003c4b5850b001e25ac1a380350dde06842448db5136202dc1b2853d019226a446681cc81930d1c01a8db51296255c05b8927062214f41b2800f12d61bbc0d08489010a1a143098159075a14ec1aa80530952244205bc347053a00d64d8800f12d6255c0428347133e180c01a84ef09ea143c4bd89111b6a2d144a580b706ca14f44938311019220ec2568862816f03845604035933e05544d486731362180c007896b12ae02141a3872f0bb6065c5a2816504ee12240d88bd9057e244405b897b035e0f5c4348889115e00d40b38817040a28bc08582a68363003c4b589b1133e05544d48197168a059430188db035f003c4b5834704ee12244cf89a90ce602144ba82c30e1105964a586730c060d9429e892717b2236c451883b10c609b4599872719162cd20aac085007e0d1a070c0e1058a023a071c4890aee385205ec6c1153e18bc31680e313b90246333861d0121021616f8347001e055404287a315820dac05e81af00e225ac49d89a9124e267c24482370c0236d44a587a110c6032646d81b080e31e8c56086df001e36d430a8a370f7601c45db81c7177102f61a380850f461b7c38b861b0d6e01c66038071176502160aa84cf068e003c0cb8c9b168a02f40d7895712d624ec4d8894b13520ad4244823f0c12233440987590a120a0446d883910ae05fc0d88627053a249c1888b2701922c541d182ef010a07040b288148363003c4b581dd133d06be1fb83c908020da205ec197168a326c0aa8347001e02f44ab896b127626c44a58489056a08fc0f7899f0dde3314342861302b20a740ad845f075a14ec4938765164e0c440d781b083df08fc15a860310c6236c0eec50b016106be3bb84ef00c2089424e82bb041902f63bb8e7304ee0fdc1e48401017a10740d783a103ba3e5a0d7cbb7035d077627685211a5106b652588a306d624c4496893312260ee430186810912142c25a863104c636ba0aac347001e05543d186df158206b46da8615146e1eec5db8bb907ee07bc0e3c1f90a0a1af4554841e835b0d1c0aa87a315820dac34d872f001e1ebc0cb8c9b1736255c4b5899f193a25ec49d894b124e0c441bc84f507661e0446d88a310760e9418e82d9066626a43008af31e621b6a0aac347001e05546da8b45035a071c4b58c9d12f624ec4d8894b135213d4304823f10c6073646d8a92838f0a741b541ad868e05546da8b4519361bbc0078cc50d0a184c0ac815b075a14ec3b38e7312ae06b4076896b193a24ec4d8894b047e0a744938311164e06c61aa883910821fcc40987ef05de184430784b1038215cc4f141ad8556371c1b541979b6a0d1a0c4c0db081a10720aac5db001e) (ReplayFast.packedGroup 6 0x3c19d8e02811f003c16482310d1a1374007808f14b21bd42e987ba811f306c007408580ce1b7c041800f04621d2465d83951cee1d743b5862305720e5c19e81da8107003c164832b06b62b72040c00f067602ca03fc13b0536083a013c00f14ee1d9c118833b1e4203bc37a82728013003c0018231004e002437786931b4a00cc01ac6ef1826292463884410ec60bda019c00f0d260372013c00f04620cec16a829915722c4c1bf8115151e2a7c3b38d8b0f8609ec0b98bb9027e02ec07084a48013000c007823106e600cc004802714ee317424c87950f4e39cc4cb807f18be264c16f8927133e24444d4853d129614542be86730f02236c451883b10c60a0c3938b29092e00d449d82c9010209cc0d483930d822a7c07b8b370c590206007830f14b209a4212815f088900d633988db11461c9c472803502961b344ef407f801e29dc11881a50a3a0b8403f808f001e29dc28e807f020639cc3d3875b197a10c42528b8107262abc3dc841480ff003c53b875b07160e4452c87b9082a068c21f80af0e9234745394027804e00240198003001e011c288886500fe264c493899f12d626a42b5837d091218041f48a4b11b61e041b5825f151a02fc39f407f801e069422440278066000c00782df124e267c4b58975122226a44328c79090e2b2c15e80530c02236c246856900fd0026019800f0006020c0408a770b3a146467984990eb6405c261802700122bf4392402781320e6c55783c70032009a041c00f027606941708521085e345471840818006003c019806100ce265c16f8927133e25ac4ba8911135221940388487057a014c5ec83f7091a236c03fc8a3107602f45fd87c280e3249c4b589751222037c4d4404d805611ec3a44039826a0d8c1c84033801e000c11887770d1a01c40268a770ec636a456980e500561c1c0828033070e048c4ae40338d1a003c53b84dd06d61e9c5cd8e730f2a00e4118830d05be249c4cf89b11222252c34086030f02236c41d88bb1652067c3608e9d1492174c21f87c3061e00ca026c96b00e20b7c007800304621a340258039009a06941138453060232ec5a28eb90266249c4cf89b11276180c158404d8a22003c118868d009600e403a8489124e267c4d8893b009a1e741584075801e39cc22486f7153e103c574407180061a3400780710b3a146424c8083019901c64b5899f0006003c038806105be08c4346804b06d6176c01c87af124e25d44d8893b12221a040ee805311b6228c525883b16661c9c25a8b93140a122405b4071801e069417082a080d710dc1c7405589120dac34081dd0772236c4518a4b035a04bc59984b1056215dc095404d815a180c34083b9034d012e164825300222c1a01dc68d102214243f6817d0c66056c0b5403981ce003a001c00305bd00d63ce8601046e236c47088e5114620ec42988611176218c63b88b3029607a41ba8497098a1f7c6368ef700d60514178831705b900ce41d886304d61214668400380060cb2018c2bd0155005e30a841107ba005a010c0490701007e1e48421083a18e47c940058c721082001c00309de001400f8020800b000c00280218a1625aa002c00f18ba000c27780050a2e244200fc00f15f61d942ce84c303aa0f0c06140098ef6003c1648cf906c20e5c59d8d4501a600c43b5876d09c23142002c59d001e04ec11584a11c61000e0078009000a2bec67283350f2a1d9c739800312d626dc4d8894b1352196424486770c12007c01089270a7a365443188d9115e1e04003826f12f5007e3048677127608fc43188db003e0dac3c04021801e2bec3b3801f801e0cec6a84003801e001457d87670b9a003c0028335006a14f4493803b15f639cc004896b129633944d889b70f2a0dcc49d836b0d0636bc3c0860f0c22236c47088d91496231c42280e31176214c4b5864b0d1231f401c80030fba1f7c419883708b2008477b80330516007c0c240218042101438584730bca1ccc0e0821e807300e401682a3122100e611f8489019601d402680388077003c0028afb0ece17344bd800f000a0cd44a58ce5136226dc004896b15f639cc3ca893b006a0dac493803b0d061e0201dc23f0912236c46c88e31496214c43088bb103e04bc422888701c6020401d87dd0fbe116413380330b7a10142f281c111e900ce3ee84590fbe1f8c11f83a710123bdc18a823303860bd416e8032807701fc6754035800a0dbc01d800e800b003c67780350012003c038896b136e267c4d88603010a26a432c8005124e001c5ec88db00aa22ec3a8848901b23742003c2bd01922442002c6c30c0625ac007833b0096001404a82c10f3a12244a5815b000e228445488130fde091c3c4857703d502164cf89b71362180c33e800912d601c401a80e9124e021415e8253122103a64cf800f0676012c160824909122a92064c13b17be03ea05bc0eb0b0d01c64cf89b713621b0c33e893b001201c41b580858f02236c451815280e325ac0258005129608fc5114005801e00146164035801e33bc01a800912d626dc4bd899f135219644d886c31c3d015600788d91b2a252c164852c8097003c73983f7154d00d6004800f006a012c64e8cef136e267c33e89270012003c4d886030d8601543c082ab0a5a14f45a289751a65015630188d91b2a309c4a5404f81fa236a025c0350012))) (q (q (ReplayFast.packedGroup 6 0x1b744f0845d07820f0c0a880d11ec1001600282de80d3210c034402980521c640bc40ad87620cfa001c0030851003e00782888157003c0df4099801e04b204ac00f0291023e00781ea8117003c0884089801e380a040c00305cd01ee007824280df000c3264069801e1d62028c00f10c5013e001830a809b000c1a4403b801e0bba01bc00f0f690016002899e802b0efc1e28007002a128c213401f87be146400f84010bee17cc5ed813908f62abc1f38dfb099900563d58015000e3a041a7830703a2095c00e83d5089e109a002c003000a0a4a00ac3bf082e1b84090400580060b9c001831300d600dc0008231007602044938015078a0f7c1d8800512f613fc5ec88db11c20034459894b09be0214003870700f50056007892701021804339803b0d3608c40358001002a211c46d8bd909de13fc4bd8c7912220a3c107813b097a0b4c043893b17360c3c1a6894b05f20a2c039817f1d460304024801d04d6078c41f88390fda1fcc40983b7092a060a00ac6010ce6228c41d800d1296021c488804f12f63a1428c806f18f20edc28b88e111b22b540268161002901364888bf900a208dc0ad804d1275005600786010e5e176c3fe80691a62218c11e8193002a0ebc1e984031015013e281804f17b101a63ab8068809f003c46c888711c222cc3008673091e140c4098d31146a134c11b804e810300dc4d4407b883a109c7168409079a0952037c51917fe167c09c8329010217da034c8bf02be2d9a01dc0370002249c4d489b10ce612ec037851900760f7c200801f17b617cc31c847b00d2108201dc00100de146401b806b135226c44938bab132e08c403d884711b631e4488828f041e04ec25e82d3010e24ec187834d129614f417c828b00e605fc75180c1009200741d1803b03c622fc2bc857b0ff901ee39785db001a252c0438911001e19cc4518a2502be22ec1ba872711da0edc28b8c7900f6238411e826115aa00542bd87b480f720ec6b08bf9088901be01b806b135219cc4d889271756265c4bd84b7115a2114443806f00f6236c27f8bd880f700044bd89a90ce626c44938bab132e176c451800d144a252c0ad815f04de0f5c27f817b08761c4454e817d00f6021e10784bd1d0101ee4bd8231122239bc03b82c909ae0d2c08685c080df003c33984b7110e22e4456848f06ea204c2218237047624ec1ad82d31222140c269804f87ae096a002c49907be0ec42008005003f14641ef840102122f6c3ad877b003d00fe73d87430e8a11ec4c74037933e0ccc001800105260b9c189806b124e1a0434689b1097600dc3c084ef09fe145c4bd8911049e04ec4bf846d097a0f1c2e5807a806f003c01f893b046e1a344d8860311b62364451883b10c621143938c1d0d960edc037815b02be05ac0be828b1bfa0d3401b82d30fc6013c4884085877e0622041c0d7005502067f48cf880ff04e403340018006000417340278592009c0088191010e0d8c04540018002015600182928077003c13589d10f69000600082de802b00543fc88790fba11dc1d783d307e900064b58001133d001e06a8bff022d0006001892700762194000806b1352180418989750a16015446d8bd9000e0daa02ac50b1146292c02a8fdf163a289c24586d90f62057c4f184b880eb04ec1f280fa80032194076806b135218044bd8c9d12ea0f5c6f3848700aa222445788db1bf228d474f810b000101ae00189bc80ab003c07e404f97f21ff2026c231059200e47378e7b031a013201dc2df12d60ccc285899f001e01ac493804f007614843bb868d04a602241f180711362180c02a407188020f24273404f80e23efa01dc99f0006003c0278bab124e01ac346803f062608c417082d3136232744ba893b045a0d3421b8603046e00ec4a5404f8006249c1f58f790006013c1528071806a0daa027c003001e26743f58681009e0772035c2df12d60ccc035850f122101ae00189750981019e194806a808f000c189403584620b2401c808680670efc06d83371a8211d2013c2310d1a2c22007c0030299002621b802b026a0e32001c003001200cc007800300121bbc3498da5046200d2004c0030012009c03a8067008e25ea033c00f06da0044056404780ea000c0138067008e0dac16f899f127626c449382370f3a043a023c00f008e10b4199807f00e1019e03a836b0006003c01380091ce6267c0338db5124e29dc4b58c9d010901d6001800f004e00241648083011e019c5a289a9132e0b7c4bd899f0ce613fc03a848f0132020404a4099801225ec2478003011e26a41eb82df09fe26c40418b45050a14f449388cd0dca25f40578303115e0af438785bf0001009e0018009004e02ac4bd800905be2704013836b00060264059848f133e24ec4d88927046e1e74301886311b602c2059c00f001210b4199896b133e264c4d4856b022621d2042c9b10c060b7c4a58d9511b20772013c00912f60024001800f05920b7c4cf808f135219cc04c899302260c6c041848f010a2d144cb80af004e025604a896a815f000c0418b45091e023c4d4853d1cf902160078231008e10b40ef808512d6249c4cf89931cf615ac1bc836312ba0462056c00f06762b0455c829906fe06e409a8a9f1e76361a03fc07f001d02ae007823106760b5455c829906fe2c4c08a8a9f0949026603a8002812b) (ReplayFast.packedGroup 6 0x8c40068cbd1cde085454b8cf903360a52009c00102e605a472d80c6801b0004118829105aa146424c900505322af423e859b05c606d409a8adf0e92339c737400780aa011c000851909321bac3bd8249072e03bc67c802b0b3611e42f9400384ba000604082df124e015400182bd1f7e2444118800306d60b4c107813b1d7a081c23d86930002149c2fd85fd0a9e1d22002c67b0131000e023801f000e0074009806500d60b7c493897b12d624ec27a857500062444111807d051a2c5c44284d5103a0fbc01840038006015402680048007004c00e8007001a000c023400d863e005a001c00500aa000c00a801f1736001c00e801300ca1a1410782d3061e0d3403582df124e25ec4b58f511276252c4d88575001a211c623817d02d6056c134883910821fcc6ca87ef0856070403c401f808e015401a8002802f01ac00b89268027011c00280550026118c0028055000600d40128b9b000a000c00a801d03da192c003806b124e25ec49d89b11222252c00f848f00fa0d5c0068319108e22244018e1907a2074c30880691ac5009653486850c26149c0ae820f07fe0542009c0050006007402a800700263ae453486850c26009c0ae823102a21d2c2cf813908f600ac21c807f031e17dc0e48399099636241a6801f80d6249c1a582e51295004e75c8685003e1d7c05c80130fa1007e75c86850c26198c00f84690871007e293813b1c6e1b9c00f847b03ce3d3200ec01d008d007e3428613005a17da00ec0050006001c02a801d003e009401f830905e60184027803b05f900fe0028055000e000c00e801f004a01ac493896b0a16244401dcd2f08c6252a012c0250d0a31f40a0401f8d0a117c3bb8613003d0076342845f0eee184c00e801f9b5200aa00ec51909321ddc3428613026a172c2fb84e71cb600b408f8f4c80070b7c023801f000e015400289270006118c4bd806b135219ec27f878111b6292c00e896b0aea01341114003924e01ac4d4801f000e015433d803b06be014c001896b122215d46a4403b9352001402a8007003e19ec493806b007625ac2ba8489162e0134488401d814202bc1188e81003a167c09c900f007d007605086fd003a05d4098403f84621a4c050802b007e11ec60a8cda8007172c09a8521011a335c2fb812508fa03d400140538b9604d428c80c50bee1aac464403b899e3a1428c83270d26021c118803b15be017c578843700fe095c1f38cbf15420a5a01fc6fd0d26054430a86ae803f0b7c00f806a8077146472d822f0b3e1bf401f874d0e8a304c357803b0bde339c10c80111e9a06da00fc927003e015400289a91296003433d88db0f921e0463c80bb12ae13bc27f891112d625ec7428e5b002608bc349803b9cb601640b783c10e9a304c60485e1155e1392016c59f143d007e00f8927135202dc035401f924e015400289a900d6252c00688db18f202ec488896b0932007a00bc94b122234bc4b5400785be00140038055002e00b40234033831e331a016c02d0076019c0298135081a0d7c06d8033024a095c128809c80a71a1475c80530272016a033c02d0d0a184c09d805300ce0fcc126847480cf036c2068085065e0a7c3af86cf03e9014e3428eb900a6016e37e87430e8a11f4348405387f60ca4237846a809b0284740820e80770efc53483c507be02cc7408085086e3ae4104402d8d0a00b43098ad3079210043bb83bf1b5200ac06d808504220fec23a8f450dfa261a016c3c90eee0efc1ef85190aae130a00bc047002e25ec0358927129600344448847063214f400280070d0a015400a802d1222140c013893b00fa0fb470c896b02fa016c2d9840d187e0f3c0e4402d800a015400380151362005c4bd806b124e252c0068847063214f4342864b00e225ac64e802705a624ec1a68c47076605f40b5815b145220e43f98d950076183c30881c303a5005e03589271296003442383190a7a001400386850c26192c02a877708020f2456980670022244428b8047014208c401383331b52005c49d89b1005625ac09a8053140a20e43f9807309da0f84572804d069a0a1c08d803b188e00b414f81c3038a074c2b4848b1a5901361c7812501e6106c026818b05d101ce342861315a61ddc6d4802b00e6024c0be8e1880cf0f243bb852100cd01e65a38b51076a108a02dc3df14d2184c0a8813908de08c41e2868500f21d6c02d841d08420e3c06783a10d6101e630981510d0a36a401580cf053e2b5c0fa84d103c901c61ef83c50d0a2f6c009840d0481019e11283e300e1005e200877707be2f6c28c8849049e01c42fb8f9f0272383200ac68500f21b7449a814f190d001e00a8055000a011c03383bf0c2a1b7400383f1086e020c5718e7b079602141f9801708e9019e050869300ce3a041fd86fd08e1005600a89a9124e252c4b582df00d6003446d80bb8cf6142c3c04015802a011a00fc01309b21a4c22e401585be01ac0028055002a007c4d48927016f25ec4a5867b09fe00345bf401587be005403340b387be0f1423d840919b6108437e83db08cd019e11880a11d02084c37e813908de019a058c46f1d7a0e4201fc6dd007d020e0038ae30f561adc35a82cf094e075c1ee8329010502be05782eb0d261b7405883c104ad02c634986dd170a117451640598932147402c88d117e102be34987ab0c2a)) (q (ReplayFast.packedGroup 6 0x6035800b008e02040098001002225ac244896b000a01844cf89b10c06000c00680070039000600980550102011c0058003077e0054001800d000a003c346802d000e08c403780011982002400f871d17e5005602380810022002a009c33300150046001800d004600b2005c0470006002c4b5800d000a0044040803112220d6c28782b70f02236c451801a8023001c001800d0026020402a80110462002409c8bff0051004e3d5835d03ae009a005c0470016265c001802f009200940ad800d002600540028081006200444cf891112f60d6c093862f0a0624ec15b88a9103635ea005c003001e0034003802f0016004c3d588ef05d6000c0038025001a00141ad8ecb1aea35f40ce838a8027000c007804700aa001c0128019002500560108047002a2502010cbab008e00e44a040138a32004a00acbab00061eac3608005001e0034003823100560084012802f006e00d40058033077a104c09e83ab05d62ef4765801517a229ea01cc4990006003c0068007004200bc00583bd037610dc018400180c6000201bc4ab000100d625780008017002c000403380da0002018c299000100be1638000805b04a4000402b828e0002013c1b30001009601e8000804700bc000402181de000200fc38100010076044800080333104000401797ae0002008cab90001003e1258000801b0c94000400785aa0002002c04701020004001832505ae299c02a40038102011c0068007000a000c1558055056e0004118868d05220b4c5338e9908fa2fcc2e98eb902460cba006c001000a000c155868d003208c40068055002206e401981bd0e961d3467c87171d7201bc0fd855a801b001c00182ab001a0152003c047000a005c346823100950016023806b0002003c003809f000a26a44a5893b12f6267c11f80aa801f001c00182b70002001c002805500060aac14882d314ce03b419c8e9907e611f419785b3081a0dc479d8bff1352252c49d897b193a003c4d840078002027c118800500aa000c00a8007003e26a44a5897b133e24442478503003a000448885031352027c4cf8673091e180410d82490bb61cbc1558c4101de10941eb802109be38745c7808b116a0ebc2de8247048a21bc41387df16f221dc052847707f1008600089a907ae2444281809f133e19cc24782310bb61cbc15587070e922ffc4d8870f0e220084434888909a609c45bc402187ae140c339860111460144317817b048a056c03b82011cdd007e0008007013e01541188015000a0a4407680651352267c00ec01d12d5001e000809f00aa08c400a800500060aac00f89a912f6267c48886010ce6140c0038c9d12d625d43ec8e21014622246fc4007800219cc30080030556007c1188039043609241ef8097013603bc05885e707ae008445088ad0ca21c1c3a48447087a001c26540218002000c15580970ce639e451283ad02b6132c73780b5031a08a414f401f800208c409d8a6701620fcc74c400580aa000c1558005056e0036000852102760b4c533800d02460dc474c847d00863452006c00108c2299a002c001013e08c402a800305560034064801510ca01844d4899f12d625d448886010c5a22a43f78005091200762ba8044800b00043bd8249072e007467c80c9001a001400f856907e600845c9401f8002001411880b1003e0f6c14f80f1123a01041bd8a6a803f1ce4000401d80021dec6b783828007000c03540178002092434681911d8e08c405380908007011c04080170006006600086850c260dbc0ab817701f20b6c37e40178102011c00b8019133e25ac4ba86811e3a077200dc9751839006600080030d1a08c401780550e9a3cf409440178666000e02380810002027c0014007816a0a7a002c0010582006409c83fb0d4211bc75e4003808e01ac000800300aa02043e289a912f6252c4cf86010ce6001c49d801712220a4464e8004802f08fc281807d0f02236c47088d900a222cc4228887092612444fb8e1904060d640bf89ff07b2194461f870f00ad001e4cf89a90ce61804001897b000e32744b584f50f02236c4ba8e20800f00040408055050a267c4d486730c02252c001897b0f8a0a4448885030f02236c46c88a311da221c003848f002e134c0288bab1362091c512815b04420c3c01b857b011e1c4404a40078002267c4d48673000625ec040805505222444281878111c6206c46c888711c222cc46d88a30c021f1c1e283df000e2eac4d88c1d144a0eb4265804907ae05ec21d8a9d040a050c03b80a909ae041c2e0401780020b041248c4104362ffc11880391ffd001e00083c507be02b475e82c1049231045ff86a100020ec41e28417079a047402e827e800701ac00389a912d602ec001894b002e24ec11f899f135219cc300800712d6020446d88d911460144422801b188e05fc63f8829163a289c36c8e38803723844598ad5133e26a4300896b11b601ec45186730e5e0d641ab8975030220642268022802f01ac023899f13520004003805510ca0b04040807512d62444287878111b6228c118801512ea39e200ac00104360b0401c86c11ffe2eaa006c001093214640d586eb001a3af41b085c915be3564392859b02da3ca2006c00104360b043bd84990a3206ac15786a100360b8c392821719f1001e00080550a3212640d58013000e011c04082d50522) (ReplayFast.packedGroup 0 0xb7c00181710002000e0018017008d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439571 : (runProg 6 (evenMask 217) (s2439571,get4 s2439571 0) p2439571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2741 := (m.upC 52 1 [54, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h58 h59 h63 h64 h84 h100 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u36 := (R (R (R Z4112 u63 63) u100 100) u127 127)
  have good : Claims4 f s2439571 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1124 7),Z1860,(R u57 Z2490 57)⟩,⟨⟨Z493,Z3712,Z493,Z493⟩,(R Z1320 u122 122),(R (R Z2060 u72 72) u100 100),(R u36 Z2661 36)⟩,⟨⟨(R u70 Z679 70),Z4021,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,(R u36 Z2232 36),Z2802⟩,⟨⟨Z916,Z4136,Z916,Z916⟩,Z1621,Z2342,(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3446,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1191,(R Z1901 u69 69),(R u121 Z2531 121)⟩,⟨⟨Z527,Z3775,Z527,Z527⟩,Z1370,(R u121 Z2102 121),Z2723⟩,⟨⟨(R u71 Z730 71),Z4059,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,Z2256,Z2844⟩,⟨⟨(R u84 Z981 84),Z4153,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u65 Z1679 65),Z2369,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3569,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1231 57),(R u70 Z1946 70),(R Z2588 u122 122)⟩,⟨⟨Z576,Z3823,Z576,Z576⟩,Z1402,Z2161,Z2753⟩,⟨⟨(R Z791 u72 72),Z4080,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1525,Z2299,Z2904⟩,⟨Z1013,Z1727,(R Z2406 u63 63),(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z459,Z3621,Z459,Z459⟩,Z1274,(R u71 Z1994 71),Z2639⟩,⟨⟨(R Z628 u69 69),Z3862,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u84 Z1418 84),Z2214,Z2782⟩,⟨⟨Z863,Z4117,Z863,Z863⟩,Z1565,Z2325,(R u121 Z2938 121)⟩,⟨(R Z1056 u69 69),Z1786,Z2463,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1142 71),(R Z1875 u5 5),(R u57 Z2499 57)⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,Z1336,(R u57 Z2070 57),(R u84 Z2677 84)⟩,⟨⟨(R u7 Z697 7),Z4027,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1478,Z2236,Z2807⟩,⟨⟨(R u84 Z926 84),Z4141,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1634,Z2356,Z3098⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1198,(R u6 Z1915 6),Z2548⟩,⟨⟨Z550,Z3782,Z550,Z550⟩,Z1374,(R u121 Z2109 121),Z2728⟩,⟨⟨Z745,Z4063,Z745,Z745⟩,Z1510,Z2265,(R Z2856 u127 127)⟩,⟨⟨(R u84 Z988 84),(R (R Z4157 u63 63) u127 127),(R u84 Z988 84),(R u84 Z988 84)⟩,(R u65 Z1685 65),Z2376,(R u121 Z3148 121)⟩⟩,⟨⟨⟨Z421,Z3575,Z421,Z421⟩,(R u121 Z1246 121),(R u70 Z1951 70),(R Z2593 u122 122)⟩,⟨⟨Z596,Z3830,Z596,Z596⟩,(R u84 Z1406 84),(R Z2167 u122 122),Z2757⟩,⟨⟨(R u1 Z806 1),Z4087,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1532,Z2304,(R Z2909 u128 128)⟩,⟨Z1032,(R (R Z1743 u66 66) u100 100),Z2413,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3653,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1291 u58 58),(R u71 Z2002 71),Z2644⟩,⟨⟨(R u6 Z651 6),Z3868,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1424,Z2220,Z2786⟩,⟨⟨(R u84 Z873 84),Z4121,(R u84 Z873 84),(R u84 Z873 84)⟩,(R Z1582 u127 127),Z2329,(R u121 Z2942 121)⟩,⟨(R u6 Z1077 6),(R (R Z1796 u67 67) u100 100),Z2470,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3403,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1150 71),Z1883,(R u57 Z2506 57)⟩,⟨⟨Z512,Z3735,Z512,Z512⟩,Z1349,(R u57 Z2078 57),Z2684⟩,⟨⟨(R u71 Z714 71),(R (R Z4031 u63 63) u127 127),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1482,(R u36 Z2240 36),Z2819⟩,⟨⟨(R u84 Z933 84),Z4145,(R u84 Z933 84),(R u84 Z933 84)⟩,(R Z1638 u128 128),Z2360,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u84 Z1207 84),(R u6 Z1923 6),(R Z2565 u58 58)⟩,⟨⟨Z555,Z3787,Z555,Z555⟩,Z1379,(R Z2138 u58 58),Z2741⟩,⟨⟨Z769,Z4070,Z769,Z769⟩,Z1514,(R Z2273 u100 100),Z2862⟩,⟨⟨(R u84 Z996 84),(R (R Z4161 u63 63) u127 127),(R u84 Z996 84),(R u84 Z996 84)⟩,Z1699,Z2381,(R u64 Z3172 64)⟩⟩,⟨⟨⟨Z433,Z3589,Z433,Z433⟩,(R u121 Z1255 121),(R u7 Z1974 7),(R Z2615 u59 59)⟩,⟨⟨Z612,Z3839,Z612,Z612⟩,(R u84 Z1410 84),(R Z2191 u59 59),Z2764⟩,⟨⟨(R u65 Z826 65),Z4097,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1536,Z2309,(R u57 Z2924 57)⟩,⟨Z1039,(R u36 Z1748 36),(R Z2429 u127 127),(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3665,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1295 u58 58),Z2011,Z2648⟩,⟨⟨(R u70 Z664 70),Z3876,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1451,Z2224,Z2791⟩,⟨⟨Z880,Z4125,Z880,Z880⟩,(R Z1586 u127 127),Z2333,(R u121 Z3027 121)⟩,⟨(R u70 Z1093 70),(R u36 Z1812 36),Z2479,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3433,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),Z1890,(R u121 Z2523 121)⟩,⟨⟨(R Z521 u67 67),Z3756,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1359,(R u121 Z2093 121),(R Z2694 u100 100)⟩,⟨⟨(R u71 Z723 71),Z4052,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2250,Z2835⟩,⟨⟨Z942,Z4149,Z942,Z942⟩,Z1661,Z2365,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z391,Z3563,Z391,Z391⟩,(R u57 Z1223 57),(R u70 Z1938 70),Z2573⟩,⟨⟨Z565,Z3801,Z565,Z565⟩,Z1387,(R Z2143 u58 58),Z2749⟩,⟨⟨Z781,Z4075,Z781,Z781⟩,Z1519,Z2283,Z2891⟩,⟨⟨(R u84 Z1001 84),Z4165,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u36 Z1707 36),Z2386,Z3194⟩⟩,⟨⟨⟨Z451,Z3603,Z451,Z451⟩,(R u121 Z1261 121),Z1979,Z2626⟩,⟨⟨Z619,Z3858,Z619,Z619⟩,Z1414,(R Z2196 u59 59),Z2771⟩,⟨⟨Z840,Z4113,Z840,Z840⟩,Z1546,Z2317,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z1048,Z1760,(R Z2434 u127 127),(R u64 (R Z3288 u63 63) 64)⟩⟩,⟨⟨⟨Z480,Z3696,Z480,Z480⟩,Z1312,Z2039,(R u36 Z2653 36)⟩,⟨⟨(R u70 Z673 70),Z3888,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R u36 Z2228 36),Z2796⟩,⟨⟨Z889,Z4130,Z889,Z889⟩,Z1614,Z2337,(R u121 Z3040 121)⟩,⟨(R u70 Z1100 70),(R u36 Z1824 36),(R Z2485 u128 128),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3380,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1127 7),Z1863,(R u57 Z2493 57)⟩,⟨⟨(R Z495 u3 3),Z3713,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1321 u122 122),(R (R Z2063 u72 72) u100 100),(R u36 Z2664 36)⟩,⟨⟨Z682,Z4022,Z682,Z682⟩,Z1475,Z2233,Z2804⟩,⟨⟨(R (R Z919 u3 3) u20 20),Z4137,(R (R Z919 u3 3) u20 20),(R (R Z919 u3 3) u20 20)⟩,Z1624,Z2346,Z3086⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3454,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1193,(R Z1902 u69 69),(R u121 Z2532 121)⟩,⟨⟨Z530,Z3776,Z530,Z530⟩,Z1371,(R u121 Z2104 121),Z2724⟩,⟨⟨(R u71 Z732 71),Z4060,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1505,Z2259,Z2845⟩,⟨⟨(R u84 Z982 84),Z4154,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u65 Z1681 65),Z2371,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3570,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1232 57),(R u70 Z1947 70),(R Z2589 u122 122)⟩,⟨⟨Z579,Z3824,Z579,Z579⟩,(R u84 Z1403 84),(R Z2164 u122 122),Z2754⟩,⟨⟨(R u1 Z795 1),Z4083,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,Z2300,(R Z2906 u128 128)⟩,⟨Z1019,Z1736,Z2409,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z460,Z3627,Z460,Z460⟩,Z1277,(R u71 Z1997 71),Z2641⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,(R u84 Z1419 84),Z2217,Z2783⟩,⟨⟨(R (R Z866 u2 2) u20 20),Z4118,(R (R Z866 u2 2) u20 20),(R (R Z866 u2 2) u20 20)⟩,Z1566,Z2326,(R u121 Z2939 121)⟩,⟨Z1057,Z1789,Z2465,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3386,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1144 71),(R Z1876 u5 5),(R u57 Z2502 57)⟩,⟨⟨Z506,Z3721,Z506,Z506⟩,(R Z1344 u59 59),(R u57 Z2072 57),Z2678⟩,⟨⟨(R u7 Z704 7),Z4028,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1479,(R u36 Z2237 36),Z2809⟩,⟨⟨(R u84 Z928 84),Z4142,(R u84 Z928 84),(R u84 Z928 84)⟩,(R Z1635 u128 128),Z2357,(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3489,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u84 Z1200 84),(R u6 Z1918 6),Z2554⟩,⟨⟨Z551,Z3783,Z551,Z551⟩,Z1375,Z2117,Z2729⟩,⟨⟨Z751,Z4064,Z751,Z751⟩,Z1511,Z2268,(R Z2857 u127 127)⟩,⟨⟨(R u84 Z989 84),Z4158,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1687,Z2377,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z424,Z3577,Z424,Z424⟩,(R u121 Z1249 121),Z1952,Z2594⟩,⟨⟨Z599,Z3833,Z599,Z599⟩,Z1407,(R Z2168 u122 122),Z2758⟩,⟨⟨Z814,(R (R Z4089 u63 63) u127 127),Z814,Z814⟩,Z1533,Z2305,(R Z2910 u128 128)⟩,⟨Z1034,(R Z1744 u66 66),Z2415,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3654,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1292 u58 58),(R u71 Z2003 71),Z2645⟩,⟨⟨(R u6 Z653 6),Z3873,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,Z2221,Z2787⟩,⟨⟨(R u84 Z875 84),(R (R Z4122 u63 63) u127 127),(R u84 Z875 84),(R u84 Z875 84)⟩,(R Z1583 u127 127),Z2330,(R u121 Z2943 121)⟩,⟨(R u70 Z1086 70),(R (R Z1797 u67 67) u100 100),Z2472,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3408,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1152 71),Z1884,(R u121 Z2516 121)⟩,⟨⟨Z513,Z3746,Z513,Z513⟩,Z1353,(R u57 Z2080 57),(R u84 Z2686 84)⟩,⟨⟨(R u71 Z717 71),Z4048,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,(R u36 Z2241 36),(R Z2830 u63 63)⟩,⟨⟨Z935,(R (R Z4146 u63 63) u127 127),Z935,Z935⟩,(R Z1639 u128 128),Z2361,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3505,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1213 u72 72),(R u6 Z1924 6),(R Z2566 u58 58)⟩,⟨⟨Z560,Z3789,Z560,Z560⟩,Z1381,(R Z2140 u58 58),Z2742⟩,⟨⟨Z771,Z4072,Z771,Z771⟩,Z1516,(R Z2274 u100 100),Z2882⟩,⟨⟨(R u84 Z998 84),Z4162,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1701,Z2382,(R u64 Z3174 64)⟩⟩,⟨⟨⟨Z437,Z3591,Z437,Z437⟩,(R u121 Z1257 121),(R u7 Z1976 7),(R Z2616 u59 59)⟩,⟨⟨Z613,Z3840,Z613,Z613⟩,Z1411,(R Z2193 u59 59),Z2765⟩,⟨⟨(R u65 Z830 65),Z4099,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,Z2311,(R u57 Z2926 57)⟩,⟨Z1041,(R u36 Z1749 36),(R Z2431 u127 127),(R u64 Z3282 64)⟩⟩,⟨⟨⟨Z474,Z3670,Z474,Z474⟩,Z1303,(R u36 Z2017 36),Z2649⟩,⟨⟨(R u70 Z667 70),Z3877,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1453,(R u36 Z2225 36),Z2792⟩,⟨⟨(R u84 Z882 84),Z4127,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1587,Z2334,(R u121 Z3028 121)⟩,⟨(R u70 Z1095 70),(R u36 Z1818 36),(R Z2482 u128 128),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3437,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,Z1892,(R u121 Z2525 121)⟩,⟨⟨(R Z522 u67 67),Z3757,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1365,(R u121 Z2096 121),Z2700⟩,⟨⟨(R u71 Z726 71),Z4056,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1492,Z2252,Z2836⟩,⟨⟨(R Z950 u67 67),Z4150,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u65 Z1670 65),Z2366,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3564,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),(R u70 Z1940 70),Z2579⟩,⟨⟨Z566,Z3803,Z566,Z566⟩,Z1388,Z2150,Z2750⟩,⟨⟨Z784,(R (R Z4076 u63 63) u127 127),Z784,Z784⟩,Z1520,Z2289,Z2892⟩,⟨⟨(R u84 Z1002 84),(R (R Z4166 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1710,Z2387,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z453,Z3613,Z453,Z453⟩,Z1263,(R u71 Z1988 71),Z2627⟩,⟨⟨Z622,Z3859,Z622,Z622⟩,(R u84 Z1415 84),Z2201,Z2777⟩,⟨⟨Z845,Z4114,Z845,Z845⟩,Z1561,Z2320,(R u121 Z2935 121)⟩,⟨(R Z1051 u69 69),Z1763,Z2435,Z3317⟩⟩,⟨⟨⟨Z481,Z3707,Z481,Z481⟩,(R Z1317 u122 122),Z2045,(R u36 Z2655 36)⟩,⟨⟨(R u70 Z674 70),Z4017,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1460,Z2229,Z2797⟩,⟨⟨(R Z896 u66 66),(R (R Z4131 u63 63) u127 127),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1616,Z2339,(R u121 Z3041 121)⟩,⟨(R u70 Z1102 70),(R u36 Z1825 36),(R Z2486 u128 128),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),Z1866,(R u57 Z2496 57)⟩,⟨⟨(R Z496 u3 3),Z3715,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1322,Z2064,Z2674⟩,⟨⟨Z686,Z4024,Z686,Z686⟩,Z1476,(R u36 Z2234 36),Z2805⟩,⟨⟨(R (R Z921 u3 3) u20 20),(R (R Z4139 u63 63) u127 127),(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,Z1625,Z2351,Z3087⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3467,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u84 Z1194 84),Z1905,Z2537⟩,⟨⟨Z535,Z3778,Z535,Z535⟩,Z1372,(R u121 Z2106 121),Z2725⟩,⟨⟨Z735,Z4061,Z735,Z735⟩,Z1508,Z2261,(R Z2853 u127 127)⟩,⟨⟨(R u84 Z984 84),Z4155,(R u84 Z984 84),(R u84 Z984 84)⟩,(R u65 Z1682 65),Z2372,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3572,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1234 57),(R u70 Z1949 70),(R Z2591 u122 122)⟩,⟨⟨Z580,Z3825,Z580,Z580⟩,Z1404,Z2165,Z2755⟩,⟨⟨(R u1 Z798 1),Z4084,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1528,Z2301,(R Z2907 u128 128)⟩,⟨Z1022,(R (R Z1741 u66 66) u100 100),Z2410,(R u64 Z3275 64)⟩⟩,⟨⟨⟨Z463,Z3629,Z463,Z463⟩,Z1283,(R u71 Z1999 71),Z2642⟩,⟨⟨(R u6 Z638 6),Z3864,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1420,Z2218,Z2784⟩,⟨⟨(R (R Z868 u2 2) u20 20),Z4119,(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,Z1571,Z2327,(R u121 Z2940 121)⟩,⟨(R u6 Z1063 6),(R (R Z1794 u67 67) u100 100),Z2466,Z3325⟩⟩⟩,⟨⟨⟨⟨Z141,Z3388,Z141,Z141⟩,(R u71 Z1146 71),Z1879,(R u57 Z2503 57)⟩,⟨⟨Z507,Z3722,Z507,Z507⟩,(R Z1345 u59 59),(R u57 Z2074 57),(R u84 Z2680 84)⟩,⟨⟨(R u7 Z706 7),Z4029,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1480,(R u36 Z2238 36),Z2810⟩,⟨⟨(R u84 Z929 84),Z4143,(R u84 Z929 84),(R u84 Z929 84)⟩,(R Z1636 u128 128),Z2358,(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨Z368,Z3491,Z368,Z368⟩,(R u84 Z1202 84),(R u6 Z1920 6),(R Z2562 u58 58)⟩,⟨⟨Z553,Z3784,Z553,Z553⟩,Z1376,Z2121,Z2730⟩,⟨⟨Z758,Z4066,Z758,Z758⟩,Z1512,(R Z2270 u100 100),(R Z2858 u127 127)⟩,⟨⟨(R u84 Z990 84),Z4159,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1693,Z2378,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z425,Z3578,Z425,Z425⟩,(R u121 Z1251 121),(R u7 Z1968 7),Z2604⟩,⟨⟨(R Z602 u5 5),Z3835,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1408,(R Z2169 u122 122),Z2759⟩,⟨⟨(R u65 Z821 65),Z4091,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2306,(R Z2911 u128 128)⟩,⟨Z1035,(R (R Z1745 u66 66) u100 100),Z2419,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3656,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1293 u58 58),(R u71 Z2004 71),Z2646⟩,⟨⟨Z656,Z3874,Z656,Z656⟩,Z1439,Z2222,Z2788⟩,⟨⟨Z876,Z4123,Z876,Z876⟩,(R Z1584 u127 127),Z2331,(R u121 Z2944 121)⟩,⟨(R u70 Z1089 70),(R u36 Z1803 36),Z2474,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3424,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1153 71),Z1886,(R u121 Z2519 121)⟩,⟨⟨Z516,Z3749,Z516,Z516⟩,Z1354,(R u57 Z2081 57),(R u84 Z2688 84)⟩,⟨⟨(R u71 Z720 71),Z4049,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2242,(R Z2831 u63 63)⟩,⟨⟨Z937,Z4147,Z937,Z937⟩,(R u1 Z1649 1),Z2362,Z3105⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3521,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1216,(R u6 Z1925 6),(R Z2567 u58 58)⟩,⟨⟨Z562,Z3791,Z562,Z562⟩,Z1382,(R Z2141 u58 58),Z2747⟩,⟨⟨Z775,Z4073,Z775,Z775⟩,Z1517,Z2276,Z2888⟩,⟨⟨(R u84 Z999 84),Z4163,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u36 Z1704 36),Z2383,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z440,Z3593,Z440,Z440⟩,(R u121 Z1258 121),(R u7 Z1977 7),(R Z2618 u59 59)⟩,⟨⟨Z616,Z3841,Z616,Z616⟩,(R u84 Z1412 84),(R Z2194 u59 59),Z2766⟩,⟨⟨(R u65 Z832 65),Z4100,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1540,Z2313,(R u57 Z2927 57)⟩,⟨Z1043,(R u36 Z1752 36),(R Z2432 u127 127),(R u64 Z3283 64)⟩⟩,⟨⟨⟨Z477,Z3682,Z477,Z477⟩,Z1306,(R u36 Z2028 36),(R u36 Z2650 36)⟩,⟨⟨(R u70 Z668 70),Z3878,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1454,Z2226,Z2793⟩,⟨⟨(R u84 Z884 84),Z4128,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1590,Z2335,(R u121 Z3029 121)⟩,⟨(R u70 Z1097 70),(R u36 Z1820 36),Z2483,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3439,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1163,Z1895,(R u121 Z2528 121)⟩,⟨⟨(R Z524 u67 67),Z3759,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1366,(R u121 Z2098 121),Z2721⟩,⟨⟨(R u71 Z727 71),Z4057,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1493,Z2253,Z2838⟩,⟨⟨(R u84 Z978 84),Z4151,(R u84 Z978 84),(R u84 Z978 84)⟩,(R u65 Z1673 65),Z2367,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3566,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),(R u70 Z1941 70),Z2583⟩,⟨⟨Z568,Z3806,Z568,Z568⟩,Z1391,Z2154,Z2751⟩,⟨⟨(R Z786 u72 72),Z4077,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1522,Z2294,Z2895⟩,⟨⟨(R u84 Z1003 84),(R (R Z4167 u63 63) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1724,Z2393,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨Z454,Z3619,Z454,Z454⟩,Z1269,(R u71 Z1991 71),Z2628⟩,⟨⟨Z625,Z3860,Z625,Z625⟩,(R u84 Z1416 84),Z2202,Z2780⟩,⟨⟨Z850,Z4115,Z850,Z850⟩,Z1562,Z2323,(R u121 Z2936 121)⟩,⟨(R Z1053 u69 69),Z1783,(R u64 Z2449 64),Z3318⟩⟩,⟨⟨⟨Z484,Z3708,Z484,Z484⟩,(R Z1318 u122 122),Z2051,Z2658⟩,⟨⟨(R u70 Z676 70),Z4018,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,Z2230,Z2800⟩,⟨⟨Z898,Z4132,Z898,Z898⟩,Z1618,Z2340,(R Z3050 u127 127)⟩,⟨(R u70 Z1103 70),Z1852,(R Z2487 u128 128),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1139 71),Z1869,(R u57 Z2497 57)⟩,⟨⟨Z503,Z3716,Z503,Z503⟩,Z1330,(R u57 Z2067 57),Z2675⟩,⟨⟨(R u7 Z695 7),Z4025,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1477,Z2235,Z2806⟩,⟨⟨(R u84 Z925 84),Z4140,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1630,Z2353,Z3088⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3486,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u84 Z1196 84),(R u6 Z1914 6),Z2541⟩,⟨⟨Z544,Z3780,Z544,Z544⟩,Z1373,(R u121 Z2107 121),Z2726⟩,⟨⟨Z739,(R (R Z4062 u63 63) u127 127),Z739,Z739⟩,Z1509,Z2262,(R Z2854 u127 127)⟩,⟨⟨(R u84 Z986 84),Z4156,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u65 Z1684 65),Z2374,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z417,Z3574,Z417,Z417⟩,(R u57 Z1235 57),(R u70 Z1950 70),(R Z2592 u122 122)⟩,⟨⟨Z590,Z3829,Z590,Z590⟩,Z1405,(R Z2166 u122 122),Z2756⟩,⟨⟨(R u1 Z802 1),Z4086,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1531,Z2302,Z2908⟩,⟨(R Z1027 u5 5),(R (R Z1742 u66 66) u100 100),Z2412,(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z466,Z3652,Z466,Z466⟩,Z1286,(R u71 Z2000 71),Z2643⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u84 Z1421 84),Z2219,Z2785⟩,⟨⟨(R u84 Z872 84),Z4120,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1572,Z2328,(R u121 Z2941 121)⟩,⟨(R u6 Z1076 6),(R (R Z1795 u67 67) u100 100),Z2468,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z3390,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,(R u71 Z1148 71),Z1880,(R u57 Z2505 57)⟩,⟨⟨Z510,Z3733,Z510,Z510⟩,(R Z1346 u59 59),(R u57 Z2076 57),(R u84 Z2682 84)⟩,⟨⟨Z709,Z4030,Z709,Z709⟩,Z1481,Z2239,Z2818⟩,⟨⟨(R u84 Z931 84),Z4144,(R u84 Z931 84),(R u84 Z931 84)⟩,(R Z1637 u128 128),Z2359,(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3495,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,(R u6 Z1921 6),(R Z2563 u58 58)⟩,⟨⟨Z554,Z3786,Z554,Z554⟩,Z1378,Z2126,Z2736⟩,⟨⟨Z768,Z4068,Z768,Z768⟩,Z1513,(R Z2271 u100 100),Z2859⟩,⟨⟨(R u84 Z992 84),Z4160,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u36 Z1696 36),Z2380,Z3158⟩⟩,⟨⟨⟨Z431,Z3579,Z431,Z431⟩,(R u121 Z1252 121),(R u7 Z1973 7),Z2610⟩,⟨⟨Z610,Z3837,Z610,Z610⟩,(R u84 Z1409 84),Z2170,Z2760⟩,⟨⟨(R u65 Z824 65),Z4095,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1535,Z2307,(R u57 Z2923 57)⟩,⟨Z1037,Z1746,Z2421,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3658,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1294 u58 58),Z2005,Z2647⟩,⟨⟨(R u70 Z661 70),Z3875,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1450,Z2223,Z2790⟩,⟨⟨Z878,Z4124,Z878,Z878⟩,(R Z1585 u127 127),Z2332,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u70 Z1091 70),(R u36 Z1809 36),Z2476,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3427,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),Z1889,(R u121 Z2522 121)⟩,⟨⟨Z519,Z3754,Z519,Z519⟩,Z1355,(R u57 Z2083 57),(R u84 Z2691 84)⟩,⟨⟨(R u71 Z721 71),Z4050,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R u36 Z2243 36),Z2833⟩,⟨⟨Z939,Z4148,Z939,Z939⟩,(R u1 Z1650 1),Z2363,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3550,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1220 57),(R u70 Z1935 70),Z2570⟩,⟨⟨Z564,Z3792,Z564,Z564⟩,Z1385,(R Z2142 u58 58),Z2748⟩,⟨⟨Z777,Z4074,Z777,Z777⟩,Z1518,Z2278,Z2889⟩,⟨⟨(R u84 Z1000 84),(R (R Z4164 u63 63) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u36 Z1705 36),Z2384,Z3193⟩⟩,⟨⟨⟨Z450,Z3596,Z450,Z450⟩,(R u121 Z1260 121),(R u7 Z1978 7),Z2625⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,Z1413,(R Z2195 u59 59),Z2770⟩,⟨⟨(R u65 Z835 65),(R (R Z4101 u63 63) u127 127),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1545,Z2315,(R u57 Z2928 57)⟩,⟨Z1045,(R u36 Z1754 36),(R Z2433 u127 127),(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z478,Z3690,Z478,Z478⟩,Z1307,(R Z2035 u8 8),Z2652⟩,⟨⟨(R u70 Z670 70),Z3881,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2227,Z2794⟩,⟨⟨(R u84 Z886 84),Z4129,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1608,Z2336,(R u121 Z3039 121)⟩,⟨(R u70 Z1099 70),(R u36 Z1823 36),(R Z2484 u128 128),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3445,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1184 u8 8) u20 20),(R Z1900 u69 69),(R u121 Z2529 121)⟩,⟨⟨(R Z525 u67 67),Z3763,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1369,(R u121 Z2100 121),Z2722⟩,⟨⟨(R u71 Z729 71),Z4058,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1494,Z2255,Z2839⟩,⟨⟨(R u84 Z979 84),(R (R Z4152 u63 63) u127 127),(R u84 Z979 84),(R u84 Z979 84)⟩,(R u65 Z1676 65),Z2368,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3568,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1229 57),(R u70 Z1944 70),Z2586⟩,⟨⟨Z574,Z3817,Z574,Z574⟩,Z1394,Z2158,Z2752⟩,⟨⟨(R Z787 u72 72),Z4079,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1523,Z2297,Z2897⟩,⟨Z1004,Z1725,Z2395,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨Z457,Z3620,Z457,Z457⟩,Z1271,(R u71 Z1993 71),Z2630⟩,⟨⟨(R Z627 u69 69),Z3861,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1417,Z2203,Z2781⟩,⟨⟨Z854,Z4116,Z854,Z854⟩,Z1563,Z2324,(R u121 Z2937 121)⟩,⟨(R Z1054 u69 69),Z1784,Z2457,Z3319⟩⟩,⟨⟨⟨Z490,Z3710,Z490,Z490⟩,(R Z1319 u122 122),(R (R Z2059 u72 72) u100 100),(R u36 Z2659 36)⟩,⟨⟨(R u70 Z677 70),Z4019,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,(R u36 Z2231 36),Z2801⟩,⟨⟨Z913,Z4134,Z913,Z913⟩,Z1619,Z2341,Z3052⟩,⟨Z1105,Z1857,Z2488,Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439571 ok2439571)
