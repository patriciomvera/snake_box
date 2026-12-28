import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2314103 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506487) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 12483067962) (lf 1400875) (lf 1400875)) (lf 129207314768067) (lf 62129454243941)) (node (node (lf 1302673) (lf 3195245) (lf 1302673) (lf 1302673)) (lf 97318457409680) (lf 8265082710607389065360) (lf 62129856929895)) (node (node (lf 18143619768329) (lf 15033475168) (lf 18143619768329) (lf 18143619768329)) (lf 68723570860061) (lf 52232909905947) (lf 679987)) (node (node (lf 14966579355) (lf 16107315312) (lf 14966579355) (lf 14966579355)) (lf 56630151028807) (lf 140202699612319) (lf 3195149))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 1053944578930204834) (lf 139651399532616) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15906480331) (lf 66528037642281)) (node (node (lf 1450129) (lf 3473779) (lf 1450129) (lf 1450129)) (lf 11363464594523139899412) (lf 14832672917) (lf 110620845065368920025317422)) (node (node (lf 972865490711117960) (lf 10201653272) (lf 972865490711117960) (lf 972865490711117960)) (lf 8523341871) (lf 68725987057755) (lf 1693419987324829752)) (node (node (lf 1008894837821505680) (lf 126454038577176) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 127008023109831) (lf 12986944728738600452128) (lf 3162391))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 14630748250) (lf 1433647) (lf 1433647)) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 29138736029715) (lf 3473789) (lf 29138736029715) (lf 29138736029715)) (lf 8120639543) (lf 122060287959190) (lf 140203773485263)) (node (node (lf 837756402579759250) (lf 15436144742) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228358177) (lf 1008927827197264028) (lf 141304358887615)) (node (node (lf 55528894275619) (lf 983080) (lf 55528894275619) (lf 55528894275619)) (lf 99135754527527676485877768) (lf 6778806339) (lf 3178789))) (node (node (node (lf 1679505) (lf 3440993) (lf 1679505) (lf 1679505)) (node (lf 12819226795) (lf 131956831289446) (lf 12819226795) (lf 12819226795)) (lf 62127843434569) (lf 68727060930661)) (node (node (lf 47832446984211) (lf 10201636888) (lf 47832446984211) (lf 47832446984211)) (lf 11584834534455804051498) (lf 15101272279) (lf 141303419363537)) (node (node (lf 1302559) (lf 442385) (lf 1302559) (lf 1302559)) (lf 111063963566275) (lf 69825364418639) (lf 3227907)) (node (node (lf 88858040197222780681601030) (lf 12482723894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1663051) (lf 13134568226422339960868) (lf 3309867)))) (node (node (node (node (lf 548899) (lf 3440955) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 12483231802) (lf 102816082665643) (lf 102816082665643)) (lf 5436448843) (lf 66528037642343)) (node (node (lf 1433735) (lf 3211631) (lf 1433735) (lf 1433735)) (lf 3557187619) (lf 6107619411) (lf 62129856897103)) (node (node (lf 84628054252200188107210772) (lf 15436128358) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8389107757) (lf 12765561280206010400794) (lf 8121147479)) (node (node (lf 8191210140627843104918) (lf 1187964) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 98530627489893313900199942) (lf 9371954918371161129118) (lf 3326221))) (node (node (node (lf 565253) (lf 3211591) (lf 565253) (lf 565253)) (node (lf 3020251173) (lf 126458199326806) (lf 3020251173) (lf 3020251173)) (lf 15906480325) (lf 131957033582792)) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (lf 30239992635415) (lf 1761367) (lf 132507192090855)) (node (node (lf 50031738707987) (lf 1105972) (lf 50031738707987) (lf 50031738707987)) (lf 69823216705591) (lf 68725987057741) (lf 208915598639164)) (node (node (lf 2617548835) (lf 139648178307096) (lf 2617548835) (lf 2617548835)) (lf 8486466157489772093574) (lf 123710025179345) (lf 3375385))) (node (node (node (lf 684626317392527492) (lf 3408215) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449485359) (lf 128657893703776) (lf 7449485359) (lf 7449485359)) (lf 14027448519) (lf 130857723322538)) (node (node (lf 10268876947) (lf 3383707) (lf 10268876947) (lf 10268876947)) (lf 3825639449) (lf 1777753) (lf 8855513644349823500462)) (node (node (lf 6241361947) (lf 16107233392) (lf 6241361947) (lf 6241361947)) (lf 1441185969377509408) (lf 69825498701915) (lf 140754603065534)) (node (node (lf 55528894341157) (lf 12482723892) (lf 55528894341157) (lf 55528894341157)) (lf 119311039013063) (lf 6913024035) (lf 3211559))) (node (node (node (lf 1417373) (lf 3391845) (lf 1417373) (lf 1417373)) (node (lf 16040583343) (lf 131957099724906) (lf 16040583343) (lf 16040583343)) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 84023517546408279781031942) (lf 1089588) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11584834533905444192282) (lf 123709622509721) (lf 141303419314385)) (node (node (lf 6375612447) (lf 13422362641) (lf 6375612447) (lf 6375612447)) (lf 55530505183301) (lf 123710025195727) (lf 3350935)) (node (node (lf 95668720124038) (lf 15033172022) (lf 95668720124038) (lf 95668720124038)) (lf 58829979607107) (lf 108203214782563847118798886) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 119860189937736) (lf 129205167038635) (lf 129205167038635)) (lf 6241787981) (lf 57731273269289)) (node (node (lf 1695919) (lf 3375473) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 6107586579) (lf 69826438324327)) (node (node (lf 88520954929301) (lf 16107217008) (lf 88520954929301) (lf 88520954929301)) (lf 1564735) (lf 121510733373595) (lf 8523800631)) (node (node (lf 6509830175) (lf 10200973336) (lf 6509830175) (lf 6509830175)) (lf 118210990497987) (lf 53332690051161) (lf 3260687))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (node (lf 7315267629) (lf 14362312790) (lf 7315267629) (lf 7315267629)) (lf 5436465227) (lf 1925227)) (node (node (lf 3422740499) (lf 3506553) (lf 3422740499) (lf 3422740499)) (lf 93696104703966975552176150) (lf 47834326425623) (lf 140203907735783)) (node (node (lf 120407194837147) (lf 13422878792) (lf 120407194837147) (lf 120407194837147)) (lf 69823216672799) (lf 12839492374438441746460) (lf 2089087)) (node (node (lf 2886000675) (lf 13422362664) (lf 2886000675) (lf 2886000675)) (lf 48933166964805) (lf 9445746397716005191888) (lf 3195163))) (node (node (node (lf 630801) (lf 3178841) (lf 630801) (lf 630801)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 14966972619) (lf 1941613)) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (lf 66524279119897) (lf 66526426882121) (lf 62129856946225)) (node (node (lf 4093878293) (lf 1106044) (lf 4093878293) (lf 4093878293)) (lf 5033730115) (lf 53332690001951) (lf 141304358904033)) (node (node (lf 30239321546787) (lf 15033172020) (lf 30239321546787) (lf 30239321546787)) (lf 128107668906181) (lf 57731139264549) (lf 3408169))) (node (node (node (lf 253969) (lf 3359079) (lf 253969) (lf 253969)) (node (lf 62125695688745) (lf 16107110512) (lf 62125695688745) (lf 62125695688745)) (lf 101553901350691461298487312) (lf 110016824881924623630434348)) (node (node (lf 118208171532435) (lf 12483338298) (lf 118208171532435) (lf 118208171532435)) (lf 12550750362) (lf 14564270233) (lf 8892402629997261095088)) (node (node (lf 4228112407) (lf 15033171985) (lf 4228112407) (lf 4228112407)) (lf 13490495683) (lf 140202833862871) (lf 3514795)) (node (node (lf 57727112241189) (lf 16107044918) (lf 57727112241189) (lf 57727112241189)) (lf 120410416455883) (lf 131407143297191) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3359043) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 128656283091016) (lf 129205167022243) (lf 129205167022243)) (lf 7315628109) (lf 66527500738633)) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (lf 29140480991253) (lf 14832836757) (lf 69826438324271)) (node (node (lf 7969714099905612644488) (lf 1089660) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523341883) (lf 120960977551514) (lf 1693419988264484952)) (node (node (lf 87046200935750735069642768) (lf 117657945423896) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 127008023060679) (lf 53332555800609) (lf 3178773))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 11879686315) (lf 126458467762266) (lf 11879686315) (lf 11879686315)) (lf 5302214727) (lf 13355938164705535475786)) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (lf 31339772813337) (lf 103367511432038939215052822) (lf 140203907735727)) (node (node (lf 102815008776339) (lf 15033491552) (lf 102815008776339) (lf 102815008776339)) (lf 139650796044462) (lf 14832853197) (lf 1720444884563509310)) (node (node (lf 11476983971) (lf 819240) (lf 11476983971) (lf 11476983971)) (lf 48933703852041) (lf 9445746397715736690848) (lf 3211553))) (node (node (node (lf 630829) (lf 3342685) (lf 630829) (lf 630829)) (node (lf 11879702695) (lf 983140) (lf 11879702695) (lf 11879702695)) (lf 16040845519) (lf 59930565189709)) (node (node (lf 47830836387863) (lf 1106053) (lf 47830836387863) (lf 47830836387863)) (lf 66524279021593) (lf 53332287234073) (lf 13577312605488242360368)) (node (node (lf 10537361557) (lf 327697) (lf 10537361557) (lf 10537361557)) (lf 97322144410151951708749891) (lf 69825364451415) (lf 3162371)) (node (node (lf 56628540153895) (lf 16107044916) (lf 56628540153895) (lf 56628540153895)) (lf 8560226109437932765320) (lf 13134568226422340206660) (lf 3162411))) (node (node (node (lf 385031) (lf 3359083) (lf 385031) (lf 385031)) (node (lf 7583703085) (lf 17046683768) (lf 7583703085) (lf 7583703085)) (lf 123709085556937) (lf 131957302050988)) (node (node (lf 963857191810515078) (lf 14362386518) (lf 963857191810515078) (lf 963857191810515078)) (lf 33539064504365) (lf 52233044189211) (lf 974947)) (node (node (lf 12819112095) (lf 15435874321) (lf 12819112095) (lf 12819112095)) (lf 1630279) (lf 122610245099727) (lf 3211529)) (node (node (lf 89464347826477860678582308) (lf 109963645616186) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 129207314784459) (lf 127558852591782) (lf 3359031))))) (node (node (node (node (node (lf 548871) (lf 3522871) (lf 548871) (lf 548871)) (node (lf 10994520702001000833058) (lf 126456320278586) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 981897982156300482) (lf 66527500755045)) (node (node (lf 1433745) (lf 3309933) (lf 1433745) (lf 1433745)) (lf 131953275027600) (lf 8855378520966094717072) (lf 69826572574827)) (node (node (lf 48932092846103) (lf 819205) (lf 48932092846103) (lf 48932092846103)) (lf 4094074925) (lf 12765570287955625001034) (lf 1666396739890462770)) (node (node (lf 12819095703) (lf 983057) (lf 12819095703) (lf 12819095703)) (lf 56630687899719) (lf 140202699579599) (lf 3244301))) (node (node (node (lf 73733) (lf 3260741) (lf 73733) (lf 73733)) (node (lf 1053944579064422562) (lf 119861129461846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14027432133) (lf 62129453998121)) (node (node (lf 1712273) (lf 3539315) (lf 1712273) (lf 1712273)) (lf 11363464596172608667668) (lf 1810581) (lf 110621361578709332567638062)) (node (node (lf 1269787) (lf 327687) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 53332555816989) (lf 68726792364093)) (node (node (lf 1008894837821472912) (lf 128653061865496) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 7896134315035445444742) (lf 12986944728738332016672) (lf 3211543))) (node (node (node (lf 40134926082057) (lf 3227987) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719403) (lf 139652607492186) (lf 3288719403) (lf 3288719403)) (lf 7449862223) (lf 131407546245323)) (node (node (lf 29139004497941) (lf 3506557) (lf 29139004497941) (lf 29139004497941)) (lf 66524279136297) (lf 118761685827734) (lf 140203773485231)) (node (node (lf 1286173) (lf 15704342535) (lf 1286173) (lf 1286173)) (lf 11806195463340117327904) (lf 1826911) (lf 141304358756543)) (node (node (lf 29140078370853) (lf 1015848) (lf 29140078370853) (lf 29140078370853)) (lf 99135754527527676485861384) (lf 6778806307) (lf 3227941))) (node (node (node (lf 1286277) (lf 3490145) (lf 1286277) (lf 1286277)) (node (lf 16040452267) (lf 15436021862) (lf 16040452267) (lf 16040452267)) (lf 62128917192783) (lf 62129722662989)) (node (node (lf 47832447049751) (lf 327685) (lf 47832447049751) (lf 47832447049751)) (lf 11584834534455804051482) (lf 14564384969) (lf 141303419347177)) (node (node (lf 2214846491) (lf 1187894) (lf 2214846491) (lf 2214846491)) (lf 1613893) (lf 69825364418591) (lf 3260675)) (node (node (lf 88859811084653856798556166) (lf 13422362678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 50032947060803) (lf 1892455) (lf 3326251)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129204361732267) (lf 12483264570) (lf 129204361732267) (lf 129204361732267)) (lf 5167996997) (lf 62129454243913)) (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (lf 3557187603) (lf 5839151171) (lf 62129856897071)) (node (node (lf 84628054252196339615170568) (lf 15704342533) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8389107741) (lf 12765570287405265141786) (lf 8121147447)) (node (node (lf 1318945) (lf 17046683665) (lf 1318945) (lf 1318945)) (lf 98531217785703672605851654) (lf 9371954918370892693662) (lf 3162383))) (node (node (node (lf 1122437) (lf 3227975) (lf 1122437) (lf 1122437)) (node (lf 7315234859) (lf 128657222615126) (lf 7315234859) (lf 7315234859)) (lf 15906611405) (lf 16108036326)) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (lf 34638307581975) (lf 52232775720983) (lf 140203907735787)) (node (node (lf 10404224882845128286226) (lf 442375) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216705583) (lf 68725987057693) (lf 1711436585126035516)) (node (node (lf 2885984291) (lf 426024) (lf 2885984291) (lf 2885984291)) (lf 8486466157489704943750) (lf 141302345490649) (lf 3424537))) (node (node (node (lf 900799099506311300) (lf 3424599) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 131956428636256) (lf 3154468903) (lf 3154468903)) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 10537312403) (lf 3408255) (lf 10537312403) (lf 10537312403)) (lf 8120639541) (lf 53332287348809) (lf 1974385)) (node (node (lf 2214830101) (lf 983047) (lf 2214830101) (lf 2214830101)) (lf 1441184869865881632) (lf 53332690034719) (lf 140754602934462)) (node (node (lf 88253503491431971867082756) (lf 13422362676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 114912455614601) (lf 7181459523) (lf 3227943))) (node (node (node (lf 1679517) (lf 3424613) (lf 1679517) (lf 1679517)) (node (lf 8781505959783715651750) (lf 15704457322) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 62128917192777) (lf 68726792429645)) (node (node (lf 87421443301523) (lf 442373) (lf 87421443301523) (lf 87421443301523)) (lf 105015911211163) (lf 119311441666201) (lf 141303419314353)) (node (node (lf 2080595991) (lf 14362001425) (lf 2080595991) (lf 2080595991)) (lf 11953832472922519257092) (lf 140202833862875) (lf 3416479)) (node (node (lf 126455045701766) (lf 819254) (lf 126455045701766) (lf 126455045701766)) (lf 12175256455500821782594) (lf 108203214755541699262988326) (lf 3260721)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 102816082649251) (lf 123158724870216) (lf 102816082649251) (lf 102816082649251)) (lf 7315529805) (lf 66528037642341)) (node (node (lf 927837191354318982) (lf 3408241) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 12470404365078690807826) (lf 61030076833871)) (node (node (lf 84122774184073) (lf 983045) (lf 84122774184073) (lf 84122774184073)) (lf 4228341815) (lf 122610245001371) (lf 7986798679)) (node (node (lf 2214830105) (lf 10200989720) (lf 2214830105) (lf 2214830105)) (lf 127007083520195) (lf 53332690051153) (lf 3293455))) (node (node (node (lf 73735) (lf 3195211) (lf 73735) (lf 73735)) (node (lf 4094009381) (lf 139652339056726) (lf 4094009381) (lf 4094009381)) (lf 5436465223) (lf 61030211084331)) (node (node (lf 5570224147) (lf 3539321) (lf 5570224147) (lf 5570224147)) (lf 93696104730989123407757334) (lf 103367511432038939215151174) (lf 132507192058063)) (node (node (lf 102814874558611) (lf 14362001415) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866543) (lf 15101305051) (lf 69826438225983)) (node (node (lf 3422871587) (lf 14362001448) (lf 3422871587) (lf 3422871587)) (lf 44535120453641) (lf 8302034753247350751392) (lf 3244315))) (node (node (node (lf 368645) (lf 3359067) (lf 368645) (lf 368645)) (node (lf 7449468967) (lf 15435874404) (lf 7449468967) (lf 7449468967)) (lf 16040714443) (lf 62129722712165)) (node (node (lf 30238247673875) (lf 3539327) (lf 30238247673875) (lf 30238247673875)) (lf 3825541145) (lf 48934106505241) (lf 62129856716849)) (node (node (lf 6241361941) (lf 17046683655) (lf 6241361941) (lf 6241361941)) (lf 5570601027) (lf 69825498701903) (lf 17249059056)) (node (node (lf 56627600613411) (lf 819252) (lf 56627600613411) (lf 56627600613411)) (lf 128106595131529) (lf 59930162520101) (lf 3424553))) (node (node (node (lf 385041) (lf 3408231) (lf 385041) (lf 385041)) (node (lf 7583703087) (lf 16107143280) (lf 7583703087) (lf 7583703087)) (lf 123709085573321) (lf 132507057873101)) (node (node (lf 711652314142883974) (lf 13422362629) (lf 711652314142883974) (lf 711652314142883974)) (lf 104466155389082) (lf 123709622395033) (lf 9445818464107209818288)) (node (node (lf 6375596055) (lf 15033573472) (lf 6375596055) (lf 6375596055)) (lf 13758931139) (lf 123710025162911) (lf 3547567)) (node (node (lf 57727649128487) (lf 983094) (lf 57727649128487) (lf 57727649128487)) (lf 129206509478091) (lf 130857454854342) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3490115) (lf 1597587) (lf 1597587)) (node (lf 837765199746654370) (lf 131954818023496) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027432139) (lf 66527500738601)) (node (node (lf 663569) (lf 3359091) (lf 663569) (lf 663569)) (lf 11363464596172608782372) (lf 1777861) (lf 69826438291535)) (node (node (lf 972865490711134356) (lf 17046683653) (lf 972865490711134356) (lf 972865490711134356)) (lf 4228309039) (lf 122060489179290) (lf 1693419988264484920)) (node (node (lf 123705863954585) (lf 119856968712216) (lf 123705863954585) (lf 123705863954585)) (lf 118211393151171) (lf 53332555735073) (lf 3195157))) (node (node (node (lf 1122439) (lf 3440975) (lf 1122439) (lf 1122439)) (node (lf 15906218155) (lf 128657491050586) (lf 15906218155) (lf 15906218155)) (lf 6375989323) (lf 13355938164705535475754)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 66524279136309) (lf 103367511432038389123694614) (lf 140203773485287)) (node (node (lf 120407194820755) (lf 819207) (lf 120407194820755) (lf 120407194820755)) (lf 139650796044446) (lf 14832853149) (lf 1720444884026638398)) (node (node (lf 11409866915) (lf 15435874344) (lf 11409866915) (lf 11409866915)) (lf 99135754527527676485877828) (lf 9445746396616225063072) (lf 3277089))) (node (node (node (lf 9887797121271134814212) (lf 3318163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819243183) (lf 1015908) (lf 12819243183) (lf 12819243183)) (lf 8781650092566125297862) (lf 59930565189677)) (node (node (lf 47832447000599) (lf 1089553) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 66526963769369) (lf 13577312604388730732592)) (node (node (lf 14832345243) (lf 1187880) (lf 14832345243) (lf 14832345243)) (lf 13356277955) (lf 52232909938719) (lf 3187075)) (node (node (lf 56628003266595) (lf 983092) (lf 56628003266595) (lf 56628003266595)) (lf 8560262138234951729288) (lf 13134568226422340206628) (lf 3195179))) (node (node (node (lf 385055) (lf 3391851) (lf 385055) (lf 385055)) (node (lf 7583703081) (lf 17046683772) (lf 7583703081) (lf 7583703081)) (lf 132505178579145) (lf 130307833036972)) (node (node (lf 1253401) (lf 14630469637) (lf 1253401) (lf 1253401)) (lf 33539064504349) (lf 51133398278171) (lf 974899)) (node (node (lf 14966595743) (lf 15704342545) (lf 14966595743) (lf 14966595743)) (lf 47833655337027) (lf 140202699612375) (lf 3227913)) (node (node (lf 89464347826474012186542088) (lf 117660227125306) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 120410416439491) (lf 1071984270166769830) (lf 3408183))))) (node (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 10994736874783114616866) (lf 128655343566906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1053955576194228418) (lf 57731273498697)) (node (node (lf 1695889) (lf 3342701) (lf 1695889) (lf 1695889)) (lf 3691421747) (lf 8855446076609906966672) (lf 62129856929839)) (node (node (lf 18143619751945) (lf 1089636) (lf 18143619751945) (lf 18143619751945)) (lf 4094074909) (lf 12765570287955625000986) (lf 8523817079)) (node (node (lf 14966579351) (lf 1187960) (lf 14966579351) (lf 14966579351)) (lf 56630687883331) (lf 140202699579551) (lf 3260685))) (node (node (node (lf 172037) (lf 3342661) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (lf 15906513101) (lf 66527500509225)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 34638307680295) (lf 1613973) (lf 110621361578709332299202606)) (node (node (lf 50031738724379) (lf 1105960) (lf 50031738724379) (lf 50031738724379)) (lf 34638576148527) (lf 68725718605901) (lf 208915598770268)) (node (node (lf 1008894837687255184) (lf 10201530392) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8486430125394151096454) (lf 12986944727638820388896) (lf 3227927))) (node (node (node (lf 79790579942186610048679940) (lf 3342675) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 15033204832) (lf 3288719399) (lf 3288719399)) (lf 100949364644900102929465414) (lf 130307900137643)) (node (node (lf 10182728842672787832836) (lf 3539325) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 66524279136281) (lf 999917878962077846) (lf 140203773452495)) (node (node (lf 2214830107) (lf 15704580202) (lf 2214830107) (lf 2214830107)) (lf 1441185969646010416) (lf 53332690034775) (lf 140203773386943)) (node (node (lf 55528357437477) (lf 17046683688) (lf 55528357437477) (lf 55528357437477)) (lf 114912455614661) (lf 7181492323) (lf 3309861))) (node (node (node (lf 1417349) (lf 3514795) (lf 1417349) (lf 1417349)) (node (lf 12819226791) (lf 15436054630) (lf 12819226791) (lf 12819226791)) (lf 53331750395977) (lf 62129722662957)) (node (node (lf 84022336846697872777953286) (lf 1089576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11584834534455803985946) (lf 14564384921) (lf 132507057856721)) (node (node (lf 2214846487) (lf 12482723857) (lf 2214846487) (lf 2214846487)) (lf 55530236715075) (lf 105784551419033653416149022) (lf 3293443)) (node (node (lf 88859811120685952352403462) (lf 14362001462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 58829979623499) (lf 61029942616103) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 7315497035) (lf 66527500755017)) (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 5839151123) (lf 69826572574799)) (node (node (lf 84628054252200188107210760) (lf 15704563818) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723570810925) (lf 122610379350219) (lf 8523800679)) (node (node (lf 2214846489) (lf 17046839422) (lf 2214846489) (lf 2214846489)) (lf 98531217821735768159698950) (lf 9371950412022486253726) (lf 3211535))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 3288703013) (lf 131955757547606) (lf 3288703013) (lf 3288703013)) (lf 8707854109071898132676) (lf 15638249672)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (lf 93696104730989123407855654) (lf 52232641470535) (lf 132507192090831)) (node (node (lf 10404368998033204142098) (lf 1105974) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705567) (lf 12839366271999406604316) (lf 1711436585126035516)) (node (node (lf 3422855203) (lf 442408) (lf 3422855203) (lf 3422855203)) (lf 1646665) (lf 123710025179297) (lf 3490073))) (node (node (node (lf 237585) (lf 3473751) (lf 237585) (lf 237585)) (node (lf 4228243499) (lf 15033368672) (lf 4228243499) (lf 4228243499)) (lf 16040730831) (lf 129758144315562)) (node (node (lf 10537345173) (lf 3441023) (lf 10537345173) (lf 10537345173)) (lf 31339638497305) (lf 66526963769431) (lf 62129856946281)) (node (node (lf 4093911069) (lf 1106040) (lf 4093911069) (lf 4093911069)) (lf 1597507) (lf 53332690001999) (lf 1153061708313116862)) (node (node (lf 88255274378863047984037892) (lf 14362001460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 128107668906183) (lf 7181459491) (lf 3309863))) (node (node (node (lf 1679533) (lf 3457381) (lf 1679533) (lf 1679533)) (node (lf 1450033) (lf 15704490090) (lf 1450033) (lf 1450033)) (lf 101553310987325458780586000) (lf 68726792429613)) (node (node (lf 118207768879251) (lf 1089590) (lf 118207768879251) (lf 118207768879251)) (lf 12752216234) (lf 15101272265) (lf 9445818464107210014928)) (node (node (lf 4228112411) (lf 14362484822) (lf 4228112411) (lf 4228112411)) (lf 11953940561512599404548) (lf 123710025195679) (lf 3449251)) (node (node (lf 126455515504774) (lf 15435874358) (lf 126455515504774) (lf 126455515504774)) (lf 12175328513094859710530) (lf 108203214782563847118569510) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 129204361715875) (lf 13422592072) (lf 129204361715875) (lf 129204361715875)) (lf 6241755205) (lf 62129454227529)) (node (node (lf 139273) (lf 3441009) (lf 139273) (lf 139273)) (lf 3959840787) (lf 14832836805) (lf 61030076833839)) (node (node (lf 88520954912905) (lf 1089656) (lf 88520954912905) (lf 88520954912905)) (lf 4228341807) (lf 122060556427466) (lf 7986798647)) (node (node (lf 6509830173) (lf 102264782405656) (lf 6509830173) (lf 6509830173)) (lf 118211393167559) (lf 53332690051105) (lf 3326223))) (node (node (node (lf 188423) (lf 3260747) (lf 188423) (lf 188423)) (node (lf 7315234853) (lf 123159932829786) (lf 7315234853) (lf 7315234853)) (lf 6376005711) (lf 59930565173291)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (lf 3825655861) (lf 103367511432038939215151126) (lf 132507192058031)) (node (node (lf 120407060603027) (lf 14362402902) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866527) (lf 123709890977997) (lf 1720444884563640414)) (node (node (lf 6644129827) (lf 14630469672) (lf 6644129827) (lf 6644129827)) (lf 48933703852101) (lf 9445746397716005191840) (lf 3277083))) (node (node (node (lf 368669) (lf 3391835) (lf 368669) (lf 368669)) (node (lf 7449600047) (lf 15704342628) (lf 7449600047) (lf 7449600047)) (lf 14966972615) (lf 68727060930667)) (node (node (lf 47830433718291) (lf 1105925) (lf 47830433718291) (lf 47830433718291)) (lf 8120639529) (lf 66526426882073) (lf 13577312605488510992464)) (node (node (lf 6241624093) (lf 17046757502) (lf 6241624093) (lf 6241624093)) (lf 5033746499) (lf 69825498701855) (lf 17249059040)) (node (node (lf 30239724216359) (lf 15435874356) (lf 30239724216359) (lf 30239724216359)) (lf 8560262142083443769540) (lf 59930430971941) (lf 3457321))) (node (node (node (lf 647185) (lf 3424615) (lf 647185) (lf 647185)) (node (lf 3288703017) (lf 139654083887216) (lf 3288703017) (lf 3288703017)) (lf 132505178595529) (lf 132507057873069)) (node (node (lf 963853893275631750) (lf 13422862408) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094124085) (lf 1008925627905540248) (lf 9445818464106941382832)) (node (node (lf 6375858207) (lf 819217) (lf 6375858207) (lf 6375858207)) (lf 13758963909) (lf 140202833862863) (lf 3383707)) (node (node (lf 57727649128485) (lf 1015862) (lf 57727649128485) (lf 57727649128485)) (lf 120410282221763) (lf 130857454854310) (lf 3473717)))) (node (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 1053937981860438178) (lf 13422755912) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13758980293) (lf 57731139051561)) (node (node (lf 1187977) (lf 3391859) (lf 1187977) (lf 1187977)) (lf 11363464596172608782356) (lf 1777813) (lf 69826438291503)) (node (node (lf 972861642219094152) (lf 17046741118) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228309023) (lf 1810525) (lf 1693419988264353848)) (node (node (lf 123705863938201) (lf 123155503644696) (lf 123705863938201) (lf 123705863938201)) (lf 127007486173379) (lf 12986944728738600517712) (lf 3227925))) (node (node (node (lf 1237127) (lf 3178833) (lf 1237127) (lf 1237127)) (node (lf 15906250925) (lf 131956025983066) (lf 15906250925) (lf 15906250925)) (lf 7449731147) (lf 13355938164705535279146)) (node (node (lf 84672462880915) (lf 3416479) (lf 84672462880915) (lf 84672462880915)) (lf 3825655849) (lf 122609976533143) (lf 131407411994831)) (node (node (lf 120409073901723) (lf 1106020) (lf 120409073901723) (lf 120409073901723)) (lf 139650795946142) (lf 15101305037) (lf 14093884494345342271550)) (node (node (lf 29139809902627) (lf 15704342568) (lf 29139809902627) (lf 29139809902627)) (lf 99135164195684672269221896) (lf 6913040483) (lf 3359011))) (node (node (node (lf 1286289) (lf 3342687) (lf 1286289) (lf 1286289)) (node (lf 16040468655) (lf 17046683748) (lf 16040468655) (lf 16040468655)) (lf 1712209) (lf 68726792478797)) (node (node (lf 30238650327059) (lf 1187973) (lf 30238650327059) (lf 30238650327059)) (lf 34638710399019) (lf 66526426767385) (lf 141303419363561)) (node (node (lf 10805813397) (lf 426001) (lf 10805813397) (lf 10805813397)) (lf 13624713411) (lf 69825364451407) (lf 3195139)) (node (node (lf 56628540137507) (lf 1015860) (lf 56628540137507) (lf 56628540137507)) (lf 8560262142083443769480) (lf 13134550210374361710628) (lf 3244331))) (node (node (node (lf 647199) (lf 3457387) (lf 647199) (lf 647199)) (lf 91882494582086001678942224) (lf 132506252353741) (lf 131957301805228)) (node (node (lf 18143619768341) (lf 14630821978) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860085) (lf 51133398212635) (lf 811091)) (node (node (lf 10671579287) (lf 15704662122) (lf 10671579287) (lf 10671579287)) (lf 56629748359235) (lf 122610245099679) (lf 3260681)) (node (node (lf 89464347826477860678582280) (lf 119859250413626) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 129206509461699) (lf 130857387475110) (lf 3424567))))) (node (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 10994736881380318609451) (lf 131953878499386) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1679437) (lf 57731273498665)) (node (node (lf 1302663) (lf 3162479) (lf 1302663) (lf 1302663)) (lf 3959857203) (lf 8855446076609772716176) (lf 69826572574823)) (node (node (lf 48930482233365) (lf 15435874309) (lf 48930482233365) (lf 48930482233365)) (lf 8389107765) (lf 12765570287955624935450) (lf 8121147495)) (node (node (lf 14966841503) (lf 1015825) (lf 14966841503) (lf 14966841503)) (lf 56630687948871) (lf 8265145767599913156766) (lf 3293453))) (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 3288703019) (lf 14362116182) (lf 3288703019) (lf 3288703019)) (lf 14832738501) (lf 132506789404873)) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (lf 34638307680279) (lf 120960776175764) (lf 110621361574202983892762670)) (node (node (lf 50031738740763) (lf 425991) (lf 50031738740763) (lf 50031738740763)) (lf 34638576148511) (lf 68725718605853) (lf 208915598770236)) (node (node (lf 1335331) (lf 10201563160) (lf 1335331) (lf 1335331)) (lf 8486466154191170060422) (lf 141302345490653) (lf 3277079))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (lf 14027448523) (lf 130857723322570)) (node (node (lf 10182836931262867980292) (lf 3359103) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3825639465) (lf 122060220711062) (lf 140203773452463)) (node (node (lf 1946378261) (lf 16107044871) (lf 1946378261) (lf 1946378261)) (lf 1441185969646010400) (lf 53332690034767) (lf 140754603065566)) (node (node (lf 55528894308389) (lf 442420) (lf 55528894308389) (lf 55528894308389)) (lf 128106595147973) (lf 6913024067) (lf 3162407))) (node (node (node (lf 1679493) (lf 3375461) (lf 1679493) (lf 1679493)) (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (lf 62127843418185) (lf 68727060930637)) (node (node (lf 84023517438318590189256710) (lf 425989) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11584825526706189451290) (lf 123709622509769) (lf 141303419347121)) (node (node (lf 4228128799) (lf 12483436602) (lf 4228128799) (lf 4228128799)) (lf 55530505150531) (lf 123710025195735) (lf 3326211)) (node (node (lf 127005338427555) (lf 14630469686) (lf 127005338427555) (lf 127005338427555)) (lf 58829979639883) (lf 108203214782563847118798918) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 129204227498147) (lf 117661166649416) (lf 129204227498147) (lf 129204227498147)) (lf 5436448837) (lf 66527500754985)) (node (node (lf 1695903) (lf 3342703) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 6107586627) (lf 69826572574767)) (node (node (lf 84628054252200188107194376) (lf 16107044869) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723570810909) (lf 122610379350171) (lf 8523800663)) (node (node (lf 53328528793625) (lf 10200875032) (lf 53328528793625) (lf 53328528793625)) (lf 113812943986883) (lf 1843297) (lf 3244303))) (node (node (node (lf 1613957) (lf 3457353) (lf 1613957) (lf 1613957)) (node (lf 4094042157) (lf 14362280022) (lf 4094042157) (lf 4094042157)) (lf 1695823) (lf 16108036296)) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 93696104730989123407855638) (lf 52232641470487) (lf 132507192090799)) (node (node (lf 102815008792731) (lf 12483354682) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672815) (lf 12839492372788972978204) (lf 1711436585126035516)) (node (node (lf 6644080675) (lf 12482723880) (lf 6644080675) (lf 6644080675)) (lf 44535120453701) (lf 141302345490593) (lf 3162395))) (node (node (node (lf 368657) (lf 3490135) (lf 368657) (lf 368657)) (node (lf 7449468971) (lf 15033401440) (lf 7449468971) (lf 7449468971)) (lf 13893198023) (lf 130857655943338)) (node (node (lf 702645114753925252) (lf 3473791) (lf 702645114753925252) (lf 702645114753925252)) (lf 66524279119913) (lf 53332287348761) (lf 62129856946257)) (node (node (lf 6241394717) (lf 1015815) (lf 6241394717) (lf 6241394717)) (lf 4765294659) (lf 69825498701911) (lf 140203706269886)) (node (node (lf 1368103) (lf 14630469684) (lf 1368103) (lf 1368103)) (lf 128107132035269) (lf 59930430972003) (lf 3326247))) (node (node (node (lf 918828892453732484) (lf 3539301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288719401) (lf 139653681234026) (lf 3288719401) (lf 3288719401)) (lf 101553901283135817486237712) (lf 110016382146554406048989228)) (node (node (lf 118208171548823) (lf 12482723845) (lf 118208171548823) (lf 118208171548823)) (lf 12752216218) (lf 15101272217) (lf 9445818464107210014896)) (node (node (lf 6375596059) (lf 14630920282) (lf 6375596059) (lf 6375596059)) (lf 11953940561512800755716) (lf 123710025162959) (lf 3482023)) (node (node (lf 26940786663461) (lf 15704342582) (lf 26940786663461) (lf 26940786663461)) (lf 12175328519692063703115) (lf 128108608413863) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 129205167055019) (lf 126457259802696) (lf 129205167055019) (lf 129205167055019)) (lf 7315497029) (lf 62129454227497)) (node (node (lf 270353) (lf 3457393) (lf 270353) (lf 270353)) (lf 33538661834789) (lf 1810649) (lf 69826438324303)) (node (node (lf 720660063086346376) (lf 1015813) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228341791) (lf 122060556427418) (lf 7986667575)) (node (node (lf 6509830169) (lf 109961363914776) (lf 6509830169) (lf 6509830169)) (lf 127007486189767) (lf 53332690018337) (lf 3391763))) (node (node (node (lf 319495) (lf 3293515) (lf 319495) (lf 319495)) (node (lf 7315365933) (lf 14630551642) (lf 7315365933) (lf 7315365933)) (lf 7449747535) (lf 61030076801067)) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 31339772813353) (lf 103367511405016791359471638) (lf 140203907735759)) (node (node (lf 120409073885339) (lf 14630838362) (lf 120409073885339) (lf 120409073885339)) (lf 105015844126878) (lf 123709890977949) (lf 1720444884563640382)) (node (node (lf 87650737709102135901454371) (lf 15033172008) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 44535120437257) (lf 9445746397716005126304) (lf 3178785))) (node (node (node (lf 630813) (lf 3277149) (lf 630813) (lf 630813)) (node (lf 11879702699) (lf 16107044964) (lf 11879702699) (lf 11879702699)) (lf 16040714439) (lf 68726792478821)) (node (node (lf 30238650343447) (lf 1089543) (lf 30238650343447) (lf 30238650343447)) (lf 8120639513) (lf 66526963769417) (lf 13577312605488510992432)) (node (node (lf 10805813403) (lf 10201735192) (lf 10805813403) (lf 10805813403)) (lf 6644392003) (lf 52232909938767) (lf 17248944352)) (node (node (lf 56628003282983) (lf 15704342580) (lf 56628003282983) (lf 56628003282983)) (lf 7969930299079227113608) (lf 59930162274341) (lf 3522857))) (node (node (node (lf 253959) (lf 3457383) (lf 253959) (lf 253959)) (node (lf 62125695672361) (lf 1015928) (lf 62125695672361) (lf 62125695672361)) (lf 132506252353743) (lf 131957302051020)) (node (node (lf 963857191877664902) (lf 14362001413) (lf 963857191877664902) (lf 963857191877664902)) (lf 8389107771) (lf 1794139) (lf 9445818463007429755056)) (node (node (lf 10805829787) (lf 1187940) (lf 10805829787) (lf 10805829787)) (lf 918844288368394372) (lf 140202833862815) (lf 3178761)) (node (node (lf 89462576903014139050622984) (lf 17046683702) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 129206375243971) (lf 1071984270166769830) (lf 3522869)))) (node (node (node (node (lf 873787397950718084) (lf 3195205) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1053944579064430763) (lf 13422788680) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14832738507) (lf 66528037642313)) (node (node (lf 1319057) (lf 3424627) (lf 1319057) (lf 1319057)) (lf 11363446580124630417428) (lf 1810629) (lf 110621361578709332567834670)) (node (node (lf 972865490711134344) (lf 1105937) (lf 972865490711134344) (lf 972865490711134344)) (lf 8523341879) (lf 53332555817037) (lf 13872496543862660726840)) (node (node (lf 725166411895472272) (lf 10201366552) (lf 725166411895472272) (lf 725166411895472272)) (lf 127008023044291) (lf 12986944728738600517664) (lf 3277077))) (node (node (node (lf 1368199) (lf 3211601) (lf 1368199) (lf 1368199)) (node (lf 129754184655018) (lf 14630715482) (lf 129754184655018) (lf 129754184655018)) (lf 6375989319) (lf 13355929156955920744490)) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (lf 3825655833) (lf 122060287959238) (lf 131407411994799)) (node (node (lf 120409073868947) (lf 15435874311) (lf 120409073868947) (lf 120409073868947)) (lf 4228358193) (lf 15101304989) (lf 141304358887647)) (node (node (lf 55528088969251) (lf 16107044904) (lf 55528088969251) (lf 55528088969251)) (lf 99135754527523827993837576) (lf 7181475939) (lf 3391779))) (node (node (node (lf 1417361) (lf 3408225) (lf 1417361) (lf 1417361)) (node (lf 11745452199) (lf 128658296356966) (lf 11745452199) (lf 11745452199)) (lf 53331750412361) (lf 68726792478765)) (node (node (lf 47830836371475) (lf 10200743941) (lf 47830836371475) (lf 47830836371475)) (lf 33539064487963) (lf 12691792317210438467608) (lf 132507192074449)) (node (node (lf 990879889489084564) (lf 1187892) (lf 990879889489084564) (lf 990879889489084564)) (lf 13624729795) (lf 69825364451359) (lf 3219847)) (node (node (lf 56628540203047) (lf 17046683700) (lf 56628540203047) (lf 56628540203047)) (lf 8560262142083443753096) (lf 13134568224772871192612) (lf 3260715))) (node (node (node (lf 9961593105864873607174) (lf 3178861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849709) (lf 132506252353737) (lf 1957999)) (node (node (lf 13745439023113) (lf 15033171973) (lf 13745439023113) (lf 13745439023113)) (lf 68723570860077) (lf 52232909905995) (lf 811059)) (node (node (lf 12819095707) (lf 16107044881) (lf 12819095707) (lf 12819095707)) (lf 47834058006599) (lf 140202699612367) (lf 3178765)) (node (node (lf 89464347826477860678565896) (lf 123157785346106) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 129207314800843) (lf 1908841) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p2314103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd43b588c711761cd4392867f0ca21bca37bc0a301421bda604ca8b0cc22a4a603c729038e2314588829a980b23244484c0380ba169c3aa4c018576257a5ffcb710e511bde37b86f50ca219fc3928b710e69217e02e898d0e22258a030cb2510bd0176030805d0ae215ec2a04bfd8d022fee2e285e697f3135c30f8bf90eda1c625fcc46b09ae16725fbc285053522ae26d88aa97eb071c571496785de259a5f9c1ef0dad2fc632885d897df07642f44bed88d616725f5c2ad119a1ff645687fc97d323345f3c8ad10e92006427886510012f9642488bd113922ae16b81970e3a167c3b6c76d11552f8e1838be1838e0a8a5edc71717b52f7e13d81fc97bb2dac4534bdb81b612d25ecc27b0dad2f5e341873497ab2dec2ed4bd3958a176a5e8c4050a3520561a387738ee620525e7c6910bcd2f362a7873497970a341574a91952221aa5e4c46b0da92f1e23586da978b1c1c301871897870b044b14bc18c36256a5dfc6910bd12ef61b485d897770d941bd83be9773122c3ac4bb786260aba5dac6570e4d2ece0ec85ea8f531fe446487a8976316fc32986130bb12ebe00587c90ebb22dc3ae4bad832a1e063c0807e8fc70de425b47698fc60fac3b48838975708cc116834a9753036c1584aad870611ac36a889111921c4c5564ba7850a0aba5d2c691063e2b525d1c191063a0d225d0c0c305392e7e0cb85a2973b0bd41a34b9b8e0e1c7a5ccc2cb050e0bd414d477f8efe016a549ca9311551d6e454876b11762a823acc75b0eb12e5e1c184b2972b0c1c3944b9380fe1a843c9885b11192e463fa85da906322d44184b8f8d6a2e360f385f496ef0e845bb4b8b885619ea5c3cb87171626c430b8a149717188c30a89b897131ad437a405f80be0184051867b0ded2e1e52b8a1b0c3a26fa5c2cb85142e18744dd4b858c0a181c4d84b8389e616e25c0c3970be52dfe31385f48fef22bc38d47718fee1dc438d4b7d85962cc25bdcac50e312de64668b410e3120be44c882e96ef1acc2f94b0f804e00943858285161e1c725bac90b0cae240a5b9c1cf0be92dc658488b896df153c5b6c711063e1ce2578caf10965212e456884a96d723244234b6984f607fa57ccb69120d040e57c810296d32bf44814b4b8e1217143048b1d8706179a081c10311d5217621a8b4a8ee31dcc4594103820603443b847ad90ba1e5603f87690f291dc6011802512260b1459d88b10ee21eb4087819711fe229c3ba88c70e1623dc58b891b063e2c72369c3490da6168a5b3c2fd05c52d9623585a2968b04fc28d4b378e1a1a6c39a410395f2040a575c13f05e507ee0fd88b28207244c06888f7166e246c5b280d1166e246c26e810309921c144798aeb09820e642a189070e72231c3ba88a7168a1c6a5b2c31f11d507ee0fd87d78ee61f5a3e9c8ad0fa52d8e584886696c32d7c3944afd8052009c57e4b5f95221fca5aec5bd0bcd2d6e2de85ea96b3153c387873896af21a43e84b558b061b143a34b53873217ca5a8c26501251db63b68860969f1fc44084b4d8aa6168c5a5c4370e691fc645e87f09693159c2604869917a21a25a3c8650f592d1630788e296871fe4464880e96831db44554b3f8fca1ebe45a87ae967b22ac4568812966f136c59b4b3b8e161c7259cc73908861cda59bcb1711fd1e3603f812d0f1a1ec645b87b0966b12cc220873496671a3439a4b318e121c72597c8af10ee17a23eac2f70e511dbe3b787d4965b0ffc28d4b2b8d621d22594c729164f22a4592c8bd11752c8e58487ee96432ac43f74b1f8a921ce258ec19711fe1ce42708b1b8a86130258cc57d098d2c5e2b88b1589c21302589c5330a2d2c463b987f6961f22a445e87f1053d1fd643687f4961b1cdc585c8a7161323244634b0795ca229a582c8ab115a2252581c57b098d2c06290872895ff0e042f34afd8b7a177257dc82f113222ba3e5c8a50f952be606d88ea95ef0b84402c77510092bd6457871e95e70e1c25984430bcd2bc642588ad119920ae452882a95df1c4c2448557070e12ca576c39915d7138c2614ac395861fc23efc88b0fbd2ba614382fd05352b9e14282b703b20a7c2f587ef15cb23244384ae38b7a176a07ec285118e23343ba876d0fde203c3fe829d068e03f41574ae18486080a56fc831116a2072566c45715992b76363845701252b6e10c864e95b316fc329863a95af1aa43274ad58e0a1cda569c5bf0cae18e2568c5bf0cae2a8431c8acf917221e64648878959b09a40494acb86660bba564c4210a312b1e13182ec958b21a4561c8bd11512b0607180e1157d1ffe3ff8877913221da55fc1dd03be2a5e54b800a957b0cd42c2874e90db1dbc4364abb81b60aba55cc26503751e063c6875f80b61d7c3c047598eb2002a55bc00b00b61d6445a877e956b0ab4559c8a7156323243fc4aaf8c26176a556c8710bcd2aae1ff8aa98afe1452553c6090e312a9638883290e6d2a8e3308aa1860e1c9a54fc399097d2a7638985e695370e3c54cc3fb06c12a5e03f875d116e1e3254ac78d00fd2a4e3928a918eda22fa547c35d0c8d2a3630487070e352a2e309871a9513275430489d8950f2a1c51284d7141d2a1e26684d114252a164f184d113c92a0e1608a818596271a53fca7f14b2298c3008a7094ff29fc529860914ad29fe301861314c129f651384cd1489) (ReplayFast.packedGroup 6 0x7a020c041003d00fe01f801e807700ec00f40318062007a406c8d5003d022e045801e807b00f400f405b901a016a005c80d00151f3e40687ce80ff216c03f476590b61d9241bc85b106d1e1644587848ecf222c3b3476391161d8a41ac88b1069208e44588228fd7222c3f5477d91161df23c9c8a50f251d8645287608f8722943e147a5914a1e923cec8a50f391dee452877a908722dc4404833916e20ca3edc8b70fb51e6e45b879a8fb322d43ec47c7916a1f1a3d0c8b50f411efe45687be907722f444e41b7917a06da05bc8bd016d206e45e8854900f22f440347bd91921ef23c8c8c90f211e264648788902f2324429480b902e202a1acc86506b12066432884e8e07228c38147bf913e1c0a3dec89b0e051e5e45087028927211424947939086124a222c83b08890d6640d83588f2320641ac41b78f7e06da3c4c7bd036d02de3cb80b680ff1e4c03f47858f2201fa02dc78900b51e0e3c1805a8ecf1e1402d400b8ece002a3b2c76500151d8e3b1800a8ec31d8400549818e2a26022fdc2c50bf52b9e38a8ae681fb0ae407e4c5589a23162626c71318cd2d363828b4c95e71c4c5794ac1806a2b0255fc037157d30de3888c8a97eb1c4462a4bcd8b7a31325bec70f17992d2e3408b4a961f1c1438d4ae18c02317a56ec60717e92b3615d8b0e890f13345be448585822cea238c04115b9039e01a80e684fb026413e4199812e0662062c0250189031e01280c68397009c0e541cd804e0732074c03501d1039601a80e483c700dc0f141e1806e07820f2c03703c90e2601c8388871b00e41c6438b80720e2a1b5c02906d50db6014836c88db026c23640478046011a022c023008911be04d8470884b026c237436f80520dba051c0a308490eae02083aa874701041d143a780820e9a1d4c04107510e9602083a4809700ec02544838146121a240c0a309010a0e05184848503028c24140cf805a033a050c0a10501067e0508282813f027c0cf41a3813e068a024c03b0091069604f81a4908f089c57047f980822b32079c03d01e503de01e80f681eb00f407a41ed807e07b20f4c03f03d103e601e80f88343027c0d041eb807e07aa1bbc02f06ed1f8e20e8c368bf71c2c26a80db0e3a229c46487f9108e0acc15781cf0e021f8c2fd4cab8dfe0a3c0e585da9953065c1648346994f0ffc28a4ca5874217f2651c3ff0c8d32861d786d498f70ffc35e864691330ffc63d445b87fe116a43ec89910f922ee45d871c993f073c1bc85f8993b0a6c3f9c8ad0fe5326e454887b917a21ea64cc20904d522ee45d88a8992f19cc33a806e992b054c394478b8f1601fa649c5710e952fee1c18bfa992314ac647c30f0e51323612a82530559322e1988c898aaa1ce2643c0c3061e0a72642c15305391e1e02d885b0f0d320e2ac8c81891212ca63fc6550e4d31f6592884898cb319436a475d8eba002a63dc51d0a2931e602d836b0f062086452882098ef091c12282ac903f22dc40f4c758a421c9245dc8bd11761c9a639c67f0e9d31c638a81dd0b9217a2637c6910e6931b610c82ec98d715ec3a74c69960e1c62633cc670bcd301636a8871980a21c2633c6fd096d31963938679964a224a33bc67700da19e2631c07f0f161f92413c8b5104d31862ed85e10b820daa62fc5bd0e1a1a1c2f44c5d8c2e2f6262dcc5b0e221c5c5194c5b93ca1c3c4fb433b8e121c2c4f243398676023419c4c598c1a0e0c38c8bdd0971315e45f88610a561ca40a6859e98ab0cc4629c5630e7121d643a88ad119a1cda628cac30535313e21984b2989b1c1c301871b160e17aa625c2f714091096212848098930af4623c28d188b0c4c156489d913a1c0a5a8c03f16a1310e35c8c4186661d2261fc287050a27823fac1c70fea2fd261ec94d012530ee0c184c6987316f42df8a5e8f1722d43c547f58fea0a6a61bc35d08092f963818be5096530d635d8c338eae1d1a443c8b5110d2f065e08984986301fc072879111161e9a617c287053530b61428aba9857195c3924c29839e17aa613c27b0db5309630085d890d722b443547ab915a1eaa611c34716860aba610c285172a0ad460e4c1f89c62a7a60ec8bf0ffa0aba401c8171005306e06884c69833006c05d8bd0982f1aec3a3484d90ee213260acb0b0e693036606873897db132c5f64c13964e1c82608c4dd0e41303e2448b96981b2c2c38d4c0b97ba1c8244bc899112d300e1c1846b077530061db81fe97870c6439b4a938ca626362df85da85570aac2f64981855e2b04156478f8f1e01fa4beca930e3125b61c184b692cf187c3b58b270e31231e312872090c70b4438e476d832e167c3b687208eeb2194431476b8caa1c9237bc01b027e2f422d3cacf0c75017602e89848b1b12245ed405f85fa1ca202ec98900ba25b4384805f130214745e1877480bf26242c6805d12da1474042808100be169c3a189730b0e2614266850f12c60b0459d88a90ed622ec3ea896680bf258c28e805d12da16344c480a30142261402f86f5118e22a43b588bb0e520c1c4af405f93121aac4be805f118e22a43b588bb0dee1c9202fc0a100bd231e2ff871710bf0b0438d46f78cae25da2c6c05d010a02042c585330b1901764c28c0312c6217c02e8989131a150c28e8c010dee26043bacc0912ed1bde05180a10dee17fc38d88a71152)) (q (ReplayFast.packedGroup 6 0xabc32a89f309b636126c1c05f1b0616444898acd11d536162d1810d008610926c1c05f0b22360c6c2871d1295353664888bf11721fcc4028d4c9b0f154c2aa828705fa361445f88b90fe62014584829d05c60b8439b80c10f1936162a98555050e0bf402f87270a522bdc3af8787152a220c6c28737119a232c3f98807166a0b8a6c2c28705fa1a64127868f05c219bc40487f3123d2bde1438af699f733ec0624d83850e0bf445488a7164a1fc44038b0900be324417187390a52155459a4d258a5234926c0c0a7091a12d26bfc005018935f63488a628217117c2d14103804a008c081810a9af721742d04d7985fa260c3b889749aef30bc17c81bd156d35d624680af09692cd614382f9053a1d9c05487b502592bde17c822b15ee1fba2b0c561166935ce22084b295e315845788b369ae308141734d578aa6355a591cb2313b935be2df89d69adb275c34189d89ad7189c5a94d69873217f26b3c5c30b821d72591cb23149d35960dc821a96371fec46582af0e72034458d4d6390da176a6b0c4eb0732130a6afc095013207fa6aec24904a607e26adc24f0f0135665a088088f4b0abc64687a501cd355e42e859c9aab295c3418a549aa716fc5154d51841e1922684c2f503220d1a591cb231a1229ea6a7c017002600fa6a6c29d028e0b8a6a2c04303f934264e18a7709ee34223edc7db152934261678987129e0c646848b5915aa1ce451884430a8615546a2871b0c1e18945328c1f143d351645488b30fe2201c3b98d449a97198c23486d49a8b0a1c18c82f51a891dc60e3861b0ee230ba6a4c8691a8f071c2f04d0991a61dcc4658807119a1fcc143831905ea34223c6c24f0f19351614e82e3068a32a41a380a9028a09bc062879d0f1d350e22887e29a830b3c17cc28705f12c8e5278b2313b934fe24887609a7b0c6416a8c0c9a7719c402d8884871b0d3c1c64b23938629ec5208a5b0a922c8a69cc46b0d061b5269bc979127e1e0269ac625142934ce2e58d31891e20ea697c1d703a62a5a60acc150e3534b639a88cd1682349a695c51f1a4934a62ff8d2795061c6a692c4650b39348e5cc81f50689348660f8aed16a611640c285889a3f27046858a709a3b09ec1a242f985f2346e0e1829a9a3307fc0fe81a903c9345e0ec8bbe9a2b12442478127152d344e534846b143134460128027053d343e65789c69a1b117c3c04d0b84f60b1c1a24d09853a0b8c6548347028a02a40b1812d018a1e743d94d0791961cd2682c8cd1682121a138c2710db1340e06287630f3d340614689c699ff0ca44e34cfd82522ada67dc79d0f0533e604d80970b4533de5228a270a8a28da4b7c96f002e004c00a884e91ab09ec46a4cef99de04aa67ac5bd0b8633d23d2c7a50f1d33d601c84390716002c4164cf38b7a20ea678c9cf0a8a2732591c31912222c8c39c4cef8f622a52488c2f5122133b614682ac99d7082c3254ce9949a148451f4ce786260bdc1a24ce5936e338e26689b299c3281418982e299bf228442d88ad113a121466ecb2717690b1616289ad05b2264a162c2c50586263a66dc9ef0cae27aa66cc9b709ae26c266bca510a42290a66aca5d0c362712669c26304ce06ea668c1e70bf9333e10c8c970c91333664b86469997189c2f94cc986761c62663c041007a130a662c18501ed330e22a83aa977f17143868bbe99830c6439c4cb9997232fe537865714b932f63408638997706040a04cb994de32c452e4cb7987232d632b85d89967227442d8cb18b7e176262fcc5f14d2195c52b4caf8e220ca439c4cad88d6010c1e04cab8dba1b8c323499d995632b426b84dd133932b650984db132d32ae52689a509b2287249bc37507ad246648c89369917061407c409d8c2e188452c404b813a012a633cc67135a0afc4c74c6785a60af44c94c5f8caa198452a4c59938228244ed893114b1315652284db133d25565228521146d25464f5891f138d25364cd80db13cd24664a28a2509aa267202ec05d0a7224624a4c2390c91251626684db1331250645184cd116924f64278521114524e62fa85fd079a18ba49bca4d145e133c4d2493593a2273426689da92630bf4330891f16be1c9a497c041007e17f2496c5bd1253076441d85eb096312c415849258c8e237433e49218c421c2438d491f838e2ba248cc50d0a7623740374911850e243616388fd838e0a6a478c40106c12376323823b0c9d235638a88d491b3065c169834a91ab0a3418982bd03b20ab45a183449193071457148bd850a32aa45bc70718a91fd630387f4803f244400f48b591f222d2456c8ed1159229648c88a49147240445148a1922a228244fc91d113d2276486889c913723d444d488b91d2222a440c8e111012196484886490b7241442d485591ca2152429c8f110a5213e47e884e81272374049484591b6211201dc02b007500c646b8030901b0084406404b8056012a024c02b0091011e04a8046808b025402240478066011a022c0330089024e46c8092802f005c0494015802a024a009c0130125007e4a4801e916b24d400f48ad925a007a452c951003d228e49c801e9143253400f489f92aa007a44ec945003d226e498801e911724a400f48819242007a432c941003d216e49e801e90ab249400f4853925e007a427c937003d211648f801e8113022400f4087810e) (ReplayFast.packedGroup 6 0x8bc3af48718d0e18043308251048e2b8443886d69bf305f40794df7887e05d454a4df5855e0944158437b89160dec25b4da181820a2c14e4d9f8c361c6a6bcc015002e00f26adc55d166d1dc616787709a471aa42fa4ac389161d72366c625161d13e626e84d3145d0cae2ae87348253000c69187ab137e356c094422995860a72094c129138106d60d58229040904a649188e312b20bf4143858f02521ce41958737167213e445481b5117e22e43f9880505c20b8c0b7878f0f862a0c545829b035608a40e641b585fa1c9c3668d7882530bf414388cd11961fcc592880700be1c9c6e682e105c6199c33081490ece1e1c3c6879f0f8a13ec3df81b5039a0a6c15082d10251347e30989b898b306bc0e644f985fa0a1c592880700be1c9c6e684f905c6199c0a4878c8f57348c3d58d1e901713bc4d247ab858e37d43d582db18b113e62af855d05fa0a1c02f8dcd09f2149429382e30ebe202c54a88d3065535c633086d48f570bf414382cf0c42375c45488af114e2c943f88807112e2c2402f87271b9a368414d832b190a19443338655037a1eac1708d9f0e6d1eae642828705fa36843998de50efe1eac3ec84f91ae137d653882cf05fa1dc452b4df38f5e02ba6f8c8b9102e140a6f7c80b118904a6094812501892a4e1e3835b06ed1eb630b8a928acb1eb42b24ded86be113c1d14a93838e2a4a691cd23138537ae5d88b6317ad37a643687969bcf225c36a4de58136026436c432b8656378e34787369bb3357c0e389749a470b1c5398d231bb137862e2883a9bbf11b46eec05b1081376e32985d89a4722cc3b9831905ea347254fc4e7153d347e18c8739119a234c3f98b410ee6347c167871b059e18846914d1f85ea347a691cd2314e1376653b8a73059e375e310871a9bab132c1c18dd38bce1bf4259438d89b20e326e8c52b06021ca26e7c86118ae34943bf4dcd85fe372e334872697e72b843308bf315c53726124825303f9371e11a87269b8b0b4c0cb83489b8707646764dc18b92074c2f44dbf86ba10741bb4dbd903e1d7c0e28c6080c301842d04dbb87060eea6dcc77b0f0536de0cb80c49b6b11a420b86d49b670dec6d24db1832a054c2cf4daf882a351a6c6cd8d033136b63f9829c8f571e1c3f082fd050e1eaa6d5c6670da936a659287fa9b4f2d7c02f4d9d96be0a723d5cae90f5636726d2c48b0965368e5928b1a9b43009401382a09b3f080433f868f040a1f843c3864912f5367617381bd0409342e17a8d0a9b1f363c28a4d9b8f3a03126ccc7d90409364e2918d929b2f29ac2df8a589b2b0bd46544d2385ea348a5f6c4cb08d62fb40a785a29b2704942824d9187da142a6c7c1810a3136363c287ba9b0b056405c80ce871b010c1e0838d0785343e17a82e2990b0a1c17d8c8499ff10643af4ba1850e0bec5d04b2384021922001cb230006277c67f89d1139e14846878d851195343e4e889cf0a92343a6c5c2ff0e4e08ac17042718d1e09c26c4c45f06fe0f0269ec66d119133fe00189df19fe23345a089d113b636244d58d3d0c36274a6c4c9ab0a86153c4e68d790c1e36226bcca83161d33fe00189db1646277c4e88d7919fe343a6c3c0cb02bd360e209878099ff26ac16c84db0e3a22bc3b788a9100e2c9427b895d124e239c2a185550aa6153c4e68d870a5214ac67f87371b062a543d8875f05fe1c9c11582e105ca0a540964d8385b21a746c18d8993aa189460f89ca9b0f26ac16c84db0e3a22a46c2cb250fa9360e124869d04a627540fe8c1f0086272a6bcc9db13a226446bc8b251a1e153c4e684e5138e2a0c1468329163535e64c889db13a21f5468785430a9e16444e684e5138e2a0c14683290e3a229c55882af01a2130266bc41b0901257e17b8197068d0be64af8013002e005444540039646000c17c89c51a9a271466b805f117e1fcc48f8a5c966b133451942f980062c8c6bc82f900062c8c15b831913d22cd44f342f980062c8c17c8d79936e26d459a8d5b865226b217ccb2305f2000c5918319166a28fc17e8771146d2cd6290854900be2dc439c40038006271459a8d4d856e27da59ac003138a2cd459140af82d602bc0964b3594f20bf43b88a5c877b117c1bf83bc95ef05d42a68a948fbf16f430385dc8f5705b459a40039646000c4db82f9056e27a217cc2f914991e36296876710ad0be617e87711489000e27b8b230632000c3c682f88f27005442a478d9506270217cc8e312b20a1c17e82f90f1a1ce446688cb0fe62c944038c2f053a017c17182e1045206ac05485290f061e1c3b387c30fc21ed40e6812d176a01ec102478d85f2248c4ac828705fa15542a98793117e22e43f9880516120a7417182e10e6e02a43c647938aa6155417c892311c6256417e805f0e4e14a42c887930e3a27023c9c2871152229c3f88807161230bc1708737046a356a001c2c7000518de00a88a08007000c17cc28705fa3532001c4f7050e0bf43d588bf11721fcc5a088051612344461782f9053a0b8c1708b590e6e1ce40de80a9049e155409687b30f6a1e743ef80c5040a18dc3df87930006361c4c188d189b6218a3d5c4f7050e0bf402f87270a522bdc6bc8d830e72233446588d10f561fcc3fe88070eea3444617829d05c60b843af87830f0e06f40548b35107e1e743f0807b00fa05ac0b180c5040a))) (q (q (ReplayFast.packedGroup 6 0x3c00681a100ca2474388831f09ca129c08c88a50a3a0344610406581fa238404980650af6018c017802d00ce13942a084a6922b36e402249058f8607322e8c43f0bcd01960498063034203f44708011001e0034452806509ca0c1c049890101fa23844768285056a00b40158011001e003408c80d111421c2c15787fb0ffa200c59287f1102622cc14d8347090a1c6c2cc872f0baa2412049ce45123a0034008800f0ba222d42b880fd11c2391c03288ed18461c2c48a406591da0194008800f001a0c44189885305da024c3a74e4789d200b4015819b01de0462611c00d0022003c2e888b5114a0c1c07e88e109d223b414282b518453916006800f0022229418380fd11c2174445a84e911da0a1415a88db11ae00b40158711063e391415780d10232062c1a38813101e1fcc584829d0e6e2ce419880a70f49391618388db11ae00843fd87fd164a1fc440988cd15422e5414d8e2b068e1ce439b8b39046a10640a7824902d21e02721c7cb03c538ce10b833305e538ae183834491cb1c5c14282b5063a038c15741f383e623926c1cb31167a0d1a5cec2b506262e72049c26301261b0410e4c878d061cda49ec8ed0e2e12a414282b50022003c00680d101f205f415781830626213e17788528ba323b438b80fd11c20a1415a8011001e003427788a5060e24f428e8533109e12244508905172a22fc3f98b410f7e0a6c2e8871a927b00bc01684a681fb0044007800d114224f448080fd0a3a360c47c84d511da24f448080fd0a3a0034008800f056a0a14450870b114a360c47c80db060e218c45488af114e1fc44178ab116d6368414d8c87055e37d4158831d035214746c188f911b6235c017802d0042129c276890511ea072430c837b0eba1d8454a878306fe38ca6c1c02f005a13842534bab8e722ce42b240fd927a2404008800f001a2284476870b050a0ad446d88d7005e00b401080fd109e14cc45284a7060e132427684e110c623d447c89051152229c06d8b250fe22ac45b5872f1c060a6c6d08c8705620dec33581a9156d03f649e89010022003c00688a101fa2eac476831f123a0034008800f0626214c18880fb09aa22d458b8df905dd2eae476800d0022003c45088a5172a2c9c24240fd9b0603f45d5891c81fb0044007800d114223b43858b6d01fa368e18388a49b0724f448088ed0022003c00688a10e160a1415a8bab123a156445a84e1114a368c5ca4bab927a24044768011001e0034450870b114a308406880db162e22d249ec011001e00344528011001e003445084db11da1c2c43188b30ee622c43ba88a90fe22c940cb858f050a0ad446d88d700420c1c643829b19522eac188831306360c7442982ed05de360c294893d0ebe04f454a8e2b19bd360e0cb84db11b6235c01088ab0e5e169421a8d829c8315340854e3f9b3a1c9a71ec1e90bf938ee34b878a86631c4419882af02e61ce271cc66b1a8e38de20a87249c6b02a40954e2b885e38aa6e5c30d1b9538ce1b48411077538c638e8bdd096d38be09182ee9c5b10f41f5c35107d538ae10b80929c531c6c3de88a6965f1c540ec82c3165e375a079c4e501e5342618b8d089c4f0cb46444e25869205341a244eb89d61302646c273191a1b5a711c2fd1175388623585a49c3f0724181829a9c3b0cbc6468ad49c37085c3244e19863e0ab270bc6a91ad5385630d81c717a72f4c38d4e1381a2062c08b4c23805a00ac090811d031603446114e118b82170c3ac4a9d8706171454e4e0f8e2e2aea706c661003d382e3de88b89c13114428c4e0782fe0cda0bdc17b03412e5e3898b969c0b0b645984a9d8d022a72701c66d06121cba4c6c1c9131919ee03580690cf5213638984b7109a17aa700c385070e2a5a381c8030e0537fe09b85189bfb0d6c1d54df784760bc26f4c285060e1fd246ac2f711a9379636a8b050e35377e0bb85b28497092c0d882029b7b09ec31086d899430c1c16381c712e5307618f8285183a2a82236c46d1b7a20fa5f9c7270e4a0c2c18484111bbd25ce43587f3119f176c451c6ff05352246205836a90e337a42ec482992e6005400988a287630c343368726875f170c144883a854b19842de86010e1a1a1c1d88737054a179c4398be7164a2254393833f0dad0a96343870d07621cdc43887350c0216f433083af087e224444a889310d62f9c5928ae30bb22bf457087250e4e0d3c20a81550466233c5f98829071212b41524bf3882a207c1b542a58f7e0a944b048cf807237da448c6870e1a0ec439a843f075e00e439b887102ea18042de86611bca1b543c58795107a20b444885d910da230439284110b2611b2448c43f069e103c1c4854f08d90ec634386010b7a198446688cb119e21ac5f38b25112e2b8c2ec8afd15c22fcc39287271bca08cc0d4841502aa1e1c3e28aa103950ebe343870d0c0216f433083af0e6a2334467886b112e32842ec43af8d0e1c3430085bd0cc20ebc6f2889510d62d042ec83b10e32260a1d7c6870e1a180433088910dae0ebc57e886710da2c244608737067e1c9a448c0390d0e1c3430085bd0cc22254449889110d62c945848ae30bb22bf439287270e6e08cc1b4815510e237de3af8df69bf7138425f43af80721a1c38686010b7a198436a86d708ce0ebc2ec886710da2c2446087370e4a1c9c4388df702aa) (ReplayFast.packedGroup 6 0x91c3f3827c9d6f0a141584eb5837207a2063c79f018d3ace2e181a90bb5398673086a6975f2ebc0f04eb18c2616fc3298bd49d5f1ac45bf4ead8e0a1a7456a82511d4930a65f38c289d572ffc39b4ea9846208dc1a54ea78832104c2d2422f845e09f2085c55302153a962de85e89d4714846154ea185aa367a74fc6650efd21d6388831f0b7a181c0ec88750bd13a763aa86f29d3715245b64e9986be0e9274bc14f068d3a561838e93850a0a72748c1530f1931361c18c4c9d1f1ce4746c17109693a2e3b9834a9d130b041594da584e63692743c66904f21b5a742c3090cd222ea6b9c4431ae515865b58b090ac13a0e09f851696d3010c1698b6892fb1984309897c9d030bdc3934e7f86120d1221ac43508861b5255dc31f157539f620085149cf708c41a24c698e322b142ee4b4b8e0e13446348b4a9cf304fc1784e778cae176a73ac2fd053932563f88b25061e32541514deb8e0a37aa6eecddd084939ce01583469ce304fc28c4e6f90761fec55d41218bba1bfc14f411f8242047c06480f89cdb0eac1af86469cd70b2c17c4e6985ee27825c8c61d038e2e444884e678ca618e2258c7170e0212c2732c70d0e6d398e10c864c9cc31e54447438b8e12153c39a84b308820e2a72fcab905d9378e1238de29ba72b945b58dd29cbb15f409d85169a7f123c69f4e5b95da307c0c2856f1ca61ad46b54cef8a16140c0b6814919dd39663da812a9caf11fc27685b09cab19ac5de4e5392c6005400980171159394672887290b2a16441a38b3d0e39394645f88c516821dcc38e8597068d393e39b8b39005e092454a4c45941631144fa4e4d8052009c2f04e4b80b622143374e098ba6228a4abca8b158a2ec241ace090a2d0fb61f688350f6922064ab8015002e004c4404e49850a0ad41564e478d02275a6e1ca2913f61c546e14da584f21e026bcc34f1b4900360068d789a9f00346a74ccf801a333a044c00d011133360068ccc80bb003402e4087801a021a01ec00d0079022e006808a807f003401f4cc7801a331a020c00d008124be006892e992f003464b406f801a01ba722c67f0c7137a615b8de89c872c9441d872519220d4c2948c78885310a41bb4de79bce22ba720c5590e69388627881189c2719845714db9907622a438f4c5185761c2c1428c510e35369e18f88ac9b47153c2ce4d1b860e1cba63bc00d007e01042ff860310ca1aa42fb4c638b7a318c0df8c771a35362625b843f096906fe57188c9037d346e6978a9503f208c43af4c7783ae35742f4410981b212d40b4810898c707140dfc1bf156d308e14288ac927b0704144829e923b036c08449099b4e2ba2480c6bf1c3523e635d874891eb0c0c0e482a291db12242a284b291d30e9426348e184ea07140fc48db85ea0a1c3fa48d78616149c394484f861e030c15140938912024a3bec26d0de103f61b285c10bb9024e2ac84b480cf156439c40658912151425a40638a2a1164323402f82ce05a439c402d8e9e1b743a5402b964a2042008c251002100860d981a9053500461228344801b23a4476800d123a0c7c3be400f88d61b62006c00d0022003c032885311da00bc47c87170126240407e88e1056a018c016802b1142133438e88a711662ac43b9802100ce0c4446b884f0231235e0068011001e024c48088a111da00bc47c8717099a0ad438e88a7156224f2033c8ed005e23e438b809301fa238414282b500c600b401582af01a2019c08c48238606346a3bcc33305d90ef6181829b06db08b41a2402191da00bc47c871701262404008800f001a228426682b50e3a229c55888e516d603f4470828511b6235c27888f50efa0c6c010836d000a123407082b1096a12dc2a683831c861e3a1b6c4cd0e3a22cc3b988b10eea229c5b588af105e22a43f888db11ae24243bc8af7152a011422f837f1c8236241de859d0966308c30c841509161e7c411836c9213236c46b879b184639046318908984706541a080c5053924263cd8011001e003448480c51b460a72484c055060a0a741a581531c4209f2010c8ed001a0044007877d063600bc47c87170126240445084cd056a1c744538ab111ca22c43ba8b6b01fa238446d88d7005a00ac0108af7152a0dfc7208e13097100863be831118460034008800f0efa0c44476802f11f21c5c04989011142133415a871d114e2dac558828511ae0084158837b03b20744484875d091a12d42a1874b0e9e1ac43ab4c2381260034008800f00ca214c07e88e100c600b401580d1022e213e0d0817705dd1df6476802f11f21c5c04989010022003c00688a1099a0ad438e88b30ee6229c55880fd11c20a14031802d00560abc068811700cf062c0d0817902ee019a0f9c4cd060a06546c1406591da00bc47c87170126240407e88e1050a0ad446d88d70022003c006831305ea019426484f1114223d438e8d83115222bc45388b3032a06443f8882f15621dcc617829d19da0abc1a280a703de07cc63b80c50f321e7c3c5877d008a3622032c00d0022003c01788f90126240445084cd05ea23b4189802f11f21c5c07e88e1056a00b4015871d1b06229c0c58ab1127a0462017c09301fa238401780ef00c91506355875680cf23b4008800f001a2e74427406580c600b401584e5023205ec260402f812603f447088ed00c600bc016802b0022)) (q (ReplayFast.packedGroup 6 0x9e43a2818713b60be44e382c104c20ccc38589c90ed6275c324865113ba3a0445f8b410e5e1c6a3b5c9dd04f2061c17c83331392271c4ed870b05820bdc3b5871b11522c945da89d28ed709e43a2872f9e16274a204c7c70f8109e659d89d913ba0c444ed895d11ce249c4e3870b0ed622a445788a7116621a4592887715621dcc20489d515122ecc13c89d30b7a198470985d90e5e3b6c20a87830f86366415685eb051e0a441a787609b3307640ee81ca9767271c2fdc2c113b510264e3876b11661dcc457889711522c94204874713b61c2c59d89d913ba0c444ae88e70eae0b042c781b113920cd419982f917660eb46cc83a1139a26ac13d804b0692062c31785fb132213bc08f4279861209e41a2472f91661dcc4548b2506163a5c397446788ce0da41dd48bd8efe1e0c3c587c3117a32326ccc5f3075a18ba5d9cbb3085e257447389d3135619845f98c2697672ecc4ed476b93b61c2c59d89d905821daa5d9c5ff0c3e17cc1cb89ca8813276c3858b3b13b2277416084090ed72a2c4e94409858209a433f870b13b20c444ae88e7115222bc592887b112e21dc0d889c9066a0be436086c513ae275454486550ed617142f48e870e4e1b5431d863902aa102412587d90efd06c64598773114e2ac44548807164a0bdc14687d51d02373467682e305c210640a486550efe00440d88d989677277418889db12ba239c5d982690d561ac435b874113ae275417c8707066a05e44e489c705ee0a341608b3b13a2396445488a7164a201c6f08ab10faa3a046c582e3055e10640a4877f09f637ca72cc707090a1c6c264860d0b7211fc4e54b3b851a276c2c78e591e1e22a459d4bb393ba0c444ed87470ea227447848f0f17660cd44e489c7051a0b0459d8e5911512ece4ee87470ea23c245d982f89e1f27444ed84c909b624d426b84c1132212fc4e580ef072a0be2784c9d10622276c19989c713921c2c160828d1cb21fec45482af0e3a034426484c11269396617b8b25100e1f54171851d0a42048c7844bb393b639645d98f111e1e272c31289aa9e1f276c1cb8f0e9e23276c2ff85f31e1f275430789aa9cb3276c38589c697672ecc4e94e358a12140c0b78e34976727744e3842f01221d1c3a889d10d961cc418889db05820cdc38d88a9114e2c9440d887b15622ecc2f18f0f13ae396415681cf1d8617d42278caa9cb31c0472c4f0f92ba239c2df865718562ed463a851d0a5214ac18489cf0a2a1d7c1f0888915a618fc12786a49767276c3a382c10e36229c55888a9164a21a43a889d106222574473892713aa2ecc38082ad055e077406880b31e1e275c65b8c2b176a10541a9852b06122ada787c08111321944324864705d6084410c83f307fa01bc44580cb01792ece4ea85bd13b61d1c160871b115e21dc454881b164a1d444e8895d11ce249c5d989d71076396604082db12ba239c14888990ca219ac33686490c8e08441f083ff07e601bc4e781430a4214243b3850302de396244ccc750e4a22644e74bb38b7a2c944348657196e37846158bb5082a0a3c148852b06121e1c3bf87c50eb222f41a78bb29e1b1adc3a34f0b93b617fc3018efd13a9012604080489e13145c4e74f07888e335a782c8cb15493c0e15289d89e0308e40504eff81e204ec05e4efd830e17d42f9845516a13bee09f813d07fe100417c888b042a397a77cc77f0fb2080a72fc401027e397c0444ef79d022dc46604ef59612205c39c87350a06095421e8b929de7079c0dd4ef18b7e32d2680cd0113913bbe20f84049ddb0ad45db4eeb9c161c92774ca01038e26ba4a8c95113593b9e0c183369dcb146c28a815b02813b8e1ea835f07553b86503866114013b7e05d81409d8f02043a58ec70e8d3b764e389911392257e15f831312bd3b6e3928ed59daa3b663308ed7972a274a76acb9513b10036040801300193b4e2de8ed2984b16f46124e4793b2391c4ea4ed38bce181c30089be9da3111c20d82829d9f085c1764ecd84d21b22765c395097d3b260408015002e004c4524ec783061fe2133c26712ef02044bb492d8c0e24b26f4c6611bd104a6398812895770afc55d4c1d8e22307265bc631196d1db626d876c985b0ae46164e138c02384a4c6c65b13192f3e3868bce9c6302040ac806e88db026c236492d8e2a24b2384c7091c612cbe3078b2e9bab1c4c6ea4e0180723802762c731000534be01b8d2e9ba71c4c6e945618e1e15825a5c60d16952aee3878aba983b0ad460e4e15859e385269bc9071a6d1db616b876c9ccf1c1439a4e198b7e399a702c7111c3130b638b8c2c91b70b1c46d4823858e208a67ac4d51c09232630388c886af0d5c67a4bcf8b8a2f3a69ec6071a792a763058a9c9ccb1a4473240678e1e019a049c70f01253b0e35d85fc91230d444484d6584be359274cc44f1d3137e605d8df89a9f020400a8013002e21925c0cb811a7302040098017002a24ba5fbc0c901792d460408b5092ef00546a74081810225da5e0c307175b0ad45fb4b3383222eb24c4c28b0189261638285531665258e3118d3892b70bf471f40858aa62cda041c2fd0e4d02064c480830102021417c8307130a2f044ad81c712c53b0610c86489d7f0c1c6508ebd917e1c9a5e5c3131795233e43487f1119d258e62889629d770d1c1a5824704f93ae61a3834b0ebe) (q (ReplayFast.packedGroup 6 0x1c82727c9e909c20cea59dc56d167538ee30182bb0e3d38ae34c8e3a99ff1bac371823e969f145c28a813707f201ba204c30700220d1414d83bd03de078c20481cc956f0c1c40988bf119a38ac1a38aa1172a08c4727814f19fd1c1e1a28b4f05350c06383870b13d90ba616b89a285cb0ba41728293052a0c0417f8ab69e7b09ec6e24f3b85ee0c643ea8e81068e0d1429285271cf61d7c72741b1862606c210ac21500293ce614689e49e6f1b1c3a44f358dd216d2799c3e50f01169e2df8bb50cae169a798c70515aa2ce45c94e7b846e39ea1b6c23306d9381615e828f03a23812797c20d05d93cb63a4874b04c611640094f2b8d5a1abc0094f299e5226e43078a529e53180c30d89ba999f296c30d89c2810302046674ccd8102333200ac0810029004e0408012802f020400b4c978102325a238c08108e11fe604087f880df02040374ab58e0e183c0ec8ab50e353c9e30181c915c608dc14d4f258c4e1acc1cb85f69e4702044bb8013002e005402085f69e431ac475785f3072e2d4278fc5bd0c06176278ec0810a7614e40374f1b85962a324b6c4d112d939de2df8e76921b1bec4864f198592368278bc751192518de04080170c6d30f6040857f0b0230f278ac75d0ebe0a244114f1393d2076452341b185821c2c0d8871a9e2300ac7404f0f8f361ee2785c70b090a0c4c0d847938102005c3c946798cf21b52588c51b16061454553c15b0ec921be3838aa68faf0ccc17682630e9d14fe15b81d90e2a181c2de81c70bba219c4378ab10fae2c4415681f9067e0a6a29ec0810a7a14fc0374f0989962e5a77dc70d0e7a2fa47524edf8a7214625e9c61317a53b6e326864704c6086a743c081002a004c00b88529cbf0c4c4c0c2c1130137360ec86110bd53666227835f0805087600e83fd04392cee04083f900de14dc098851691331b1c3a7476582fa3b7a214c7651676229c58488a9164a276c13c89df0e0a0c444ee87390a86373432887250a3a10a44eb8e6513aa22641d0844f139a145403389ce9133276c13c89df06222cec4538b0913ba2b5421489d70d06276473289d50cfe1c1439c8765085e22a4592886912ba239c4938ccb0be6272c2ff8d9913a510a64ee8b3b11522c9413c89df1b9a1944392851d13b61c144538b0906221ce42a18765113227442148ca7139d10a64ee8b3b11522c9413c89df1b9a1944392851d13b61c144538b0906221ce42a18765011e019c4e684e1098212fc765839b089210a42d984a70222057404f4dcd93b609e44ef87051676229c58483110e72150c56a867f0eca37344eb864707fe113c4e780670a9227346fd89d09b9b276c13c89df0e0a2cec4538b0906221ce42a187651cca27546e689cf00ce15244e689d11cb30e846fd4dcd93b609e44ef83111676229c58489dd15aa1a0c4ec8e6513aa1c1439c85430cfe1d9421788a9164a21a44ae88e7124e274c615851d0a2a113c66585f3139617fc6cc4b7f8caa275a3b2cb7f13962cec4538b0911522c9443489db04f2277c382831112ba239c49389d313ba186456a8b390e7219fc2a18d9913ae373417c82610c92193c32884210e4e1c9472c89d10eca13dc0338403139a0d7c6fd476584f2277c59d88a71612276c382831116721ce449388e712ba22a44348b250c322b546cc89d704c219fc324864f0ca21c9c3928e590a3a05541208543100e273c28b84011cbe048c4e482ff0f1a395437f85c10b7a170c17489d5040a3bcc3f0888b014a1d9272cc51d02aa09042a1895d11ce249c2a485550a52273c54a85171cbe1d7c17f89c89b9b276c13c89df0e0a2cec4538b0906221ce42a1818302fe37344e8854f0a9227344e784c11be7125c28b4dcd82fe060c4ed827913be1c1459d88a716120c4439c85431626273c0338b15139936662df8bb50cae30ac34c85db1caa055411987670ebe215c54a85550abe14b25bfcb3b114e2c2413c89df0622276c6cc89cd00ce273c6e689d11be614cc7438ad502fe0be45a882611cb219244eb8e650d0627545bf89d89cb32cec4538b0904f2277c1888d99139a019c4e78dcd13a214cc74389db0e0a277439c85430a2a39644548b250ca21c9c76d8efb05ee272276dc4210cee1f8c202847f1cae0d7c37183d49d0f145c59d88a71612276c13c89df0e0a0c442a187389cb336644e68dcd09da27426f9cb3b114e2c2413c89df0622276c33f8ad49bc304dc1784dcd9676229c584827913be0c445ac4d9989c6373417c81871b31373659d88a7161222a4592886913b609e44ef8705062225744738927048209a413282611ad227547328dcd13ae2744324865113a6180c57189dd0e4e1c9459c873902aa08cc29485550f01373613082691676229c584827913be0c444ed8e6513ae19244e986030102194413c89df1676229c58483111cca275c4548b2510d2276c38289d313ba16f42ec82a50e4a0d8c39c89d90a3a129c2a1847f192e05742d94d998306130259dc9db04f2277c3828bb313a6367c4d54b31811e024419e4a898d22275a397c0c901da046a13cca8913ae271c13c872f13a51dae1368e248e5f195c4ee427984f21cbc2bf89cf0b0627344ed8575126a2744160876a9513271c13c872f08a21d143238583139a15fc4e789db0aea24d44e882c10ca2276c3b5cb3111522c9463a89dc8e5f) (ReplayFast.packedGroup 6 0xce27fbc8691ef53fa67418fe90a293fd600984511ce1102601084089f9328245358a7714e23f244ed4ff394da27d45328d1713853d961438f649fe33f146938fb29f8b0c047e28a789f67282453c8fb313813fbe505812913b935b66b689de9fdb28245358a7113b60a1c32a8f649b87282c53d8a771386277418087aa91bf27946e189b28207040c46f4d0f850e343a55cca7b0e1a299219cc339106a1c2c09f8fe9026e0bac7e583631fda0cf412d808906e62ae27f6c5ff06662aa400b8ec9113a216c2df86570bb221b44608aa105f13fae4a087189fd31f8c1ae808a9fcf3ba44e44fe5940a28044fd8a0913fe281c2a78dea95132a244ea4fe393ee0aec4ef4fe18cae3d925b3ca0114122d9c4e44fdd940a28045048b679dd23e0219ccb6706713dde1e3835b07453dd6536869114c92d9e41a831106c617fc385812302fe3f742bf87450e8615ac2bd8fdf1eea005c0098e871d92227442d86570b7e176443388050852308c5b34f758622096c379812306c63de47ba8c3f1fb63f847bb8c5f1ec93f865028a011412255c5034fdf879e108c2404fdd8e1605fc28a87e301220cda7edc2cb056a27ca7d7c7fd16821c6c5d389f296633ebc65c8739119a2d0438d8b3094df29e453789de82b302e40ac4fd991823a026edca5b14da376c5394fd798be1c9a65cccb914f53f5650589dd1222270a7e9c4230de53f4618389d29f9f3ec44fb871514cd2ae611f806e906b20d47e58ab900293f3650f8a6d14ca28c45a58a729f97061c0bf85169573098455c4a6f860229745378a7513ee0aec4ab4fc98caa020a7dfcc5f1f7e296a7e3c72714020bf44e94fc586021c444f94fc3842606ea7e0c333066a00527dfca6d0ca629ca7dec2c50e353e661808a7b14ba3e647dc4be99372294c52a89eb1cca2fa468b4fbb9d4226ca7dccea113893ede0018d2714113ed613482610c913ece3d589da9f631c3438889ec9f373e6c53c4faf90ce21b458488af0e721c6c53c4f9d9d8a282c4d78a011f3a28120acc15902812a1e5438a1d145e132c5264835906a3eb6048808f066d3ea652d8fa914e53eae1438b669f532ec45364fa793aa27344eb8a9d13953e962e285e89e273c4c4db4fa387a20f1c25f4fa198723e127cfca55144e294c50a8383179d3e162ee8cb713ae071c4de4b3194d629647788a76906b3e1441a8b309f3b195c70a4f9b94d629645318a771cca2d8c65b4b3594f229ec59a83010e323e665628cb89afb35f45354f9594aa1a445294835906a024400e8aa907e20ddc31381ed1f293e5e3a885b09f2b0bac0dd4f9395061c827c8cf9114f53a760508e9c9f2329e44e28a5d197e277c7c7c3011c2914fe52d8a65138627d44ee82850a7d3e3653d8a310a9e293a7c1cf83144d3e2e523854f14513e260f681ba987330e452a85c514a53e1e517854f14993e1641a813705d6024431783751f0a01ba53eca7d14b12cd65288b3514f13e160cf823e96f32de439c4f838a9e29127c0c5bf18d13dfe7bf87170e2a28a27bfc9e50e2627b27bec28515693dde7bb8a769ef71fec4548cc913e626946168a2e9ef30c044f98717145d3dd67ba89da9eef0c045398a6d14b60b2c4ab4f758602271c4ec89d713a60b044ab4f718576394a7b7c4110f193db655f82ac999b01bc1fc8ccc9ea305f405d80f8864f0c043018ea5160e1c6a192c325064e2a52727c87b10e5063e0c7859f02e604326b4c1d718271a542f44b83802a3d42385c8350fc61462180c70b06012a0623f8b828e0b12242a284cd09650c0618089ea86771aec3a74301982627c44fa89c71546304c4f8833b1ad21c144fb8f6d0602307c4f1861f117e2d045408e4f1ee2264c16b8c109edb160c2c28e5295031c2c6b4870513ee0cec1808a811ede278a5a9c6bb16a52a0638589eb0e162a0426b870b182627c430f872111522c947b64f71897e13041d080ef00193db67b689c7154227d27b6c66113e924560ca819712293dae2818f69902e229a6b4cf690e1635a438289f71e6e0c027b4c70b182635a438289f706021b1c19d87570ae21d3a6b4c7050e1627dc18086c718260cec1328d690c5e17d267ec12519f9347616a8d1c98271c1438589f706021ac419d8f6b1eda3dc47ba85710af63da44f489e704be27d46b58f7313c6304c63a4f758e160c0438289f71eda1ac47ba81e904ca1d3a609c4d718253dd6385870513ee0c0435889ad13ea3dc47b689eb03723dcc75f89c69ee719443248cda9ee31c2c4f5861b13593da62c28f689edf307c57685850b0600327b6c70b138e3dac4f5830106761c144fb86b10df635ac2fa89e3135a17fc0e38f6d13d2135c39088a90fe20a6c18389f49edb27ac2b88751182e27d466d8ebe9ed71c2c5404f698b0625da656c9a714e632b45274f67936e18845254f6585fa020c6f7cdef05c53d8e3d7812a9d97138c7654f618fda3aea7afc197060e2a8c75d4f5d83821d627adc4010c8d3d661cf80409eaf0c1c1a34f5584ce17e27a9c25b0de53d460098017113d3d3e1b6827503fd3d3635f86bd00193d2e35986b500193d2637a86ed047a02827a3c7c30f053b6e2008eda9e8b0e7c1d0801300813d0e00b8013002a22d2074c0a701d13cfe3ab874a9e7b136c3108f3f1e793d0650a8a1f176a28620fdc2d9008607ec3904f3f967a))))) (q (q (q (ReplayFast.packedGroup 6 0x28047f388690bc13d3663d84bf15da15f40068f4d0c9217f41058d648303127c0c04e219522020a59aca050106275a537cfbf0e3222a44348b251f5217647e34181823a18bc1e383d10c5600fc1b185ff1f5e1c2c59a85430302388462d8a6e9c432bb480980bb1c4200f259ac62f078e0f441b185ff097e1d4c59a4faf86c63e442b59007151e1b1c7cdc7570e913e463a78d010a293bc62b384be9663020c4e84a6f966229ba710ccd319a1340622987e28ea71d4c8144cb98602305259acb3518b6000c7f24cb5863e278257ac2fd05cd16be10a8648823b127c08e44b1941228044d78fe7140628345418cb5161d047608e84b10bfe2edc1e786271f9e16bc2528af50cfe1b7465c85430ada388265cc3c707a217fc25f902919712bd66c783f9011a21d428b81850ada02f46808e9c90eb04c409d8d0100dd16be2d7867f0d5e3cac3568b83002a1e4c6a7885b10ea394a2d7cfcf0c8e19241ff83f9042a12947fc8af50112095c10586f300de1d5409a85170b5e057a710c003141234b45064cb9800628244fd89ff141a2a0c2a78c14996b2b143ef4caf95ea3b22552c515154a14625dbcdbf0c5a1aa4323411d893e047257ac0130f263a1c31b82f907a7216c17b8770823b00fc2588af5195e0f441e390071efe0f3c65a83d30d560d8c2ff8ff90c8e00b42c08513094a047408f815f198a333405e8d511972222a08ec18b034604740688bb7141227044f989db06260af45ce8faf10252ede5b18a831a4e22a445388690fe22ac45db8a01135e3f9c3ef8a02976f2edc4a84d019aa2021a65cc85510b6214c17b8771114132be01f84b115ea18b261fca3114ca2e5c50f4b67862627d25b1cc3f1a012bd631388f91b7e32aa552c18102b112c65b383630bfe3e6c2a18aa50ace2bd431384b110e3316c59844b19872316c52e8a0d14f228cc53d8cb9197e299c4e289f7051a219c0ec82c310e22b9455884b10bd52bd65b38f9b154a0d8c57a4997933213444cb4af58ace316c2a185ff15ea2cc65988a0914b229ac53b89f30cae32bc5b18cb096632a0c598871b204622a44348ef095eb316c5108a79146632e44e289f709a221b41618af4954b3e6c2a18b6706c617fc710862718723f3c7c88aa51f6d38862ff8fc51c412a9645488a710d22c245528ef10e7138867108003141240b64fc84d713fd3bc681383291de140ae257883aa0530f441e785b0954b282c5328a6d13ea1a445524ef19de22802813d02713d53bc67788a04a04f27bc66d8cb09f373e6c29985150a2e109c3f1841d088e0f4404780911cae16cc0ab806f028200641118cfea04b13845a44feb863228027cec13b00253e6e5b383630bfe109c3138c391f9e3e8c59a8f9b1f3a3faa213cdbf06ee109c28a50238632282a7cdca0913e60ca47cd4fe1838e27725b3cfe107a20f3c65a83c7200e0f4c01f8b66951f15fc2c08a8e9dbf004c0a04cb58ad61d4429985b096cf3b7c2ff802d0b023fe47bf8c39093e0d8c385812302b23d4408e891916ce32d27fcca0b14ee270c4fa82c306263fe27f0c03f1dbe18b265accb516821c645048a5914d6276c7eec2871fc132d640488131dba3eac7bd8a01140a21a465a4edf86c617fc31386b11b7e0ddc025874918d61d3c035806d1dbe1bac3a88a870b0205ec2bf812302820064009822104d6073c7bc849b023e3f745b38a5b14ee29b44e189dd038e3e025b3cc6716ce1fcc5a08f93141229644e0891f13b52d9e4048813117e3b7461f8b67204327bc6258ce096cf2d9c041831319b53fde7fb87291856312a7eecc672042204c7ee8a0b149e27746ca89a6a0431ff45a08f93141233b44f94fdd9012204c76e8fab1fb93b7676e89d0a03f1444178501d987222fc460886b10fa176452a8a57197a294a80dc3330afe005a80cc9e309ae27a280bc9eb0576274a80acbf70075404e60f8aed0af200323a0c1870e81354e6a98a26a023297c4de8f7d13dd403e2bd90070ff21d1a806ca3113ba27d4805cc2d134d116e2bf86c108b5402606d8c20a00f15ec25f50059412017c4ed4ab585862ad219ec01b08020cf2801c53700dd400633f85fc9fff27ec06d89949f4f3e9c4ec4ffd94da287c5188a65153a29ca7fdca131b76291a79ec2d71e793fe650589f514ca29dc4e1828d15693fde3ea8a009ea709a47a94feb98b624d4710c003140a28045058a091fce195c2df8bd496f7098412d823e951f3b2461e8945802e0c0400a8013113a216c4a0865716f632c241aca4f099a28c219ec33d0a351d06047817f0fc6146a01fc49f007d0cf60ad817f028100fe01f8fcb1ff20cf219cc89f0e1e022c2a186370e7223345a08e6b161d00fe7e58ffd007e3fe47fa8339106a0d8c3a2857b0afe15ac7298a8f1eee2d447618d4f10b616f4450885b116a1c5c7fd403f9f963ff419c88351cfa3a0c5a7851510b608446df83d1079e00fc3248041007a131445a889f0e1e022404583110bfe19fc31b8ad5119a2d047f585b10dba1d4a01fc83506723ff47418e7d0112022c7e58ec907a20f3c5a7821100d217fc73e80891f96022c01f80411d86353c2de803d098a00ec18883630c921d0435585b1003e20a40d08661094a10a471085d90c6e25147fb4ca7994e004a7fecfcb1ff20cda7fdc017002617fc4a08c6910aa071c17c4ff99f6a) (ReplayFast.packedGroup 6 0x250c4858ab714d9406653289c314ee27d47be89dc915b222c4568865114221547bec2c31ef93fd600b813d0a353f7e35c874c9f330c1c4ed4f818096045a79bc30114c61c544f94f3582a21dfa74ec20905d937ae2de8b1c96cf2d9c5054d8f808200f42624963937228544b18a449a93097c74e4cd999b20b0c80c403f893e00fa658c50f05dd2ae610682f28c5315a42b680168897112c65889d6889732c46a389bc86bb282c55c8002845309fc11f411d850a1fd201fc03f023a0d7428a41199e6a16ca01fc11d06ba00fc6c7844b0afe15ac00b81190eae3cdc3144119889615ac2bf811d06ba363c00b857b00c608a400d85191976055c552835b06e21ae41b185ff0c5a17f40e78f510232282453b8a6b14b2195c7ec886d196104660258a8709360462438c313140104667bc85ff0e32229c55883630232319c7c08b63188a312c7bb444b823a37ac08e837106c60474114835d1b1e018c28c801b197601a41ad85ff0c5a3e6443887550896024435a8fdf20ca17f2438c5430ace21c21b9c71b114e2c2460a87390d2241ca114c11d1bd604741ae82291b1e15fc00b835b007e1ae46a485fd04be2cac1ae8519026e0dcc7e9ccff00dd3e0638c88a9114e21a45588f81144e27ac4cf89d31f87036c75b4e9d84b208fa114c11d045237ae1b8862e8c530dc43144229823a0d746c7851904521bac09b8dea9ce30c7c4f94deb86e601bc11f8209002e15a43aa444b802e02842254229823a0d7428c8d8f026e00fc114837300dd08a66f5827f045208fa6f5c017089608e4176444b889611643794d4986e218b21e8cb6d13dd08a610482631fa601ba031cd8f00c60ce400b411d845218b41e8811d007e0bb41778211026e35225dbc581027e38cc7fa43d1823a2edc6a18519026e08a41e8803f20f218b26a4c37500dd2ede08e83d1007e2eda63dca6b14ee419c52c43d1845204742ff8fe90a86350c73888a11116219444e830106ee0f4408e8fe91a8639c404483630bfe15ec2b58a8e976f3cbc20ec5150a2e107409b806e8fef0c7c4f743d1913e1a4460a4377857622b2114c11d007e08a463d890107a20ddc10c80150e7f04f417943d18c4e2eda1bbc2290e7e047401f83630bfe18bc1e883c706ee1fda490c2cf18291fde74184bf1142222c00f885510b6229445a82cf1a92248239fcc7b007e1cfc35d83c718d60e8a1bbc54306ee144c17743779f8a39c432388a1113e19fc6964229823a37ac31384271b7e363c2ff8e71007e08a43fb837700da3f0c2b486b30122108c74e4ac3952a12345614f819f0232c432b8fe09eef29ac52a89d7137a27bc0e38c508fef0d8c450888b10b6227442a83010b7e071c16785dd10da1fda114c6271b7e39c41b185ff20d22aa4358857b1eee08a45474deb823a00fc385813d027e41dc83d8deaa0fb115422c85fca0f71c2c09b862f20f30dd48364deb86c63fa42a18deaa0ef0d8c7c8857b0afe3ddc83b80150d8e0f3a83bc57f20ed37ae450885b003e22746f5889ea0ef2284445808910b6007c44e83011ee2255a7f0cfe1138535263308d49115141d6539868314f541ce18f89eca0e30c1c63f4ddf9bbe2792837c21905e52fa64f5831f17d13a7674e862ea0db3cbc037506b90ee2c72834c56b00593f0e00a81e71f85419e65b8a911769419612c86f2a0c729ac75089bc9f333e6453c4fc39f860052830ca1709a228a27cbc56b1f2d33363558ccca0bf40dc4f9496392c6295282ec9ab17de271a82dcaa50e161f8c0478158a0b3071c484505794a626ec48889d4a0ab2a442ec50539b521f52828c9f318930764624504f8e520bdc5ca89c8980729945188a73149e300c50f504d85ee0c1c4e44fb79ffa265e3948725189619547db44f9932e13e426a8a0ea097053c1a550418caa1b5a081c10320814126503812913b12dfe5bf89d8a08f0c645014f879f0e29e2822c9c3058627d236fc56d0a2e21d40bb86dd0dbe16da031c3ff00c5410e10a81baa08332143c6503f87fe15a428a503d85ce05b6170816d025940ee053838106fa2afa118c6d904621b52745c27b1d1622ca102c2e705c609341025039802604d4814503793c627c44f689ef16962792818cd1111cd36ee4f189e913ca11ac6dd502f85960c0432a8e2291bf27ec4f2831311bd377e4f18b9713d936ee4f18dbb13d933e6324902f043701a409a8089043525c667c897091ab28244e08a6314e223544f94dc39e8e072a3a9c27b1371193614689f2879f34e4114ccd1125d0606114871a823b370c299811d0ada109c28b83d1079e377a08ec11d030218aa19cc64704c619320c0c1811b8640c43a985670ad23ddc2ff9037002600547a18e8717060ce419488aca06f1afc324903584be17f23a9c11d0302370c81885330ea6109a819c2bb05a2264a818c5330ad62aac21385150a2e0f441e783f90b6605dc0ab902f9dbe40a67d7806ea02727ac80989d2a04727c44ec901385760a727f8c0131fe1401e2d780889fe33b246a7801510b6007c7f2c6611e3d3ede503805f13b13ebe3618f4d84161922770c66101051cfe39f833a9b87060408e862f0c560f441e38f4d007e0d8c2ff8ee11b861cfe63d88f90b021cfc761864904be34e2770c181023a18bc31583d1078e3d3401f83630bfe0cec6e1cc5b1fe2370c00188a91dc2)) (q (ReplayFast.packedGroup 6 0x325c3578cea9fcf08441784fa385ea0b2c1a24f8b8136025c2d24dff829e3aea4c4cc6d1312228433a8c9708023c746ff4f61998227227adce99097d25ae04d809512d60e0c1e04f4d83820812795c07f029e3d82548c98d15220ec276dc5290cd61c92736cea504a21cda0aec15d0a3533662ff87190992129c66c8517023236140cd81589ca3022c202421b9ca23c747be851507f20ffc0378e31026204d42538e150992219444d808904361c642de88e90c9222bc45a867f20d5398e1d8877e9c2b41ec70a80149ca3007476d4e158d5e16ba696c9ff00be274266cc71919b21c6a36fc06900da14cc5898e7d0dbe05047958f4d194d0f0e02283c2996b100446e4c158faa27e23fbc40120f6386c7fa4373907e0dca089cfcf0226270452c89db038e1fdc53b498998da3d6c45047f793e60adc4ed8f990fed20f601785a08fef260c4a5891313e639c45d687f3156d1b9634d83870bcd0e466bc836a86e72a5421281910b410576731813f1141044e7e785ff02ba26e4089865114b6274c167875b0e35044e0ae89b914a624ec4ba83730c621b2c7e785ff14b6044c52289d3059e1c6c45488a711662c943f88b090ee632441c88c15166e1ce434e8323152a2a841838b950f36210c294866f038609d441182a311b22622314cf1d169d0e462ff8fcf02ba26e44e982cf0e3622cc3b988a7161222a45928b4106e6044c0018a01148a296c49d897512061fdc5508b95064216542948ea921550d76200839082bb18b41b986cb0bfe0d7441e86510cea1b8c3728c971e3a057431489bb14ca3afc4ea46299f9e18a431644b1939238544d7415d8ca23f3c27685bb02ae057428c84a70c8a0d8c6f08d27096222a443487f11e3e415a41ec35d1f9e17fc41e89bb13aa0b3c38d88a7161224868398738907b0dcc089835d0c5a1b2c7e786298bfe18a4471892312b2270c4db8d27150634b44d588a916821a6c34e8ab7164a38dc19190ad19221e02314c5bd075a349c5418d2d115222bc45388b10d361a74434876f10ee2c243ba8afd2142428c39c8b6d06462a543c5883d13ea1fc459288691c6e34f43af909d0616274439481c702a60a8a089c03f0c5a3f3c2ff847f09da14cc04f903f094e159c2b681130cfe1abc3148920822739b42d7864707ae10042898049022640521aec62d06e619cc2a1809f06ba3e2c2718cb50cea3c747be8e311f46129a65ac62d06e619cc1ae8a650a86027c52389bb1f9e0b5465a8a03208e0bdc7284cb58c5a0dcc339835d0bfe3f3c4dd909905aa229c5848b41120e24fc4bc90730fed19ce33983f908f60dd429c842c86bb18b41b98543013e3f3c2ff835d0ca219d478e8b4f196a21b44578d26996b17fc57180031fcd0d7631683730a86027c7e785ff06ba270c4db89591246238c69388a9115e229c5928e3710ee2c248568ead21550d767e7909b1f9e3a8431683730a86027c7e785ff203e0d7418c8cb486bb0b542de88af10ee428c454886915fa22cc3b98b412166000c1ae8ab7139142ce04b80990691407e16a88b30ee60dcc85980970132407c1a450b385aa17fc7e788af10ee16f485188a910d22bf45a083730fee407e18890a48fef0dcc2a18fcf15aa19fc3fb8e7d1d062d3c6a8888b156e22923fbcf1d0422407c325409f89da14cc5898e57023240fc73e86e30dba055c0bb803f0fee027c2d784a701920102858c0130f2510ce21985e6a15f20f421250a585de0bb409b90a49abb22c43ba88a910d2065c26d8ea70b4a103c78f42479aba2b54123825103f142b633683090e4d42ae2a98555152a1d7c854c52b06161ca2853c4190bb14296108806e9d2f22cc3b988a9164a0c2c74b87289c6f2c94434866b1c6e3c7a851c039006e17aa850c95d059e376273fc2751cfd427e01785a297e317fc1b18bf1007d42763af84250a5606542d0509b919a2d0475050998e360b0c4f6509788760faa84ac17702ae027a849c5331cad421632b8869164a26347c28e7718562ed420a8155052e390c3c64ff3838e39da732c9b917de27aa1b9c4f70bfe3f3c1b94be990f62c94615908515a51fde589847f09da14cc72b81190dc605dc0ab803f013e0f5c08a84a68ed327545298733860e2ed21b9cd27114e2c244578877115221ec59288691cca30e45f4837306321fdc8398ff31f0a3ab473b87330cae2efc5e78c2b176a0d3c20a823303522b4c31d843f0ed2080a848c0d10219344e5348a491a261b5246ac8d514ed124e2e385e68017002c249508f898e0f342604c4d82b6146a155c4d107060aac62650698f2a2104834508b82e6422a846c2fd050e0b82845c169021941a61df83c1081e11ba738ce7114f13df678e85168c6f0cd419980130c6d31f663e8b948c6f0c4419983350c6d2aa68348aa88c6f394c6a786370f263df417c50778afe3c321b9ca8306e641da844d01113ad0e461c88360a10f145c28a813707ea01ba5feca6d17fa29ca842c51d07c21452841c13d05dd2a6e54d808a9243150c00a801305f2248442a5081802618da801c015002e004c7a184d11135386e3578e1a8a6b14d4801507f9d32131a474c017001a23a283dc3ff0d5a191a83cc13f05dd41de4f789d7063e4042834c3fb011541961fd80169ccb2a0c69388a716822c2439b8a8920ca39944bc893f120e2adc532506592f6) (ReplayFast.packedGroup 6 0x1e4c27b8113125a296a089c5ff0f26027c36e862d11d20c0469388a9114e2dac1d68d290a86044c59281bd09ee0e444818975148a274c5ca85290a562a8432f878310420dbc6218a8e87230c0469388b10eea229c5b588a9164a0e446154d298bfe0c043168d27115e21dc04f86dd11d206f416d8793187234a433f8f411f72399452949298cb6232247ecc2b196e2ed432b8e77005210540aa823305da1dfc10088310c7638b431f46dd813e1b742bd85430ea21e4c61c83010bfe13dc47e88a9115e229c458887715622dac3ba862d075a2a0c494892d82263b5c541892d07232c944348c3906021da47c28bb51cee2bf420a8155072224d484281c712b10e465928bb510d239dc1198f8512e242143c189cd10420e42089ca8310d230e41808a5514be29b44eb897b121629244de8a2b1f0a34f475f81c7099a35e433581129fab2afc2f546dd8c5a027c0de86dd0f2617fc694cf410602349c4538ab1115e21dc4548a8305b630e46948fb91253294c4dc8a2713a627ac14289289f733b5c1808d27114e2ac4457887711522a0c496851d0a2a0f841808d27115221ec592886918723e143b48bb50cae39dc5f48733005210540aa863f04661a544ae90569daf0c0469388a7156222bc43b88a9164a2a0c7dc8ed714b53ee65928c2b125b29944ee8a3113ea270c142892c9e8329b44eb8ea5860e3dda694cc6b1d9618da67cc5eb05521ef2079cea501e612fa66cca4f13ea28c477c89a697a33ee451547199076122c2468abe84f33b7c00b8bd0837b027c0de856b0e321e4c1808533212614546df8cd911522c944038278837b06f47fc4ac38fe20c0414382cb05ea342441d8021158506f618085ff1a4e33e42a1809f0e3223a43c984f711522c940de4cf9813e1e4c47e88a9164a201c7fb851d04f123a62bd8e4320ee00b435c8cf9201e138c4744cf98af6060c0bf8ea50a351c6647e88a9164a3fe404f8d290af6150c3c9875109ee06f67fb8c39060217fc38c83ad1a4e2a0c45488a70fe22dac67c890312ea24ec4dc8a01148a289c53e89d31a820bd45cc8c910a520a1c14e81bd0efe20ec6c08bb899f31fc44348f8519f23a0417b86570bae30bc4eb4cf990d23e1401489c912ca421450247199fee0c045438719115222bc45388b111662d045a787f110ee2dac3ba87730e4610644b88f4119f2240c49d8a531402291451389d314aa0b2c6848c911baa197c3af86930d2a2a5267cc3010cae19b452f89d71286242c5028a4914562e5c5cc8dcf1b6633e27dcca49134627bc77cc197123934a604f879311fa22a459288071a5209e628b812304f2282c4ee8d0f062200b213cc517024600b418882791f5628043998a049d4b423c83f4d298fe22c9428e8cff9fee2dee7ea8a5a91fb0c04694479391fa325c5bd8137013e19d432885ff0a7618a455585190b022edc2008caf1d920be400a885b1d7e1e4a657c33318da02225bdc8fd0ca20c042ff8d2711522c94258c4b11d023fe2258c3011402280c2de84b0969f22a45928e8111522c9455089c887a70c040098e8705f20f4c3c948fd91fa027c1808b4f1d4a3be403185811c2a15ac2bf803f0c5a32bc70a806301122dec67f8ccc96f71aac5bd87489df31aac02e4ea5813e2d3c3558746969f2d3c3164cf9838212343ac4b3f825a2cfc13e48538026005c4294b4f813e23f43a8803f0d560c045a7857f0b02385402e8063195e19cc0448cf900de33fe09a80cb094e057c27881a299f3082c67f4b4f8ce623f404f86ab169e39f4555851710ea385467c4b4f91fa14742ff83011a4e22a4592904f1ff123f6180809f0bfe349c5418ea511523c745a787f1176e018c2c08e151116216c42a88a5060e23f2031c40100c523f661188fc9d4b027c35582110c91214e42988a49c8715ec3a348538faa214a60acc15143d03b6076803c848b21dc44b868b1d4a091436b4d7f82ca066263cc9d109b626425f8c2cb13a92f8e14183d6813f027c31548dd91ba18a25a2cb250e4e0a5c72149a9948e1334514498b949e136c4d3489f854a292a430c2bb174d20fe4ca87d5134d15a651682a51461109605680c48227325463c409f8c5a0eb408989c514f6027c2a18a5d14ce16f453c891b13161b2c7e785ff1fce3ee416a8861117e22a445788690fe221dc5f88d3d0ad2294421289a909e2277c18381c7054602fc36fcb950a3a129a212c4db1156065c294852b0b461d7c41f8425086e10ca2b4ca7914ba3ee445487f1138a0b5453d856909da129c05f8be313bd15a62b4856d1706147428685370a6a33ac823421b8d2a3be204fcfe7117e204c404811314f6297453c891b13163f3c2ff8b45113e283417b8e81176a194465f866b0cda145c091809f14a237443bf87830ebe1f643ce87e713be3f8c3b8828703023d7c6bf8204813f00fc2ff809f0dbe086a81ec005052606ac81e489f9f9e044c7f388bf168a29ec44f8cbf1542277a82bc1ab1df1227e7418e7d113e086463682f102fe04dc64b8e14968b29ec28e90470faa2d145064fe78226297453c8fcf1fcd411e53d8a5d14f232fc39288bf1fcf2d047dc4b45968a19d43144b458fee3f9c70a9047113e0ffc5a24fe7827a3f9c7be50479c2a2e0c44f82171cf140fe12b86f29bc3378409b901f84c20bba80ac2870f7920a600b882899d7))) (q (q (ReplayFast.packedGroup 6 0x2e9e15a8ba6a1cf12fc260835f1bf2146a872c4bf1d3214525f5cbeb0e6d438e6ce8728a1c33a0c843889ca0df0a443b04ac9995e00547e0906e885719f42158ac8a1bf0e0c6e6400f8c16003a249c713070a124a86ec31b1c01436e2c090d9866a1d2a602c68108d62a743058c04909b09cc36b4039807200d401b884ca1af3b24719c33520dd24c6498906f037a32be657813f1c6541be09e906f21a924c61998fc1066a005c49850d5811a160471684011fe932be3618217195e100432750d394be353c850c3331d9d340e39c831118d92f6e142831f056a42825d6cde1034115a62b48a268f53065c15f907b0f522472400c99f13d62f6c400907a81471bd405186ee9137004c00b80151135081615a8bad053a070468140af8f661f7405782049c8719940e48ae2968b009c5a241bf8c0e06fa651c4cd21a50aae30682aa922b04ec65143878e260e1a04bc097122907ee31281fa9bd718146f54b1f86022c7a5aac6bb1c8623e45aa87470b0a34e4130864f1f6a10845a88d990bf93db638982af01c603847b648bd9c9a22f2631c60718c52b0e01b8ac29ebf0b247af41bf9c9a06fa236ce4d08d90e2e266838a97e7026c5f94b1b8e222c6a7f8c0171fe10aae38b82aaa03b317c80e50398c363afa630ce4d18c12f8e01d8be29947328c81c4f0b85823c2a6f2c3011c512bc61808de4870f0e1c57847ff8e2a1ffa122c60104893ef61808fbc9a4f0c046934fbb86023eea0c0c30103012456011891483f713740fd4bd386022f4a71dc7151c753ab63018eac9d0b0c047424c69860231a25eac30117a9388e1808e2291770c0445d473d8e1a1cf2866c70f2199383600b8e0c8fef15fc3fb46e58e1e1b925fdc71317f537ae3898dea97df1c545f7505b8942416a42fc30110bd35a62e28d68963b1c4c58e44678c2a119a6e6c7151b992c462bd8b109e43189c790496d860225b24adc28712b53bb61428eec9d630c0475849578602255a4bec30112f907ce16581f28ee30c043b84dd78602375a5fcc30117f1259e180896698130c0460448ab860222aa675c06919d52186180886098df1c346374bb7976e3a0a57ac28715e93bc62708ef0867b0cf473e501b830e406a382c3010e092e6e3018b9a8e5f13943974d9f8602367a750c3011d41234618088d090c70c04431471f86021c7a38ec3010e391c6e180871a95170c0454550978816425a10ec09104390fae20583ea83b71d7c3bf8a9503b61d62869c3170322360a868c09701320d2a2a8c5510322167a0edc68b03b617a2867c68915290d6640c8359096615341f7473d86421a7439e50cd8a9e31ba865c0a90409432659384869c17382c82750c79b2a2d0c61650c5874a2c0a5dcc48d1771430e7d6874ea0f70a3415f907a80170d4c0054c49851a1c0c624441f8026005c77290a700d6107c0a08516913f293c5228a47113e2942850c7bf156d36b66d68ab68c2318444dc4b21937e281c5308a5713b22c8485050c193a6194c4eb50bf93a631744d550bd8036429c28d400b8382002a590cb21122124c6009885a856f0adc49850bb94e61a1c53d50b994ae1a1c52e442b885619f25f1c04101162f8a140c41b050119e633c8724837b004c0de50b7898212fc74c8aa69f2b3e5452e50b59406294c52f8a650cae2b4c5678e80954f1454553851a9bdf0a3417b8e81062637ba853c453080942864f88c49137d42765158e0f13453b36766874aa1370c045008eb1140d426616089eea10b289c5168e1914521a045164ef993fe27844fd8ef913290fee047801b07f6050428d507f85f22e64743507b8626383a83bc415214d41ce4e985bd13a941ae1898e52a0af023c04686c8a0a3280c50389f913f62d2c5024ca38d82328a59dc5351676145260cc0bb1832146c20f8516a08f16bc81c8088997b171465e500f813e18aa72fc28d1cbd06c6481897514ae28040d889ea9fcf3a1c7408e0d80260054706885a9fa72c9443d8727189618e43408e81140d3ee60ac84a69e83298c79b90508fff31243ff8dcc9c5b0cd483c8086931305dc0ab8ede91d304d400983f100dd044e20f851a81e70be417e8e86813f044c04f88e901e630f44c48a7714b229ac32b85ff1c37276c626caa1117e32844e049899c36325c09b8e3291fb30f435c8333131232c45db40f3813e03cc01648dd90d22c9443d88fc81e7044c04f88e906660cd484080f320ed1fde1ff8e2d189a2aaa0aec3ff11b903ce371809f022623a4199833521020c444f98f3714ee2964531815d14d603cc51787f71daf0a144ed47f786660cd484086e302ba29ac21783110fee145c28a813705d639961f88fd28fef195c2de851d18563bac45f88c509161fcc3fe87730fed03ce21789f31e6e298c2ff8ecb143a03cc28e8c2b117e231443587f30ffa1dcc65b836513b60a143fbc9f31306244c4ed8f991fb630847248347053a029c0b28abe81e73a0c28a8e9901e505761ff87f702b938b664b907a9a5319fc3a348e99e6e23a25d7cac1175d24b617b8b25100e3a041708651164523a60898a5911d21fec5048a6320a22702474ca090fe227043c9c91113b51b76146883a87230b3c48f436f92f225ac4b441bd802a005c42d4113813e34a42b5809f1a52150c2ff83010c5a349c4588775114e2dac55888af10ee22a41d686dd11d2) (ReplayFast.packedGroup 6 0x13d40ab8116844315ac543857f0b02443c2a181b90bfe088428e8f1d044a343461e912b00263b240de889d18562c9c7c94d0d950e090467f8f931226252c4c18a1d145e29ac5268a5914ee16fc7fb88bf118621ac3ba8e550b3e16742a881951a1933fe45488b1164a1dd460a8ff712e2245c4a78a4f1462167c2ce8551032a11946864c458fe22c9467f42218afe160488781b9044230f489583d387a63b22110c57f04420e8c2b5909b0bfe2a1c0dc86eb1f2622a44538b2515620c042ff86b10bfa2d8c5418c44844316040dc801b0cf60884375ca1d14d629644e0913d141237f44ed467b807e1c2c33d8140844317fc2b58a8721363e4c4538ab111522c9400d86b10afe160488781b904421d2464582650bfa0d7c5528519094e050427a81571f01088618085ff0d6216043758743150608842fe8b63188b073c12f8c451fee17bc7b98723055a3ddc5da88708bdf3a0450089af20722722110c01b06be17bc28c826b028201a411042b794b229dc4e08a0913e60adc4ed509b8c5e15ac2c0857f04ce06242388f9a9dd3020c5028ee921352cc659889fea06b296c53689c30f5a277280dca73149e2fe450f4de78ca6379c7c9500b964a201c5508f7b9a1e282a0dcc1b90d7632bc752815d06760cd469c4ea58afe160469c41f3950e3e4c4538ab111522c944348f790dd207cc732cfd119333a9461589d683e7245c4c3894f149e27d45188a1f14b627744e18e491fc217740f988e503aa0da43c046e98e5227d452d89dd1fc231420dcd1130d621ba488581b9005a0cd43a38751193214ec0d0851d150e0c4402585ff092e10a4898811f1a4e3dec4538b25156230b475289f5201628c254cca99002d326628a8517026e0bac7328d388dd306e488985ff0afe16042b5910f150e1ba428e8f1d0a1a32646588c3d002606f4764889d18562c9c6644cb1866632c264cc6b1203644ac595820904fe1b8c135803f0bde0d82374c5810afe443c88986b10dd234e4044813f203d1ba688981b90d62406c8958b2b0dd61b8c3748c990a260d7c81a82f2993300fc1b08519085a17bc09b8c9900dd450664d889ca26f2ee46e7512998ae44a2889c62f0371310688584271b7e0e747fa41b99882442c0dc86b10e8e1d3c3a883351e460e7488990fd0a29444e7918a8706223de428e853b0342444c00c80f90bea128c21481cf1f023f6c898871d1152229c5928ab1185a26c47528e4913e93a966158ea4a26328745358a5914ee270489e85bf1856187489888bea227022c09f851b089e07a42fb41b9988206e488585331626145409e906521fa444a64dc1bd21023b245698c9b1f2506e65438c41037118567df8a1d149a29c452c8a770c2a44220dccc330d8a044c33f910b0eae436c0dc8e53002e42040de8ec9090a22745f488a8988315fc2c091370d623104791874322020bb289fc4810de144f65358a590cae29da809ca5b1fa2404a4d8c6190c3626c289dc307030144e64f98a7713b617ec7cc8e3ea26f15ac543857f0b0206e42b5875718821b1c895801319bf3b2417c830719bd44d65388a5714d227644df85bf1f1d44ce52689d11f1e26da898c86b1682176c69381c713b525464a889e0a25f2a9c2028eef00d61d92896c57f0b02444a861c195068d31066208f229c5b1d3c0bf8eef0a360d7c2f944998d8a430a15cc2b912b503de00d813f1c5a03dc7418499017903d619a813d01e9346e14283071a35088e111823e9bfb16fc5c844239bfa108a895c57f0b02005a894cbb90efd367655f8eb69a37367468d4b2d965a32bc17c91278afe1b040ae50d58026005c01d4b2d811e4352445ccaf1c5a222c17c813f165944963bf912383822ee2835d06b1d0d44865b189fb13c226544e480db032e2d0a88fc0db1685447606d819722370c4c5a14da99b5241ea863ca0b149e27d44d389dd218e28c25a1c2af16863d5a88cca45133e27ac50087a9144d445e4d08a471452280c3d489eca22b19447a94b2d8afe2cb2889c3a304cd1afe87e835f04cd0fee35f864e82b7146c28a815b07f544463588f22a21f007400a83a30d8e33420dcc0151f821b1c0dc510d8d8e02241c985f2a2170ccc44c439d8d8a0e742f94b8f971e00525ffcbff0e6944262358678a20f0c7c4fa445588aa11642f951058d062b62881c25d04b217d2880c25f04c617d26aac9d3185b289c4f58c2d133d1fe610886750c911bde6aa8a5c834b24bc2008924822704fc74181130ded06261338b510ff217d207ac0f5034a062254cc39d153143fe00b801500793d564e9828513d51cfe7aa83ce837317d40f381b90e7e3c8a133c5f904ce17ca87ec453089e17ca87dc44f07a943e62e2863a970b005c00a8013003e41c444e4611970a184450a50f7840209aa87aca27142a294c4f590df137118463088a5296e31ce45b88726a10f0c7c66d4e9d9d3a01ba29ac535210d43ce74182130412421c04450f19402280c5068a07054a282a727ce4f0c7115a62b48a28a1df00bc1a350ed850a0ad48714f0393aa277c4ee8f0313a543ae485894312f61e02874c903127625d43c0403d808200f4263501fa03e0bc2490c65713ad0f461e88920a1cf12fc26090e7072a43a21e8cc6f07a1108e1ee83db08460a0a874cdf91ddf146c7778516a123424426345fb856a17ea860d0c113b1)) (q (ReplayFast.packedGroup 6 0x353c7a18013113600544148ec90c1a0e0c44e880d006221147c988a711622d046e987751b9e1a4c34a85510f15109e2b585810afe15ec2a1802d084e185224cca830e39109e24c857b0ad62a1c2c0857f0a8600b421382412256353c00980151d0e3b240de8bc5113a0bdc66e4427950e3dfc31b83630e16048c213873314a6289c50a8a55148a28041c1860d05ee3e4c45488a7164a201c5b58dd31d023c24319870105cd1cce3998a5f1216250c4bd8a2b143228145e28603070622a445788a710d220bc5588b6b1ba60eec6d984371cbe409a399c6570e661da65e2873f958a3c7a399ca1714060bdc30c90668c6f2a1c31b872f98722a1c7bf8b6315061c7445488b1169e2c943f8883b0eea413c818897108321c8c37580bf02a602b425384f501f603143cf87670cda197c52a46eb9506404c14e89208c6f30e45328917130e293c5188a1f14da296c50589dd0c1a0e0c5e282cb1152229c4598bcd1ba61dcc3498ac2893315ac2c0857f0af6150c01684990c2b42041208a4d145e28745438f7f14c62964302913d070629ac2e28a771306252c48989db1f322a8463d88bf11720d94435884b17ce32846e98e771e1212e42f58693035212345d745f18ed2297a24cc56b0af600b45438f7f0afe150c27b8427150e2a0c38e88a9164a12644f789eb0e66271a24cca8715061c74458877512e222bc43b88a9187218dc30890f511ba297c5158a1921be26f2213ca65122e261c5188a1f14da296c4ee8603178a0e0c45b82cb114e374c5e68b6b0d2636cc56089f4883f22fc5a0871c874722a44578b2510ee3eda13cc90712f23c2c532422193aa0bf45324213802a084c7e082ec834b00b453f857b0ad62a1c7df81a51f2622a44578b2510ee3ff45508fa6834b28745178a6b149a29c46028a6282bb2a0c45d81ba805b00b40d28b5504421fdc3a8857b0676057419e83110d7609e428e853b1e3a14e464b84810c9235447da8239007a34e4378818302f217fc260872f0992319c1408a5914ee2704504905913b50a067c988a911662c943b9883f209e293c5058d9513b909e63fb833b067a1aec28a851722120fe40bf86e3208e34e2110c1a5005a15ec19d815d067a109c61a8533204a2c4c27081831f71057635d857b2216057455e8d38834b00b42bd81a50d6231ac110808d213508860168279034a1ac411082810af61262140cc6b16a215ec2fe839f225e125c2604221834a09e401686b118d60c44110857b0a2a145c6df812302fe056488484a70bfe10a426484e5225a1bac7c988a91166201c80587731ef61c8c7d589ff1952265213cc1a5005a1ac42bd910b157a34e41d084c7097e139410fcdf91be506ee52d89dd1f1e270a0d2c02d0af6069414086c50d8e06ec29d853904f2087c0bf8183217a3bbc58c801d1eb1087e01682210af63cfa0ddc2810d8e1b140d2802d0af6145428b841f1cba05f458c839f008217c4853806d043e06ea140c02d0c5e0a041d085f2850315ec716818918d5069601682210c5e15ec8858c4105021b1408981a506b71b1454c84710e7d0a062bd8c32844315ec8128b131de202ec0be83a1073e11c4020912f1f8231aa0d2c75721b500b601681a50a6615ac5898aab1cfa0cec0bf83a303732d4476141a5805a1aec0dc81a506761d1c19e8c350fee0e8c76185f316a20994371817f0c923df410781e8834b00b435d81b90afe1604752805d034a0d6c35d822108020e8c7618b5104be23e4371864884430fec655826111f106962bf8581221e00b435d805d037208841d1801b0802069428c806b197508863178266805b00b411081b90c2a14cc589851507c244243a588990e9e1d4433f86c51f7e312c4c48893115244c426482810b6544c65c38f9314e22f644e050999bde27ca632c2c50e39185663281b90a7214ec28e8a87044244c433f86c50d8e1ac430a82789ee72c9c4cb46159f7e18543ab874b02fe146c1f08f731896444c4548ff70e3a230484c887d15a6295c30f8a14a26300b411081b91c5a1d3c24c8188a25b1bac6228a8311521c72716c08f1c593196543802d044206e428a83e122121d3c33f86b1170e3192884c51521fa4422889ca730c26296a884c51702fe06227c0ca8303013dce7b98f93143a2934538910914ed3dce45488af164a225c7b94d0d946241ec4fa402d8bfe08840dc862f0d6200b47c0851d1e3a0894686909b066d088e00c8222a137023c0bf8eef0a3600741af8e3c9a1b1ac43a38751150e00b418885ff1a1a3de484d8a2f14d6296453b89c1227a28244f985bf18560a3415e88bf1dd61ff425782aea1373e4c45488a7164a2ac47fb8a3114da296c50589c313ea16fc16a828d20560aba7c0c3110a2e048c37584291a4e22a45928807188a402c7bd8f778e463eac5008bb514093dce3928a73149e2f2450f4dfd94e629b47588a5a98973efc592887b1a263f5c6258ad31f8d344e5398a6d1c32296a632cfbf1a263e4c50e8a4d14e229dc50489db08d60bf46324d13915222bc43d88971a2618e42df8a57142a2f2452246bf8d8e30ca110d09b0d6215ac54385810afe150c0dc82211e46090435f851d1e3a08946868cff1bfa287452c861d8c3a27026fec9b1202e1c7235fd09b0b021ac4110856b03720d6e896804b00361afc2f98aa50a320d6c25381411ea2) (q (ReplayFast.packedGroup 6 0x11f43068f9311661dcc4588775115e21dc41788a9164a0ea42a188f105d20e8c3a4447d91e6286c50f896913f23c2c4f143a3862210a41d18b4f1fce19447da43a38c1a0dbc48b894f149e28c4539901b1416300c3758bed05963e8c20a8d090d123692174c8af10ee22a4592867f0d863f9c375427994c2280c13c89ec83b715ac2c0857f0af6150c6578ac9225620a4009889b1a9e3d0c17c8ec9108a2034018801f0c1a0e0c45b82cb090e308c89d846b17f222bc45388b1014e054c294887716d6374c3ba84b31b661a242d186fd0322076a051c60d1f2622bc417836f11661dcc4538ab111521fc45418b632062028c0818a25145a27ec4e68eed08d6342418982f50776392481d8180820718347c988a716d622bc43b882f070622dc6d98b970776374c05980e30dfa10dc7ea40a39b7627c2005c0a3005a002c29985151d323bc408141f38c12183450d41038146002c299851507c22c4c091802d020628745358a6314ee28bc1748a710ea207cc2db8477141227cc17b828d06261d1c17186b9101226243fe85b520f6202a174c5c50d0219547278a9c8207028c00585330a2a2c4c081875103e611f423b84050e8e1ae483281a582fe1d2a081c0a300160694299851507c2163c01684f71f9a41443ff84c909de040c38c8a1b205e272a081d0511f9a297c4bd8a6913ae0ba478d8e851c4622a445883a30cce1fc45a381028e3341447e687190b8a18347c988a9115e22c41d187f11fa620bc5a38b7f0cba197c1b782cb02051c665f887188fff028c2998515162600b439981590fb7415c0bf874e834b028c00585b70349076e74281da8b6f2c4c09e85330a2a1d440f9847d08ee101483283331fbd07ce3a88b130a663e5c2db84ef21290696051800b0a66145454181a5005a3dfc82f81f314be242c4bd8a2b143229a44eb84d10c1a3c6c1838285115222bc45381810fe221dc5588b6b017e239439984ef213a268c15580db1e321a241bd8d9c8e6714cc6df84a683e72a0c0d2802d0e3207cc50d89cb1e362c9c83841f38146002c2998b130a2a04f40d28137027e163c01684f703e60894541905f0e32183438d88a9115e22cc59287f110ee1dcc7d38aa1172a0c1c83882850cba4344811890f1d211c6653089d520c2195429ac307117507ce29a806f07e2084c8708865003e2d2c45a41a58146002c0168a65143e29b45188fcd0b8a183426887511f2622bc43b8d291639002e0d284a903e600b45318a6b143a028c27b87190a3a296489e860513e63cdc53b8a630b8a252c48989db1f322e5445f8fdb10d61fcc14290ed05363bac65b80ad00151c6601685150a2e439474c8732834b00b40f98a1d14c628bc1c18a6b0b8a069450489f30ffe270234ac7fd034f3d044e041a583e600b45178f7f14c628740d2851d13e629ac53b85c51306244c4ed8f99172a0a1487688bf0f7e02b43fe8be70916239452c83830c0a37ac5ad8693157d069616d81f3005a28bc5358a7714c6171450e89831296028c28a85171d060f8409e8a59227a276c0d286051542420454888bf118210bc55487fd17ce21f40d38b1d0c7e27cc34a820311ca1f6a1d9c379076642420f9c1f30a3a00b438c8a831132224c45f8b410e36184450b84d7148d1c66016871914ca293c50f8a6d13ba135c30682cb0e3e22bc43b802d14ca287c3068ac115870c4480c4ac193ea00b453285c518d619fc5f789c28e5f04fc08990bd0a36111c37882391cf11c6654381f30a3a00b4541871d0e5e1c6444cca830e3a22a459288928e3330e44538ab111522a0c1808a65122e261c5188a1f14da27d44ee8a5b0d2623941c182850e322f32397c8af10ee22a4592872f0be222643948c2b1fa122665158a191bd62952449c7290e4a2e544908fd08e5f29945188a1f14da18445fd41f3814600b428a85171d32224c05185151b7e07ca256c9f513ba282c189872e83e707cc543802d0146145c09184ad062210a439788990c223e4c4548b25100e402c7bb8ff69133297c5298fdd14051cbe5278a311ef6356424344ad805a07cc051874f0cfe14541f090b50c2230e4543830115062d8c38e88a9115e20ec43b86eb0e5e179c2568a2717d228aa375ca31143e37ac52d44278fe22c945b18ff9188a17bc39186ea83e7028c28a84270a2e04f483281371d060b6c543802d07c222641888995085e0fc4554806f034e08940f946118c06086e3068a1483e72a1c541871d115e21dc41788a910f62c944348c390c2243d480c81f306de41dc2f88afd21122ed432b8ad30c7e055410d4995802a337a44cc0a30a2a145c09e9065026e3a0c01684f715061c7445488af105e22641f8906d1551226661c8d4f113600540de8ec90c1a25ac46e889c884f00b405185151d32145c2138893a1ca1cce26384e51bf1109e21386b9005a027c05185150122335c28b8123150e06943a7831104b610a454186f10e3a1cae328900b1151185613f913e884f0244051802d0eae3b343a341a5a1e61de2051c56b0afe109c29c84811e3a14740d2802d0af63dfc2c0809f0c2a420450e8a2f14d629dc53186b904fe32c41c185c501461bc450482f70e86194411d872b14b209ac45f860518511856016856b084e3c74112851d0af62a1c2a18615048232c467f86379e523e4a30ac56b0b0215fc2bd85432256) (ReplayFast.packedGroup 6 0x1fdc30a90808207012c005806301fe29dc35580f3141200b48078aab0a2e420409183a30e9e276c32883111ec903fe02580ff00c627cc53b8b13024629c40798a0914b219846f740ff809628745388a4d08d600b4531860b00c6296407f851d14ee198433c867f186503fe016804b14c629642de80ff011e28745388a4d0c16018c0058103145e076c33f8aad0cc229da0edc0630a2e05fc3ab874c81ff012c53880f31412018c0058a5903b61b041ff80ff0a3631ac53b812313b60c443308f6483b7012c031800b01464202079c04b001632bc8938e332101012e031800b009603cc355815b8ea21d1a079c00b009614cc0318e7d162600b4079808d167604ec043820f1f11045e53089d514063b8452940f3805a29fc031804b0a6614540058aab162603cc0ac873309923e4c4548b25022e1b0c76482f91d0e38340414117805a29fc031804b0a66145458980f302b21ccc2648f9311522c940058e7d07f2048c555874f062210a408b90471fce3b2208bc651201503ce016804b0016018c2998e7d155632bc0ad8bb71592222c4988e531a9e007c6f490b0809703cc0ed802d013e002c02581170d562aac1ff853b1e3a2c4464b844908f9045e00580630d5631ac19e802d216e13941d2821f1605012e00580f30d56018c025874e80bf39f428a851707f204c464b88748097002c07986ab005a076c0f9861100be2a1c0318311067a05e40bf81830a2e3df428e86751aa2012c45682810192045a0f9c0f3005a076c174405f83e62a1c00580f303b6017c3088f9311522c941558aab0a3a413a155ca870016018c079805f0c223e4c45481f303b61aac3a78311067a10a41558013002a3a1c611892c85573ed43288b4e80bf07cc543800b01e6076c016809f0d56285c4ea8a0314a618647c988a9164a017c041851d0ca22aac1d18d4e83e72a1c0f9427983b227d20f9c0f3005a299450f860d1f2622a43f881db1416296c4ee8fe11731076e0058063034b1aac3fc862882b7002c657912721ad040e73e8517074a05f458140ff80c6002c0168aab07fe056c29c83a70906116a079c10300c6002c016875701fe1b0407981a50e960cf40c183a516310696543802d00c6040c3ab81db03e63e4c4548b2501e609e4827851d034a145a13cc02d02063fe2079c0f30206002c07f86c11d0e20a4764889b05f20b2c26b82219c1a388a0edca17148e135c13c4103801603cc016810303e603fc33f86c1159238cc596800d002e394c0098c230062431444d8829150e3e4c45788a7105e21dc5588b6b06de3d0c5668dd509260aac2a689808207002c01680ff0d8238cc6a740ff80c630ca079c00b00c6028e3618c3280c7002c2bf856b01461aac0168063187a23f453b857b0a86027c5318a091efe276c1438a1d145e0e0c4c1894b12262a1c52c85bd0c0a2f941d1865101e63f644368e5481e7194464b8fd9028621b42ed81c9224902be31289ba80c702bc1b1800b0afe15ac05186ab005a027c24086cb0af62a1c7bf85810a86076c031822101fe040c4148e870026226c00a8f4305f203cc422880d006218341c188b7090e0b2c14388bb0302029c45488af114e22c44598b41164a1fc44178b6b0eea1dcc62b885317320eec6d98d25046a166c6bb8eb8820718c427b8241020623cc4b48a0f1426272c4fc848705960bd414388a9114e2d045a78ca318ae2c943f8880716d630545cc829d0a5208d46c087870ece1f843da81b5025a2bd2081c6ab09ee18347c988af105e0dbc459877311621dd445487f1164a2d3c12081031a4a0ea447b893313f627346e88b99059608d4684875f152a117c1c083ba875319443068f9311661dcc457882f11522c941c183bb08ba413c37887230b3609b4541834a82073e4c457882f06de22a43f88b2511fe28944ff89d11a5a3fec5cc82cb0822321411a878c81ff245c4c3894f149e287c5188ec914162774081860d070622dc120848705960bd41438181115e328c053882f07760efc22f80ff1861088627b8907127e25e450b8a29148e27545328a030442353c1d484870ca222a445388b11682315c70a87f1100e2dac3ba8089173236cc69280a5046a1dfc3d7903d0eb1018e0318651075218447c988a9169e21a478f8a5a875328a452389d514ca2d3c24341db8ad616042bf857b0a8632bc89581da815f002c2bf856b01461aac016857b150e0ea47bf85810a8623c40ed80ae890314ec78e85390a1a325c240847d8c9608e437840af813e2a1c17486111f2602bc50f889b169e19441d140af950e027c17486111f2622bc417836f11621dd44538b6b11521fc459283a911e23dfc31884f7015e2d3c3288e15074620a474380131e860be40de907f1ba234944068031172e0ec489243a38672192466b82570de102be7c988b10eea229c5b588a9100e1fc448b894f149e28c461f8a0b14b6277445b8db30e0212345cc82cb05ea07240e081810ec236c405742e993aa280c1108a530ee226ea0edccaf159220a4009889b1a9e3d0c17c8ec91846211440680310c1a0e0c24382cb060e22a445788a716821fc443b8b6b05362e5c37e88bb0bd608d40d49136814700b400580a3187a32bc46a40a385d215ec2b58a87005a002c7bf81db04f211f42a1836301450ba62bd856b150e00b4005857f0b021d5c7bf81db04f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb426484f11f263dcc08441318016012c60f85b500330bfc02585150a2e0f840918fbf003229ac52c89db14ee28247f685bf05fa0c4463986408033002c0258517024614541f082ff075a006461c8a7f0fb6056425384c909e2138c7c988a90c5219fc61c8a7f1f2622a43148e47164a045c7df874f02120c447b28fd7140a10e450340198096145c28a82ff0d7e04c40368069077e2a6476f8141214e113c00c8e3c877f012c100c3f50a2d04c602585170d7e1454098813b11d104c6005804b183e145c35f8fbf0a2a0bfc098801d089a38c420290a7094e113c2fe84c909e2073c15583bf0401113617f804b0a2e01ac0a083f582fe3cfa155cf930e3a40cc155413195360fd40378e510262005a1fac06b07ea021c0a0435b802e2f8a07bc00b09c613c400c80f685ff002c025835b0a72125c24f8c33089a115c17f84530d91115e362828308e1113619a9082843f29b45398a5b13ba27d415d895682133efc1808a6d14e6245c4c3894f149e296c4ee89a714ca27d4340903309b6218c1938af112ae22bc45388b103be118c234887716d62d1c5fe834f06d62074413821f0f160e2424680c102110bfe22b844d05fd19e6288813d1fea00544a0445386b6082678e82090ef10d6e02585150a2e3a0c1f0813d1866114c68086c71b0a129c26486790cfe442c1ad8017002a17fc8a046c78096145c09e8c330a2a114c6808ed1001613c423886798fae1b22320c639159e3f5a238d10b08e2005486a83d6857f065c15f891c8c2b331405e445b9d922e1417c443996c621bc34088a9114e21ec5588cbd0c82195451889dd134e27d4505903305ba383a1e6cd85203d0a0655280ff9da2116a025c0ff14b2276c5358a710096056e7e488bf10d61eb44e0404b81fe30f41998ac7009630f207fc5810afe15ec00583ad09ee056c33f80ff225620a40098015037a007c44e89410c26379c64d8a8f08c6098e4488adf07d503fe2bd85b502b6098c363800b0e8a19fc2bd8543075a13dc1e68aeb01fe24641408062879b056c00583cd06e2334c04443cd82b61b1c005867f0af6150c1d684f70c2a03fc26484a7154a3b441e682fe81ff29fc61c830101fe3e4c53788a9115e10545928877022e179c1a7836b103a20c4314843907d518a643d8b251f7e18e459a8d128c2b056c131874505d9182e52990d311ba2992304c71d0e3629f47b384cd1f7516de7df8869164a1c947d4415b82b615ec2dac51d0905166e26689b681ff29fc7df8f9311522c943928a0b13ba0a1c07f4483890629f47df8a83226a302410044839f7e1206541871d11522c94392820186a606ea0adc3010b0215fc2bd854300160eb40ad8201225620a400980151e863a1c0de801f113a203401889410ca6184c2df8eb11f2622a445388b110d22dac3ba85d91af20e8c1b5881d05f216fc891901488b707cc1e6c35f19850e8e20a840f0b3908060ad857b04020a061b18fbf226a2a0c1408a7d0c262a2c562844a85033efc38e88a910d22c947d48ee913ae255c4e94201840202940ad857b0a86002c1d6806312320e8c61c8a7f16c60a021d1c3ad1f7e0e8c2ff9113055617d481981cf077e1c721d1cb631f7e0c047c988a716d60a0437e83531aa612cc1bc85fd039e0efa1a9ca6d0b7e296a140cf9311621dd44548b25060229bc1408415081e265c2ce8a4e84033efc0ad83010b0215ec005820106c60dc433d8089171a30e453f8a6f14fa24d47c78ce3226508062bd83a31232056c7df83010a86002c1d68b6304020f3461c8a7f14de3e4c01488a911622c9441d877506a625c407f89971fae2cc4294828106d612344128a2b139a289c548830f00b503fe1808c391f2622a441d8a6d14e6293c51880ff091a11a41404117822e29921e6cfbf0b0215fc2bd800b075210141af85f30bfa073c89a85ff1a4e22a41df886920690efe5418b63060222a44538b2515623ba44e689911752271a1d4caa5094e0e941d3c089079e079c1e685f4874b0e4c1b0420196c60c042a183ad00d6101c65d851907c20fd40448201187229fc1408f93115221ec41d848d210a28aa1d1c15b0afe15ec00584f1094e2a940668ed109e219dc1d1840500de0d7c1ea862b1a9217f21d1ced107c213c47df8543080e0fd4044836f03ce17d42ff91350402349c49a88a910d22c9481a8b31010613344fd42019f7e079c2fa91350bfe33441bc830104021bf47c988a9114e21a45928b6b206a3ba425989cc86df330c17fc62b07a908065b18fbf075a079c2fa85ff1f260a0454188a91de6379443d8201091a18fc51542e993d621c461642ab93b2184c4e942819f7e0c047c98a6f115222c40148b2510761dd41a9897106d62074410821f132e3f5c598852b0f060bfc18689c8843f37f44a78a5b1eba2772107c8a9164a17ba0f9c62b03b701241ec415b860216042bf857b009644ac4148013002a06f400f889d1282184c3298eb11f2622a44348cb310d216042bf8015002644ac44e85bf108a002c1d682f9131a2d1476440ff94e6299452d86811bcd03ce6f08e9c80c7032427884a680970ccc7cd402d84260222005c02d001603fc355806302b500b6025800b00c603fc53b86ab01e6282452c802d00be14744ed9005020722fc3f98911138100b6025800b01fe1aac016900f020614ec78e8539192e) (ReplayFast.packedGroup 6 0x22a461c8407085a194405181ba822f3d5480940a3964a21a461c8f851c9a176c64c836b0a56208405140b992ba37644ac40a391ba1e0c4eb81c3137901a638d88a9115e21dc2f589790c1501761d28eaf03ce022200cc01900ba15ac299851507f2002c5898123155613b40348135176e02e409d84a71dbe0d8c36182210e9e1944188842903120ae47ed8a7f0e561c6a034c01900ba15ac589800b0a662aac73e806909da028c1b181171c663f2c0bb817d067616cc58b8a7f1efe0cf422e874f0cfe2a0c7fc8b2103621984578411785f225dc0de90811d92005470680411d86353c2de80ff9f1e2152051c01900ba15ac589800b0a662aac73e806909da129c6c280a31c66066c0bf817d0b660cec3a78b1708ba29fc7bf867f1ff2087c59081b10cc22a0c57840a392ee005401d80411d8618ac1ed4069811a1b0c03480fe80bb017400c8201022e127c0518aab1f3a145a075c0eb17ed088648a8faf1ef9045e10080a5001601741ba80190af615fc2c08013195e1b0c25289250a2602f4068823b06c60cf453f80d10a862d8c66280fb022e296c52b890312ea29144e98a0114fa405c66482fd1c462d0462b81810cd2199c67d411786c60cf453f811713520bac6938f13115213344348a2d1fca28c208bc3631f2622a459281170b7a088211dc189007e19f411e823b04d6073c175cf79043e2a0c1558608857f186c4df42ab96c622a445387f115620ac44a889f4807f00fc880864883132d440c48a930bf908861418c6904423f840e3866113b108864e18661137d0806005805d06e20d8c00c82ab05d6088424f849b01460804840800d002a13044a082be8443449c110433d94e2296453b866105710afe53f886510b6228445282bf003d0bfe7c988a9114e1fc45588c2f05d2237c0e389ad20f6263a174c2e913a50bae61a80188557006402e836300160dc40f982ab093629fc2c0857f0af618ac211803b002a085436186490ca20ae469388a910d22c9408b8f1f1f8e296a15fc6610505067e2c0857f033e005215cca7113b6282452c8a7714c6388461242b7915e1c6a155ca7f0b0215fc2bd8caf159224c461e8d4f1d92007c330894105071cfc7c941f38b0215fc35d83cf1d4a24bc1e38b8c822b343450540cf94b62d74532405d803201740678c350a72002c08a8497094607cc00d900f18661b04141801307aa3bfc1d541f3803201740678c35092e045429c800b03e6403c110828307be0aac1ae8d8f0982005407780488557033c24b801900ba30d429c811503e6403c005822105060f541d5833d1e7d0a068938e330025088e51889a713ba27d41688fc28443023c1ff8ee4843f0adc53841f38032002c8938ac91c660d6a08ac0a3003103fe0468caf0281033e005805d0a2e033c6c284a709c6006428a8ed11cfa2aac61a83ab03e5033e00585170a2a3b4400c83f91cfa2aac2788063094e2f8c0668ac90eca30d4260900f07560f5202ec57f019e14e4141857b0032002c07f84f100ba1aec361912b06dd03fe06781150af6006448c80ff033f1b0c02e415b9fb62eca07fc5810afe30f47648e8705f2220470682d11c45033e06781150b0215fc2bd80190016056c48c80ff187a3b2474382f91ee2088207fc00b003215ec08a80cf02b616042bf86c3033e03fc00c86c30af6160466280bd0a26193c13087571e5903fe0348cbb01fe1462034c06b00d2249433e8401200d067e00c857b00160454067828102b713c42538aa508023b441b7413194ca27547118a02819f002c00c86bb1d4a056c08a85810afe15ec098819f0a260fe410f84a7017e033c065806f1f5e194411189db141229dc4f982b91349088e48c82ab115222c43f88b4700972d8c541804b1df239d466c40cf819e24bc034842b0b5d087e24e8615074d067e552864f094e097c49c415b88020e92098c0630752100449782151de504562c0857f0af600646578ac9187a44ac4bb80131e8620a44a08041003e2114761801915922cb400c8caf1d92353c43788a9164a21a4729871700160eb44988e0d1fe216f470983b1168904265268a0913e628bc3d489a4809727444c889c7057e273200cc00b003214cc2b584ed1626145433b804b06ea1f8c047809108e616cc0ab806f033e3e4408482230281042633b82eb047d012e00c856b0a6614541f0800b1f7e2c4c27684a7017e36140258159011a066c3ed817f0b661d3c23c867f214e312c00e839311522d8c89c8a830e3617fc0f485f88097002c00c85330ad613b428a84a71626361408483e11f7e04f40258c3914fe04545358a7114ee298c7cc86810c810456541871b11522c943eb845a821311cc2278108809715ac589813d001613b429984a71b0a14548858a99009610142398397021316cc08a83d6809715ac88583f108f211c469c4019821200641b182ff026214740258c3914fe16dc454871b1f7e087c80b9055132d012e005804b183e16d4098c2ff001600647df830106c6012c28a83e10fc63b2c10f8131187229fc80e8a6f1fae2cc449a84cd05fa27ea098c04b0a2a00643f1844f1a0219dc01f85f280330064084ca5913b629ac53882ff02b5006600c851d05fe012c005813114fe403c1df8ed10a220fd408483d487eb113c1af8eee877f04c400c851d05fe012c0058aa714fe042426084828213)) (q (ReplayFast.packedGroup 6 0x18e016800b00360d8c00c809f0a2a145c3f190fd027a04dc7658f371ea2018c48c80a3062202e452689db14ee28bc4d289f31fb6079a05ccc391506319445488a7116221a45928ab1168e355480685f10c06409c65b8c6913ae2f4414c909c814710747978fe880c705dc05f853f00c6276c89e89f3050a44e2031ca831e521c6c45488690fe23e8408b405d8e3a2fc40518bc513a500ae52689db141229dc4d2900500563652024c02d09ee2d8c0bd891903123de402e80b9022a02a40a3816f025a252c4c18a6b149a276c5048a5914ee28bc4f987b10b7e15341928e0b095e308200dc0630a3a012400c801b0d62042200dc00b00c61474024801b005a006404f80f31c5a0422079c3370e9d028e5e28863133d018e005802d0a2e006404f80490a2a018c6c284a709c61324091801b1c0e1d3c33f815716c612b463288a9114e201c55882e917d24082031c4f1094e018c06681590eca05fc260874b0e9e1b843588ee28093006c016800b0032027c051811f0a7605ec48c80f300921adc07a81408093002c00c809f005a047c07980a302f6006c0d0804881e7006400580f70335012648c8f1d0a3a027c0a0847500920f641cb838f008208340798c6713b6296453b913d1f3227cc531811d138103ce63288a9164a3ca40798e6515860bb208fc00b0032027c016801b023e132428b813d1d061454051814108ea113c0ed41e7832e0a1488f41b194ee28bc4d2900913e5028e016800b0032027c278819b014604f419a81a10a361d2c1fa86e107a9066e089813f00c6146a051c02d0032002c04f801b09e2047c29d851d0336069c23a8ecb07aa03e449a8a7d072e05dc7ed80bf014620d4794871b164e32620d3c017210200547778d8f0cf1068619a874e833713c40d0814108ea0f541bc839703363b2c05f80f90235066e61c80a315061c744548b250fe2045c7948c9913ba29947f089c315ce27d20a0c0171329047e28a85171d0604f48328063002a101402090d508f624da031c47521f5006e016800b01220234031851d0a76047c0a0801b18323bbc091815902ee05ec48c8189822a055a0bdc00b09c6439a0bbc1a109e2046a0a0c00b0032027c35c8063011a00b408f8ee50a7605041fa85f302771474084411598ca22a44538b25156220fc7fb8114823f082403140f398ca3ca44548b250dd1028e4ed8a77227a27cc7ed8d1a80c700b400c86b9011a002c28b874f062210a41998f2102b2129c26484f109c6431c7ed8177023e30e4794817d20221c8c32b82ff140100b603180a3005902ee2cd8fba80c700642bf8581005a004c005806306ea1c2c09a806f04fe03cc05d81231a862a941b1857b013e05ec24d811b123204ec48c86b919960f1437886510312319410784ac813f189c04f415d93b628240ae8a588313276c5048a7713e60c4c7b2417d98ca083c0dd4063805a018c051c50f094602f4068857f0b02004c65880191e3a09fc28e86b90af6150c0058f7902123abc31391010146073c622893514fa08fc3fd88a91fb6418c3288eb70b7e27cc7c789ac8213311408f87fb034e2822051cf7904fe189c665910106f2311411f88490ca212e42408a2e80c715fc0168581002603cc00580630af63de45b180a301ff29344ed8a0914ee28bc4f989a51fb64472051c57b1ef215fc0168581002603cc00580631232006435c8c65014622a445388b11d5e189c6659103164a1fc45588b47039e012c11180bf0bde129c32883c90de103ce09f8aca817302e45048a77145e27cc4d28da91fed02e663288a9164a20fc7fb88ab149d01760848c65058a22a44588b25168e3fdc66c402d8b0215fc2bd8019005a0d8c02e8c3d1d9225140de85ff0c0644446a7405d801600b41b8857b0112017428e853b1e3a143c25080ff02f603cc48c8c450ff622a46328a09145e02e44f940ff86662ae202ec02d0e16048c00583710112006435c83630b0215ec07f891900ba19ec5c6813b8276055e5048a77227a426209dcb63095a319445488a710d22c944038ab10be23fdc1748603050632dc813872319c103fe016870b00160dc4044857b00ba416c65d815701e713c4645811a80bb16042bf8212805b16042bf802d187a44ac7648015113a06f400a82f90b7e195c07f402d80160064016850d00ba03cc09d817793b6282452c913d02bb298c46d89c08277017428e811f9e52349c62288a881e732c4016c019001601a42bd802d0146276c5048a77145e44f44f98fdb12b6020c05f88bf094e1ff427880b9a0f62692051c57b00162d8c54180a31232319445488a7116621a459287f115621dcc1748ff91e5231147d085ef1dba175c391829a814713c425380bf084e3ca44548d2680d33abc31381e7221900b600c85810afe002c05c84a70276047c80f800b003215fc2c080b9094e04ec016800b09e20b142898c390af63dfc26483330b0215fc1d684f7069a0d841bc83c91e5201a478980f3085a028c3288a5b1fa2057209dc6b9074e332c1af805c81730f3480f85810afe0064005851300ba00b408f8513069a02e41b0411f94d6276c52c8a77227a3e645318bb5117e21ac56e89c081730de461c857b1efe144c24e80bf0b022eb4199857f00160eb427b8a831e52349c03488a9023e3c4c3f883cb022e03cc051ca831e52349c457876f0172) (ReplayFast.packedGroup 6 0x12f40c28266842b115413381850985084e7888ce6841f35846b580ef1e9508361f386930c71082e594871a8413153c2a289f70016279a100ca8309ae1c820f9c9731d79079e0d1800b0341076e5128a310a42288a0d8ce6913e9069e66d89f4834b33b47ff82b2834732fc53d41a1946e290432b8a3a833f0c7c4f3419ba2062e220c4c5710b6105fe8808eb482fb036c38b84cf00c905ee3318e9e82ef071c30b866112e505761be8381152d056657186d71d6608b40f78dc282af0c1c6d641418b7a2f5209dc5870016162a09ac569146504c6168828b01820a7a091c8691cee07044c68b250b7e30ac5da9077052e0c3c41d87831a7e1e3208fc0a104ae096c17640b9898203bc05c411d8ffa2ada08dca0912b6276a08ac16702ca0aba089c67512921bba084c163028a3632081c2c5173503fe32e865f0f0503e600b8013002a227207bc4d11f2503d65f98c2681e72dcc15640f1992609a43a340eb8602179c583885e819b04f477740c981de13aa05cc01321fd028e3a785410e95027618085bf0c26017202fc7830efe1d8402f80e11be901a6454848480bf1e2c3ac80e11b11017641d88a91f25012e0248a71057e295a024c09d1a3e270201fc035186100f6165841f172900c617a8770803709b487b4019949229144e887ad136d002e0058019003615ac3a89092805739ac38e401b80963c7400c801b0d5614ec64b8d51196a147401f8031001619cc024803d010e21d4015805d09c603c4260402b941203ac4f98313005501763a7831102f23b9c02e8919218e31944548b25209d017627880c9023500f600d800b0032027c018803f009601243558f1d0a76325c02f8d51196a14748408013007a017202fc47507fe11f202ec2f91052214c8648f428097006c555803f00620064355805f05f200346538e7d002a01045818f431d9220a484085170246121c454880700963a1c8358faa8097006c0188049834a006201fc019003600fc29d8f1d192e082c114403f801600640188517003639f4355808d012219cc02e874f026a099482180888063006c00c8031007e3c742868cea8063002c024837106c600642c0857f0af6150c04f801b0d5630f417c8f23002620a476480151e86353c0de8301184631dc4a0880d0062211424385bd050631a44548b410cd619b40e09129107500fe00c804b001601241b1857b0a86027c00d86730d5600fc5b18069014603343a4831104b609847da84291dfa1bd432786511fb61174289815f031602e45048a77125a20447ab40b9817229f44d48f1f0c0602ee43682b681731c7409888a9116221a43ba8f1f0b462912051c01900361aac0058673013e00fc034804b00920dc42c0857f0af624640d180b903e6022470a82150ca2193c289815f017e446488b85bd02fa0572034cc9700de09fc377403f8032002c02483710b0215fc00d86730d56129402e803f034602e40af80890a260854327403f8032006c005867300ba0124252804b06e216042bf857b0d5601a44ed8a0914b229dc14380a31c2a411c01f808902be2fdc7bf818b01a23f6c88d89f2814719440818e8080d3006400d800b0ce6017435580630092129402583710b0215fc2bd8543013e0c040348e150de2411c01f808908ba057c5fb818b01a22a0c7948d27114e22c41558ab10eea3c4c46f84cd0b4501a618080190036002c339805d0d56018c02484a50e86012c2bd865100d204d405e851901a21914541826b039e0aac24c871b14fa186c05d406980160dc40f98f291ff2083c693405d992e40a2025c00b00920dc41b185810afe15ec2a18019013e006c355863109ee23f46578ac9050224c444583011282394c79188291d923d0c6a7880d0062211471d8c770b7a308c1608307114e22c4141818118a22dac3ba866b0cda36c46c081c10efe20c43ac8bb9070a0d62024c5810afe006400d86ab0092012c78e819f0a1a32d467583d31879012e02480190b0215fc2bd801b0d56012c02e8c3d22560be400988291d9200547a18e871846121c4548749062224b202ec04b003201242c0857b0016027c00d86ab0146068c7bc805d0622096c13090c70dde194464b84290c9e3f6c289815f017e256c89089fe80bb1aac3a4404b809200642c0857f0af6006c355804b187a44ac17c80131d920054743894118460ddc38e88a920d624b2025c0190016006c33986ab00c6012c64b806f041608fa025c5810036028c0d18019001601242bd80b900d22d8c0258f3701fd012e48c805d115222c459287f1168e012c05f815f0a260ce432884b0817304d46c340a38032002c27884a7019a325c7d78ccc80c71b9c12b8648809316042bf857b0a86002c00c809f003623f46578ac9050244ac729882921aa250402082c10e3a0f641ed88b108ba13c43ba8b9f110100b6794871a8037006c016801900c601243588d0102761452024c06301461474024801b014614ec031905b00160dc4016874f0e823eb48978176814700b400d85150fc6018c7d68f9080c7002c00d8371005a00640318d010d721adc28a851b0226125409e81a71329018e005801b06ea0d8c00c802d013e018c28e853b1e3a12840d080a302ee05ec48c8f790e9e0c4419980f3017206c44ed40f39702002a051c0190016028c199800d1d963d4407c8df70e5d028e83c8c6b01f1))) (q (q (ReplayFast.packedGroup 6 0x2c244548b250b1e0b047fb83290a42079a047c1a7047e161429f858d0a2603bc0478485114e2c2462f8587034615fc5b681a10a862c641cf80cc8b1b069c11f85850a7e058424288b30ee622c43ba88a716120b042c08c5f12be065c2c585870346421c5a68e9706922b5412485688b0f1ac455e4585890a229c58488a910362c945b781a300160684290854509123fdc28283351c5d08fe62f84db099a135c2c285130a7e14e411f83248aff15242908301114e22c45a08b090eea315c6ab857e8b0b317c26684d70a7e35ac29c4329834e162c14683290aa2178c38e88a9114e2c9455884d90b0915fe2c08c370afd16161808b390e72160462f86cb0aaa15a40268dd10b0e16122c5ca050b0f195c500458592863cc22c0c66b0cba29522bbc70f1905132e26585768aff06f42b4457b899a2df4585871c8aef12242908c7d096502be30880ae8ad7294c32b8a5e8aa3154452245698ad2295433690ea8ad3197c32b90e88aa3195c524454d8cae19b44bd84ad14bd15062b18e8e8a7f28ac32b8a268a73286432b8a14857b14e415e89c28a730f6c15ec2bd034d146e49089d28a27268c32b899e882716742cf8413166514461908ad48a1f02b46db450d966e1a6c2e844af914e2c2445788771d5a22cc3b984af115113e615d8285066113ae34d8afe89b30c0470e44d3863e08a2267c55f06461ce214bc5bd10d22c9441d8e13052e1c9a261c31d031a0d2225ec623184d12e645f90ad0a9e23346e784a30f1512c622182490f1512be79584ad9c6e3ab43c044a58cca0c0c0e488a3155d128e1918c5289431a3c1908736893f0b2c24eca8b164e2a8a24dc543097a400439a44998aaa00bc2cf44979ace176c2ec81c106cd0566527846b14e5017e38b805e80b301640ac42698df609a208ec2b50239125638a8cf889070a145a143c98b7a0f22140c70d050100ee388803a87a33ec41e844818e222faa11dc4d1047508362e2820c88fb135c5b2425d8d762e02031c25d00c511ee09c82ee88f3180472144758e1e3902099c6bb0c8d021e0998086827304e4043413f827e021a052c0a5010d11ce4e181fb143d11c653989c316d2287a231c3011d11116e5208a4f0a8a28c222cd10714f5115e20f89c688ab003435e8b8088a705340aa80f8889b1fa475d4439857a10e208ec11d1c9110b615e8285085910fe2558b7080fb01ec03e86a0885b071c2164439860e0a14603443396c20a6a218c18705dd10b655b8307193910ae53a871113e1109e2908307172a2d7c4864423903a20943ec878b0eb2016c423854b0922364a210c1950b45107e18f89de841327a410489e483db09940f6441d8ae21d1a0bbc2c715460c1c0bb88be8823160c78643e787ce3cca202c8f9182e061c00f813a87eb0c4c1e343f193ca12244f343ed863227f205ec0bd010d0f7e6b789d287bb10ec10187e1106e01fc2af909687b726f432b89b887b3172441d81b30bd50f5e4e68cf10a9e002c4ef43d381421bc21e7c5750aee00321e6c6ad0d5e00321e5cdf10e490f26300868908661b521b3c75d06ce1d7a1e3c28d0e0633b21e2c8bf16821c6a1dfc6bd19490eae324864f0842100a1d4c7470e92310c0c3800c874f073c5ef438f896612dc2a2894c83f309ec30b81f882b31804721866502b10dde2a8859d025610c41f64375866a0ccc006436f8b0a0032065c0cb010d0176180805c86c314846f88c7486bb171c698435b87260dc41ea435989f228bc4d284d314390cf600681e920f9099e22a8266867310846cc8338811739344814089830e30ea043c0870116022400643398c8617ca192c6b50d66003217fc39719950be6592861b152a1e543af888f0cd638dc350872505d7104461342e98016288a15fc4d50b190ae679c89fa856f034458b42998382001449e829b02a233ea12dc817117108fe0778aec8447186410040378e2623b201ac035006e3adc49541bd8e6a095439c40f9899a167a078c4d50e3901064da8911146d00ae51388011401007e7d6874908b21d2a00bc66118e900560cb84d90b49004e2b880f0801b06f40158b83002a004c00b8299003e088c020823f1a9e25dc76180f904b642c4840800d0e3e22a443487ad05f10a660158b83047e353c3588d3880574204180800d0056229c5848013002a005c11f8d4f053219fc69c42ab8c363fca14ccda70e6d0a0e021906885032cdc34d843f0bd909a637f828905161d84697878f0d3a17a211fd0812162183c006825b0e3e08fc454425ba1620b54840423f8fe2005c00a801310b64204858860f0602003417c82cf18461c7c0e3829b115e229c3b78ab11ca60764724833f03f108ee3068c0b12d908b60e08d3f107508a618082cb156d088e114908084431c4c15882b305220a3c86e403b863e0ad41428156801b0be48408015002e004c735800d003e08b438d88a9164a216c5518ec8801b42042648015002e004c020800d0076130c110403ba102132400b8015002600ec66389408077132400a80170026010401d82230476331c801423b88fe0f5a111cd4f06c6005c00a801305f2216c85882cf038e1f7c43688af044508b600a8017002608b46a7885b0c0e2152116c01312ee005400b80410bfe17e2114c6130379088e38d86030379088600a80170026010401d9003128211fc31383dc843f) (ReplayFast.packedGroup 6 0x132426d84d50aa2114c29f401586de2c5a009c23700f200544538b6b01de00e40d1800b03420c04009853901e6160462f814f0aa211fc3a884ed03ce14742d88189079e14fc1208aef057a15a20f3c079002a22a459281e6857b12242ad80d9096908de00985390a2613c403c801511661dcc4548b25057a00e40d180130a72317c32882370aa211fc3a8851b060e2e5428e85b10b760f3c0c586b9047f0d2c13686f2846f01e400a88a9164a00e40d1800b034214840f3cb950a35032612c8ecb019200320a7c0390346002c0d085211156152c01c81a30016068429080ef00262dd42c08c5f0d960b5c0cb88ab0e3a151c45888b30ad21dd43b980730b4a3aa46ee40ef8072068c00581a100f20c2c2938729117e2d0400a4039860203cc03c8c39007222a445788a7164a21dc58480ef0bfe403c28681a107b6133c46b81e681df004c29c8c5f01de154423f803911661dcc4538b09115e21dc454830101e601e461c865107b60af4794814f0a1a079c191802f15aa0d2433f877c829f01e479482bd002614e462f80ef0aa211fc01c88b30ee622bc43b88a9164a0c040798c390ca20c2c394851d0a4e053c27681a1069609b4378867f1972179c2a183790a2a34041ea40ef81e600e44538b09090622a459283010b02021405790a90ad102be1918c8880ef0c2c295820a807301e400ac2bd0059004e03c83ad227a02bc009885f034d004e89e801303462dd45a0801500e201dc19182290a350056079913d0026068c4538b0909060eb403c80af060230e4457887709d6428c4548b25002a12a42c08569009a0c2c39485270a5615941e840158026068c00a83ad00f244f4057830101e630e45ba85810a7e03dc2688383007222a445788a700ba0e1c417887716122dac4b583d9095e3e7c5e784a312da15dc54a80b110661d741f783650f21004e00a83ad00f244f4057830101e630e42c08c5f0016068407785510ea2004c29f80f709a20e0c45788a700ba20bc43b8b6b12d62c7457984af12da2e5c11f867f092a02c42ad874d0ad200fc188830b03260b5c6c1401398be03bc2a88751075a01e489e80af060203cc61c85810ae208dc16b8c11115e21dc78b874700261044188867f001a3a5c2f385e902c20e042b481df034d08de07785510ae2317c3a88513046e13a476384c081df002c0d0913d09ae03ba00ac3ad00f244f4057830101e630e42c08477064a13247c988a9115e22c45928877168e1dd419481a30016068427084e50aa2144c29080150eda151c16b81970e52150c2a5830b076615a4257c5eb04a6179a255c32321dd120e34e851088ef0eb403c913d015e0c040798c3916ea317c365853f01ee13441c184890916123445488af114e2d040d08b25105e21dc584800b12d6428c58e85eb0346094c7ca84eb094619b425c8d2f095a1e3c834830b0ef61ca402282d7095d0c9662f83250652068c00581a10a421544229cb170ae21d441b7cec7097d0ca689e83ad00f202bc0d3885f11661dcc4538ab1161222bc43b82c10e020c040798c390b02421c2758ba50662136474b8e7b21d50c960d3913d075a01e405782c104160c1c28d427f9ce61ca211bc51309ca12fa0b2c5450a4222a445388b1164a2dac3ba8729046e059212cc58306dd059640d8301099a122425a845301f23e2c41d850502ca02c43bf82df1ec508fe2a180f3001615c40d08c0f0a7d079e03c8c3901e60c048518b750b0215a42a68d6914a9047e2938c8e81e701e42b540cd860212242688db880f344f40d38c5f011e154403c81a30d6205cc2c5831318be023c2a8807903461ac40b9858b034e0a341608301019a204c3fe8b4110be17fc07940cd8ca2317c2a887510016068406681730b160b041808b750b0242cc73d875f0f72047c2ff871b1152229c5928ab11fee1c8c5e5834701a235fc06d8b170a7d05ce3a88c43079e1d1a08fcc5f0ea2194437786ed04da11dc67383a90b1503361608e970616149c42f87290bfe231437787730ed501e60478551034e0b041808c5f0ca2421c03c8e97090a217c08f85ff0a7211fc0b9853f019a19fc378826d1c4a204c40787fd16122db42558ba70a350336185830115aa3aac469814f102901e6843808f0aa2069c1608c5f0ca201e446688d316821dcc42f85ff023e14e406681e701e214fc0b9c1730ade307a0f3c07b011e2dd40d382c12166160473d875f0f720664194411f834e0b0436683da819b317c0668161064a2dd484381a7058201e446987732166160473d875f0f7223345a0885f0bfe1ff404785510ca211fc378826d09860d246738d7f0b16118c0e78f25001a09fc08f40cd96ea421c0d382c100f2234c3b990b30b0239ec3af87e70f7223345a0885f0bfe1214047855118be1b2c3288569085e033429c81730a7e13540cc8f570a3505ce23f8399183e15cc192800d0de209642fb40cd89ba1b340cc827d069101e684383010b022ce403c807100e615a203cd087034e2db41808b390582160403c8569005e05cc241851a80f3421c56a81a706022dd403c8253023a146a047c1a705820c042c0823f090a229c5848ab1019a023c0f381a3210e2dbc61b8b6d1d2e2b5459c853f0a8615a41208253001a118c1d08c1a86530d2413783da83cf002c0d0823f01df148401e851a819b069c11f8485114e)) (q (ReplayFast.packedGroup 6 0xcfc3b3879f0f0e1f8414e8c7f000a1f1419986210e3a22cc3b988af0ede1d7c3e485c71e1609ec685834b062a041468c41af964a05740418a710cc2296207fc33f164a0bf404187290a4e03fc20c833f100e0bf414383bf07a220ea0aecb25010600e40ae8b250106194435583d482bb0f8c59282fd0e52020c20c86cb067e201c3f8828706020b2c5cc883b1a220a74642815d1c1206bc3c18e4b0b9618d417082e7062602a44958760877f173432f83be87c70ecc3a883e3002b15c4270801487c70ecc2c7800b07c62c9417e87290106106419f88070fe20a1c1658b991a22321411a878d0f06122449983d087c728fc2448a2e87b716f451343d5900e27cc1898b2321190ece1d9800b164a0bf44aa8728877f201c6998635077d0f4627d8d3f03562bd21d9c00b067e201c3f88b2505fa0a1c1d98a3f11f628d41c88c9101061ca41d88bb508321d7c3c387830fce1f843ce82cb17320a742ea80050e362cf47af43bf99fa0b9a1d9c00b0fe22c9417e8729160233a41c889b6845b0c043f882fd050e0b2c5cc8e0904590e3611a8f4706650e1e3c387670fc21e7c002437b964a2e5440383191f5605245508419050e3b1441d858f09f614b219fc9830fe20144026807300ea013c03890e907222562199c5d318b10cae16682fd1b42247c5d0893b1aed0ca6293820a861b0f1439242bf85ee082a15bc90100190ace6a689c48403187c100429394ba29d453d8a7913be3f8c24e42818b860a4c3de414d8b7e1e1c3c187e10ec20d4470c863f0d0a080a09dc14d02a2043a086c19705a6043206cc0d901aa2a5a046c091011a04ec885418d864606347ab424b94ca29cc3408a6c844342ec532417d8d0638620aec30d1b8e228a06dc62505b21c7a06bc4cf0f1638ac1954005818a001486540d38aae156c3c740c78d1a157465c409f96523e4a009c01313b9024e3a3874906660962009c9ab13b6004c4ea860f138e076418089910bf6257447389271f7a22a445788a71166225c43b8b0915621dcc04989cf0016277c22b83871a2e0a042418e971cfe0acc06b82f913a5024e4538b6b1562276c0ec830112ba239c04989cd09aa036c2448709057a0882049c8a71612276c049854302fa2db44ef409393b622bc43b88a71562024c06b80d301a2183c0ec8301013e0ab437f85eb06f2131a04fc9db0602257447389270622107c18d874f0cfe17b46388fa506f205744eb84c51396139c05140938c1e076418082b305620c4420f86ff02fa31cc5f7401393b60c044c889c70bf626ac4ae88e7124e027c06389dd065222a445388b3164a206c58487730126273400989df08ae381479d8b6d1d36133c59c8e971cfe150c4e88b1501a20abc1598701052207543c28a950f6a1d7c3ae812b0a4a0f8c2844013938e26ac2fd899113b6027c06389dd0652024c4e688b30ee60c0400989c91dba0adc5e540139322276c04f89dd138e26ac2fd80c70652024c4e6817d115e225c12580d10025092e12589d708520cea125d10b1356092c55e800d0742131a125c67f0d620e32009c9db13ba024c4e6817d221622cc3b988af112e22a443d8b250602257447389270496275c00982af05663a5c73f86ff039e075415f800d02c2161c55e83e716fe391215fc6c51949092e88586bb06762af4188800d0566073c1df417d8a8615c44e8808f8a4222aa009c9d7062227744ed8013011e19fc358837b13b1023e4ed89dd0e9e15c44e8808f18e9004e19f80130e4d024e4538b6b115e225c18084d501b6122438482bf02fa0af46c4809306f2150c4e889df04960c443a5833b0e9e1d444eb867f071b276413d837b8c424102125d07b01b622cc3b988a910f6257447389271c1e0acc74b8e7f0dfe073c0ea8ec300fe2a544eb87e10ebe0f9c125865d0c7d042e1e790d90019031e4ed880311660ca44d5409f93b6271c2fd89ab139e031c04f880311660ca204fc9c71322036c4ed84d50016277c1c3867f08ae0c044ae88e7124e2aec70282b30dfe1c0414881cf04a60ca445488a7116621a45848b6b0ac21dcc5fa84b7152a1e2c1bc875d0bee0d3c1bd85ff1396027c4ec89d304f61764712817a818f276c4d589c70bf6273c00589df070e19fc22b83011322257449389cd08520ca445388b111662ac45a387750ee60e3408589d118f23cf44ec8d6b018e272a085cb4901a237e415782ef16c5031e02181971b8a04340878347021609bc06980d702a21e14063438d9356276c4e7800b13be0ca4459877311621dd45a388a7161222bc3b78429139a271c2fd83870cfe115c2f1899112ba249c264838d0c620ecc4e580430c4a3d3c1e883d5032e3714086810b04de035c5c943d5939a13844e843d1939e002c4ef830112ba239c493827b1e7a1a343478e25098615943c5877f1ec2101c85243b39ad6139c4ec8f3d13a10e3626489cd0cfe276c4e7800b13be178c18089c70bf626ac4ae88e7124e275c6b686990d2e35ac4e580430c4a304445788a7116222cc3b7882f16122d1c3b987391e9e422c71587950aca20b40cb838d021e0d1c2328f34870f1cc422b8ad5119a2d04194cea113a50c96539910514d908de34590ce83cf198474041898e921d1c19983ce829f1c5c73740f38dba278a077c1d907e901e6398842b209100e689e8013846e00e40d18c5f0026) (q (ReplayFast.packedGroup 6 0xe1a2c0cf8d0aff277422c8a3114f6293c68287388aef3ca4186457394ee2ed452c456b82ba3cdc3de4569949a28bc7c38545001628fa2b2c50b0a0e0f8c291822a8aa3229c5b588af10ee125425b454d862a0b3229fca39172e284229cc305218514b64e68489139d0f6e1ed8a28812b0bc40fb4083856607da01ac035012901360268082871b01341c6451b809a392a0a6c04d006a0532269c035009a134a069c035009a034a289c04d1edd036601a804d01b113ae01a804d1755104e01a804d0825035e01a804d01ad08de01a804d046d108e01a804d0845125e0268035092d12c60268035096112b60268035095910b602680350859047601a804d02390f7601a804d07b90166026805882f701340bd4367809a00d41b34299809a0a6217cc035009a0be2134c04d006a09a226ec04d006a3982114c04d006a08a201dc035009a00ea0abc035009a055a091c04d006a048a141c035009a0a0a084c035009a042226dc04d1b85017e01a804d00bd131e0268f6c807f013401f4205806a0812262c04d1a75130e026803517b512e601a804d1b490dce01a804d06e511de02680350ac9119602680352155114e026803520d110ae02680351e610b96026803505c910a60268035156d107e01a8e10880f00d40268e2a87ef013401a88bc87eb00d40268ef487df013401a8f1487cf00d40268cee87c700d469f43d5809a00d463141bf809a00d40df43d1809a38021dfc0351acd0e1e026878c86f700d402687a4867f00d40268af6866700d43b1432d806a1d72195c035009a345218ac0350ec10bc601a875885cf00d40268a94859b00d4026878e8567013401a878a855700d40268794854300d4026878480ff00d4026807e84af01343b3422d809a1e1a02dc04d00b508ae0268782843301343af41f7809a1dfa0e6c04d1a5d06be33f873a833726c469a89b882ff2a0c15f417394c628244e08c4913e505763268a08825f15bc2b9800c8217187c5e4403592960c0449582c1021600d4493410b9296248c40188b31d4224ea04dc4890e110266458871c812b0a3c83740758c4e066a039c219042204e409783f700dd00ce76c87248047013401180330f010136026895880e31d440b98c430d6e042a028c08700dd013e1808687161a2a32026c98300e201cc0278075009a014404d8d370c1e02540ae871a812b260c0ae88af0ede01c4039804f00ea0134028809b1a6e260c3078099012a07f40ec89608137013c03a805100e60134038809b21d625744c1898712ea0b3c0e3861b05562d5c6af416d8c361c7a04dc987013201d4039807100a2013404d804f02da25fc87486610c2e1b6c4c3895d02da25fc027805100e201cc03a804d21d2185c3308ca1112905b60d7816d02fe348a0d7c04f00a201c40398075009a05b487486a912ba261c0d781cf039a1f4419f896505e22b5c3248c97026e0ce20e6c1c70132025416381f6835f05b469141138c921bbc0898257014105b64ae804f00a201c40398075009a43a44c185ff059e37643b788af1b3d05761618960819f29ec7ba80ce81ff0b4407840b5800a0b3c056c8a90e35020e04185270a4a1e1a041c7290e4a0c2c3358786800b057407f8a7906021fc417e828705660a7405689c51a820e444a98027000a0cfc59280830e5210640a980b51c9505261b184a681ff2c9404182fd0e5210640568235004e001419f8807063242347d581490f0e1d9c441885701fe05b41bd40ff846a174c31a866e816b02b40138b2501060bf43948419046a0cfc0ae80ff039a000a056c7f1050e0bf41508b250e52054c0128c2f02da02d4056822b035e0312115cb2505fa1ca4041841902ba0cfc40382870f321e7c3d78767076208ac6c58a5d05ce0cb427d812c82db05747e240b58fe20a1c17e82a1164a1ca40a9808308320094617833f107602d416880c1129629647088e62816b0a1c5928083007218c43f882fd054230bc05a901714b102d659282fd0e52054c0418419004a0cfc403828707620e1a002c33f100e1fc459282fd050e020c3948c7f1b96106405a852702da30bc15080250ece1e1c3cf87e1000a06be16882cd138105b60ae8fc5016a201c59282fd02ba1b2c63f8dcb0e52020c20c833f0a4e009c3c387e1065613ec3e28661050e20ec19987ab14b902d659282fd02ba1ca404184191b960cfc3f88fc502da06bc01380b5059e000c64281cd8b1e1e3205ac16d035e2c940ae80830cc20bf43948fc51b9631fc40380b482db0b6c0ae86cb1f8a3eca05ac0b502922bd419581ab120a1f7205ac027164a020c33082fd0e5210646e58c7f067e201c14387670f0e0e343da87c50fc220ec0e6832b016a06ac0b641af85fa1fc45418c2e82bb1fc41438b25076605740d78a831a220bf43948c85067e020c20c8ae9046a016c44287830602163c3c68315128e03fc116866e862b2c9417e87290fe20ecc0d78a83190a0cfc1438d110106106457482350b1e1e343c387e10f8a1d9c3cf829d0602201c63f8005065613ec18a883b020e0ccc7458dd686570bf414382e315ea09340da4315964a020c3f883b3035e2a0c574823505fa1ca46428807050e344420c833f0ece1e7c3c387e1053a31fc002858f0f1a1f1418084fb10760ccc19582fd0fe22c940d78a8301062ba411a8729190a201c1438d110832) (ReplayFast.packedGroup 6 0x284423f807501cd063e51e82db031e03240c58a3f05961c7438d84c9034e28d43a885b908fe28440d9c6251369069e2cb8040831f28fc165818f0e360c044f38b9d10261fcc3fe8b99188e07c44da418f91661dcc5ce89e6819327f445480051481029e3f2827c808327f40c78a3f13fa0b2c18084a9014e1c74468871b09ae266c50880410fde2c246608a4301921ae46b580e79472180c51b40a7947e27f417a82cb050e1b2c18088a9114e22cc3f88ab10ee62e6414e8d0913ce0c4c6238bcb077a0d146ca81ef0022029c073827d0fd61e9a0c7ca3f05ea279c18982c10602288c24388a9114e22cc3f88ab10ee62e64623834503de26d20c4ca3f146e03f450885c10bba0d3c511848b0602132427684f1146a266c168871f114e2dac1c7413b8b920c52074ca3f05aa26d206dc8a716d622bc44b83011ae610d46278af081ab019c4e6408f8d521bc200fc01f09e213b427189f513d227cc00589e70412023c4c9401f8016279c00f89ef0e6213244f9830111d6278c074858f09de13844c989e507e204ec36580d5031221e44028b6b057a27d40c787bd01b6094c1248255049e27ac0d380710c3218fc4f083e907ca0b9427e82df0e5a22fc3e982d91359036e1808b6b1ae62b9403f888d0d4a18341c180db0bd5063e2df89ea81b70c043de81b3021e036c57d828281ab03a427784c901aa0626453899313c627cc06d89ac82db31944f940d5827627cc00f89ef13c603a427089e515ca05b44f684ef13260b5c06a416d8c1a2fea06ac9f50ea213244f986b1165601c406a8747030e0cdc45d85a9222904ee00580e909c22794277899313c6007c4f789e7099227cc18089f10c3e40dc7c988a716d60af44f989f50c3e13247c988a9164a31fc45788970016279c4b385270a4a23ac09d80d50b560b5c0d8874f1d0a442c19a8219001a10bc25c82e70d0a410209dc65513e6187c475867f0daa410423084b881d327a426489f50016279c29089f3007a271a06cc9e313e616bc4d6401f803e26b2021c5bd16b612bc087401f93d6007c4f889f30c36002c4f384c911d627d44be86611f26148445488af114e27a43b7882f16d613bc27684e113260b144f189e507e2010c5dd80d913da1aec1d3893881b321dc180838315de25b412283d901b103560c481b0803f27cc00589e7099223ac00f84a909ca138c2708993058a278c4f4804301b622a44588b25168e1dd44fa852118ea1ca40c7866d0cd604ec10c87a301d1007e00589e7099227cc18089e507e2007c1d684f109da264c16289e9041205b44538b6b00ca0e3c06a88a910362c944f489f311d627d42908c750a0619ac1ab8164803f002c1f889e50d5627cc30d89e70992007c4c984ef13d208240dc88a716d61c146ef83791d86097c327864913ea0f84328836083733e4c4f9401f93c6279436589f30c36002c4f384c9060203ec06d84f5115e229c2c78751105e21dc5b582bd003e150c2ab8c1713da16f41c184af0505007e3a8800b07e227944f983011bbe12cc47c8071182e0de40c3801f0371182e05f84a6898f2e545af83070866242415187010df60a24282850317fe051c21e84c6884732f410683e9084510462088c43001a096486c45d783be0c6c156411591661dcc4538ab1063a04541a345998da208dc0b3c34502ce0d2a231c2d50c1e076438d8ab308c51656185904a85d7199c175459183320d2a16cc2d91a890d9e160828511521fc414e88b30ee6229c55883bd10c232a411580a71b350cfe160831f067e2db42ca8591068e2cf438e433f919a234c5a087730e3a16641a3426f94c63ca43058a5314ca10641638d9f11661dcc4538b6b11521fc44348301038e147448383070cda0a6c45182a30e020a2414585dd017e054c1b183670456129c3ce8315099203141b2834f142e175c2718a47145232a446c84b304de0cfa305ca530c1618543f888a91a4e298a30ac1c7058e228c7c78a628c170c1c532453180b6216429846098d860962300c54501f1175e2768a53038e0b442eb871a893322c43ba88a7161212621b6c6031cf60db40a044c7972a22e440b8739064606f418384c7059a1ec41f185050be2438c145812a8bfb0c7c08e45fb8e1a133c6ad82b2855f029c15742b58c923c0437941ed850a0c7c15a8b1a83d707ac0f68c6c8bf31e8c2a3854b05ce039c6fa45f79daa31d22f8c0a9028e04aa096c12d0f620b9a263c4cf037a0b9a240c4c70331075634781d50901179e42e82b3215d131e15087ba84bf097c75a43999152229c1ae8ab1098d099e60f83990afa099a2ebc8a910d22c943f885d08bab24d42ea84cd0bae339449a85d5099a20d452282cf0bce071c16785ef860e0a6a2f3c7f11152367a2e9c2cf0ba5175e14289e88bab24d451889e51366289c30d81c7060e3142174c22d0fd904d65188a27145a04d400b82e88ba7186c0e3829f0fe202b22e8c3070546228c05f85dd06c61b7a211c681197a43e46a586d708462242169c6270d6201d47a4421f8d1a0b9a08ec7110239043e16687cb03c104366b58c1f15da189c359821e81d3065c169810d01d2043a2e6c81f05cd172e41582cc88e311c44d345b781221adc1e945b590660b9a2d7c2d5118d166e0c884b881bf037c178458d94621384527458b934213545144587933e1354513458582aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3de407980ad091228c44fd852d0e36001445440f38c22178c37f83db0b7a240c50a84d101ee229c1cc8b6b15dd02b67bc814f020627e407980ac829f3de415c8e28820713441c181a6820300ac07d89eb13e606c41f88a8513c2278c4f285bd0c221c7c6c18383019a22cc19a823b179a05a414a87730aae004401f402b98ce053c1ac8f79034a00ac4f589f311d606c44f0899313c605b42de86111b060e0c45788a7066a033411d816902022f3441788770502155c14a804317760732015c1030056086c52c41a593ca040c513414f86b21c042448a2f146227ec30882c50e3e0bdc454820b100e13ec171402b86b23de40818a59120600ac5008a270e3e155c146839882070d642de81a5114e040c0ae8a2f029e26920d2c5e31ef22ac45b587bd0ad6069415c828d055225b44fc43359ef222a4453883b01e62dac5cb82b8863b1aac3a885750e8d0c6e4538ab111523de45b18cf31aa90c4e005803d145e12242b48a7719d2140a176c03904110b9653b8a6b14b23e6483342df987200b4454887b0c7626f452a8f8f13ad014632480510c8d058e47c816306750b66155888e85af29dc1808a310baa3e342598bdd17890b4e146870317950b0e005803c857b06542cd42af8aca147c28342839026233471283491672133c240427f96aa1012127c5490422341a124c65107c20f2a121c21712020ce41fd421d86a2102c1bb4211964a31d2104cc750e4e0c1c4e841ef83220c8c1a3409587d20f9404a41b98596387a0d0c7d91062080c1f5863c82df1a1442640e9838e3e3c2e9829b02a205ea064c59d084241dc0fb403d939e29041838a3f007a032451a80e9067e279a074ca3f139e290418382cb01d104e61e8828b0371045620b84c4816702cc1bd40e781560aba051c62103fd00f601e89ce80830e8c1b5403d948228fc0648a350596290c18381a101ce135c01e88bb0a5614a408a8a3f019228d416580e709ae1c744538b6b115e21dc45487f1060e22ec01e85290a5628ec02089fd0146428409c40a3947628fc07380c9146a0b2c26b871d007a14a4295830711f6279c1b38311014504e651f860d0bc6032451a84d7075a0b2c18088fb0a860964511853f1b660e0c37e8701091a17ac14d8021046a025208aca3f019228d416584d70e3a22a43f88651168228ec183804113fa290c18088fb14721aec099890113ce0f841428bc106ce045411a8311063608b410c80a30e920b9c446854304b21d5c22f8a230d960dfc34f844481cf28ec51f804113fa0b2c50880e711522c945508651146e127451e86ab02de28e431382ff120211542f98335072604e20b7c0c9146a28ec50880e711522c9464888fb172a14a451b83b1045620843f8886903de05bc4da418985160c520b7ca37142228fc16581c70fbe17441b584e30311039e51f80c9146a121c0b78a230bfe2d4c07341a18c6228fc51b81a1207226d209ccc6d05de0bb409c821712dd078e2f485ed0b8e0e220d9c4691b55067e32f8233117505be0b78a3e8317229c55888af10ee0c040ec8dcd05860df4178829101ba0ac2064c0c91486273c02089fd03c601c451e40c98192279a096c27b1a8e071c60084bc8193290418f8a3f0582032450888fb031628fc0d98b0e81d307bc10540c9947e23ec0648a3913ce0b040f18a3d148203a4521819f025a062e5a08229139d04b60748a43147e07bc58740e981d2290423f84ed147e1d4472b851d025a1aac01c8a370c060c32096c0e90ea216e40c5851d0e9a0c44096827e83c7078c4f340c993ce28dc10480c91479082651b81f1147e26d44f382c11482367c5a088fb1486134c4e741f188fe1d4416940e9947e28dc0748ea1136903a62a180e91486229c5848b6d13cd03a60748a23147e279c16081f11422134410481b30e3d082651f80e9144607c450884d1139e279c160858f11f622a459287f114822f0474a803d1542054c20c8235070d07c64f38a3f058207c43a883cf060211fc03a89b51472076410488a71562311c03889fc841328fc1e781f10ea211fc03a8a39136a183c0b7401b91661dcc4538ab11152201c189801a8193032452041f193ce28f40f1ca41019228da074c1ef01d1006e14682f7188e339c17081cf003503a607485711486150c0cf81e283df28dc51f861b1369078e51f830118190476183811d050a10220dcc48d107501ce14284d880a3085c1088073001a0fcc10e8050834f154438f418f8cd608620b7c85f13cd058e1e78756819328fc309885f019204b618389ce8213198464686a709ba2224447831d04321f3c15682eb1d66078a064c8a9164a1984393404180820c4c4f34041819222cc3b980411a1626d2064c041147e0b2c6eb89b480830b6c0648a3f0602010452182db07da058c5e182f50596330459c812d068e1c740848771146d04b617a8287102620443f98807053a0b84687824f02de02a40a3812c821328fc180804114860b6c1f68163167233045e18a3d05ea0b2c01781a7021220441a284b104921edc3f284eb04fa135402a819882130bd414387f1100e0a741708d0f020e093c084416385ea0a1c16588cd1196234c3f98b41100e1dcc5cc829d0e360b846878347077a0d140fa814b0486058c0548b3e808328f416d8a3f0596063c2a18041146a1d442b883cf1446032438e871b09a2) (ReplayFast.packedGroup 6 0xf540df81711cf61312036cf7f148e298c4838a6514a628a429085d5091215144dd8f2905aa3a84186809f1152229c336866b0616206c5b581f702ca14146ba841e803701b40448ecf0d5602243a7854300da021c015800b007a1b2c00d403194ee282c52d80311385006e1208f371ff203646748521150600b44ff801b13d103660708f2902fe2a0c016857701b223bc4ff8a01140626bc4f088b10cda07643ba8bcd064e110420940e1941227048298f4081b33ca40bf8a83005a15dc81688ef13fe280450189af13c2082c458866d0cd60eb40ec830b0eea08645e6832708820dca044c06d00d23ed2036c0870d5609643a7808901b200340c1806d211e18b2036c6ab011201a400580e11b3201b420d83d281c31aac034864681b3021c03486ab072a113c224862d0c961bc411c85b681131aac12c874f01b202241ba80690d56191c3fc80e081131aac12c874f01120cda070c4470b6d0366043862d04b2138c25f408780d21aac0438ec11202036455e8f4501c1036603486ab010e3b04480813301b237b4070c1e91d850366034808712021aac76082ff0c4e332c12e839306ea11ea043c0690d56192412f808681971fc45bd80bd964a002c01e904d160227fc1d989d08137002c53b8a0919d20c4c12d87d4810f00ac0058eaf1a4617fc0438a7714b2282467489c10faa22fc3f98792810f002c01e80871a4e22a459287f1209a413c580895513fe26dc1c889d0810f282c5278a5b143e270c11188a90fe224444ee40698056002c33a8069010e09fc37183391a46359456b408780d21944015800b007a026c53b8a09010e1a5445f409b801600f47fc8087013322fc5a0815b0059021e7408c7513fd01a6328802b0d56002c01e80e100d22af420886e30dce026407b8087013613242c18ecb097e13044ce8e9907362b6c076409b8d562af41ba800d042e07ac135409980d2104437186ab192e2af407081430ca200ac00586cb149e296c4fa809901ee299204cc91709520b6c005803d13ba023616086030e3622a44348f1f0b7a176c4598773114e2ac440d8301050a3e3c0e081c910760d742eb849107c60cb43d987e9045609f428f8d5d08162e8c2fc812b0a0d01a6070802b0baa0c0464b81430ca2002c01e8069010e245c5278a5b1462116c4fa8a650ed2122416085bd0c062f142a8814100ba229c45888b3070a06b41488b6b0eea1dcc178806507460a9c1b681f6810f18dc4548b25041101a6070802b0ca21aac005803d011a038c2f98379010e0dd43a785430baa0c0404c809b190228c451289e5042201a204dc84910322c944588725208a1c7204cc5d50602076c24484b31032056c04c40878d56002c015808d01c60ce456d85f306f203842ea8c970ca200f417f839d010e03bc06c81db0a42032c4f480bd0582034404d40ef949e28c450f8705103222c41118a5a81b3175439288bf1682121406c40e38d561b8c3a383a90e92061c2288adb0679038616d8c9702861944015800b007a18c43658a4d14ee296463a8ce9117e22e446188c50fe6212c40b87750ee603cc07786f90b7a17045318101145e15a4189850501c2189c50e8a871aea34941bb40e1801600f43558a77005633a42b480e101c5040652c86cb0d5600ac64b8a4d14ee002c674803d0ca231d445f87f3118a1dcc07980ef0b7a298c55e84110dc603de1218b77001903ce0a1800b007a27cc24784910e02244c7cc89db02b610e45e08205038207240cb83e3089903be0778f790d56002c55e84110dc63cdc5bb82431e45038e4ed8569145e29dc526800b007a17cc1bc84cb01c62872077ca770ca200ac0058ce91dd63b5c4f940e3821a0bfc3138ccb011a0dd4791839308f5038656d82491d8102b6335816480bf12bc351402b8d5600ac3a88748805701c4005803d00561aac3a8841d1f5a02b45148489140627b41468a6314a6299448383111ef20bdc16080e1079e00340b0817901c6121445d88a9114e3a5c336866b15622dac41d85c10b86017a071ca630b162a0483040e18d561d4407085430e8d038601586ab0ea23eb40568a6313da0b045018a6505ee0984005803d00561aac3a8841d145212245318a651f6a193c32883e111760f2c2c590610a3a0382056c00b182e061c1e78b5104c23b0c1fd835f075500ae3558751083a3de4005803d0bc60c741ba802b145e296424485bd02e500ae355875106220c741ba802b08fe02b42ff86030dda1bd452d8a0113d6194413682c1042502b6355875106220c741ba841d1ef2002c01e80ad11de282c4fd89e11402122416085bd10be3a5c45488af114e2c9441d8877051e0a4407187251c0619ac0fb82f1070a26bc24a846281c70c4418e8375015a1aac3a8841d13f6038c01540ad8d561d44188831d06ea107405689e505722ad44d940ad8d561d44188831d06ea00ac20e800b007a122405680e38a3a0384633800b007a1224188831b0bc600b2070c47f0ea213cc2dd85b1033a0f3c64b8f52815b3de405682c1057e296c2de80ef138502b60bf89f480571074318800b007a00ac07d8f790b1e056c08080ad122605745178a1d141229dc52c84890c0a0bdc2de83c705a620ec3de87bf03be077407180e11022219c4048e5505c20b8c09280f30f6e07dc0cc8227068503ce3ec82f1036a03f2056c1010c22)) (q (ReplayFast.packedGroup 6 0x6540c8808280a7032c4d3400980a602dc4e8800913b207c400489d913b6272c4d58625016e274403889c90016276c69388a9164a277401c8e808013274c4ed80b70c260324004815b151622a44578869164a225c3b789ab217e309c21b80cd038a01ec4738bf313b901ee21b89ab076a0ee42258dc901a500260ad89db0c263e4c457889711522c9406480dd0012273485f867f016e2744365805301b606344ee4009819201ec04e800881bb276c3098f9311522c9405b89d100a61aec4ee81e71392037406d89cd001201ea06dc57102fe036a06ec9db0c263e4c4548b2500a602dc4e889dd03ce272435d80c9039e027476189cd0ae20e8406dcabd22160032064c66113b9027603d80c9058612244ed86131f2622bc44b88a9164a21a462e80db184e3acc12980d313ae112c04e840f13ba0b0c4eb887b164a276c4738c0903ce149c0a68291138d034e02985e311ce0b0c39886310d4e2774026888c819b276c45788970c26309c13d876f11522c9443480b711ce17840ff83b701ea2772064c9db1d0a277203dc2c30912276c3098f93114e2dac45788970d960c04473807b13ae43044ab8eb1013a036c0b781ad0192072c0cf89dc819312243e087c30566034c25a8d7901bd01ee161848913b6184c7c988a716d622bc44b88a910362c9405b80530bc60c0447387310c6227746048e850cc20134292852701b6223402d8219107201ec35382e71ae2156c5f984b51b6605ac6c8407b914e2ac44578897115221a44ed8613060201ec1fb89c680130b0c24489db0c263e4c4538ab1115e1dbc44b88a910d202dc02985e30602239c398827b11c207e40fe80c90c6227740048c090cc21bfc29386d701b604244e340c9858602dc1ef80098912276c3098f93115e225c4548b2510d2239c4ee8c090cc20bac29380db184e17641db8008816f276c2c78a83016e2764161808913ba30244e940b780a6276c2c78a830d6202dc4548b2500160b0c17689dc816f276c2c7871d09ae24d46b589ca813711ac26b847d033a10840c8809a80831a2c3448603046e0acc40f80411e3e199436780c881370acc0bd8bc680a7056c4e98053001627644ee866113b6275430190730602239c1618a8b18122f4c45488af0a4214942938869164a225c43b82450bb21c9c1e48309043207dc1738009016e026c0c589c6816f239c4ed89d513a6180c029800b13b22774330907317a60b0c60485210a4a149c54588a9164a22bc44b88690bb20c0443b83c90e4e0c2400480891d6606b45e680cd06f227342b88dfa801308ac41080f506d6002404d405393b627544e9860305862ecc02989dd034a00e418680710111014e4eb89db13aa274c30190730602239c4ec8e4721822a2c1938bd3115222bc45381a910d221ec44b82451562014c70c8ad9041a2f640e583e90f821f1c3ec82b305e207841018127062e124414880e701ba02da0d2c9d713b6275430189dd150641341e28bb4832f17140088c12812f11ac26b8dbd0daa1b641398097070206742a582cd0ef6069415e81971b6a0f0a0d2c5a51d4e148c25c409788d61b6413982311b7a135c1e083bb1b6a025c23e85a50a96151c2918022833b11ac2d18d2b057906368268fd6830f0c045bc4133833a04cc2d9405380aa014a0c1c711085900061448000822f045c52c40e380be038a028cec100a105fe2b78e5882f313dc2c4417389ee100a01ec519007905b628a803c82d3145c01e413f827e00f20b2c53b007904de09b803c827b04f401e415d8afa00f20a7c56d007905062b3803c826714dc01e412b8a6600f2081c3ff007904062bc803c81f3100401e405987f200f2029c05300b10006000829880d301a46564073857601ca07bc32f03a9033e7e780ce81e71c3428640ef8e1e1502076ce4d092d038e1a98dda81c3099c69040d985920632065c47314ed02f616584a4816306ec53b40ad8e22130a04fc70f0945026e01384da810f3eec517406d804e0e32034c98b14ed01962c38a5880bf444c53b4037999e29da01accd514f100ae62a8a58803702bc0de82b28017021c00d806900561aac005803d0c62017c1a6864707c201942ea806d03b6122401b85210a4e14944aa88ff148e180c2de8bc500ba22a443489b71a7a08ac01a89e8806f002c0ed85d51efe00f4365891714b62994301803680db1754005803d00da296c518845b14ca12247b58bc480db1754005803d013e01b45238a290a8a026a04fc5d5001600f467b8a27013712242818f690c6d01b62ea800b007a180c5e288a910d22be404f40658c8e0ff41f0801d013601441ba82ee80bf006c043806900561aac005803d0d9601b402f8a7714b227044ed8ce9087227ca02fcf7f001600f431885d51e52019445488b110d2206c065877515f20b6c76080a500be027c5278a5b1462116c7f080f90b7a122428185050bba065410e409f91522c941048729172a3f444e689d120e602b202fc5d500ca229c5b588af10ee22a4005803d0c62076c0448aef006e002c01e8489164a1cc431885210a4e14944aa80bd076223fc30185bd075e3b0411581f7014a0c54443805e8113277429089d080cb1c745e2901680bf0e1402f8492806f3e4c4538b6b15de12244598773115e21dc3b788a910d2293c52d89c30a46147c01b80650b7a0b541c2805d0162) (ReplayFast.packedGroup 6 0x39611281c911ea14f445180bf0292177a06bc301099e178c3d088870172418c70b89b30912156423a806701e23bdc5b681bd0d420c444d7844118da029625d80a501c903563f2885103ee3aec2938193028a137c24485590a0902e618084cf0171032e18089b718ea093c45f867f015b2d0438e8d6b0ba902ae3ad871a8153009c180803701621c6c37e86ff0b7e06fc4fa402780a202a401c80270096186c0cd85cf11c6385c4d98489015a26b2013c66b0cda0c0438d88a9114e2d044348b250fe2206c0028b09023e009c10c81f70f5e0c1c21484cf09a60c84173855d197210f44d681c717c20a6c2f887010a1502a60288301122e00dc4e18fe10e3600c445488a7116222cc16d88690fe2206c58487750ee6133c05480ab019602240ca806b0a9216842cf81bd09ae179a055c4591cf502a602b8417083210342ee81210dfa170c2e08e350a121ecc054831481130c0438d88a71612133c45987731152206c3f88869122e022406583051c122f8414d85dd0156051c0a587010512069c1a3850506a20c842ae854c81970c042678917098a07dc05cc4070a22035a044c9170a6201ae0a98155054501464e389df13a6239c4ee89ab0c36367c45488af114e2c9444b8b0900a21984604816b0e4e05548568c2716da164c289405193a626ac6cf88a715622c244548b2510d2186c4e389df11ce277418089d90112115c8568b6d1c0a2b5459c8e970a8619fc035830d0e4e3a0428e904d02d204dc0289077039a086406483d7019609040f4405187be325c028406b8cfe2ac458485e30ca200e432b866b03ee221c350824109b22d8c02c816500d502264ec89d31356367c4538b0911522c94434861b13be239c4ee85e30602035422b8013215a0224267817f16723a5c10780b91396090421582b30b7e39540fb416b9812198454588a9164a1c9c0aa88a71612184c18080c7002e149405181f70942133c15940a3951622bc3b78897115221a4309823304ee178436d80a3076e11b2065c9dd0e3622a459290ad1db6239c186852b03ee08644538b09060202bc43d886913ae112c0b580cb080e0c840d040898e36229c584830113a202bc458877511522c944ee80890a92062c58f8ea3041606f40d583411af507360aa85db20ee08cc1c3418788fe189c376400f801e078a0b8c69d1cd901763018f93115e20bc454830100ba0ebc14581708287050c08f830f192e0504105814d03bd05c602d81f710820bc4237836506fa0eea022c6031f2622bc43b88a716123ab407988a9164a0ec44178301070600fc245848d16b61c040b884ad0566114c0e681810eee0b4402241718ac6061c0b888b6840b122c246818c83030c3c10581530301063602d81f7104a0bc41b5818c807f180c7c988af10ee229c5848ead01e622a459283b116d61fc4180805d075e03bc142828b07a212b425b8043007e071c167884e840704dc64b814c840316f407984ac8267271c0ad84e708fe12a44ef83010b1e05040998457192e2b54275867f066201645b1418393e629e453b89131ce2060a03ac7510d62002c31384f308fe01d437a86ed079e08f45c585b083fb050454f41eb94b600e4550416b8aa61a5c65c4095891e1244196832b012a05ac15741e9816e01aa0f3ca8b114e2c24454887b060226dc4de8bd70d0605f44ab8653130a1524084826283bf14740b4406b80d605a409e800c83b727c44ec8a61050a33ca0eac41f03ed03365eb817d0a86033209dc35d027620ea0b5c54702d506fe18f88a9114e20ec2de81be8053154c2aa807f00f61fb40d8402780520094013812111cd072e43d886917620fac0be41c5944e3e5423a41bf96122ac426784d90855021e0438a26829f04f40a7816880f301e453a41b1869208bc1a341ad858e071c45488af075e1dbc0f281f880432a2c45487f110d20acc074810f1d6606b401041af829e00320d5c2d90d4106a618c82f5050e0a6c38387ef04da2c240d786f083130a240c4419d97222872092c2f5050e0c043f8880706ba20ec5cc829d1a1e0b842488501024a13ec0d588ab06661e7c21240978b7a0c0426b80970d1611ac0d4819d036106ee0ca850e836301ec2d285a30a4608640b541918382108a0c6c1c118d10106180871d114e2dac259838511661dcc4588775115221a4020818d03221b4a0d6c30502f506a63318bbc81f306542918600810303e40404007800e0d541f3417983820f8a048c09102f105360a6813d0799035622b80d4817702ec2f041a78e0214220d2c36f0981068e6c284a6833f068c5508a7a833b16f43448afe831b05d4746418b8a9232e20b9c285053d05be07380c482d7152c173408186e20e92035c10302d9007600e808115b601ac0b9415d842a12fa0a6c137025e020409f412f81f2191a093c0051e0902e627480b882171a3c10f4061992214ac03041018d7a0402037c54302d9016632387f900b201ba05cc12f017104261008b0502150406081864681eb1224266830108ea06f4077838b1ae6172a06fc8a7161222bc44b88a910f621a41d683010d061cdc5eb854302ea307c7c185bf0ca617640be8ad9086a224412685cc81bb04fc0b440db8e1e15645ff40d3850a27ca066c3e102d9032e39b8699019302bc59c82e6816f0574080800c813b276c4f9815b1d25020e1f1822a80f7))) (q (q (ReplayFast.packedGroup 6 0x11ac26b8555213d001e0018001003a01442c7812b000e012438d88a9164a1b2c1808129093a28040a780630ca22a82003c0490e3622a45928dcb10d21b2c7df8fd71126022c18785850a261054578844b0ded000e00e8a5b1516229c5848003149e26141808001115221a4459877311621dd4457882f112e1fc4365805f122e01444e18fe1000e287c317815909ae09c401a8a3100a613940ae837908ce0f0413d80bd015e01ec1a583050045014e50f89c300a6327c034403589ae261448b83010a9e2fb46d1847d005e0a84159885702f636bc2974007860200743658fef0002296c54588a910d221ec4538b09000e00d45188c1f15da02dc24d82651d9d00d61808003149e12a42a7857e800f296c3658a6d01c60c940be8bd7190e093421d909702ea16d2001c0010256163c00e8a5b151622a443488a70d96017c48b80510602270c7f08fef0f5a053c53680630ca202c46a388cf00061bf437f84c90b1a13bc27685d30ac2269c50f815101820da405181d48007270c52d80b11a8e1bfc1b1860b0ba5000600e80510002000c024871b11522c9408f8dcb093e1c6c4588775114e2c2445480470602240c52282190a4215240c5821102161b3c41e4003800200743658a5b00be293c545818b018e22a445788a7116241d4347889716122dac3ba8a6d1036293c2a489170d960c040018fef1a06001c04d8a1e800f293c2f183ad000e28c460f8aed030a024419e4007963e152424480070e090006000801d00a2127c00e86cb006a2e1c000804700a21c6c4548b251b96047c4538ab11612031c48189b903ee27ac7aa80f706620aca023c6670a4a0c32000c035143e296c00e86cb170e1c6c4538b09115e1dbc44b88a90fe221a45a080c70b1e01442f1830113863f8423880fb04f602f425084cf025a07e414182cd0cc60c7c3e5800103c900d600e80510602012438d80c71152229c4598b2516121dcc01a811f1b96127c3a980331fa2059c29284a121d100d600e80490e36229c58488af0ede22a43f880c7075a01442f18301122e296c4e18fe1094209ec26782cd03fe0acc173877b0f96011c09883bf01d21c0414281ac804b0a144fa401d80a2016453d8a5d003a29440128a21044622a44348b250fe2324453d8a5d0762186448d89c5038e38e407e822b031217ba012c3ad00b20074528891b14ba29d453d8051138a00d40e38d9f115221a459283b1192238e4115882100e6318200ec01d00b2297453a8a7b00a22714012903880c7040415b4059803a01442f180591206296c52b8063154222fc46287f30ee627ac18f811c80c7296c03180738eaa019a031ca5b007219444dc812b00c6021c0cd80b51401016600e8051060201640258a73121e01e44df871b038e0c1c81c88a9115e229c1058651007219b43358869164a1fc43b78b0916d6147403589010ba2228c14d8247070e08ac0f484c918d206242328d791459016600e8051011e1d5402c8067007604340cd80aa80cf194401c86a90c92191c08986271e0e40fc15a40598602007404780031416028403380b106a6016464b8165026e407c0f44067806e1c6c4598773114e2ac458488a90fe221a4180808f0006282c5278fe11386245c028865100ce287c07e805914da19644fa845902e601cc07380c90a720fba02cc6a9120201640b281e881430c0400e8581011f014404781fd028205fc270819b097e13041cf80a10062009405540a1825603740b4816d027a36fc5c784a70346044408c408f80a20c0404780250156186c4d98307135a22ec18f843f18390096095858f0ca200e4336866b010e41345b180630336082c7c08181004a0e1a031c6a90c92189c23f81870de2018c780408f8256014401b89c31fc228c4018808f016202ec37f835306c6174c04380bf192e129c09b815f0b5a05a2047c0370e36229c5848ab100a200c4454812b06021944043835313ea11641428b6d20562182043c6a9020204bc4808ec1035e0372033c62701c100ee2ea8534804f01ac1c34007800e03d200ec051004e296c52b8a5d137200ec7e88aa1117622fc5a0871b033600742ea820f0055007652d8aa1117e2d0438d85ff060222e458484cf118a1dcc40b884b0fe622ec2648b2514ae178c2c7847f06b6019c244855919ea01f400e852507960f941fa407d80aa070c13a882305460d2c14581991e1e0312033ca2703da396a00ec71b14b6240c244855900ce33d47f5801d0a4e131c28281f5028a0d2a00ec4750cfe0c042ac81bd16da12242678903043207dc87487a3017210bc2208a55003a029201dca5714b6240c2f183010ca200e4318803b0bfe066c70b8a2709121564043847f1fa2023c03e8419081a37c45ca408f811e26e411281c3014206a44808a0080fb1564244851b0cde047c293887f1172036c443807d07e9021e51385590912296c1808a450baa148438e849907ea229a01dca5b12061c6c5a084d313d5009e028802714f6271401a8ebf14f627146cf88a9164a0ec448d88691c72047c11587f1038e0c1c2e88b951c120a6c29085dd031229441b284ed1441009e0288301004e02a405585ff0096186c30c819b11c6032c2c7847f09da0d6c1838aa1117622fc45c88c510d61fcc4258b411612205c3b984cf01ae1edc3f280e51d76035402b819901fe041c043803b1cb5) (ReplayFast.packedGroup 6 0x5c42de80f3015e0acc3f282e710860b34459877311521fc4434805500ae0c140ca8ebb038e2b743ef829b0ce206241a78bce8033180c38d88a716120c04457887702e216f407980af05ce1e6c459877311521fc443480190606072479388f5119e0a2c6db8ea88033180c38d88a716120c04457887702e216f407980af05ce22a4434821920ee357425486030e36229c5848301115e21dc2de80f3156222a400c870113ea0c7c56a80b310c1008e365802b0c061c6c45487f1061e082c01181c700d500ae301871b11522c942de88690026229c58488af10ee2d0410083230451009e3358529061900562de830110760ebc1458a7b122e28c42ea82d701de0f42001c0010b1e000c16180090056180c00a871b115221a459287f115f200bc08f802d0762013455087cd0cd608ac0188027145a13842e88179003d00c61838603038e1f7c2e8829b09da06241b28a1a805f000400180090056180c00a871b115e1dbc53989c31fc209e40fc401f8602076c3308296802b000400180090b1e007c0018001001200ac3a882c3005e122400a8a30805f16f4301800906020074693402b94ca00ac532858f003f002c00f402d8b7a1c6c4548b25076221a4180866118120a5c709872720ee07040aa80830b09009e301871b115e21dc45485bd060212241d7883b050a06241c28bcd095e0782011c6030e36229c5848301115e21dc0b888a91c6e16f44348b25002622cc3b98023005e0c8c74b82e90361008e30185bd01e60c040b8820100fe0c2c3f68dff0415004e33687270466176a003c5bd0c06245c14481c1127a06e414d8ae30bba054408a40038026000c0008f290b1e00b445488a710d22c943f88b6b15f20ec40038a67138a16f40e38e391c260c1c5ca85d1053601ac26484e109da1c041c38a3314422bbc02e40078006004c000802d11522c941d88f2910d22be44538b09115e21dc3f880070b1e0c04011802b054a05c471b89bf038e2e5401280268057127c5304023800200b44548b2507623ca44348af911661dcc4538b09115e21dc0028301004600c401589af02860c1c25582008057138401540319c6e16f4079830102e21b2c59283b10b1e00c40e3802b099213bc64a8201006a03644cc40358b7a0114102803e80632c941d889b3013e2e5425682b3014e1652015c7f1164a21a40e385d0804726ec1378b948027001c00180011e523c0c47389df20e627544d58b0f115222bc45388691c6e21dc5848d3d1d5a008c4e684e10026009409581411eb605b2012cb0f114e2c242fd81f706160ca2009c9df161e22bc43b88a7161203cc75689ab115221a469e8ab1112e239c3188301138e115c009905d16da3a5c099855f05f1008e4ef8b0f115e21dc4538b0901e626ac45488691a7a239c04f84ad08ae3a5a003c0030002163c00f800680430f8c3f4401f807230e47948301005a3e3c45488e3024626f2003c03900023ca418089df13aa275c4d58a89161e0c9c65c82df1152229c0eb81d310d22c9443d8b091e3e23243938ad30e6e0b741ee4003800229942de8a7b1fc2270c4ee89171e52163c180802d016222a445788a7116621a43f8876f10ee2c243b987df02e203cc001800714e60884769804f15c22cbc65c834f02ea09a401040078c6229944e18fe10fbe105c2de80f3060205c432889dd0b1e1b2c0038a0b003e027c2678a31025605040a68168803f0aac4428671060609d475488f500fa04140ff4007922e001c6a084c48007299443487df082e16f453d80f3060205c448b8f75019e29b465c8ad51b8224a432981750272022423b400180060004011800b14ae0b0c52d801f148a14840248fd10415008e00082c30006296c00f8a450a4200e4449830d117e2d0438e85d50056135c50a820f009244d200fc00314b60004004801f1fa2002c52b8a5b009226e438d80b5115222cc5008b250ee61c9c68e8651062224040b1401f8006296c00080090072007c52b80490e3622a459281ea803f296c0388a01000a388c454871b033601d400f8064800700040048003093e000c54588a910d222bc3b780010d9600244e18fe10f5a29b435d803103f2073c76185f50c5e0e5c1ba8ecf02c5007e2b88c1e8007000c0008023003e012c0cd86b1004a02b445f40258586002c17640238002007c02581f10335007e001800100121c6c4548869164a1fc45508039001626fc0e385d11782007a00ec8a90033009441d4003800200247f08037000627d41828c50800f0bec3b84003806e0024539800b06a63f844e18d9f115221a42ee87f1114e29b4058865b0cb2245c161830104ae08ac3cf882113ea0a140b98d330f7a10941b583e303a207ea000c051003a000453d849f14b900060018001003a1b2c0288301009204a438d88a9115e229c4588b25112e2c243ba8dcb000e006401a89b9148a2804648898500a62854235827100b21c94294802321d10166328866700b1014e38d88a716120c0404080530e72340c188813f05dd0166874816100c5014e2a18c1f1f0500d6028801d093e000a00cc00700a2007400180490e3622a45928dcb115e225c43480010d963efc00c889301163244294822b00b6208441c803514aa037c4b140358e36229c584898511522c946488dcb11621dd4457876f10d20c040f381cb038e091c63090eb0047)) (q (ReplayFast.packedGroup 6 0x150c60f861d1439001e5b689f2800b298c30389c080071d540008a771f3229e452689db14b2244c001856918b628bc0028a63000e00264658b2500ce1c9a003ca2f14f229347388b58800b16f400288cd1196234c5f38b250ee61b9400381ef05ce0c8434e80111df500162de86cb010a02bc5b681bd0012006c1668ebf154207cc3f288bf118a07240e0827d17ce1dcc021834b070a0f4403d8189091a14a477540038eaa000453b8f99149a276c001800511963f14006400594b229dc59280050ae628240078a6a801b00045268755000612a453c89db14b229dc0068a09001e44f4626400f94ee385c00786511899003e35489010c8e3c1c15a400d815e29dc4898287000a2f0c18c8cc10ff620442218d9502ae27cc073837a8007000453b8f9914f2276c52c8a631f9e000c16d800d227a29ac6be82e5154207cc5488ad10b4e22fc45c81c117ce2c240b883dd18dd003653b8f9913b6244c00688cd1196234c3f987fd164a1dcc1d88edb1922095c3cf89f31ce20274654816e801b29dc62686cb14f229dc489866d0cd600242a18549040605a428e8b95117e23141778be70ee60c440b8818300510026335866d0ca202bc042873d0e6a006c03d82e70cfe07dc0038061118a11743b9823e800f0ec476d8c910431000e4ed8a771412000c32b86910e1a16f4143800505fa049c3fa8873119607cc0798bbf02e2389c0e0810e80071c342de89db14ee244c5048287000a0bf443988cb01e605c471382cd00fe0b9c3ce87e10006001c393811b03e622fc45c81b50f7e201457a81470849001e17e82870cda001c648852b1172438c2198805028e3d32001ca7713b6282417e89130006001c393811b03e622fc06081c910d603b2003c66d031d000e17e82870a56030c871400186020004001890314b6274c529800714ae29fc54688a9115e22cc59287f110ee1dcc6e580090586011c08f822b04ae08643dd800d0b1e3f445508599001e289c24484930312379414d813b00da3c6413d81670b21003e000800314a6296c0038a57151a22cc3b989d311522c946e5890314fe00241618047023e08645508fd10b3200344538ab10fe20c042708b170ae212fc06889eb1eaa0de41588bc101d60764036400d8006296c0038a57000200241618a53151a22a45928a450a4217da004c00314b6274c0008a53000e295c54688a9164a372c4598773114e2c2453f89030602297485c8009006612845508667004a0e1c3a985948013013c52d8a8d114e2c24733817511522c946e588af10ee225c4818301010a15ec64881b321d208ac6f182511056003a003c0010006001c00589d314b600e404c8aa0800f00040018a5313a6296c52e8007001a00247ca8c3914aa00e40f588c1117221f45848639038a31bc1f0812b00dd00360018a5b1fa2001c2c78a5d0002294c4e98903060212a40048f951872295401c81eb118222e4462887d16121dcc31c848318de12ac21d82cd08ee0fa427f81890f7900260018a5b14ba000452989d31206002445488cb161e27ac18f85fd0bca2b52004c63100061b2c4e98a5b12062c943f88b95154210644f581171782054c11a851a800f000c52d8fd1000229147948a5b14ba082c19f89ea800700040018007058600245328a470a423024530800b007215da004c00700120b0c00180010602180c2de80150e3622a445788a7116221a45928897105e21dc5b5877515f200345278a7308f2004c3ab8097143e005c09a85d501f21c142448545070a20ec020828b1a96063200bc2c309c60694304809314162d9c09240138c061c6c454886914e611e457c88af112e21ec40d85bd06023efc12580e314da09145e981090321003630180010006005438d88a910d22be4003800905860c040068013005a292a009c63100120b0c301871b11522c9408f85bd10d2004c00288a7156222bc43b8301004e005c115822d0fc2007c4f8870107c607040ee8c71055a06dc12a8206802b001c00586cb0b7a180c00482c300060004180871b115222bc45988690fe221dc3b98af9001a293c536801d131a1c0400a8305032a065c14d834b038e0704010827c802b0b0c18086030e3616f4005801d09121c04454886914da26344598773115e21dc43d881b0fe2229c365801513ea023432c822b07c607040ee8c710c661e2200ac60306020bd45cc8197038202541f1820d0cb208aa006cb25007231d40918a48800f000c0008301000e0a4c53f889f1e061c6c45488a7164a21ec5848ab1001a29945308027000a0ec464886611812005c4c290f10a3a033452f801503d200ea00ac2411a6e13e44f6400d8002001c53f80030e3622a44348af9114e2c2445788771e06227c14983010b7a03cc057800d2176116456a400d964a0ec464884ac800f000400389d51e522994183820b04de26ea003c0030002180c38d88a910d22c9457c800714f6277c52880051922009c5ca819f141a14742908203007a05a408180150862003200ac8a914f600145068307042e27dc179831106cd001e301871b114e2c24457887711522c9443485bd0602001c4ee89d1002602bc03b8200800f180c38d88a716120c04457887702e216f40798b6b11521fc443486cb0046293c05782e7005600645188015219a122c2468007065900ae301871b114e2c2418088af10ee) (q (ReplayFast.packedGroup 3 0x240058d97227a001c0388a09001b27040f8819c800f0004004800b227a365c4ed80030ea2296453189c101a60b0c53b81c70fea181c00382fd091228242088a2e801300044ed8a5903062702003cd630f2d000e0038001149a29dc00182c313b6296421389c0800f001c025800114b229dc0038a710cc2386a003c001149a29dc00182c30a42276c52c89130d96002c89e8d9701a6224c77588c50922123c3b98f991c7e10cc0e381c903820f8c17887e90f3206ec75d40038002276c52c8a77000629c4002c1771381000e0018755000229dc7cc8a59000a00240008a5914f2000c002800d0ad2001a006ca79000e) (ReplayFast.packedGroup 1 0x44ed800314e229dc0028a588003056c000400382b6000c00089db14b2001c37c8009001601c489e8a09001a3cda004cfc5000f000452c89db0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314103 : (runProg 6 (evenMask 217) (s2314103,get4 s2314103 0) p2314103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  intro h32 h61 h64 h82 h84 h89 h91 h94 h96 h106 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R (R (R (R (R Z1423 u84 84) u90 90) u91 91) u96 96) u124 124)
  have good : Claims4 f s2314103 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1004,(R Z4083 u114 114),Z1004,Z1004⟩,Z1895,Z2648⟩,⟨⟨(R u71 Z301 71),Z3811,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1210 u84 84) u96 96),Z2059,Z2807⟩,⟨⟨Z532,Z3924,Z532,Z532⟩,Z1491,Z2289,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z727 71),Z4008,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1752,Z2424,Z3373⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R Z1055 u69 69),Z4112,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u70 Z1941 70),Z2665⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3839,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1294 u58 58),(R u106 Z2161 106),Z2829⟩,⟨⟨(R Z579 u92 92),Z3944,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u32 Z1543 32),Z2332,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R Z789 u96 96),Z4026,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1789,(R Z2459 u64 64),Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R Z4138 u126 126),Z1110,Z1110⟩,(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨Z424,Z3877,Z424,Z424⟩,(R u32 Z1382 32),(R (R Z2219 u105 105) u123 123),Z2846⟩,⟨⟨(R Z627 u69 69),Z3968,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1590 32),(R Z2379 u126 126),Z3246⟩,⟨⟨Z854,(R (R Z4045 u84 84) u124 124),Z854,Z854⟩,Z1824,(R u57 Z2496 57),Z3488⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3760,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1150 71),Z4154,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2017,Z2764⟩,⟨⟨Z490,Z3904,Z490,Z490⟩,(R Z1450 u61 61),(R u106 Z2250 106),Z2893⟩,⟨⟨Z686,(R Z3985 u91 91),Z686,Z686⟩,(R (R Z1687 u105 105) u113 113),Z2399,Z3321⟩,⟨⟨Z919,(R Z4063 u91 91),Z919,Z919⟩,Z1852,(R Z2567 u58 58),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R Z4087 u124 124),Z1032,Z1032⟩,(R u6 Z1909 6),Z2652⟩,⟨⟨(R u71 Z309 71),Z3820,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1225 57),(R u57 Z2076 57),Z2812⟩,⟨⟨Z550,Z3928,Z550,Z550⟩,(R u32 Z1496 32),(R Z2301 u61 61),(R u57 Z3002 57)⟩,⟨⟨Z735,(R Z4012 u126 126),Z735,Z735⟩,Z1768,Z2432,Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3644,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1063 6),Z4126,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1950 70),(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u1 Z373 1),Z3859,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1336,Z2170,Z2833⟩,⟨⟨Z599,(R Z3948 u90 90),Z599,Z599⟩,Z1547,Z2343,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4031,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1797,Z2466,Z3432⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3718,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1120 7),Z4142,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z1991 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u106 Z451 106),Z3881,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u32 Z1387 32),Z2223,Z2855⟩,⟨⟨(R u6 Z642 6),Z3972,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u32 Z1612 32) u64 64),Z2385,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z863,(R Z4049 u90 90),Z863,Z863⟩,Z1830,(R u57 Z2503 57),Z3500⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3776,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1156 71),Z4158,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2025,Z2768⟩,⟨⟨Z500,(R Z3908 u90 90),Z500,Z500⟩,(R Z1454 u61 61),Z2256,Z2902⟩,⟨⟨(R u7 Z695 7),Z3991,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1705,Z2410,Z3328⟩,⟨⟨(R (R Z945 u84 84) u91 91),(R Z4069 u91 91),(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z1869,Z2616,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1039,Z4104,Z1039,Z1039⟩,(R u6 Z1920 6),Z2657⟩,⟨⟨(R u71 Z313 71),Z3826,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1232 57),(R u57 Z2083 57),Z2817⟩,⟨⟨Z554,Z3932,Z554,Z554⟩,Z1534,Z2311,(R u57 Z3012 57)⟩,⟨⟨(R u32 Z749 32),(R Z4016 u90 90),(R u32 Z749 32),(R u32 Z749 32)⟩,Z1774,Z2436,Z3386⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,⟨(R u6 Z1073 6),(R Z4130 u126 126),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u7 Z1962 7),Z2700⟩,⟨⟨(R u1 Z382 1),Z3863,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1346,Z2185,Z2837⟩,⟨⟨Z610,Z3956,Z610,Z610⟩,Z1553,(R Z2355 u42 42),Z3211⟩,⟨⟨(R u1 Z804 1),(R Z4036 u84 84),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1801,Z2482,Z3443⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3725,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1127 7),Z4146,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z1999 71),Z2753⟩,⟨⟨Z474,Z3885,Z474,Z474⟩,Z1391,Z2231,Z2863⟩,⟨⟨(R u6 Z650 6),(R Z3976 u126 126),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u1 Z1647 1),Z2389,Z3298⟩,⟨⟨Z900,(R Z4055 u90 90),Z900,Z900⟩,Z1839,Z2545,Z3509⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3784,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1170,(R Z4162 u124 124),Z1170,Z1170⟩,Z2035,Z2777⟩,⟨⟨Z513,Z3912,Z513,Z513⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R u106 Z2264 106),Z2908⟩,⟨⟨(R u7 Z703 7),Z3999,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u106 Z1721 106),Z2414,Z3337⟩,⟨⟨Z955,(R Z4073 u91 91),Z955,Z955⟩,Z1880,Z2639,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3621,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,Z4108,Z1048,Z1048⟩,(R u6 Z1925 6),Z2661⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3830,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1277,(R u106 Z2156 106),Z2821⟩,⟨⟨Z575,(R Z3936 u126 126),Z575,Z575⟩,(R u32 Z1538 32),(R (R Z2327 u105 105) u125 125),(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z761,Z4022,Z761,Z761⟩,Z1780,Z2448,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1086 70),Z4134,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u7 Z1971 7),(R Z2721 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3873,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1378,Z2195,Z2841⟩,⟨⟨Z618,Z3964,Z618,Z618⟩,(R (R Z1582 u91 91) u96 96),(R u106 Z2360 106),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),(R (R Z4041 u84 84) u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1817,Z2486,Z3470⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3749,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1142 71),(R (R Z4150 u114 114) u124 124),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z2004 71),Z2759⟩,⟨⟨Z481,Z3898,Z481,Z481⟩,Z1395,Z2241,(R Z2884 u64 64)⟩,⟨⟨(R u70 Z664 70),(R Z3981 u84 84),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1661,Z2394,Z3317⟩,⟨⟨Z907,(R Z4059 u90 90),Z907,Z907⟩,Z1848,(R Z2562 u58 58),Z3517⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3801,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u32 Z1178 32),(R Z4166 u124 124),(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z2048,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R Z526 u91 91),Z3920,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1486,Z2280,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z720 71),Z4003,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1746,Z2419,Z3352⟩,⟨⟨Z973,Z4078,Z973,Z973⟩,Z1886,(R (R Z2644 u113 113) u123 123),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1025 u5 5),Z4084,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1900 u69 69),Z2649⟩,⟨⟨(R u71 Z302 71),Z3816,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1214 u84 84) u96 96),Z2060,Z2808⟩,⟨⟨Z537,(R Z3925 u114 114),Z537,Z537⟩,(R u32 Z1492 32),(R Z2297 u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z729 71),(R Z4009 u124 124),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1754,Z2425,Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3637,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1056 u69 69),Z4123,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u70 Z1944 70),Z2666⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3841,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1295 u58 58),(R u122 (R u106 Z2162 106) 122),Z2830⟩,⟨⟨Z580,(R Z3945 u84 84),Z580,Z580⟩,(R u32 Z1544 32),Z2333,Z3178⟩,⟨⟨(R Z790 u96 96),Z4027,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1794,(R Z2460 u64 64),Z3424⟩⟩,⟨⟨⟨Z161,Z3701,Z161,Z161⟩,⟨(R u7 Z1113 7),Z4139,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u7 Z1978 7),Z2729⟩,⟨⟨Z433,Z3878,Z433,Z433⟩,Z1384,(R (R Z2220 u105 105) u123 123),Z2847⟩,⟨⟨Z633,Z3969,Z633,Z633⟩,(R u32 Z1608 32),Z2382,Z3247⟩,⟨⟨Z856,(R (R Z4046 u84 84) u126 126),Z856,Z856⟩,Z1825,(R u57 Z2497 57),Z3491⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3762,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1152 71),(R Z4155 u124 124),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2019,Z2765⟩,⟨⟨Z493,(R Z3905 u84 84),Z493,Z493⟩,(R Z1451 u61 61),(R u106 Z2251 106),Z2896⟩,⟨⟨(R u7 Z688 7),(R Z3986 u91 91),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1693,Z2401,Z3323⟩,⟨⟨Z921,(R Z4065 u91 91),Z921,Z921⟩,Z1857,Z2594,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3596,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1034,(R Z4088 u126 126),Z1034,Z1034⟩,(R u6 Z1912 6),Z2653⟩,⟨⟨(R u71 Z310 71),Z3823,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1226 57),(R u57 Z2078 57),Z2813⟩,⟨⟨Z551,Z3929,Z551,Z551⟩,(R u32 Z1497 32),(R Z2302 u61 61),(R u57 Z3003 57)⟩,⟨⟨Z739,Z4013,Z739,Z739⟩,Z1769,Z2433,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3645,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1067 6),Z4127,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1951 70),(R (R (R Z2695 u84 84) u114 114) u124 124)⟩,⟨⟨(R u1 Z376 1),Z3860,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1339,Z2177,Z2834⟩,⟨⟨(R Z601 u5 5),(R Z3949 u91 91),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1549,Z2345,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),(R (R Z4032 u84 84) u90 90),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1798,Z2467,Z3434⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3719,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1122 7),Z4143,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u106 Z454 106),Z3882,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u32 Z1388 32),Z2228,Z2859⟩,⟨⟨(R u6 Z644 6),(R Z3973 u124 124),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u32 Z1613 32) u64 64),Z2386,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z866,(R Z4051 u90 90),Z866,Z866⟩,Z1832,(R u57 Z2505 57),Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3778,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1158,(R Z4159 u124 124),Z1158,Z1158⟩,Z2028,Z2770⟩,⟨⟨Z501,(R Z3909 u91 91),Z501,Z501⟩,Z1468,Z2258,Z2903⟩,⟨⟨(R u7 Z697 7),Z3995,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1715 u42 42),Z2411,Z3331⟩,⟨⟨(R (R Z948 u84 84) u91 91),(R (R Z4070 u91 91) u114 114),(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,(R Z1874 u5 5),Z2618,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1041,Z4105,Z1041,Z1041⟩,(R u6 Z1921 6),Z2658⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3827,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1234 57),(R Z2086 u42 42),Z2818⟩,⟨⟨Z555,(R Z3933 u124 124),Z555,Z555⟩,(R u32 Z1535 32),Z2317,(R u57 Z3013 57)⟩,⟨⟨(R u32 Z751 32),(R Z4017 u91 91),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1775,Z2437,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3663,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1074 6),Z4131,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u7 Z1965 7),Z2704⟩,⟨⟨(R u1 Z383 1),Z3864,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1347,Z2191,Z2838⟩,⟨⟨Z612,Z3959,Z612,Z612⟩,Z1575,(R u106 Z2356 106),Z3231⟩,⟨⟨(R u1 Z806 1),(R Z4038 u84 84),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1806,Z2483,Z3445⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3733,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u7 Z1129 7),(R Z4147 u114 114),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z2000 71),Z2754⟩,⟨⟨Z477,Z3886,Z477,Z477⟩,(R u32 Z1392 32),Z2232,Z2869⟩,⟨⟨(R u6 Z651 6),Z3977,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u1 Z1649 1),Z2390,(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨⟨Z902,(R (R Z4056 u90 90) u114 114),Z902,Z902⟩,Z1841,Z2548,Z3510⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3786,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u32 Z1172 32),(R Z4163 u126 126),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z2042,Z2782⟩,⟨⟨(R Z521 u91 91),Z3915,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1480 u89 89) u125 125),Z2267,Z2909⟩,⟨⟨(R u7 Z704 7),Z4000,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u106 Z1724 106),Z2415,Z3339⟩,⟨⟨Z958,(R (R Z4074 u91 91) u124 124),Z958,Z958⟩,Z1881,(R (R Z2641 u113 113) u123 123),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3629,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1051 u69 69),Z4109,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u70 Z1935 70),Z2662⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3833,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1291 u58 58),(R u122 (R u106 Z2157 106) 122),Z2823⟩,⟨⟨(R Z576 u92 92),Z3937,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u32 Z1539 32),(R (R Z2328 u105 105) u125 125),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z772,Z4023,Z772,Z772⟩,Z1783,Z2450,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3683,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1093 70),Z4135,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1973 7),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3874,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1379,Z2196,Z2843⟩,⟨⟨Z619,(R Z3965 u114 114),Z619,Z619⟩,(R (R Z1583 u91 91) u96 96),(R u106 Z2362 106),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R (R Z840 u82 82) u89 89) u113 113),(R Z4042 u84 84),(R (R (R Z840 u82 82) u89 89) u113 113),(R (R (R Z840 u82 82) u89 89) u113 113)⟩,Z1820,Z2487,Z3472⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3756,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1144 71),(R (R Z4151 u114 114) u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2005,Z2760⟩,⟨⟨Z484,Z3901,Z484,Z484⟩,Z1428,Z2242,(R Z2885 u64 64)⟩,⟨⟨(R u70 Z668 70),(R Z3982 u84 84),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u65 Z1670 65),Z2395,Z3318⟩,⟨⟨Z911,(R (R Z4060 u90 90) u124 124),Z911,Z911⟩,Z1849,(R Z2563 u58 58),Z3519⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3803,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u32 Z1181 32),(R Z4167 u126 126),(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z2049,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z527,Z3921,Z527,Z527⟩,Z1487,Z2283,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z721 71),Z4005,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1748,Z2420,Z3353⟩,⟨⟨Z975,Z4080,Z975,Z975⟩,Z1889,(R Z2645 u123 123),Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1027 u5 5),Z4085,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1901 u69 69),Z2650⟩,⟨⟨(R u71 Z303 71),Z3817,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1220 57),Z2061,Z2810⟩,⟨⟨Z538,(R Z3926 u114 114),Z538,Z538⟩,(R u32 Z1493 32),(R Z2299 u61 61),(R u57 Z3000 57)⟩,⟨⟨(R u71 Z730 71),(R Z4010 u124 124),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1760,Z2427,Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3641,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1057,Z4124,Z1057,Z1057⟩,(R u70 Z1947 70),Z2667⟩,⟨⟨Z368,Z3854,Z368,Z368⟩,Z1333,(R u122 (R u106 Z2163 106) 122),Z2831⟩,⟨⟨Z590,(R Z3946 u84 84),Z590,Z590⟩,Z1545,Z2337,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z791 u96 96),(R Z4029 u124 124),(R Z791 u96 96),(R Z791 u96 96)⟩,Z1795,(R Z2461 u64 64),Z3425⟩⟩,⟨⟨⟨Z162,Z3706,Z162,Z162⟩,⟨(R u7 Z1116 7),(R Z4140 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1979,Z2736⟩,⟨⟨(R Z443 u42 42),Z3879,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1385,(R Z2221 u123 123),Z2849⟩,⟨⟨(R u6 Z635 6),Z3970,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u32 Z1609 32) u64 64),Z2383,Z3257⟩,⟨⟨Z858,(R Z4047 u84 84),Z858,Z858⟩,Z1826,(R u57 Z2499 57),Z3495⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3763,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1153 71),(R Z4156 u126 126),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2022,Z2766⟩,⟨⟨Z495,(R Z3906 u84 84),Z495,Z495⟩,(R Z1452 u61 61),(R u106 Z2253 106),Z2897⟩,⟨⟨(R u7 Z691 7),Z3987,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1696,Z2404,Z3325⟩,⟨⟨Z924,(R Z4067 u91 91),Z924,Z924⟩,Z1860,Z2601,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,Z4089,Z1035,Z1035⟩,(R u6 Z1915 6),Z2655⟩,⟨⟨(R u71 Z311 71),Z3824,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1229 57),(R u57 Z2080 57),Z2814⟩,⟨⟨Z552,Z3930,Z552,Z552⟩,Z1499,Z2304,(R u57 Z3010 57)⟩,⟨⟨(R u32 Z745 32),Z4014,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1772,Z2434,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3651,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1069 6),Z4128,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1952,(R (R (R Z2697 u84 84) u114 114) u124 124)⟩,⟨⟨(R u1 Z377 1),Z3861,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1344,Z2181,Z2835⟩,⟨⟨(R Z602 u5 5),(R Z3950 u91 91),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1550,(R Z2351 u42 42),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z800 1),(R (R Z4033 u84 84) u91 91),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1799,Z2468,Z3437⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3721,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1124 7),(R Z4144 u124 124),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u71 Z1994 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u106 Z460 106),Z3883,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1389,Z2229,Z2860⟩,⟨⟨(R u6 Z647 6),(R Z3974 u124 124),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1640,Z2387,(R Z3261 u125 125)⟩,⟨⟨Z868,(R Z4053 u90 90),Z868,Z868⟩,Z1833,(R u57 Z2506 57),Z3505⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3780,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1163,(R Z4160 u126 126),Z1163,Z1163⟩,Z2033,Z2771⟩,⟨⟨Z504,(R Z3910 u91 91),Z504,Z504⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R u106 Z2260 106),Z2906⟩,⟨⟨(R u7 Z700 7),Z3996,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1718 u42 42),Z2412,Z3333⟩,⟨⟨(R (R Z949 u84 84) u91 91),(R Z4071 u91 91),(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,(R Z1875 u5 5),Z2619,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1043,(R Z4106 u114 114),Z1043,Z1043⟩,(R u6 Z1923 6),Z2659⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3828,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1235 57),(R u106 Z2154 106),Z2819⟩,⟨⟨Z564,(R Z3934 u124 124),Z564,Z564⟩,(R u32 Z1536 32),(R (R Z2323 u105 105) u125 125),(R u57 Z3014 57)⟩,⟨⟨(R u32 Z755 32),Z4018,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1777,Z2439,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1076 6),Z4132,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u7 Z1967 7),Z2707⟩,⟨⟨(R u1 Z386 1),Z3866,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 Z1376 32),Z2193,Z2839⟩,⟨⟨Z613,Z3960,Z613,Z613⟩,Z1576,Z2357,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),(R Z4039 u84 84),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1810,Z2484,Z3446⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3735,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1130 7),(R Z4148 u114 114),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z2002 71),Z2755⟩,⟨⟨Z478,Z3896,Z478,Z478⟩,(R u32 Z1393 32),Z2233,(R Z2880 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3978,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u1 Z1653 1),Z2392,(R (R (R Z3313 u96 96) u124 124) u126 126)⟩,⟨⟨Z903,(R Z4057 u90 90),Z903,Z903⟩,Z1846,Z2554,Z3512⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3787,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u32 Z1174 32),Z4164,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z2043,Z2783⟩,⟨⟨(R Z524 u91 91),Z3916,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u32 Z1482 32),(R Z2274 u124 124),Z2910⟩,⟨⟨(R u7 Z706 7),(R Z4001 u114 114),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u106 Z1730 106),Z2416,Z3341⟩,⟨⟨Z964,(R (R Z4075 u91 91) u126 126),Z964,Z964⟩,Z1883,(R (R Z2642 u113 113) u123 123),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1053 u69 69),(R Z4110 u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u70 Z1938 70),Z2663⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3835,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1292 u58 58),(R u122 (R u106 Z2159 106) 122),Z2824⟩,⟨⟨(R Z577 u92 92),Z3938,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u32 Z1540 32),Z2329,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z778,Z4024,Z778,Z778⟩,Z1784,(R Z2456 u64 64),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1099 70),Z4136,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1974 7),(R Z2724 u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3875,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 Z1380 32),Z2214,Z2844⟩,⟨⟨Z622,(R Z3966 u114 114),Z622,Z622⟩,(R (R Z1585 u91 91) u96 96),(R u106 Z2366 106),(R Z3236 u64 64)⟩,⟨⟨Z847,(R Z4043 u84 84),Z847,Z847⟩,Z1821,(R u57 Z2490 57),Z3477⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3757,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1146 71),(R Z4152 u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2011,Z2761⟩,⟨⟨Z486,Z3902,Z486,Z486⟩,Z1430,Z2243,Z2890⟩,⟨⟨(R u70 Z670 70),(R Z3983 u90 90),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u65 Z1673 65),Z2396,Z3319⟩,⟨⟨Z913,(R (R Z4061 u90 90) u126 126),Z913,Z913⟩,Z1850,(R Z2565 u58 58),Z3521⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3806,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1186,Z2051,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z528,Z3922,Z528,Z528⟩,Z1488,Z2285,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z723 71),Z4006,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1749,Z2421,Z3355⟩,⟨⟨Z976,Z4081,Z976,Z976⟩,Z1890,(R (R Z2646 u113 113) u123 123),Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1028 u5 5),Z4086,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1905,Z2651⟩,⟨⟨(R u71 Z308 71),Z3818,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1223 57),Z2063,Z2811⟩,⟨⟨Z540,Z3927,Z540,Z540⟩,(R u32 Z1494 32),(R Z2300 u61 61),(R u57 Z3001 57)⟩,⟨⟨(R u71 Z732 71),(R Z4011 u126 126),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1763,Z2430,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3642,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1060 6),(R Z4125 u114 114),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1949 70),Z2679⟩,⟨⟨(R u1 Z370 1),Z3858,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1334,(R u106 (R Z2165 u105 105) 106),Z2832⟩,⟨⟨Z596,(R Z3947 u90 90),Z596,Z596⟩,Z1546,Z2339,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z792,(R Z4030 u126 126),Z792,Z792⟩,Z1796,Z2464,Z3427⟩⟩,⟨⟨⟨Z163,Z3716,Z163,Z163⟩,⟨(R u7 Z1118 7),Z4141,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z1988 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z446 u42 42),Z3880,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u32 Z1386 32),(R (R Z2222 u105 105) u123 123),Z2850⟩,⟨⟨(R u6 Z638 6),Z3971,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u32 Z1610 32) u64 64),Z2384,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z860,(R (R Z4048 u90 90) u91 91),Z860,Z860⟩,Z1828,(R u57 Z2502 57),Z3498⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3775,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1155 71),Z4157,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2023,Z2767⟩,⟨⟨Z496,(R Z3907 u90 90),Z496,Z496⟩,(R Z1453 u61 61),Z2254,Z2900⟩,⟨⟨(R u7 Z694 7),Z3988,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1699,Z2409,Z3327⟩,⟨⟨Z937,(R Z4068 u91 91),Z937,Z937⟩,Z1866,Z2615,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1037,Z4103,Z1037,Z1037⟩,(R u6 Z1918 6),Z2656⟩,⟨⟨(R u71 Z312 71),Z3825,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1231 57),(R u57 Z2081 57),Z2815⟩,⟨⟨Z553,Z3931,Z553,Z553⟩,Z1500,Z2306,(R u57 Z3011 57)⟩,⟨⟨Z746,(R Z4015 u84 84),Z746,Z746⟩,Z1773,Z2435,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1071 6),(R Z4129 u124 124),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1958,(R (R (R Z2699 u84 84) u114 114) u124 124)⟩,⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1345,Z2183,Z2836⟩,⟨⟨Z609,Z3952,Z609,Z609⟩,Z1552,(R Z2354 u42 42),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u1 Z802 1),(R Z4034 u84 84),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1800,Z2471,Z3441⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3722,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1126 7),(R Z4145 u126 126),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u71 Z1997 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z468 u90 90),Z3884,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1390,Z2230,Z2862⟩,⟨⟨(R u6 Z648 6),(R Z3975 u126 126),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u1 Z1644 1),Z2388,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z898,(R Z4054 u90 90),Z898,Z898⟩,Z1837,Z2542,Z3506⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3783,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u32 Z1168 32),Z4161,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z2034,Z2776⟩,⟨⟨Z507,Z3911,Z507,Z507⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R u106 Z2262 106),Z2907⟩,⟨⟨(R u7 Z701 7),Z3998,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1719 u42 42),Z2413,Z3335⟩,⟨⟨Z952,(R Z4072 u91 91),Z952,Z952⟩,(R Z1876 u5 5),Z2630,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1045,Z4107,Z1045,Z1045⟩,(R u6 Z1924 6),Z2660⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3829,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1274,(R u122 (R u106 Z2155 106) 122),Z2820⟩,⟨⟨(R Z574 u92 92),(R Z3935 u126 126),(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 Z1537 32),(R (R Z2325 u105 105) u125 125),(R u57 Z3015 57)⟩,⟨⟨(R u32 Z758 32),Z4020,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1778,Z2442,Z3403⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1077 6),(R Z4133 u114 114),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u7 Z1968 7),Z2713⟩,⟨⟨Z391,Z3868,Z391,Z391⟩,Z1377,Z2194,Z2840⟩,⟨⟨Z616,Z3962,Z616,Z616⟩,(R (R Z1581 u91 91) u96 96),Z2359,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z814,(R Z4040 u84 84),Z814,Z814⟩,Z1812,Z2485,Z3469⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3746,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1139 71),(R Z4149 u114 114),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z2003 71),Z2758⟩,⟨⟨Z480,Z3897,Z480,Z480⟩,(R u32 Z1394 32),Z2240,(R Z2881 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3980,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u1 Z1659 1),Z2393,(R (R (R Z3316 u96 96) u124 124) u126 126)⟩,⟨⟨Z905,(R Z4058 u90 90),Z905,Z905⟩,Z1847,Z2560,Z3515⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3789,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1176,(R (R Z4165 u124 124) u126 126),Z1176,Z1176⟩,Z2045,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R Z525 u91 91),Z3919,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u32 Z1485 32),Z2276,Z2911⟩,⟨⟨(R u71 Z714 71),(R Z4002 u114 114),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1742 u114 114),Z2418,Z3351⟩,⟨⟨Z972,(R Z4076 u91 91),Z972,Z972⟩,Z1884,(R Z2643 u113 113),Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3633,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1054 u69 69),(R Z4111 u126 126),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u70 Z1940 70),Z2664⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3837,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1293 u58 58),(R u122 (R u106 Z2160 106) 122),Z2828⟩,⟨⟨(R Z578 u92 92),Z3941,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u32 Z1541 32),Z2331,(R Z3076 u58 58)⟩,⟨⟨(R Z786 u96 96),(R Z4025 u114 114),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1786,(R Z2458 u64 64),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1105 u82 82) u94 94),(R Z4137 u124 124),(R (R Z1105 u82 82) u94 94),(R (R Z1105 u82 82) u94 94)⟩,(R u7 Z1976 7),(R Z2725 u61 61)⟩,⟨⟨Z421,Z3876,Z421,Z421⟩,(R u32 Z1381 32),(R (R Z2217 u105 105) u123 123),Z2845⟩,⟨⟨Z625,Z3967,Z625,Z625⟩,(R u32 Z1589 32),(R u106 Z2368 106),Z3245⟩,⟨⟨Z849,(R Z4044 u84 84),Z849,Z849⟩,Z1823,(R u57 Z2493 57),Z3479⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3759,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1148 71),Z4153,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2016,Z2762⟩,⟨⟨Z487,Z3903,Z487,Z487⟩,Z1434,(R Z2245 u42 42),Z2891⟩,⟨⟨(R Z682 u94 94),(R Z3984 u90 90),(R Z682 u94 94),(R Z682 u94 94)⟩,(R u65 Z1679 65),Z2398,Z3320⟩,⟨⟨Z916,(R Z4062 u90 90),Z916,Z916⟩,Z1851,(R Z2566 u58 58),Z3522⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3810,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1193,Z2054,Z2806⟩,⟨⟨Z529,Z3923,Z529,Z529⟩,Z1490,Z2287,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z726 71),Z4007,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1751,Z2422,Z3372⟩,⟨⟨Z977,Z4082,Z977,Z977⟩,Z1892,Z2647,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314103 ok2314103)
