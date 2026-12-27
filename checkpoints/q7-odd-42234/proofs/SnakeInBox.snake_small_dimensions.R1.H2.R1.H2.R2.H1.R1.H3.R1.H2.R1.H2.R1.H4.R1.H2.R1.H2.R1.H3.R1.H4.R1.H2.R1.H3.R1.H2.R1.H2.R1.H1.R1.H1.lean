import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2431402 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3227927) (lf 1204357) (lf 1204357)) (node (lf 132504104607917) (lf 14228602964) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443753096) (lf 128108608413863)) (node (node (lf 14161240211) (lf 3539287) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 138553766936676) (lf 66524816023605) (lf 66524816023605)) (lf 14295916691) (lf 7584194637)) (node (node (lf 7969714099905612644488) (lf 12080685108) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9298023808194401632412) (lf 48933972287513) (lf 2056403)) (node (node (lf 725166411895472272) (lf 16912449553) (lf 725166411895472272) (lf 725166411895472272)) (lf 117111478853827) (lf 1135028616360984732) (lf 139105067049149))) (node (node (node (lf 1188989885655154697) (lf 3424553) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11363716799950966136852) (lf 126456722931776) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 13758980293) (lf 62129454243881)) (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297257) (lf 102762974726248130400518164) (lf 1080994217999302828)) (node (node (lf 981886983952629915) (lf 1187975) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911309487) (lf 1117012018962530504) (lf 112434676557187076642734132)) (node (node (lf 1035923583082487942) (lf 131951596797976) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 56630687899719) (lf 140202699579551) (lf 140204511707326))) (node (node (node (lf 1679517) (lf 3178813) (lf 1679517) (lf 1679517)) (node (lf 846777897163456660) (lf 119860995244116) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 128108608659657)) (node (node (lf 118209782161559) (lf 3482023) (lf 118209782161559) (lf 118209782161559)) (lf 105016045559963) (lf 47834326425623) (lf 140203773452463)) (node (node (lf 14832345237) (lf 16912539772) (lf 14832345237) (lf 14832345237)) (lf 4362592317) (lf 122610245066907) (lf 8121032761)) (node (node (lf 128104984289445) (lf 136350717116456) (lf 128104984289445) (lf 128104984289445)) (lf 8486466154191170060422) (lf 59930430971973) (lf 8389599297))) (node (node (node (lf 139273) (lf 3539273) (lf 139273) (lf 139273)) (node (lf 828762948696850582) (lf 14630518874) (lf 828762948696850582) (lf 828762948696850582)) (lf 101553901350691461298487312) (lf 132506789159081)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187757) (lf 999917328870719638) (lf 132507057660081)) (node (node (lf 12819095707) (lf 14227767313) (lf 12819095707) (lf 12819095707)) (lf 13356277955) (lf 53332555767885) (lf 17114833147)) (node (node (lf 12819243183) (lf 139650057355316) (lf 12819243183) (lf 12819243183)) (lf 119310502125765) (lf 1062977070778040516) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3424537) (lf 1597587) (lf 1597587)) (node (lf 8855301943827497320592) (lf 15302344804) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 113813212455107) (lf 1071984270166999238)) (node (node (lf 46731190542357) (lf 3490139) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 138553901154406) (lf 35737953443865) (lf 35737953443865)) (lf 14698569923) (lf 68727060930661)) (node (node (lf 7969822190145161560200) (lf 13422862408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738356211743) (lf 66526963769369) (lf 1728691)) (node (node (lf 125905692598437) (lf 92369177608216) (lf 125905692598437) (lf 125905692598437)) (lf 125908377182403) (lf 69825498701911) (lf 139104999932092))) (node (node (node (lf 7379382255801213173892) (lf 3375413) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716973740197) (lf 139650862661696) (lf 101716973740197) (lf 101716973740197)) (lf 14832771277) (lf 66528037642341)) (node (node (lf 7822230220957885309060) (lf 3408231) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136902151184565) (lf 121510330785941) (lf 1957999)) (node (node (lf 1946378261) (lf 12214919222) (lf 1946378261) (lf 1946378261)) (lf 140200551866527) (lf 1117012018828214424) (lf 8121147447)) (node (node (lf 1333122668064800809) (lf 98967321215016) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 113812943986883) (lf 1144036915530023070) (lf 8523849849))) (node (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 1396180759429439510) (lf 131955623329876) (lf 1396180759429439510) (lf 1396180759429439510)) (lf 13893198023) (lf 132506789404841)) (node (node (lf 118209782210711) (lf 3473779) (lf 118209782210711) (lf 118209782210711)) (lf 1126004373065261234) (lf 103367511432038939215052822) (lf 1144046262788145326)) (node (node (lf 2214846487) (lf 11274616849) (lf 2214846487) (lf 2214846487)) (lf 106115691421873) (lf 8191345281055680184474) (lf 16712007864)) (node (node (lf 8560081976655523119240) (lf 12483723316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120453701) (lf 1603345245998456900) (lf 8121098337))) (node (node (node (lf 1187977) (lf 3342673) (lf 1187977) (lf 1187977)) (node (lf 35737953558581) (lf 136354072559706) (lf 35737953558581) (lf 35737953558581)) (lf 132505178579145) (lf 8855486620552901755048)) (node (node (lf 119307817394327) (lf 3473789) (lf 119307817394327) (lf 119307817394327)) (lf 103916399665309) (lf 66526426882133) (lf 8892402629997261095088)) (node (node (lf 14966841503) (lf 14630469649) (lf 14966841503) (lf 14966841503)) (lf 13624729795) (lf 121510733455565) (lf 17114816699)) (node (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 1062977070777794724) (lf 3260681)))) (node (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 12148170899) (lf 16912957564) (lf 12148170899) (lf 12148170899)) (lf 113263389532354) (lf 1071983720075411622)) (node (node (lf 99516071190675) (lf 3408225) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719541) (lf 139654083887216) (lf 106115288719541) (lf 106115288719541)) (lf 46734814781461) (lf 132507057823949)) (node (node (lf 102814874558611) (lf 1089632) (lf 102814874558611) (lf 102814874558611)) (lf 106115691405487) (lf 119311441764505) (lf 8121131093)) (node (node (lf 1026915284316102788) (lf 105563317338136) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125908377247941) (lf 69825364418591) (lf 8523735135))) (node (node (node (lf 147339658625040) (lf 3506485) (lf 147339658625040) (lf 147339658625040)) (node (lf 99517816152213) (lf 13422559304) (lf 99517816152213) (lf 99517816152213)) (lf 15906611405) (lf 66527500738601)) (node (node (lf 47832447049751) (lf 3539303) (lf 47832447049751) (lf 47832447049751)) (lf 106115288604825) (lf 121510330671253) (lf 62129856897103)) (node (node (lf 10805813403) (lf 14228185172) (lf 10805813403) (lf 10805813403)) (lf 9371810785588751548590) (lf 104576584825608357357961290) (lf 7986798679)) (node (node (lf 10920940896786848227336) (lf 109962437656616) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 127007486189767) (lf 6510338081) (lf 8523817073))) (node (node (node (lf 1695889) (lf 3211591) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 119861129461846) (lf 101717107957911) (lf 101717107957911)) (lf 16040714439) (lf 136905372803301)) (node (node (lf 7896026205551422750854) (lf 3252619) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1126004372998078618) (lf 122610110881943) (lf 7584210993)) (node (node (lf 4228112407) (lf 12214255633) (lf 4228112407) (lf 4228112407)) (lf 106115691323553) (lf 9224371956382669815962) (lf 136904768684216)) (node (node (lf 11879686309) (lf 117659824472116) (lf 11879686309) (lf 11879686309)) (lf 48933166948361) (lf 128108474425509) (lf 14167666970339759226944))) (node (node (node (lf 10134659219) (lf 3473749) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 15435874400) (lf 35737953558569) (lf 35737953558569)) (lf 1080978823225868432) (lf 8255299693)) (node (node (lf 88520954912905) (lf 3441023) (lf 88520954912905) (lf 88520954912905)) (lf 106115557138605) (lf 53332287348761) (lf 974965)) (node (node (lf 35736342732825) (lf 15301640209) (lf 35736342732825) (lf 35736342732825)) (lf 15235375299) (lf 139103053766813) (lf 8389615725)) (node (node (lf 97318524526761) (lf 125356540198966) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906181) (lf 1612353544764842054) (lf 3260685)))) (node (node (node (node (lf 1368199) (lf 3178785) (lf 1368199) (lf 1368199)) (node (lf 837769598330101906) (lf 117660629778496) (lf 837769598330101906) (lf 837769598330101906)) (lf 5436448843) (lf 57731273498697)) (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (lf 106115288719529) (lf 102762974726248130400632900) (lf 139104127590605)) (node (node (lf 120409073901723) (lf 16644087928) (lf 120409073901723) (lf 120409073901723)) (lf 106115691372703) (lf 136903762026697) (lf 8389566517)) (node (node (lf 127005338443943) (lf 119856968712216) (lf 127005338443943) (lf 127005338443943)) (lf 8412670172895966150788) (lf 122610245099679) (lf 140204578824383))) (node (node (node (lf 1286277) (lf 3424567) (lf 1286277) (lf 1286277)) (node (lf 846777897163571364) (lf 136352864600136) (lf 846777897163571364) (lf 846777897163571364)) (lf 5302214727) (lf 62129453998121)) (node (node (lf 100615582834835) (lf 3457387) (lf 100615582834835) (lf 100615582834835)) (lf 7084382990303170461848) (lf 990909030104334484) (lf 132507192058031)) (node (node (lf 10805813397) (lf 15301927012) (lf 10805813397) (lf 10805813397)) (lf 9371806279240076607646) (lf 122610379350219) (lf 8121147497)) (node (node (lf 101716705222823) (lf 11275075624) (lf 101716705222823) (lf 101716705222823)) (lf 127008023044291) (lf 15369789635) (lf 8523751489))) (node (node (node (lf 1433759) (lf 3408201) (lf 1433759) (lf 1433759)) (node (lf 105015642841239) (lf 131955757547606) (lf 105015642841239) (lf 105015642841239)) (lf 53331750412361) (lf 136904835899561)) (node (node (lf 84628054252200188107210772) (lf 3473785) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 68723570810909) (lf 999917878962176198) (lf 132507192107185)) (node (node (lf 10805829783) (lf 12885426193) (lf 10805829783) (lf 10805829783)) (lf 869299194305118368) (lf 68725987057755) (lf 8389615707)) (node (node (lf 15906218149) (lf 126455917625396) (lf 15906218149) (lf 15906218149)) (lf 99135754527523827993837576) (lf 130307766132933) (lf 3449251))) (node (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136297) (lf 17046683744) (lf 66524279136297) (lf 66524279136297)) (lf 6107619411) (lf 1630370142700273738)) (node (node (lf 119307280490633) (lf 1089553) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472861) (lf 53332287332425) (lf 974931)) (node (node (lf 87046201075363972919820304) (lf 16107044881) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 55531042086981) (lf 995415378645057692) (lf 68726792364093)) (node (node (lf 132503030849705) (lf 138550679928886) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 128108608643271) (lf 3244303))))) (node (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 132504104607913) (lf 14362820694) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 131407143526599)) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 139653278580836) (lf 31339638497305) (lf 31339638497305)) (lf 14698602707) (lf 8389501029)) (node (node (lf 7969822190145161576596) (lf 12214902838) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9298010295745849426076) (lf 66526426865689) (lf 2056371)) (node (node (lf 864779649745649808) (lf 16912621692) (lf 864779649745649808) (lf 864779649745649808)) (lf 125907571876035) (lf 1826911) (lf 139104127525053))) (node (node (node (lf 1188989886728896521) (lf 3457321) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1387172460663054356) (lf 131954281152576) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 14832738507) (lf 66527500755017)) (node (node (lf 6641530511650192507012) (lf 3506533) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614297241) (lf 121510599237843) (lf 1135039063399170220)) (node (node (lf 981886983952621714) (lf 10201653272) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911309471) (lf 977398781112287384) (lf 8523817079)) (node (node (lf 1035927981531652230) (lf 136349643374616) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 56630687948871) (lf 1144036915530088654) (lf 140204511576254))) (node (node (node (lf 1679533) (lf 3277117) (lf 1679533) (lf 1679533)) (node (lf 1499191) (lf 14227865684) (lf 1499191) (lf 1499191)) (lf 14027448519) (lf 128108608659625)) (node (node (lf 100615985488019) (lf 3359091) (lf 100615985488019) (lf 100615985488019)) (lf 103916399648923) (lf 103367511432038939215151174) (lf 1144046262788341966)) (node (node (lf 14832607389) (lf 17046757502) (lf 14832607389) (lf 14832607389)) (lf 35738356162593) (lf 122610245001371) (lf 113643491687329514818043960)) (node (node (lf 101716705222793) (lf 138549740404776) (lf 101716705222793) (lf 101716705222793)) (lf 8486466157489772093574) (lf 13134604257418583777348) (lf 8389533793))) (node (node (node (lf 270353) (lf 3178833) (lf 270353) (lf 270353)) (node (lf 855785096552431766) (lf 125358956118106) (lf 855785096552431766) (lf 855785096552431766)) (lf 114912858317001) (lf 136904835670185)) (node (node (lf 84122774184073) (lf 3375485) (lf 84122774184073) (lf 84122774184073)) (lf 106115557187741) (lf 1777753) (lf 132506789224625)) (node (node (lf 14966579355) (lf 14228267092) (lf 14966579355) (lf 14966579355)) (lf 13624713411) (lf 68725987057749) (lf 16980599003)) (node (node (lf 16040468655) (lf 12483739702) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 1062977070778040484) (lf 3178761)))) (node (node (node (node (lf 106662426886276) (lf 3473689) (lf 106662426886276) (lf 106662426886276)) (node (lf 8855301943827497287824) (lf 15436562534) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410416455883) (lf 1071984270166999206)) (node (node (lf 46732801155093) (lf 3342685) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023593) (lf 139653412798566) (lf 66524816023593) (lf 66524816023593)) (lf 14698569875) (lf 62129722662989)) (node (node (lf 1269787) (lf 14228168788) (lf 1269787) (lf 1269787)) (lf 69823350956087) (lf 66526426767385) (lf 137454121795762)) (node (node (lf 125906229469349) (lf 98966247473176) (lf 125906229469349) (lf 125906229469349)) (lf 117111747322053) (lf 53332690001951) (lf 1139548160517701820))) (node (node (node (lf 7379454313395251101828) (lf 3391797) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716973740181) (lf 116561655005256) (lf 101716973740181) (lf 101716973740181)) (lf 15906513101) (lf 62129454227529)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 101716973658265) (lf 121510599237829) (lf 7584211047)) (node (node (lf 4093878299) (lf 1523847) (lf 4093878299) (lf 4093878299)) (lf 140200551833775) (lf 1794139) (lf 8523800679)) (node (node (lf 1333122667527872520) (lf 100066832859176) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 118210990497987) (lf 1144036915261587614) (lf 8523849841))) (node (node (node (lf 148439304486928) (lf 3195205) (lf 148439304486928) (lf 148439304486928)) (node (lf 11437512784544570728470) (lf 136353669906516) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 14966972619) (lf 136904835915977)) (node (node (lf 6715326495144419672198) (lf 3506547) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9224227824150620029082) (lf 103367511432038389123694614) (lf 1144045712428351662)) (node (node (lf 6375612447) (lf 11275477032) (lf 6375612447) (lf 6375612447)) (lf 106115691421857) (lf 9224371956933029675162) (lf 16711876792)) (node (node (lf 8560118005452542083208) (lf 105565196386356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 48933166964805) (lf 1603345246266892356) (lf 8121098305))) (node (node (node (lf 1319057) (lf 3375445) (lf 1319057) (lf 1319057)) (node (lf 31339772813353) (lf 138553095848026) (lf 31339772813353) (lf 31339772813353)) (lf 941365585509941392) (lf 9150634525732254580904)) (node (node (lf 101715094462601) (lf 3359103) (lf 101715094462601) (lf 101715094462601)) (lf 139100906021045) (lf 48934106603545) (lf 1085498367919390896)) (node (node (lf 8191210140627843104918) (lf 14630920282) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14161600707) (lf 139103053766869) (lf 16846119099)) (node (node (lf 1071961176731410598) (lf 117659958689846) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 128107668906183) (lf 1892455) (lf 3178765)))) (node (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (node (lf 12550856883) (lf 17047175294) (lf 12550856883) (lf 12550856883)) (lf 119860593524939) (lf 1908841)) (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107974313) (lf 138555109113976) (lf 101717107974313) (lf 101717107974313)) (lf 48933972254741) (lf 132507057823917)) (node (node (lf 120409073885339) (lf 15301910628) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405471) (lf 136903762043081) (lf 8121131061)) (node (node (lf 1026919682362613892) (lf 109961363914776) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 7822338331541218279556) (lf 105785658228184424664121374) (lf 8523604031))) (node (node (node (lf 1286289) (lf 3522869) (lf 1286289) (lf 1286289)) (node (lf 103916265447589) (lf 125357748158536) (lf 103916265447589) (lf 103916265447589)) (lf 8707854109071898132676) (lf 57731139051561)) (node (node (lf 1252030385236410391) (lf 3359083) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 136902151184553) (lf 990910679573217476) (lf 8523735143)) (node (node (lf 10537361557) (lf 14362402902) (lf 10537361557) (lf 10537361557)) (lf 9371810785588751548574) (lf 104575551798932480008470554) (lf 7986798647)) (node (node (lf 97318121824421) (lf 116559507521576) (lf 97318121824421) (lf 97318121824421)) (lf 127008023060679) (lf 6510321745) (lf 8523817057))) (node (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 14362083414) (lf 105015777091751) (lf 105015777091751)) (lf 16040845519) (lf 132506789388489)) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 119311441649815) (lf 111225344864161882050265136)) (node (node (lf 6375596055) (lf 12215001142) (lf 6375596055) (lf 6375596055)) (lf 106115557171377) (lf 1810525) (lf 2056315)) (node (node (lf 12685025453) (lf 119858847760436) (lf 12685025453) (lf 12685025453)) (lf 57729259970569) (lf 130307497681093) (lf 3219847))) (node (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 16107044960) (lf 35737953558553) (lf 35737953558553)) (lf 1728595) (lf 7449976907)) (node (node (lf 101715631349909) (lf 3506559) (lf 101715631349909) (lf 101715631349909)) (lf 106115557138589) (lf 66526426882121) (lf 1007733)) (node (node (lf 53328528777241) (lf 15302008932) (lf 53328528777241) (lf 53328528777241)) (lf 8338874188302428700867) (lf 139103053717709) (lf 8389566573)) (node (node (lf 106114751783085) (lf 126456051843126) (lf 106114751783085) (lf 106114751783085)) (lf 119310502109321) (lf 13208400242012188368966) (lf 3326221)))) (node (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (node (lf 1482805) (lf 119859653066816) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 57731273498665)) (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719513) (lf 102762089264516544363790356) (lf 139104127590573)) (node (node (lf 120409073868947) (lf 16912523388) (lf 120409073868947) (lf 120409073868947)) (lf 140200686117047) (lf 119311307448473) (lf 7852564565)) (node (node (lf 127005875314855) (lf 10201333784) (lf 127005875314855) (lf 127005875314855)) (lf 8412670172896167501956) (lf 140202699612367) (lf 140204578693311))) (node (node (node (lf 1417349) (lf 3473719) (lf 1417349) (lf 1417349)) (node (lf 846777897163571348) (lf 138551887888456) (lf 846777897163571348) (lf 846777897163571348)) (lf 6375989319) (lf 66527500509225)) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (lf 9150449853405433495704) (lf 990910679573102740) (lf 140203907735759)) (node (node (lf 12684894365) (lf 15436144742) (lf 12684894365) (lf 12684894365)) (lf 1581121) (lf 138003676373211) (lf 8121147481)) (node (node (lf 101716168335497) (lf 125355600674856) (lf 101716168335497) (lf 101716168335497)) (lf 127008023109831) (lf 15504007363) (lf 8523620417))) (node (node (node (lf 1695903) (lf 3424585) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 136353804124246) (lf 105015642742935) (lf 105015642742935)) (lf 62127843434569) (lf 128108474212521)) (node (node (lf 84628054252196339615170568) (lf 3506553) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1423172670715232284) (lf 999917878962176150) (lf 132507192074417)) (node (node (lf 12819112095) (lf 12886089792) (lf 12819112095) (lf 12819112095)) (lf 869299194305052832) (lf 53332555816989) (lf 1040507)) (node (node (lf 15906349229) (lf 131953475846196) (lf 15906349229) (lf 15906349229)) (lf 99135754527527676485877768) (lf 130307766132901) (lf 3482023))) (node (node (node (lf 12013723795) (lf 3424599) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 126459138850916) (lf 66524279136281) (lf 66524279136281)) (lf 14430150867) (lf 1941613)) (node (node (lf 119309428007061) (lf 1187973) (lf 119309428007061) (lf 119309428007061)) (lf 139100905971885) (lf 66526963769429) (lf 1007699)) (node (node (lf 106113677910173) (lf 16107315312) (lf 106113677910173) (lf 106113677910173)) (lf 1459221259950293061) (lf 1135028616763703452) (lf 114852565098911132447113276)) (node (node (lf 132504104607919) (lf 139650191573046) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 128108608643239) (lf 3260687))))) (node (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 7084346957107568115856) (lf 14631256154) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6107537483) (lf 127008828350631)) (node (node (lf 1220629) (lf 3391835) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 131956831289446) (lf 66524279119913) (lf 66524279119913)) (lf 14430134467) (lf 7315693645)) (node (node (lf 7969822186296669536392) (lf 1523845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9298023808193998979228) (lf 66526963769417) (lf 1859795)) (node (node (lf 864779649745617040) (lf 17046683665) (lf 864779649745617040) (lf 864779649745617040)) (lf 117111747289283) (lf 53332690034775) (lf 139105000063196))) (node (node (node (lf 110512261243017) (lf 3506473) (lf 110512261243017) (lf 110512261243017)) (node (lf 1387172460931489812) (lf 136352327729216) (lf 1387172460931489812) (lf 1387172460931489812)) (lf 15906480331) (lf 66527500754985)) (node (node (lf 7822122132367603810436) (lf 3539301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288703145) (lf 119311307530437) (lf 1135037413527748780)) (node (node (lf 1286173) (lf 11275395112) (lf 1286173) (lf 1286173)) (lf 140200551866551) (lf 1117012018962530456) (lf 8121147495)) (node (node (lf 1384489) (lf 138548666662936) (lf 1384489) (lf 1384489)) (lf 1468220762757857351) (lf 1004422578034032798) (lf 140203706269886))) (node (node (node (lf 918828892453732484) (lf 3277119) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1396180759832100919) (lf 125358553464916) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 14966989007) (lf 136905372803303)) (node (node (lf 118208171532435) (lf 3391859) (lf 118208171532435) (lf 118208171532435)) (lf 105015911276699) (lf 103367511432038939215151126) (lf 1144046262788341934)) (node (node (lf 8117414157133615939732) (lf 10200743953) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362477601) (lf 138003676356763) (lf 136904835801273)) (node (node (lf 6789194545579406164104) (lf 139649252048936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 1603345246266916965) (lf 8389533761))) (node (node (node (lf 401425) (lf 3211601) (lf 401425) (lf 401425)) (node (lf 855784546461073558) (lf 126458467762266) (lf 855784546461073558) (lf 855784546461073558)) (lf 132505178595533) (lf 9150666052579048063176)) (node (node (lf 101715094462613) (lf 3416479) (lf 101715094462613) (lf 101715094462613)) (lf 139101174472891) (lf 53332287348821) (lf 1085498367919587536)) (node (node (lf 12819095703) (lf 14362001425) (lf 12819095703) (lf 12819095703)) (lf 14161584323) (lf 53332555767837) (lf 16980598971)) (node (node (lf 12819226791) (lf 105565330604086) (lf 12819226791) (lf 12819226791)) (lf 119311039013063) (lf 1044961022799544484) (lf 3211529)))) (node (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 12282405043) (lf 16107651184) (lf 12282405043) (lf 12282405043)) (lf 120410282221763) (lf 1044962122311188646)) (node (node (lf 46732801187861) (lf 3162463) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023577) (lf 136355548954736) (lf 66524816023577) (lf 66524816023577)) (lf 8043744303020015894674) (lf 68726792429645)) (node (node (lf 155033153011739) (lf 14362386518) (lf 155033153011739) (lf 155033153011739)) (lf 1432213955031851038) (lf 119311441764553) (lf 8389599349)) (node (node (lf 125906229502117) (lf 100065759117336) (lf 125906229502117) (lf 125906229502117)) (lf 125907840344261) (lf 69825364451415) (lf 139104060407996))) (node (node (node (lf 237585) (lf 3424565) (lf 237585) (lf 237585)) (node (lf 103915996995749) (lf 117661166649416) (lf 103915996995749) (lf 103915996995749)) (lf 14832738501) (lf 62129454227497)) (node (node (lf 30238650343447) (lf 3457383) (lf 30238650343447) (lf 30238650343447)) (lf 136901614280873) (lf 121510599237781) (lf 8523751535)) (node (node (lf 4093878293) (lf 12886007872) (lf 4093878293) (lf 4093878293)) (lf 140200551833759) (lf 52233044189267) (lf 8523800663)) (node (node (lf 1333122668064743432) (lf 12483625000) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 127007083520195) (lf 9371950412022486253726) (lf 8523849825))) (node (node (node (lf 1302673) (lf 3260741) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 138552693194836) (lf 105015777091763) (lf 105015777091763)) (lf 16040714443) (lf 136904835915945)) (node (node (lf 7895918115861830975622) (lf 3539315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1126004373065261210) (lf 119311441748119) (lf 1974385)) (node (node (lf 2080595991) (lf 12080021521) (lf 2080595991) (lf 2080595991)) (lf 106115691389105) (lf 9224371956933029609626) (lf 136904768684216)) (node (node (lf 8560118009301034123400) (lf 109963242962996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 40136939708425) (lf 130307766132963) (lf 8120967233))) (node (node (node (lf 1450129) (lf 3391829) (lf 1450129) (lf 1450129)) (node (lf 31339772813337) (lf 139652607492186) (lf 31339772813337) (lf 31339772813337)) (lf 1080978823360118928) (lf 9150666052579047833768)) (node (node (lf 119307280507017) (lf 3383707) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021037) (lf 53332287348809) (lf 1085498367650955440)) (node (node (lf 1318945) (lf 786449) (lf 1318945) (lf 1318945)) (lf 15235342531) (lf 121510733455517) (lf 1144052860663316666)) (node (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 13208400242012188368966) (lf 3195149)))) (node (node (node (node (lf 1122439) (lf 3277083) (lf 1122439) (lf 1122439)) (node (lf 12282388627) (lf 109964048269376) (lf 12282388627) (lf 12282388627)) (lf 119860459299010) (lf 62129454243941)) (node (node (lf 99516339626131) (lf 3473761) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107974297) (lf 139654620758136) (lf 101717107974297) (lf 101717107974297)) (lf 51132995510293) (lf 139104396091597)) (node (node (lf 102815008776339) (lf 15436128358) (lf 102815008776339) (lf 102815008776339)) (lf 140200686117051) (lf 119311441666201) (lf 8389566565)) (node (node (lf 1026919682631049348) (lf 116558433779736) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8412634141899923931268) (lf 122610245099727) (lf 115457101795695841518534718))) (node (node (node (lf 1417361) (lf 3359031) (lf 1417361) (lf 1417361)) (node (lf 103916265447573) (lf 126457259802696) (lf 103916265447573) (lf 103916265447573)) (lf 5436465227) (lf 66528037642313)) (node (node (lf 1252047977422454807) (lf 3391851) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 136902151184537) (lf 990910679573217428) (lf 140203907735783)) (node (node (lf 12684861595) (lf 14630838362) (lf 12684861595) (lf 12684861595)) (lf 9371810785588751483038) (lf 104576584825608357357961242) (lf 7986667575)) (node (node (lf 101716168335525) (lf 117659019165736) (lf 101716168335525) (lf 101716168335525)) (lf 118211393151171) (lf 106389051217826615441096736) (lf 8523817025))) (node (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (node (lf 105015777091735) (lf 125358687682646) (lf 105015777091735) (lf 105015777091735)) (lf 8781650092566125297862) (lf 132506789388457)) (node (node (lf 13745439023113) (lf 3408249) (lf 13745439023113) (lf 13745439023113)) (lf 35738221977629) (lf 118211661586583) (lf 132507192107241)) (node (node (lf 6375858207) (lf 1523729) (lf 6375858207) (lf 6375858207)) (lf 7121298999747529801888) (lf 53332555817045) (lf 8523849851)) (node (node (lf 15906250925) (lf 12080382004) (lf 15906250925) (lf 15906250925)) (lf 57729796874249) (lf 130307497681061) (lf 3350935))) (node (node (node (lf 12013707411) (lf 3539285) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 16643981408) (lf 66524816023607) (lf 66524816023607)) (lf 5839167571) (lf 893003)) (node (node (lf 119307817394325) (lf 3211649) (lf 119307817394325) (lf 119307817394325)) (lf 139101174472885) (lf 48934106505241) (lf 958547)) (node (node (lf 53330676293657) (lf 15435874321) (lf 53330676293657) (lf 53330676293657)) (lf 1613893) (lf 139103053717661) (lf 8389501021)) (node (node (lf 132503030849709) (lf 131953610063926) (lf 132503030849709) (lf 132503030849709)) (lf 128106595131529) (lf 1612353545167495238) (lf 3162383)))) (node (node (node (node (lf 1122313) (lf 3375401) (lf 1122313) (lf 1122313)) (node (lf 1387141674337476628) (lf 12885688384) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 5436448837) (lf 66528037642343)) (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184567) (lf 102762974726248130400632852) (lf 1135039063399366860)) (node (node (lf 837756402579759250) (lf 17046741118) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200686117039) (lf 136903762026649) (lf 7852564533)) (node (node (lf 127005875364007) (lf 125354526933016) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 140202699612319) (lf 140203773386943))) (node (node (node (lf 1679493) (lf 3506487) (lf 1679493) (lf 1679493)) (node (lf 828761849185206420) (lf 139651399532616) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449731143) (lf 132506789404901)) (node (node (lf 100615985504407) (lf 3408241) (lf 100615985504407) (lf 100615985504407)) (lf 9150449853405299277976) (lf 1761367) (lf 140203907735727)) (node (node (lf 14832378013) (lf 16107233392) (lf 14832378013) (lf 14832378013)) (lf 35738356260913) (lf 122610379350171) (lf 8121147449)) (node (node (lf 128105521160359) (lf 126455112319016) (lf 128105521160359) (lf 128105521160359)) (lf 7896134315035445444742) (lf 126459139875010) (lf 8389599345))) (node (node (node (lf 1695919) (lf 3457353) (lf 1695919) (lf 1695919)) (node (lf 855785096552530086) (lf 138552827412566) (lf 855785096552530086) (lf 855785096552530086)) (lf 62128917192777) (lf 136905372803273)) (node (node (lf 84628054252200188107210760) (lf 3539321) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1423205656265465884) (lf 972895731106496662) (lf 132507057856721)) (node (node (lf 14966595743) (lf 13422362641) (lf 14966595743) (lf 14966595743)) (lf 869299194036617376) (lf 68725718605909) (lf 8523833435)) (node (node (lf 1062952877965025444) (lf 136351522422836) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 99135754527527676485861384) (lf 128108474179749) (lf 3514795))) (node (node (node (lf 14161207443) (lf 3473751) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 131956697071716) (lf 35737953542185) (lf 35737953542185)) (lf 14698586323) (lf 7584194661)) (node (node (lf 119307817394313) (lf 10201636888) (lf 119307817394313) (lf 119307817394313)) (lf 139100905971869) (lf 53332287332377) (lf 1666398940256174162)) (node (node (lf 106113677910169) (lf 16643981329) (lf 106113677910169) (lf 106113677910169)) (lf 1459221260487196741) (lf 1135028616763637916) (lf 139105067180253)) (node (node (lf 106114751766697) (lf 12886425664) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 131407277777095) (lf 3326223))))) (node (node (node (node (node (lf 1597575) (lf 3408153) (lf 1597575) (lf 1597575)) (node (lf 8855234388183685070992) (lf 1523808) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6107553867) (lf 131407143297191)) (node (node (lf 29139004497941) (lf 3440987) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 136354877866086) (lf 66524279119897) (lf 66524279119897)) (lf 14430134419) (lf 8389501005)) (node (node (lf 7969822190145161576584) (lf 12885991488) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1564735) (lf 53332287234073) (lf 1859763)) (node (node (lf 99517413531813) (lf 17046839422) (lf 99517413531813) (lf 99517413531813)) (lf 125907840311491) (lf 69825498701915) (lf 139105000063164))) (node (node (node (lf 6198790635083801870468) (lf 3522857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103916265447603) (lf 138551351017536) (lf 103916265447603) (lf 103916265447603)) (lf 14027432133) (lf 57731273269289)) (node (node (lf 7822230220957683957892) (lf 3359079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288703129) (lf 121510330785989) (lf 9298240007367613317292)) (node (node (lf 2214830107) (lf 12080701492) (lf 2214830107) (lf 2214830107)) (lf 140200551866543) (lf 1117012018962432152) (lf 8121147479)) (node (node (lf 1333096279248805896) (lf 139648178307096) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 1468229558850879559) (lf 1144036915530088606) (lf 1148555359906676926))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 11437512784544570728470) (lf 126458065109076) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 16040730831) (lf 132506789404873)) (node (node (lf 118209782145171) (lf 3424627) (lf 118209782145171) (lf 118209782145171)) (lf 855787295844221082) (lf 103367511405016791359471638) (lf 1080995317645164718)) (node (node (lf 1302559) (lf 10201735192) (lf 1302559) (lf 1302559)) (lf 106115691421881) (lf 9224371956933029675210) (lf 16712007896)) (node (node (lf 8560118009301034123428) (lf 100067638165556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 1603340847951945796) (lf 8389402689))) (node (node (node (lf 663569) (lf 3244369) (lf 663569) (lf 663569)) (node (lf 1515577) (lf 131956025983066) (lf 1515577) (lf 1515577)) (lf 132505178595529) (lf 9150666052579048063144)) (node (node (lf 119307280507029) (lf 3441021) (lf 119307280507029) (lf 119307280507029)) (lf 103916399665325) (lf 48934106603593) (lf 1085498367919587504)) (node (node (lf 14966579351) (lf 14362484822) (lf 14966579351) (lf 14966579351)) (lf 15235326147) (lf 105181121531399715726917660) (lf 17114816731)) (node (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (lf 128107132035271) (lf 1062975421309026468) (lf 3227913)))) (node (node (node (node (lf 1220741) (lf 3522841) (lf 1220741) (lf 1220741)) (node (lf 12550840499) (lf 16644522104) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 1243039678521868309) (lf 3375457) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 66524279021593) (lf 138554572243056) (lf 66524279021593) (lf 66524279021593)) (lf 1744981) (lf 139104396091621)) (node (node (lf 87421711769747) (lf 14630821978) (lf 87421711769747) (lf 87421711769747)) (lf 106115691405495) (lf 136903762043093) (lf 8121131109)) (node (node (lf 810742502202318980) (lf 12483493912) (lf 810742502202318980) (lf 810742502202318980)) (lf 125908377215173) (lf 69825364418639) (lf 2089087))) (node (node (node (lf 630801) (lf 3473717) (lf 630801) (lf 630801)) (node (lf 103915996995733) (lf 119860189937736) (lf 103915996995733) (lf 103915996995733)) (lf 15906480325) (lf 66527500738633)) (node (node (lf 47832447000599) (lf 3506535) (lf 47832447000599) (lf 47832447000599)) (lf 136901614280857) (lf 119311307415701) (lf 69826572574823)) (node (node (lf 6241361941) (lf 13422878792) (lf 6241361941) (lf 6241361941)) (lf 7084410014100092207262) (lf 51133398278219) (lf 8523800631)) (node (node (lf 10920940896786848227336) (lf 105564391079976) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 118211393167559) (lf 6510338129) (lf 8523849793))) (node (node (node (lf 1433745) (lf 3342661) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 139652204838996) (lf 101717107957927) (lf 101717107957927)) (lf 14966972615) (lf 128108608430249)) (node (node (lf 7896026205551489900678) (lf 3277173) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1126003273486450842) (lf 122610110881991) (lf 7584211053)) (node (node (lf 4228112411) (lf 12080783412) (lf 4228112411) (lf 4228112411)) (lf 106115691389089) (lf 9224362949183415074970) (lf 136904768684216)) (node (node (lf 8560118009301034107016) (lf 116560312827956) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 44535120437257) (lf 128108474425541) (lf 7584096321))) (node (node (node (lf 1712273) (lf 3424597) (lf 1712273) (lf 1712273)) (node (lf 66524279136309) (lf 15301640288) (lf 66524279136309) (lf 66524279136309)) (lf 1080978823360086160) (lf 9150666052578913616040)) (node (node (lf 119309428007063) (lf 3408255) (lf 119309428007063) (lf 119309428007063)) (lf 139100906021021) (lf 66526963769431) (lf 1085497268139327664)) (node (node (lf 53330676293663) (lf 1187936) (lf 53330676293663) (lf 53330676293663)) (lf 14161633475) (lf 139103053766861) (lf 2072701)) (node (node (lf 62126769446953) (lf 12214599734) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035269) (lf 1612353545167503463) (lf 3244301)))) (node (node (node (node (lf 1237127) (lf 3326235) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 116561118134336) (lf 12550824083) (lf 12550824083)) (lf 1679437) (lf 66527500755045)) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297269) (lf 139654889193596) (lf 136901614297269) (lf 136901614297269)) (lf 64327135043605) (lf 139104396091565)) (node (node (lf 120407194820755) (lf 16107217008) (lf 120407194820755) (lf 120407194820755)) (lf 106115691372719) (lf 136903762043033) (lf 8389566549)) (node (node (lf 100617059377319) (lf 117657945423896) (lf 100617059377319) (lf 100617059377319)) (lf 8412670170696942895236) (lf 140202699612375) (lf 140204578824415))) (node (node (node (lf 1679505) (lf 3408183) (lf 1679505) (lf 1679505)) (node (lf 103915996881045) (lf 131954818023496) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 66528037642281)) (node (node (lf 87421443301523) (lf 3441003) (lf 87421443301523) (lf 87421443301523)) (lf 136901614182553) (lf 972894631594852500) (lf 132507192058063)) (node (node (lf 14832345243) (lf 1106016) (lf 14832345243) (lf 14832345243)) (lf 9371810785588483047582) (lf 122610379350227) (lf 2039929)) (node (node (lf 92919941079177) (lf 119858042454056) (lf 92919941079177) (lf 92919941079177)) (lf 127007486173379) (lf 15504023779) (lf 8523751521))) (node (node (node (lf 1695879) (lf 3375433) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 126458199326806) (lf 101717107859607) (lf 101717107859607)) (lf 1712209) (lf 136904835899593)) (node (node (lf 31338296188937) (lf 3449251) (lf 31338296188937) (lf 31338296188937)) (lf 68723839311925) (lf 122609976533143) (lf 132507192107217)) (node (node (lf 10805829787) (lf 1523857) (lf 10805829787) (lf 10805829787)) (lf 869299194305118384) (lf 53332555817037) (lf 1024123)) (node (node (lf 12684992677) (lf 125356405981236) (lf 12684992677) (lf 12684992677)) (lf 99135754527527676485877828) (lf 125909316706469) (lf 3416479))) (node (node (node (lf 14161191059) (lf 3359063) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 16912449632) (lf 31339772715033) (lf 31339772715033)) (lf 6107603027) (lf 909387)) (node (node (lf 101715094446217) (lf 1106053) (lf 101715094446217) (lf 101715094446217)) (lf 139101174472877) (lf 66526426882073) (lf 1007735)) (node (node (lf 87045020344130017658339344) (lf 15436226662) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 55531042054213) (lf 1135028616763703500) (lf 8389500989)) (node (node (lf 106114751783081) (lf 136351656640566) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 131407277777123) (lf 3211535)))) (node (node (node (node (lf 40134926082057) (lf 3408169) (lf 40134926082057) (lf 40134926082057)) (node (lf 1387172460931514421) (lf 125357211287616) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 14027432139) (lf 62129454243913)) (node (node (lf 117110136316053) (lf 3424613) (lf 117110136316053) (lf 117110136316053)) (lf 101717107875993) (lf 102762974708232082422267924) (lf 1135039063399366828)) (node (node (lf 981871590655615122) (lf 1105937) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117023) (lf 136903761928345) (lf 7852433461)) (node (node (lf 819750800968704134) (lf 126454038577176) (lf 819750800968704134) (lf 819750800968704134)) (lf 47834058006599) (lf 140202699579599) (lf 140204511707358))) (node (node (node (lf 1417373) (lf 3522871) (lf 1417373) (lf 1417373)) (node (lf 846776247694688404) (lf 117661971955796) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449862223) (lf 136904835916005)) (node (node (lf 118208171548823) (lf 3441009) (lf 118208171548823) (lf 118208171548823)) (lf 105016045559987) (lf 52232641470535) (lf 140203773452495)) (node (node (lf 12684861589) (lf 16644104312) (lf 12684861589) (lf 12684861589)) (lf 35738356260897) (lf 121510733373595) (lf 8121131065)) (node (node (lf 101716705222821) (lf 131952670539816) (lf 101716705222821) (lf 101716705222821)) (lf 8486430125394151096454) (lf 1876069) (lf 8389599329))) (node (node (node (lf 927837191354318982) (lf 3490121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 855785096552530070) (lf 139652339056726) (lf 855785096552530070) (lf 855785096552530070)) (lf 101553901283135817486237712) (lf 136905372803241)) (node (node (lf 84628054252200188107194376) (lf 3187075) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115557187765) (lf 999917878962077846) (lf 132507057856689)) (node (node (lf 10671579287) (lf 13422960712) (lf 10671579287) (lf 10671579287)) (lf 869298094524989600) (lf 51133398294557) (lf 1007707)) (node (node (lf 11879702695) (lf 138550545711156) (lf 11879702695) (lf 11879702695)) (lf 114912455614661) (lf 130307497435301) (lf 3547567))) (node (node (node (lf 12013756563) (lf 3490135) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542169) (lf 136354743648356) (lf 35737953542169) (lf 35737953542169)) (lf 14295916739) (lf 8389533805)) (node (node (lf 6789122479188201341064) (lf 11275378728) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7084401006900703232156) (lf 66526426865737) (lf 2056419)) (node (node (lf 106113677893785) (lf 16644186232) (lf 106113677893785) (lf 106113677893785)) (lf 112713432342723) (lf 9298154428528259072156) (lf 139105067180221)) (node (node (lf 132503030833321) (lf 13423296584) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 131407277777063) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p2431402 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b25fec361077d2fee14b874c97f3046c1684bf78d22011246ec2f50f11209e46e81ad0fbf1f7c413482191ae20825adcb5b11352fd644d85c897e72dbc58e4bf1871e17825f7c6950ddd2fb6347878697d71a545e34be986362e125a2cb45115d2aee55d886e97cf0e842f84bb5861e2ed25f2c19b0c152efe1098325177d2f8e2e48be19792207a5efc4510dd92f762cf8bdb8d7e1e7a5ecc3b30c112dee3d08b7b0f452f5e0f2805e95cf2b9c4754bd58c8a1d1a5e9c39d0bd92f4638f8b1690830a5c3a542dd90820b725e7c2a90e952f36472882a979721645e4c8e511392f1e34b8044978b2b4c40e480d913220325e1c65d0e8d204646f88109783198c5b044a18906165c2a5449b89361bd42504bbf8ed20b2a409c8e110252ef610982e505952eee17a829106b12ee6101835c976f0bac1654bb58426097a5d9c2370bcd2ec657e85ee975f12cc3808784975b0e440224bab88ea127a5d4c20d052e097a5d3c82f174b06b4411c7db10452e8e37e8ba1905223b44614b9f8d3601125cec64d17370acc3a44b998d6a1e825cbc5730f092e56287874c9727143c3a54b918a1e2e3e23d84dc971b144c3a34b8b95a620a2566c769062a2b325c4c89d0bde2e1e3eb88a8970b0834148825e96ab2d544114b838b3213825c0c20306bd2dfe3ef883296fb0acc10181cc96f7168435e805e96f31a3c3774b7785ee01125bac8e51056088a5b9c7dd10e52dc61ce84dc96df127c5b6c8a1118221c25b5c22316d321cc5b3c89910612d9642c8b6391ca21b25b0c2ad0e992d7e57b882e96bb1d843c34b5b91da23aa5acc5ed1642234a5abc59709c12d5646088d896a708540054b51853a1d225a7c29104c12d361d98b3696970e3c2004b49968620925a3c63f0e8d2d161ec8b438fba217a5a0c5190e8d10fe1d184c3087e17b259fc8d711e12cf6154874896770ecc30648538ff223444294b3985222cc259bc47b0a1a137259ac64716671ad43764b3185ea0d7a597c20d052e0982596c76116570bd43c34b298766192c289860d0e0a1372593c7130e852c9613582230be22c8e4148b2191da229a58fc42d00892c7638d83770b912c5e3af84770df92c4e2118b12962b11ec28784da962317942f1842f0d260112583c5e50bc610bc1c94abf88a22afa577c6c108a2017a571c6830cf12afe0f4805e892b1d4c3ab8a77157e1e245718495157e1d6c53c875714ee1d7c530875312de24dc48882ef05da0114577854d08162c3c3d34aef95c612543ad8a790ea60b043d34ae38eb629e44b787530ebe298424a893715da2b6619387a08a831aac5384495957e1d5c53b875f14c21d4c4b789110f120bbc17680450f0a109424a87090586153a24ac75b14f224dc4b7875f14c22c4457686c114e21af4539875714ee1d4c55f879d0f120bbc48882ed008a1e1434c8a6f0c2a10bc33d82eb13aa0b9450e82d30b2e294c0f3859d0b061aa4168811b0a822b6453a8b1713de09a458e89b9092a1f8443b8ae3162a2bba24ac6f31052226c11085c3010a12e45218495160d2c7613486150dee07bc2f78b1b83522c6645388ed10392c5e132825d0546033258ac6fb0dee198c3a3874909c6147c15084c5133602bc4f74ad98eb629e458887530ebe298449b896f15da1d5c53b8abf0f121af456c8a7296232afc3ad8a790eae29dc3af8a610ea625bc49b8b11161e11342a682c10f112c4e212878496231d6c53c87530f452afe3ad8a790eae29dc3af8a610ea625bc49b89110ade15c402282ed157e2c3c3d1853d05992c3e194832700bd2afe55f8217126e244400587090ebe29843ad8a790ea6166c2078551161b0b143d14abf8eae29dc3af8a610ade25bc4888571008a0bb43a98abf05912c2e24c839d06ea0dca55fc75714ee1d7c530856f12de24442b8804505da1d6c53c8937062a0ca41928327143a017c4f78aed157d2c263e58a7296071aec3cf4abf860e1d5c53b875f14c215bc4b789110ae201143ad8a790ea61e7c35486bf0d7629c453987530f0e1a6c0ec8a6f0c2a2c0c1338269157d2c1e37d86f310d6226c2e183771462198c3a3874909c6147c156849d160b266c04589d496071bdc580c2450bde2bfe41d8afd918222b229fc53f059d2bee19485a10f4d2be608d854a95ef1f6c4504af5815e091a579c4c5093a2bc6573887695df0e845184aed8b3a166c02f4aeb8fae21b424e4ae989322b9e3f0886a95cb179c2f08659031d2b8e37d86f710ee229c26185ed15c3138c56fc6130e8d2b76245848900152b6e2b780448fef085c00547ed8fee1f4e01887d30fd92b663ab8a7705ca1f2c50e4ad78d5617ba56ac8d50fae20ac5654ad391da20d2568c8d3159f1f8445385ee959b083c16f82ca95971c4c10f4ac98e0e2aba563c3b309b12b161bb8a3095871cc42f64ac1881e0dca55fc23913a92af63fb804a95771f644734ab991862ade47688d2956b0e742f84ab3890a121c0054ab181821372557c19b0c192ab61c484b69557027c25b4aa985022792553caa714a614145164aa789de13cc5184aa59546279414089c6954709bc13a89ca95432a8453f8a870c2a2a32550caa114f6187453e4aa18c2e18a45424a9d953a2a7c51f84ef14852a7e27d84e914a52a765258a5b09ca29d254dc11d0002011254cc00f00e604cc08e804d0089) (ReplayFast.packedGroup 6 0xb3c4ab4d3d8822154269dc76512ad34e63c0867b0d06260c01b80330f0e1e343b18a99895a15e23c0ca990d06260c6818a990d06260c33d878112fe1c3c16980d3010a138c01988fb129e02a414384ad043a20ac3eb88d519e61d0c39189871a6f1d843c24cf38cfa25ec3098cf295331e044bf870f05a6021454c894f050e087441787db1142171430986170c5225dc4bd8b331a6b261c699c7b312dd2a6654c8d1a9a331d5c3bd4a9985ea1f66691895a8f03034c04284e300a200dc01988fb0fb2259c2878cf712de258c05480a50e3608bc004807700e610443c085cb11421f6c438849f093611dc2a9856312d634644c147818b7e01bc036867b0d0619f44c1897b0dde341432287811a491f6616980d30b7e01bc036803311f61f6454c867b0cfa25ec3778d050c8a12b43c080a9014a08bc00480771a4b16f43854a9992de0b4c3ec8a990e3a340c4a74abb8822153a54cc0d305a61f6425e85bf006e00d454c86130b8a226c3f088a71576257c29184ad1a4a25dc32286a10f0a1d846354d258c261cc45f34abb8c26349432e864b12f62b5c4bb4a99806623ec54c8abb0b8a22843ed882f1a5a1d22698c3a11a5f1acc2f64d2d85a602141338235043a253a55dcabb195718cc30c897b129625dc5ce8b3312b61eec4c34abb8c2600cc47d862b1533257c28c80a9046a1d223ecc0850b7e138c037806d006e00d44c186a50eae1c54341896f1576258c28c895f1532239c3ec889f0b8a184c3158caa953312b434187150eae01bc036806b006e00d43bd87c70f861eb42ac895b12f6261c4b586eb0dde1d9c3a2835d062a1e7454c8c8e957711d42b1849d15761dea695c7690f4134a60578946994701b403587350e5a328a693c297041a08e2692c5130c96259c39889769a471f344b74d21860e347e66c835a9a3b0a441af4d1b998a260a68cc7630a9d345e108800a9a2b19143a44d1381ba344641a8d0f91da2012686c06f00da19ec33e8caa9a171f144bd4d098e5a1cc44c389771a0f19145994d0580de01b4028804f0f0a1bbc37587610c8a1b2a681c2eb12ad34060ba895a99ff083c4ab4cfd864a255a67dc7630f0933e636687c318d6260c3b3856b0f0933de289850f12be0ddc4b14cf58eca0b22679c06f00da19ec3774cf18e1e19f431485c299df05c404380d88fdb1fb40254ced815e0922675cc0307ad33a615681ce99cf01b4035828104de32b44ad4bab81162eaa672c8ad015e1f6c41d824899c71c943a14ad195a21d0a670c7e1114e337e35985ee966701bc0368b3299bb1aa42f74cdb8d6a1baa66cc2e512ad2b5656a87428fd71fac0184cd78116088a66acc9f130d334e037806d0cf619f44bd86ef0d6a184c2f6897699a31efc4bf4ccf862a0b22666c31506b5332e27185130a3e259c4a38cc988ea331e045849c998b1efc4b74cc38c9e0a3c4a54cc186ee170a65fcb6f0b8532f61ce837507f532ee46a8cb98fae22742e24cb78742130a65ac6830b8932ce4698cb18fc232be46186fc995b32844a94ca5994a236a655c6ef12f532a6309806d12e631bc653c62912f532965b9849c9947254c4c38ca186360d7264fc31512ad3276045822099370ddc64cc5c3192f2db424c4c9596be1712649c6f101160a0c1114c9186c610841cc4c8f88fa152a5cbcc8d16ee1a545cb4c8d8f121e1c2ba8bea991701ec0654c89833607325bbc2f916ed321e21584270bc1321614c825c99071e7c3d1831f157d30ae1dd8c2a990310b41c94c7f890a0ee463e860909c21ae435b80c900bd31f61dc86090c1a1ae40cf4c7b9462144c5294c79885a0e62629cc5318ee26c43168a3298ef18e431589ba98eb1ae43764c39987224944df89b100be187c35f89bc987331d431c8627127a30e45424c75925e28dc02f86210d7e28d2639cc730d761ad402f8925126624ec2898627125d31ce4a589670a26257c31c862712f61ad44bb4c71802e006c270893298df00d401b806f0d4a1bba636ca3d0c662a0a629cc5314f9317662c86990d363172635c97b18d31edc4c34c6798ca184c62f806d00de257c37786330d1e25ca632c6130022004c48486270c66318e48a891318c316dc2f24c5f98b21a5c34a8c5d95b6011462dc2f90f1131663c2878705ee2b6a62bc283003e037a62aca5f0a1e293a629ca370c6626fa628cc4f146a18cc4de4c4f8c32186c4d84c4d890615442a384e100f215c408e4c4b82b205941ad4adb8ae22b6a624c7c30f6e2a4c3b08a94988f113422086ec988b0c7435e87a498871aec23386ec98830c6c61fc7610f4530f617a823a98771c1425b4c398d7e017a61bc6b50c1130d65d38222971f14445c74c338c8e182a5e3c13d08622f1a618c20306ad30be1c185e4985b07f40e7485d91822172615c6b70c1130a65b188d4984f075c0224c2590e6172c3ee88a298470abc3a54c21855e1d225a2cb450bd9307e5b1849a983b1f8443b84c2983723b44714c198fc2229c2f84c1791da226a43dc8d710f52c6658c81ac982b2bc42614c1391da21da608c1ef0361303e590889a908b1fec45d8844981b062c32a85e2980f0bf417d8c0698170e842f64c09854a2ee25c0c2a51701301e34a8044911b237c4464c05841e0b7c11c47fd854a080c1aa47d580961f543fe4c03914e23b442b4c0188f2161429a4bff903a)) (q (ReplayFast.packedGroup 6 0x355e3a58347009e01341758841065d34365c58d0d0b8a226c3f088a711d60f4c2df806f00da01a401b88fb1a122ccc3768c6f12ee1aa43b085ed073a0e844af85190a3e0fec4b1894707320d940458367129e33fc3854d5186ee1262475c8eb12dd35166a98b1c91d72e2c4c3872d0eb616243db897b1a1a171445087db105e226c3f088eb00de01b403586ed0d521e5418387bb0e92256c13382a906b6253c65ec2d3043d2e2e5c589870e5a25bc3db897b0cba35444af85c5181e34c25c5cb8b13061a0c2e2889b0fc2229c65e8cf992f6334e3e1896e997b19746a2895e97171d845c585c50cf619f43c2897b1a1219744af8b1d12c6334c2518d5708f225aa5c5c4e311361f845c58d090cba19144af89771a9e11cc23a847912c6355c4b54b8b971625ba651c47509312e2e3b080350b7e00dc35087850aa625ec44e87d71122226c3f088770e8a138c5c589630a3a14642b5894712be25ac22e84790b0a16d40ba8d591946256a5c5c55311421f6c43887450f0216fc271803511f611d424c837712be198c665894f19fe064411e43d38b7e138c01b803507a614644b1896f171632f432e897b0d4219f42e288a10fb621c467c8c6a997b32f45c583d30a32258c23a896f0b7e138c037806d00d200dc01a8d0d0b8a226c45087e10fb6229c4388d49093e154c2b1837513060fec3b0839d0f0a1a846848b330dda25dc35485ec97170f4c28f894712de184c65e8d631aba160c2c2896b0ece359459987490f4625dc13383070c36252c15082ad12a6253c0578b8a9acb184c65e83d312de358c6ae858512d61d9c2c1851f128e25ec3168615129625dc6b08953015e1d243d18267055a0c1c4a78b8b84462e2c1234d6180da01a46b04d638c2601b403487351a121cc44a9897b12ee18b44a58d61854232226aec613197a0f4c28c896308ea147c4a384e31aba25ec599874912ee099c30d894b05420ab44a9894f015e088c2628d5f982620a26aec4e307a614644b18613197a25bc2df8037006a1b343508d5d0ea61d5c4c189570f0e1e1417582d30aa6253c6a48b690449357623a8caf0fc221ac67ccd490aa6158c679cd37130532f64b78c6b07a625bc4c385890e5a14644b1847509c601bc0348d0d19e621ac43887e10fb621dc45084c3197a172a679c4e30a32258c4c3896f097a014402685ab08ea01bc0368069009e00dc0198d49093e154c2b1855506ea260c4b583fb0ec61bb43c486cb075a1eec208895b0a8e15341728cab891604721e9c95f12de0f4c309862b195522ce3dd895a87a7257c1e9847912d61bec37c847309c633cc4b1896f097a01bc0368051009a33e44c385ab0f6e25ec6a885c511361f8445388b31a62357435486ec9abb19e42018d450ec6356e2b5854699f3257c1e9847912d61be423984e319e6258c6ab8cf912f52d6e5ad85c49aaf1d9c28e894712be1e042df84e3009a00dc01a803311f6355c352856b09721e241ca836306ce00242a7870b058604726abc06f00da1bbc375865f0c8a1aa44a58977003e0e842f688a70fc2215c44d83d90b8a0dd434184b90ad6260a67cc3d308f225ac2718cf312c625bc2df8037006a1b343508cf887a7138c679896312de16fc01b803507a6334c4bd86a10cfa171444d87e110ee31ac28e894709c6355c6acc96f097a014402687cf0f8633e44ad898312d616942c28c41098a02bc4a94d5792de1cd44a987cf12b60a746514cd39a12334c4c3875b1aa235562e28d539962226a6a8c06f00da0144027867b1a1a191436586ea99a725bc6808d0909c601bc03687490c8a25dc1d08d4f0fc2226c2e2867b0d061bac4c186a91a6e334c2b588ad12d61f6c2c2887d0985353e1d08d0910ee229c2618d450bda160c6a6c7611a8f1aa43cf4d019a1201bc03687451a1a1bb42e286a911361f8445388c31a02261c5998d3e9a031d6c37e43d389c633cc4b1896f0a3a251c309862b0c3218cc4bd89771296342459989870eb6343465787e1100a226c2e583d30e92099c1598d0101bd2a6615082608f03138c0428781128e2a644b1871b1a8e145c28f896712be33ce23a8377093e21c43ed88a10b9633cc58e4d4792de25fc3c0894701f601b403587b30f9a261c69dc95b1a73327c1ae4ca991da20a254cc0851532260c07d84e30a3a144404f851b095a25fc4b3896f129e257c38787270c5e32a446a87d7113a171433d8d371a8132a659387b319ce261a54cc6831532258c28e8c2495332a64612ccc512fd2a6638a84e31a8e147c4b7896712be158c1bb8c251a911e062df84e30f0234e454c8ca912fe34ec4b74d4b855a1d226a4c4750939351e4b7871509c6143c67b89630b96158c6a14d45806e00d42df86a500de01b463786eb1a1219143548d3f981625da69dc98300da01ac3e387c312b625ec1af874518dd32a64c18715006e00d42df86a500de01b403587c10f521ef4654895b130e25ec2e2835f0dd6227413386b50fae25dc46a8ce29533034c3c08a990ec200cc47d8d3f0f112ae630b86fd1572338a54cc7811a8a2a6469d87889a63184c3228d3112ed2a6601b80331531351606987811a7202142718051009a00dc01988fb0ec61e242a984ad12c6029438d800900ee01cc20885510b5634d44bf8cf70b96350e5b6849a9a831ecc4c34d3f895a02a4052821100e6) (ReplayFast.packedGroup 6 0x8bc1af4b0b92fe1c9c388870709ca160c2a9892111f6253c5858953042a002c43b8d771b37099c6734b0b929e25fc39387110e0e13942c18553124223ec1378d7710ee1fdc4ab487788ea234c46a87e10fae21dc4368b0b098535de3e68d7712b536564b1896f0aa630743a4896709ca11d46ca8d9992e61c6c5c54d958c261c1c4b3806d00d60144490803511f618fc32b865112ee0f0c4af897b0e620e8422e84c310ee1f8442b83d706ea1f3c1b9895b00160d7c108878315c93076383896312ce25bc272804f12421d146ca82b50a3e308415182b712b6257c4a789530e3e1cd46cb819f183a25cc2f1868f1b09307623a8d8306ee25dc24c860d10d60e7460e4d97806a23ec0c74d9592c6259c4b784e5128e148c6ca8cff129d365623a871f199621ac3f088771ace230e4a987d98426255a2bfc96312ce25bc2728af30afe35cc23a8583124223ec38587d90de21c4438f871b12fe253c4b985b90016230c13382af052e251c4a98d93815e359c6c7c2491b0f21fc69cc8991079230e3a486570ba2148c048823c8fb335cc2bf870b009a01442d2853d15e6160c2a9806d00d6248447d87d91b0e230c2dc800b1b1e149469c8d9181f603bc0414d8f809a248401988fb1b1e0ad4154829d019e02a40414d8f80da01ac69c4d7f848a23144728836918725dc4b1896712de139457985830aa625cc6c1895f1afe230c5c5897e9187154c2c1896312ce25bc272897712e6360c4af8d7f0c262bcc23a87370a4a25cc4b389770e6201ac03487811b1a363c07f82671aee234c46a87e10fae229c461889d0bde1bf433885c49b1f01b4035804d124203bc65080d09b1b00242de4d878e1616dc6c385f71b17327c3d04d8990f223944624d87806e00d459986a119b21e1a661c3d30e92022c15a89468fb31c2c4b38963009a24844ad87d912fe330c2db8d7b12e61e041e9808317161d240778947019e022c14b894e9717184c5c54cc392c6259c4b784e508ea014449088fb12ee1cc466185b9078a002c6c3895f0a460e84261887710fa1f843ed886b115a3524042808301de1d2430985f09b0f01bc03680690cae0fec2e986ef1b09330e4bb896312ce13944b98d8312be330c6bf4d858f9e25ea6c1c73108ea0e841bb84c315e212626bfc06f00d235fc6c0c36d06ce0fea6bfc06f00d20144490803711f60f141cc83fa9afb184c30d874912960adc15683d3128e022c4a74d7b924223ec2dd800a9aeb08342d6c5b70e1515fe028804d006e00cc29d857f0ec216b26b4c6ed0dde1ad434789770c2e25ca6b2c2d3044132b6309806f00da01ac17a835f06b60a943ce894b0dda35a2579c96312ce35d44bf84e90e222bcc23a85830aa601440268037006625bc2d585810f9a256c6b28947195a35dc46988d50fc21f5c43b886d1ace35244a9808b17d2253a656c06d00d6099c13d8cac9aef1c9c037806d00d61d0c30987c912f61bb4377879d0f060d6a6b2c4e90e4e1c4423a806f00d601a40838101054e0ac41338085129e252c6a4886b10da1f843eb887711aa130c593839d0c2618ec6b24d758e962bcc4b389630b06154c0358069006623ec1338d75129e35dc4a3810105460214053895300121cd43a389630e3e259c037806900a2248401b88fb1af60e6411188310fba21cc6a484e712be192c1e283f89af711d432b863f12be25dc27383a1182b30546a44d779aea253c38f826708ea13ac0458d4910d621b443888730fc21f5c3ed87dd10ee207c45088311ace254c14e82a112b6252c3a38d771926130a6bbc6131aee25dc325864512be25ec00f8c109aef184c1ce806f00d20e844af865707f225cc1ba85c89acf1cd46b34d7584ce11d44208d6b055e0ab41548953128e252c4ad80af09d6131443b887d0fc21f6c40e886b115a1d1c6ba895f003e35dc4b9871b1aa135de3098651182225ea6bac61300de01a432b864b12e625dc38d84990be235be1ba839d07f1330e3e7865d12f52bce4b389630b06154c0268921015625bc2728af312fe35bc3a5894f1aea099c38f8947019e022c14e8d4912b621b40ba87d7100e0362579c96709ca02ac23a806f00d601a4388872715e61314042887719861f844a7886b11a6022c24c87cd128e0dd44ad81090562099c4a58d7b164d35d60358069006623ec6ba80b90546029c0844d758156258c4b3847500de01ac034804d124200dc47d895301a21cd400480710212099c124883d0fba21fc26284cb09ce0e744af83ff0cae0e641fc4d6f80d601a402689211aea330c4bf8841019e0abc0844cc38156259c23a806f00d601a402689210e221c9c27484c510ee1f8443588d309320dd466180cf0212099c1558d7c99870dd44b384e90e4e1c446bb8211001202e44a38d7f1986257c1bb8973047a062c4a5828f1add330e4b3872700de01a4028892108020fe430983c519861d0a6bfc06f00d2099c1498d7d8e86252c6bdc6130c7635e6200895e9aef01ac034804d124203340688295021135d60558967009a2484042807101a221044bf84e915e711d4388872715e535ce01b80330a6e15e26b8cc1311a535be31d874299fb33f44a94d6d8e3e33226b5c7270e6a25fc14b89529ad318dc4bd4d67815e13126b2c3ff12bd358e01988fb00ee029a6afc86b1abb1cd405787e110ee13126accd5f0441))) (q (q (ReplayFast.packedGroup 6 0x34026f5c50f12ce14644af84e30ec21e7c3d18b791bd625ea6fbc7311beb0e846f9c4c310fa230445685ec9bd71f3c6f54b798d5201bc03686b512ee1cc41d084c310fa230445685ed0c2618645bc4df192de15fc69989870f9a256c3b08def993e1e8a6f6c68f16b935a6037806d0c2635a26f5cc9f12b5379e28e8de69bd31aa43754de78f6625fa6e0c68f0dd509d66e0827512a631044ad4de5913220f41234de38f9a25fa44bc899112d378623d8ac69bbf002408d8d3c9bbb19f42e247d78fae20ac10f4ddb84260c946ecc7690591375e0358069055e14746df4dbd8a7a0b3a694c73504ce0ad469482468fc31f8441a82489a7701b4035831b1a170a741ae4c6980da01ac1af457f9b7a260c2bf8c2498371da43eec21305a115fe6de898318d201b4035857f12de1f1c69d457f98d236f44c187dd12ce15fc2a9806f00da01ac028804d04ce342c28c874512be25bc2d287c70f861d9c4ad897b053a0acc15486ef0dda254c4a5894f0cf61e7435a87350e320d6c4bb82d30c4e1d5c3bd8c1b1b7536f63ee857f00a201342b585a49a171d1c3ee89671b7a1cd4398895312ee0a743228d0b12b536f63a3861304ce31a43ee8051009a25bc2d287c70f861d9c4ad897b053a0acc15a86450cba254c4a5894712ee36f44af4dd58be2374e6e688a89ba313146e7c8791b9b1f5c46286fc8fbb1f74634c98718d2372e67e89829b8b0b344ab4dc180d601a4133826f04f6253c4a385111b7f027c0844db380de01b43a386130dd6194433d8dad12e533f63d6896e98d315fc028804d0ad616a23eec57f006e00cc2cb857d18d21f746d9895312f625bc67e897b12de143c3a5829d1b8536ce37887290e6625fc4bb850f1b7e1d1c326894a8fbb31a44bd8033006e165c2be896f0afe36cc3ee8cfd8f9225fa650c06d00d6328260bc6ab0bd92dc618382448fbb11ec0288921006623ec287874b0e8e1f744a582b70cc6196415682a10c9a2dc426e8bfd077e12dc00480a296e30134490803711f6032c0048071072a12da3eec50f0e8e184c3a5826712f625bc23d8dbf182e25cc32b895f08ba1f3c4ad829d056a254c4a38507003e06b440e88250fc21f7441a885f04920f6c0558b70982f25dc3a386130e96099c4bd87611b8a253c6e587a1182e256c0f78dc119f9305e1338761053a0d1c4a987870cf636ec60b8dac9b97014402786c69b8b37144bd4dc985a619ec3c34dc7860e1e826dfc50f0e8e184c3a5826712f625bc23d803311f6369c31f895f08ba1f3c4ad8bcf056a253c4a38507003e36fc41587d710b20f741ed8375073a12dc26e8071014536fe3b08037006a087c16986a10f0d36d60428db49b6731a44bd8033006e165c2be857f12de36cc4bf850f0e961d1c6df89730e3a253c6e2cbcf1b871f3c4ad4dc19b761f8440e81a89b7f184c13387610c7e195c32c897712be252c3e7895b053a0ad44a989471b7b007c6dd87e117fd36ee41a88a7048a17bc6dcc3070d521e826d9cc6912f61f244b74db1813208fa6b7c20f059109d6035806904ce09d41468953128e030428881069a5b03045c74c69806600dc2cb857d0ec215fc4b78c691a5a1e0c6d8897f0a1e35bc3a54db180da01ac39487cd12a6256c18d835a9adf11ec28787470daa197432287a112ee35bc39989529a5b1d842cb847b00de01b4026803500662d7437786eb0f3a1ad44bb87330e4a254c4bf850f0ca21d2c420829d05fe084c3858d8d1b6d31a601980370b2e15f43b0857f12de11ec634895b0f9a25fc287874b0e8e184c32e86450ca225dc4b98db10d521b545ae8db3129e1c745678d2c9b6f047c1684d2d9052226c2e48d2d1b6b0dd425b4db3806e23ec11382350e1612dc1b383949b631d1c322865112e61974309874b04ce01bc036804f009a248437587a10cf60c1c6b78953065e362c26e80ab049620d43f0889b1b5a253c611820f019636be6c6870a9b5b1c742e24d8b92ee0e742f887db915a1f6c41d82449adf01444908255049a1374385836d077d31a601b8597006615f43b08c691b15347e60b883498d3165c01980370afa01b4035879d1a3d2bce4b9897f0e26184c4bb806f00d219ac2868acb105220bc3f087db114e22842f68d6f0b9115fe01b80330afe2bcc2cb857895e72bcc2bf8963006e00cc4b785790a7631a4633897a9a87145c6114c67930e154c037806d0f661eec4bf895b1b5a1d243a386ef0566144c33d868f1296257c4b98c671a8536b62a9806f00da01ac028804f0c261974322865112be1b2c4b986eb0cf61e0c6a1835e9b5701bc03686ec9b5301bc03686450dd931a6634896e90a7214c0254da780de01a46d2c3b30c96144c1ff4da38dfa17bc5c3cb8711893686567886a9073235c41c4d9f903e06b26cec8f11157235c4554d958e36087c5af8b1c9a870ddc15482b5129e251c04585011a86171a6bbc08b093a35ce658886a96f32de44b94ca58e22140c0458ca50e8532b6036806b04ce09d4598895a967303040834b0b80da01ac59c4af3806e00cc2c0457f80a201342bf85aa90ef1ea44bf457f806e00cc2c0804d00a2169429c896312ce25bc2728af31ae6160c2a9892111f615fc3838d9512fe1494388872716160834108800b01a221dc6bb87430f9a32b44ad4d77841a254c036806b00d2099c13a80ff12b6) (ReplayFast.packedGroup 6 0x20d42f28af384522b7656e870a906b251c12a80af097a09d42b5852312c611d4271804f00a2154c1ba83e10932182443586c911da388441a48b38aa6095413a896f0ad6258c301874904ce25ec25e894f1166251c291808b16d6332a459c2b51b851fde3a4897b006a00dc2df871b0d421e1c3fb894f1986370a3fbc04f009a0a5c1758b31055a0cbc4a587a30c5a23aa301c63f1b310956490804d0afe09d44b38af30ec6389c4bf84830fee1c2c30184e104aa145c3ec8c8a8fef259c2bf8e2712fe09d4241860309c20954289895f0a2e251c2718af30ad6258c3b1804d006623ec4908051006e154c38387f712ee22cc63380cb014a16e41b8897316a63132633c4830ec6138402880371166385a5a9c71b19ee18642e488a1118221c424d808b129e0a5c175823a8fef014401b88b31af5180e4b38e2712fe0954289895f09c609d4579856b12c625bc4908051073a1fdc1b683bf0c0616dc4bd897308ba1c6c67b862b0cfa0f5c5e585c28fef0e7457982750ec6259c241857f11f624843858b5312a638542a88e1b058a1fdc1078e1f0772253c4bb89870e5e259c713897f04aa145c4a3826d04ea2bcc2b5896301161c7c3b1851312be25bc63389870d6625ec30f85ed16eb2dd44544e1580a200dc6c5c3690821202646b880896a738546c58b5284ab15fc13a89671c4e25fc579825512dd362e1b485509a7334e442f42558906136426d804d124201443a5874704aa261c63587bb17aa19744ad83bf053a0ad400480ca84ab1d1c309874b04ce120c26c84db0ec61e8c3cf830704aa17f44a989770e66362a579c9671c4e25fc13a84830afe01344908051006e260c71484db12de1eb43e3898712b61d9c69d874b056a2bca714ce2712fe259c01980370a1e160270ec61b0b91216e46b885a9bc314346f04dab813208ea41ac835048d20fe424883e8c0709d43b184830afe23ec4908051006e0ee470e85f90c0636aa713c96f1c4e35025accb5919c5389e13a857f0ece25bc6f78dfa9c4b0dc42084e0f8c2e188c4b9895f0a1a383a711c2e50591388618382750ec6387e2bf87a29c3b1c2c3fb8d3d1c3701340198e1980fe047270bc8fb1242002a5a9c8fb12422d4a70ac04d0066084c10a811c9beb00241dc80cb09c135e6106870a9a7f23ec4908d170e15339e158835495e7032c459c00900f234f213ac033006e15e44b788b312fe37f4459897f1c2a25bc2bf82751a8223ce35a8e0a84eb22cc4bf896f1a7e25cc479896b12ee185c3928af31b561aa413a896708f2161427788a71bea257a657cafd10f9229e0378069124201441ff840107020f1213ace1515e636ac35488b312fe25dc3928d3f12e6185c387896f11e615fc037806d00d211ec657827509b21bbc1ce867b0bda22a445388e511da227446985c319c60dd42828d78995f2bcc6d44b3f8ebe2ada579c8b312fe25dc3928d3f12e6185c3878e1512de23cc4b5857f1242014459f87b3130e1d843d18e0b0d521b543af878705a61f344ad82f506360c544a78ce7195e259c23d8af31bfe19846d9c3bf00120db46abc2190e1532be23c84ef156f32bc55b8742967f22cc4bf896f0f662cfc4c34ca985d60cba59fc8b312fe38544b7857f0ec21e8c70586d50f0e0d1c6fd48b39c2a25bc69f897311e615fc01a80331166261c3b087a30e961d1c70582670c262cfc35a86d512ee1e1c16983471aae0bfc4a783250e3a254c399821f195236ea59fc7610f461d2c4bd8761006a00dc3508787068e370a459c96f167e22ca6d4c04f00a21b2c6d54b3f91e638544b787b712f62f544bb872b1b5225ac2c3875d0f1e34843ca8b3f113e38544798b31129e013c02886cb1b6536a63548da90d6625da690c06d00d6348270ac033006e15f269fc033006e34fc2be4e13803e06b2707c6130c46383a708c63f0c152d2e32b8b4a9c1f2d2c4af4d3f9c1e25fc69f896f1b8237f25a5c06f00d22d2a6e0c06f00da3702707cd3f0afe37ac4b78e0d98d6382e3b0879e9c1331ac4b74e0789da38161d08e0188ba0f5a69fc8f31a7e38044bf804f00a22d1c3634e03809e01442db86c69c0325bc69f8dfd8f9225ea6f5c68f00de01b432886ee9a7f1a3c037806d1bd61a3c35488f30afe01bc036804f0066014401b89770d961bbc4b785790c261944329865512fe257c4a587250a0a37f44a78285164e236446088ad1a7e17b44b3839d1bff11ec26c4dfd8d1e01bc03686ef0ca225fc5ae82f51bf71f344ad4df98b6e062c32185e49be312745b3c87316ce08826f5c63d0ddd379e05782731ace0c2c6f2cde510fd2cc6036806b05522cc26e2c2d30f0d32b61338ce7195a253a3fcc7f9009534fe35486b51a7d34c6094810c96f318f42f04b0b851a09ec143895b12a62c2c4a748f389c625ac2bf8033006e25bc2bc857d11e6144428d851d12ce257c4bf84790b0a379c4c387610f9225ec5bc879e91e725bc2bf806f00da251c6f8897f0a32143c4af896708f216146f5898718d634c432286ef0efa23ca698c9870e5a138c4bb83a1098621f446088ad1b8a34c46d54dc5809e01443654d018e8a0d72479c72d0eba161423c84e300de01b42a98da90c8a1aa43a486ef0d1e1e0c4b98d0112a6359c43c887f11ca226444288f30a6a1e5408583071b8934063228d61052e252c4a786330e3a)) (q (ReplayFast.packedGroup 6 0x8826f7c6b505a60ddc6f78a6514e2267c23b855501162d9c24c4e338e6e1dbc5a286b513e237bc4f94e318f0a1bbc0a181d305fd38b636b8e329aff09543b0879f0f42167c2d08e311afe1d243a385170a2638b4150832f03c238fe37386ed0d2a11aa716c21b1c5a0ae26bfc2550ec21e843cf859f0b4238c42cb86130c8a194432e865f0dba35fc716c243065638b25c8c27d1b2a2e444984d7f860e0b4c19781e10dd619ec3c18c071c6e35fc71ec71f0e3a29126bfce3d14f629144f88a1f14c61ccc58b82691afd38f671d8e2904fa09ac4f24e3b935626f44d889b7136638e63998e349c6f11ec28784b49c6b0ddc58b85c315ee232236ec6dd1c6711ac21487849c631d8418e82f705f20d2402f88f717d601143c28cf788521baa12ac9570ec212f412a878905a634dc33d8deb12e60b94175895b129e1c7471886d50e921d1c133850f0a2e33dc4b189470b96022c4528b7f044138c66f589730e3a01bc03687610f421bb4192861312a609a47144e2f80be2c3c7104e2d9256278c715c05f065a38862d087a29bdf34dc36a874904ce1d1c33d871f05a620cc30c8c7b86ee2bb66e585c29067138c69b86950e3e0b4c35e86bb0ec2242463d892f13262fac045813504422bb44198a2f109211dc2aa887509392d1635a86bb0d7a1d845a28def1a6e301c71086d50e8e143c4868beb05de280a714cdcb1b59388649f8a5b00be11ec25a8e210971389e49f805e9c43014c28685a117fa1e8c70fc16509c136ce6d984e09a1f00246ab4b45968a343c6f7c90b1a6e2fac1778a0095db2bb41b7c54b0a9a0dbc2084d0f8ec21aec6878d37180e1a5423e84b9002636245f58da9826a153a687c6a90d6a1aec2bf87611a6e36a46038def097212ec23f84811a1e386e49d8915001538562e28df397c206b2687c4e31be6146470a89091222343c4874e158a32138c5f582ef140a27fc1d086191a7e38362c28a069be724645f582ef141d37be35486b50afe34dc36a867b06ea004c5f582ef14161cc46cc8def0e8e283a6f7c9ff0a32283a6e5cb5f043d36a660386950cf611cc37c847909720dd40098beb1b1212d409a854f1afa29946ccc3a10c3235026c4c363082135f65348519145d35062f68c0f0b85301e007813f17d52d164898b451a6d237e37e8d89098515fe46f87611a6e1e242bf871d12262d165f582ef141115fe3b087891a6e1bd46a08c070e3621dc5a2857e980f244c60389d69a83246460389dc968b34dc36a87610f121ad435487470e92138c28c8b45120227644eb89cd13aa2fac1d08619026a34fc2c18585191e274a5a2c23505fa0ab45f588ff0026244c48a89091222186c25c83a108fa34fc2c2890e91bf1bd435e86bb0d6a1aa44a08a9315122a0402f871b0e3a293446f89df1a821c0423e8a6b168a138c28c8a3b14ee343e1d086190b0a34fa5a2c6f10e961d1c4208c23168a099c15686130cba27e44d28375138628ec05784f50976007c0428dbb1a1e036a6a0c71d13be1c6c5268d4109660dd45a24d418e36293437a84e30a3228ec53b83a10c3234fc2c1858514d61d9c2a581610f452d16378874b0e8e308c15686130cba26944e18a3b09ea007c1d08b4491bf1af435d86b510ee250452e8a4d1526017c23d850f0b421364259874707c62ff243bc7611a6e1e242bf887708f6237c5f58cad801e004c25c48df88f604fc17e84b50a1e277243bc90d180e27422bfc9cf1216301a13ac8511306180c4bf82750afe25dc43b89870ece1ef43cf86b512f521de42889830c0621da428c60312fe15fc4b788df12ee1ecc3e4898711e625ea401c3a70fa62142059c04b01661fec45d880291bf180c4bf896f195a37ea431c8630feb237c3fa804a995b09d42b5860304aa12f44bf896f153a35044b9897f0c2e1c3c6508ce311aa239444e85c50cf633645ae4ca184ce32b465089529af712645b685c89ad70c941324d4f858a047269fc7311be5330e3638e0a95d318541bb83d716ca1262301c57f0c06330c4b78ae9009e01443638e0c99972cc44a74ae984ea330c2b589630c0625dc12a8deb12e61c6c6658ae91a2f35f46864ccb84ea330c2b589631bd625cc38d825512de139430189770aa6261c6d485890cba360c4af4ae984ea330c2b589631bd625cc38d825508ea25bc272860312ee154c3a386130cba257c1bb8ae91a9d330e13a857f130625bc3d687c7130e256c3b38dee98cf1c5438c8973129e31363288b3c983b19744534b8b8c3e0e845a9c731182d2d2e169877a95e7084c132492191f6248468b48b38a322d2a437c8d710dd180e12a82750aa6180c309863f0c8a192c4b9897b12be19f4459856b12de258c27684750e36326a56ecb6d0b85180e3018746906b084c3854603806e01442bf82750c061c1437f8d7b1bbe255a301c2550c06260c41a863f12e61c545c548358c0620d44bd88b399a6260a44fc8d7113d20d6037806d0dda1ad46e589868fef1eb44c1460384aa12f413a88fb1242154c3b1856b12de258c30187f716661d244c38589183a2b723fbc25504ea15ac4b1860312de1d8c25e857f006623ec49087490fee25cc41a871f129e0abc2918af30bca178c1c187831a7e1c2424580a5047d20d62bf825504ea1d8c4b7856b12c6180c3fb89730e92099c47d892111660a5c1578d6b12a6) (q (ReplayFast.packedGroup 6 0x97a447c7670ed6284a439ca6d0ed2281242fcb070943004c2f243c9885611aa12ac76104aa15fc57984a110e60f2400b801900a6015447b8927165e217c4368b5d191a19ec347893112721c6c715486d85ea32a242fc3c90942249c3b087a110be1b545ae82eb1255217e3b087a10d522bcc1e4893b002e00642508927165e24a4399857f125e1b7449286270bde22a447288c5113a09547208e2d00aa21cc3a487470552143c5e889310cf61a3c43689388dbb197c6a543c99c8209543b08b7b1c8215fc12a885f0d7a078471f865f10be078435e876104aa39042bf8e3f0dba1bac33d8613161e21cc2508af317220f2448a89d914ca29c451a8beb05fa1e246468553148e1c6c1bb887788ee21da1e4c76104aa15fc72084a1161e217c35e81e1065638fc5c886dd0dd619ec30983c90de21be439989c71206279c4f78beb05fa1e24646855313d20ddc43bc4f919310f263b082550afe39042508873161e217c35e81e1065638fc5c886dd0dd619ec30983c9138e240c4f389ed17d60bf464689e907971c6c71a43c984aa15fc7208b0f10be1af40f08e3f172226b442f831d0792099c13882770e96145c4c843c990be078435e876104aa1e7c720857f1c7e1b74375867b0c26160c18e830710e6128439b84bd048a36ec41b883b11da2394460889b111e207446288ad0be221b443b87830796285c48583c88797143c6bf43c98cf62fac0a186130afe1e2464685531456290c2e383cb07920f342da8345035d21b638d8b170b860ddc517485f84aa39045878af30afe1d8402f85a1063e0cb40b28e0b1c5a217c24283bf09be145c4368ab3172319445044b878e662c02559c4a1156609543a482b917222f42559c65f0e920ab44808ab290db390412a8b0f094221b432f8749055a2722436ce4104aa017c2d08af302ca15fc42f8485077e137c28b84e3162a0cb418f8b0f140212f412a857f15e612844398e4100be1684705886d08e631445c34bd196ba1bbc17d8204970f1c6c7188d7a90db1d8439b85531a6e1e2443b86d50e920ae417e8beb12221554487485f8b42382c3548165162a1d84196831f04aa3904587830710e62bcc2bf8db309b613842718517073a2ff41df836d0e162f5c5ae822d044e2d143a486130cbe21b43c2855310bd21b650f899d13760a245e8485f989e217c4d589b713661ccc38d85ed170e2c5a42fc86d18e631c438d885e98e3285c63889e898e728544f38c7185121f6a42fc377003e217c1ec486d931a264413887da90bf216442f88e5113221b445784990df217b2627ca4714ca28d44cf89bd08ee1c6c1bb801f09322d941ec4bd78d5219ec34786d50e92099c1568bd118a22f5c63887db148e28d4627899e98e327a44f3898d189f1c6c1bb801f0b862f2c1ec47db8e661f6a5ebcc5113661c6c71d4bd193e229ec51989bb0e66189c3edc7db0bd921ce72082550ec212f42cb84830f46382c63886bd00be05840b2854b0aa213842b78d8a89432bcc720857f04aa1d8425e821b0942165c24187a31c1631c458786bd00be0cb40b28db28943086c579857f0ec221cc5e8800711ee24e4328868f0e921d1c3c28b5d0a1e050c64084a105da15e45a28429031e06fc3774bd19c8209543b08b7b15e621cc720857f04aa2c3c2508b5d17231a3c5044af39c8209543b086b511e62f5432287a10b42133c30788a180322f5a439ce410afe09543b088730a1e1d1c6bf8c730c26197c16982e51c8a2e4471748738e3a39042bf82550ec2228433d878516ba154c16984a105ca3914717893b125e24d44988c4f06ee11dc32f87490e8e0a84271892909321ccc4398bd11132232a450ce410afe09543b088a11c8a38bc721801700320c945794e458d7a2b62721c71d1c5638ba450c71d0afe1d8463984a109c6145c3c48553114139063b08e398b3e2c0a450ca01114227fc30c8a0a91432284718c37713fd22862e188a1118221c424c849b08ee022c4cc4e2b927624bc49a89311252186471c4def83f21af43764c738afe12845ae868f0cf61d843c4855304aa1d1c30986d50f3e165c6bf8e3d18e628226bfc47b191a35460078013096d31ce2e288a1118221c450089ff140e28145d0c4f9106711dc6a8457f8a262f0a250cd7f0d7a1aec12a8761097a15fc2508597090615bc3d18c7100be05840b285511b161382250c57f0f06050c250876104aa35fc35d86bd0d6a0b4c41980430076075c17b8ba1000e24ec62789390ca22d143a384ab1901313e6278b909743017c2d087a302ca2c542bc4b91802e006c496892f17222492419c57f0f06050c2a984a11afe1af435d86b5043609543b082ff1066168402f88f7127624bc49b8935124a063c5bb8b970c4e10b4498871f09f211dc5a2893906ee35ea5a2c6510bd120ce3b082550d761af416984bd0f4631041a3831f0e961d2402f8c730a1e19444978929124a24c449c826b1b2915fe3b082551afe1aec35e876f0e6e12f469b81db0d1e1a5436a857f168a1d243a3826709c6145c4198e31174237bc49c8e2a9c670cb43d14e318b2e120c3d1854b02c204d454d44a18ec209546bf86bb043612f432f87490e8e099c15982a1056e143c2898e2d1c62076c3c1868f05fe38f409a84a117431cdc3b78b4509c61ad416988331c6637bc53d8a63133a1ccc0458b171742) (ReplayFast.packedGroup 6 0xae034802a9d5f3ab44d5827313113ab6144827113193aae00082189d43266405789ec89ef3a8452984f713353aa625b814109653a9e10884810e153a96063825e9d4313bc28489969c5323942778922977b08445de4df594ea296c27889a29bbf27544e884ef13b9360e020811c9a0b0044007824098ff006c00c8610898313041244c7d8c2a26f262fc9f1054626725dec099176f08f411d81d70321250e1ca84b29283146449fc64b0e9924f628c89398cae1d3249bc61b1c5124d638d8ea0926716ec63f49318b7631f2497c4851be924b63b58dde9257139c6c149278ec6317a492c6031a09002e48b800a92472434493491f9216249248dc9071245243e481891e91db246c47648e59222239246bc91911ad234648e88d0919f242446748cd92022332465c8fd1195232648988c8917723fc45d4899920a2262442c90f110924a63b28bb691ef0c3c5de405f91f6017a423c8f9108d00560068014805700340154027801a009a014c00d00510086030802080470184011405f91ee017a003c00700bd0016002805e801724f400549279266002a492c9310015248e496800a923f24a400548ed9282002a472c9370015235e49f800a91a3250c00548cf925e002a466c9270015232e491800a919324e400548bb924a002a44cc92b0015221649a800a908f247c005405580aa002a029c0530015006e00d800a803300640054015802a002a02bc0570015005e00b800a8063211c0184817908e205a025c8bb00951fc645d87f0909b22ec42647e991761fa2400c8d110011f9e46887e68ff7235c3fd488391ca2212424c8ed1105203e424880e91132264444487f913221fa390c8cf0e411bf646686fc918f232c37e47fb918e1bf23f9c8c90df9012e3fd804a80631fcc01847f18fe200c2751c733048938be3b28e2e95d31c6c5744b258e662c92186c6af0619379e39a8de69b2b18cc6ca4e298e3a38a26bdc71b1af53a8630c8c9a98ff001c63f4c7d800e31f221fc731087d2f1e0358bc6993301fc64c4ca5850e32926fac0071be9377e2458dde9b071c6c6c14c838036320a043c719010d2c1e39a8b06983b146460e4cef84fe33ba637c06d18dd3a7e3b287889d3b19645cd48ad853622b25dbc20f176d3a6e30d8dac977b1d945de4aef80362bba0bbc06302ed05e603181789d331d84581446180ce118222fc06708bd2b8e3ab8ae28e9f195c3a74e9785523012654c2a519510f2603783c897fb006c5fe4c81802632026b0c64d1ac131e60098c7898931f246244c8b802e322a237c06f08dd0f1600d83c4877b006c1de43c180360f021e1c01b07850efe00d83be872f004c1cb402b802a00aa57dc76915f511c6037847088d701bc235446d80de11b2051c00f0145029600780a4814f003c053420780da081a102c06d0409082e036820a830b01ac0c24027802a009a014c015005106060358180957f006c55f40cb802e032a066c0170199033e00b80ce833f00640cf40d1802e03421c9c013072502a600780a8841301b4104418380d6060a0d1c0190345068600c81a08733004c1cc439580260e521cdc013073506560088194832300440c841938022064a0c7c011031d38fe0358e3e9b1310846c44873911e21ca648c01319213a5632c874c9d2713dc6b34e9182861604747c04306093a1601281069d03118c1fc4e2f85ca2f1c1af482b90560c545278e2f05663a02717ce8510560c545278a430f6638bc5254e8d856638ba745c17f06bd3a2622984450dd93a1e37384470ddd3a164158315149e23864708a489d071d9472c4e819cbe292a73fc6b51a5539f67378a4c9cf7016c36448c182c60b4245cc8c1117139e60db83fa9cef0094084482d91ae20b245ac8e5116939d609883589ce716247334e6582c60b2a415ce651496397c4154e4d88f228fa5e3c787178e1e2265ec3bb08a920ae5218a4f0ed2399452589630f921efc5248a4d04060b941ab835b056239321bec8d511ca20ac65e42d986fa0f72043c08705b20882738c559148139be5278e6d8f5a290a735c6e708561bb2732ce65173539a60ae835c9ccb0acc32f8a491216258c7328a4d0f86290a733c735015e09b41248d87099139963b282e50f0e1e241ab835903aa10c409e80449cc7145c3a54e618d5a292272fc7b3148539763598a4e913b239444e8ddc9cb7293c470c7b71485212e470884a9cb30b943c34e578cc61d2272ac7c91485394e01280fe9ca333b44ca47ef8fde00c2727c0af1329211639985ee8d631c0426d430d8d62012c422830c9c9b38fc1664e4b8d121712724c3ab09b93386670889a99eb0b9467a4e478b2e1e9a721c4830e15390640280dc9c7f055c09881809c7732e44544e358ed60b42717c65f0e9138b632c87489c571eac5264dbb8f6e29226d9c6630e9f144c3a74daf88f229026bfc46707f532a60c58c0497ef0e342f0469f8d262fda34ec69d00861a7a64cc0811b5d31ce0cd825c98e331c4397873514bd31c64f5872d13f5313e4f1873514052f5e393872913d52f46545872d14ad2e46020803f0d412dee23e856b0f12323c58bc54703b604d45898044961f1bd437880af1bca2c1a199c16502d22c52198c33300b20cc2583c0af09ea131a579c5750ae60112559c04100860bfa49dc4e51945231611e8239027e0292456c319017a))))) (q (q (q (ReplayFast.packedGroup 6 0x41961b584430789418e17d82fd00892c7e3c3878505f60bf458f4c278f0e1e142f18143184d37563138dd4a0c322a42f8505f885e1e1282ecb7b0ad61e243c282ed05de10bc022505b85ae087a82cd0531451415e23a84eb01162d9c24f505586c20f12829c7c714f1414645485eea09f04dc167504d84ce088a825cfd105a1412630a8e9b126e226c16b8b2115a617bc124824502a20c32823c733171141160c585e2a0872f2445e50418e3a354c6ee503f852e0a5427b4e598e06396281ec71b06ee11dc81dcd530b8540e624a8a06a06f25bc00288e4a06b1cc42f85033852e09720aac7d302a930161538c048877057c06541558876055455e503183360a840e54bad896a12dc0a18baca05f196c816c02507f940ae1c58feaa053001c00b502789ba113c5fe502587222de2811c06700c20f744ae4dc180a2013c3658dc0a04319ec2e2501f996220a4111501d84020d6a80dc4770a69406603880a2a02f080437550158d1e298a809c4e91ecd404631489baa01f0374806c80f1101402e0e9820696ab2d540d750099ae6127a64ec27f1939401e1f18361072940163168ddca0072da424f4fa98ec63ea25cfc699173d40063b18c5c9fff00c44344ffd8cfa170a7fdcb770f113fe638084b49f9f16dc7e74ff78116127a7fac63f0bc53fce1b1842107293fc67e884b89f8b19047e24fef8a32195c1c78c3b0bc93f867f083d69fdb11dc24c4feb88f614342594fe988fa15ac25a49398a3e24e27f3c5e30bce195c1c94fe5850632727f1c38f096d3f8660988569fbf11e46e64fdd88ea130a49fc51f127d2b1e2898ac69fb7110c2364fd98a323ed20bbc1770a8d3f5e24582150e153f5631e85b70d1e178a40dc163010505de0b1854e809705dc025881a9fa706743084fd1826601cc0514fcf8c822f627e6c39d07b5116622c839f07b53f2e20f846a9f93253c002800711993f1e2778a5e9ce3158c7384fc58b6e2fc27e1c13d02113f063288b509f7f1acc5434fbd853a1d2a7ddc0851c6d3ee61c785e89f6f03040824fb5871e12ca7d9c38909653ec624185171e813ebe3a586570a4536a63b1856b0f0a1e2423e8da9162d3eb604480de9f57154c7d4c2d30f113e9e3b187890f0e1a6c56d4fa58c8e2f627d1c5891ecd3e863598a709f3f1ab45394f9d905e2bdc7a54f9b86ea17927ccc5b71e5a0ee442f47ef8fde1f9c7cbc02103593dde28f8f769f2b11d452f4f9396ce35227c8c5171e413e3e10a88d09f1703047c54f8d89063e2427085951ebd3e2e28a83b309b93e261dd8f5e9f0f018403281b098b31d8c62c4f8586ee171a7c1c5131e353e06489868f0d5a245a7bfc6ad14f93df63568a229ef70ad414e898c9ef30ddc24d4f778cae1d1a7bac7630ae2316a7b9c08b1ee3243473188fc9edf267452a8e63856a398a7b6c51f1e353dae28984009ed319443a44f6788ea13127b2c4750ff53d8e04682209ec305741ad4f5f800e001400c4f5d803e0f727acc5b70c7a178a6d4c2f916ee2c4c217854f1eb212e258bc7630f121e1458b854a96f71d8c2b587890f0a076c23e8cad16f636a434c8045026a04fc2a784b91eb7112c6c44da98ec615ac3c4878503b611f46568b7b1b5204fc0228b130a9e3d660398ed09b53076c23e856b195a1d8c25a84b90a3210bc1ca804506c636a27abc7871eab075c0c74491892217227a9cb5f04453d465b4849a9e9f022c5b58cc69e9b18fc6304f4b8c662c727a4ca1f0c7e2882663c4fd198d3d1e28787469e8b25d43f64f438c7628ca6dacbc9179a17246da82229e83030426d4f3f82da0d6a79ec5e50bc207640c74f3b990e11aa79cc0c104bd3cde0a185789e6b3cd452184e714613cd627284ed14553cce15a87509e6311441de4f2f9ace27d2796c5b70c7e1822795c68f0bc13ca623f838906e53c9e2db85e09e4b184c2e24f238a3a3c86151874a9e3f14740a44f1d82da0d7278dc64b0e8d3c665bb87869e2f29bc52a858514c525ae4b58007000a221278ac83f0489052615a874a824f0524093810c9e27293c3968a3e90030a8c3a447f990021fe2788cb1306e610bc21687849e1f15841bc84989e1b1d8452e4f0b93a616144e84f09948629042c28a3e9e0f3c1c145828113513c1e4d7828513953c167828279050a271a782c9a904de26aa781c75d14093c067808f0314c216345294f038b0e16245284f0194f2297c2c28a6c9dff12dc1b084dc9dfb29d42ac8a689df7167c2d080069df3111422783fe9def3b7c1b684dc9deb0284179823a9de702bc2644ef19de226ac147898c9de309ec13c89889ddf1a0c4f84eed82c6047a775ca830c622712774c15d03013b9e32386089dcb113c22583729dc700f401c857d19593b8602980570b493b7e00d801709b93b760b380ce9db711142374ed9889e0f1266fc72b19bd3b5e7678ed58d062a0a769c6ab0cf13b460b1811c9d9f170c5414ecd8f0225ca765c5c311913b2633f868314f9128600884a09d8f117400f83da9d8b2a2c4fd8ec38e6617c2760c0590b55169e008800f0479168e2d3805b0b453afe02b80530b553af63aa8a129d77059c06646fb8df6363c2624eb99d723aec282850b13353aee518850913253ae653a89a30a0e28e26fac38107f113de27b8df49d6f059c0684eb58b761822759c62d0c6e29fa758c1910481) (ReplayFast.packedGroup 6 0x145c3a682b5056e241c45d82d71b29429e3ed907912161c7c853808b11fa145c3a682b520b6241a853c7db20f2242c38f8222a1472bdc2e3509f84da425a6acc71f08ea13ac0458d591acd42762758de69a0b089c01d803904260a7417f4abb8e6a2bd23edd09d0fb61d2a54dc109020a05640c147dba13a24343ed891d122200040018d0511da2aec2a984e3214642844858a9b0e0e1d2484f865d1226429448450a389c642743ed891d121a244400080031a0a23b454d8abb0ad61464442890908f2428c70d83a1196e21f457e87490e5a184c69750a3800600048518748a13b24343ed891d0e5a244400080031a0a23b454d8abb0e121c1c84e856b1aa2146428e888509c61d1448488cb0eba11e425090a91226233438e8dcf09c6000c0008d67196e130c4878915073a424a7edc3fd1fb6100284ec9111216139423a82671536154c38380030002427446590a70e8a1284489871b21523d3c46650a9841a0aa44818de7120d429e488890b09ca2a6c383800300021d1c84f8913214a233c32e90a0a14b000c000892b122a428e32290a18f6e002a84fc90b08ea000c01e80110b7e3f9c32b8f811211427615a9084913b0ddc6bd47db921a244400080031a0a23b454d8abb0aa61c0c3838039001e003401e87db120a083c10988cd12063adc44e909d121615e438f90890b36167447e805f056a0c9c83a87a102021b043a2851f1c361284484892b1225427644e8267121a241410989030e6a2aec00080031a0a23b44888a9b0e1215ac6a8851d110a138c46584791b2532b641f8248913b2434482821312062aec00080031a0a23b43ed8eb7041e23344888a9b0e96138c44e8e1b195a146428e8909119642561d08e66995b084c48180010006083c466855312221c0c01c800f001a00f448585790e3e42242cd859d0a7a23f402f80ff064e060c17282cc913b00040018d0511da1d2c27187490c26243455d87db120a084c75b8903041e23344888a9b0aa6003c006863f0c8a192c489800b12121c7422e889d1216148c65680ff112605b42da489d8e3a138c00180010ad6147444288cb08f2359c44e8878a1271c1c12787450c191f6e48287030f4642444838e0b03d20c1c35487070076004c001803d00020044107821306520afc466890300be1e1c13486bf0d76386c35085e50cae184c48483a10fb52a6e3818709000600042c185890b0a24744428e0b0f46424c0f48a9b06520b1484e805e9537382c38187a303d21c2447d803b007200f484a832d00be2a6c84ec44d0aa1425638187a32122382c0f49095065e426e02d86c6a1230c544824d05957624444868039000600f4000876f0afa34142c18589123a42548464ef38e06353e18a87a29a0b24344888abb007200f43b7857d0e1216046a885190006000428e88cb1a0a2424848891309c6353c70d83a10c323bca84cd06b196d3bce3989083120641ac7795097a106243a6a7d0970e061c2438380390006000484c8609077a016c2cd84490f4e353c2a850998006000435a908c9a0b424400180010e8a3414322908ca1271c0c3848003007a160c2c4891d0f3e1e8c35f86c12125341600180011a0a197c8464d058ede19a468290978f5a2472682c703007600e484a859b0b3a017c35e8e450f420c7419583011a0a3aaa84ac7030e12000c01e879f0f461af435d90938822017c0b08550a1231c1c0098003000200442f2908f8ca242363e1800a9577420c55d4c7b8cc61d3255dc001000631ec476891115761f1c483508b8006000432f865d117636544844abb9576351e8438900995b184c39a84750e06000c000886f10f622ac24c8377122618fc70d83a1196e160c6a385f2957724443848cad121600040018c7b11da422c48187170ac62434381821b04320b0c15f87ad123a1e8c55d8583056a42244654abb92061c24656890b12222434381800f001a000c01e80010f461e842c18eb708a6422447e80ff02fa2aec2d2508b92061c5c2b1890d0e06003c00680030002422c46682190f5a247418a87a30f42160c75b8453211223f415a80ff06ae05f40f1805ea1170aa4682508989ca11d46b38af1198d31ee381908318f641ec3c45087841e241263dcc7b123a2444842c7bb120d420e10989049f03184c001800112263e0431f90819bee386a83fc44b0a9d31ee3848cad0e0600ec01c87850f1231ec106821305fe310414e831b16a23ef43d086d508a641fc84080bd01d2017c0f1835ca103003c006826301fe079c0be805ea0ff0a7401d803900023aec774852304c60d7433181e7040d31ee381878905a61e1433d890d12221c24656890b09ca11d401c80030002240c83d89072102241410782bf119a1e8c1348eb720ea31ec46580af02ea359c83f888098f71c7c383800f001a000c000810101fe1d1428f82b70942242445d891318ca31ea840c7030f1241ec38480030002160c2c28e0b0f46221415f81e90a960584197507f84e6000c000880f01b2022c480907d841e226283dc00105ea0b9410c50798e12143c6a8507782b61e8a83ac15d030541ce17d87890f1a1c0c0ec8238996f1cc465b5071813e08ea837c041007e1a92836c731098e41ae65785f0a0d31cc41d08627003e17c4833cc0307b50d0e05787310742189c00f8b0710fa2204411880f107e06bc06e83430495)) (q (ReplayFast.packedGroup 6 0x3f7e0cb831704c53aae3de88ec99c31d646e64ab986160912250c75f1fbd089e85384a104ce000c00080b511ae1c0c38487070026003c0089013217224748559079123e12e467086b50d7a1aec70d805f063e1e8c0ae85a10b3a24344428ee308f21d7c75582270f0623342f387131572244a755c70306b61b643c34ce18e06000c000879f0f42160c0b48307049a3aac18e8903054e017c465859f19c2243283cd0b9123a42ac80984a104ce000c00080b511ae1c0c383801300221c4483c89130bca179c30986d50e861e844698307049a2b4c85850798006000483c88bb016a235c38890b9123a42ac80984a104ce1c0c318874311b22bf485b820d054e240c46590870f3e1e842c18169060e0c74670805f0b3e248a843c0030002421a85bc4a104ce42e448e90ab0006000405a88d70e22404c83c88bb0c621d0c46c8afd0e063aac3d090878d521ad42f78e1aa0f342e448e84a104ce1c0c01c800300020a9414c82b10406233475589030432232c3d087a31c8a1aec2c18ee900be0d6c2d082d31ab22432809c003000202d446b87090026003c27184b72026242a250c0030002128485b891c95ab0b9448244a1a10e128475590a68943003c384800100062b5448f8d5109c602d446b9087119a1c4c381800d0f421e8c35a86bd0d76244470d805f0e4a05742d0859d02ce243444280ff08f21d7c4658cb1050e1f34469891b09422c9a56ad0870e06429c85c891d15aa3aac3d087a30d7a1aec36c8e6900bd3aae18a831b1d552b5685390b9123a42ac247907915a942ae0018001016a235c38187290e4a243c48a907b86362e6283cc703007200f45ae878520f642ac18d8c410f421af42bc859d00bd2b5685d90b9123a41e485380010006421c46680b511ae00ec01c8ad5050a09bc47f890f0406084c18d830306ad2b562508003000202d446b871315a942ee85c891d214e0004001870305a6226418a8e450f421e8c1ac86bb02ba017a85cc003000242de05a90b591ae42ce3d98910a16309144814f9d801a00446a344a18006000405a88d70e0e003400886130942244c3188f9ca15f05a40b182cca15700e401e8e990b3615e2853c003000202d446b9097920e423e3e68910a107059407f5077a0ea41dc0c150798006000405a88d7202713ec4884f9d91fe351e10181ce9a0b1af435d805e99c3000c00080b511ae1ca43848013001e02bc13d8247107a21fc749901308f2247c44284b90ad62dd647687bf122102d605a8d468fb718243bcc60d0d72067a22dcf9d0445035e0e581cf03be082205ac7db016a1d1c48880030002145c465874920f2242c38384a11226138c289826701161de4476890906ee423c06b88ff0566241c22d87f98f9e002a22dc0b50e921f6c83c890b0e0e1284489874709c6144c13380030002145c465808b0ef223b44848377211e035c47f82b3120e244412a82258f76247206bc90918ca2c7205acce10006000406b89130cb222ec328800b16ea241c0f787db097a089431f8e1b0e0e004401e90791fce1aac33d8d051212184c48588f9011623f428b8f2112061ccc2f788b1115620fc45f8249048a1b4c0a880b508b61fe2670c0030002035c4898659117619440058b75120e1f6c25e82250c7e386c83c86ab0c26242c38f90970e6617bc45488b1179a20fc110834104892dd63ed84bd0006000406b89130cb222ec1128651001618fc70d90790d56184c4858f712106022c38f89030e662dd42f742258006000413e82831ee2246a06bcd051212184c00080030ef223b43ed907912161c7c25e870306ee33847b8808b214e09b4141890f11fe197c488800b01ae154c3c287890cf60b4c2e188a516fe089206bc45d0a02126c4388b6310ba22441ee80d70b6a1edc2c18c411239429e68289090fb641e448584bd19c23dc4280808b06ee184c00080030ef223b48478b1ca13f000c00086450cbe386c70e88ba99c3341448487db20f2242c1bb86130002000c3bc88ed0e3e3d4c48b82550c8a197c48e8e1b11761cac6708e1ca11f1c7c38188a3114a2dcc5bf82211f56126a845c5171ee70adc3a54f53920e1f3c4884d058c260004001877911da1f6c83c890b0e3e1c0c28986570cc6192c32e874b122622ec70d800b04ce3d4c4528e9b0cf61e1c1698d05043e41ec417890710462bb27a9c2670fb641e4485871f097a1f7c5bf822301163dc44838aed83de06a23bcc7db20f2242c38f84bd000600048538613213e1de446786570cc6192c32e89131176386c00586890b8a24dc45282d716fe246c7b982228ef31f6c83c890b211e244c1bb909f214e184c38f84bd0006000457682d712363dc4045850121561de47a985c695db1f6c83c890b211e244c1bb909f214e184c38f80030002422c005868915d9423e48880030002423c85350ad8f4216842cf831d00bd42ae38f837716d6126a84fd09f04ce1d2a7dbc00f001a3eda854c7ab0015427e3ed80030002427a853c7db0006000485382670e9a427e28b909f1195429e3ed8b8d0e0e128448987db20f2242c4848377214e20bc4188af716e642a485588ff215e1d3427190aca15f1f6c83c890b0006000415b88cb0a0242b624d8563122142ae38384a112261f6c83c890b12120ddc38f8c650b9142a648487070942244c3ed90791216000c000808b11fa) (ReplayFast.packedGroup 6 0x242c23a87690006000469587a30d52160c4609013210123063b480b511813ade000800311321da41128eb6a0ef1da401c9076920b00040018904a1d30c9c1644eed82320b426a8c22502aa23f40e48039001e00340008d510e0241dc0808eb781a23adc0b287a2844b000c000815511fa089428b890591ae072484b4225844a055447e80bf001a003c080815b0072072483a86b102ae241405a82d0844b24440e489071dda0892861c6490c153bb68618001000643a42cb859f00be00e477680b5113243be19382d0a1db1d7c3fd50eb8f9e1f3448b8255123143a648881c9120e43a43e78e0b1a0a245a874c003000223b40e48cc99992241a809c6bf2025439e3d788ec9ec709a471043098bf21c2a058c73504d20c24058824685ab1c7c16a8f62873f163c1cf84c2a0b709a482d50e5860e1e8a871c2691746087a870c15901a14366326874c82ab055448850d18ec21e225b5cb6b093942b63af88c682ab000c000815511ae07243e689069d27161474941558392241c000800302aa42164768cc98f8e24420aac9110392241c001800102aa248c664891d04aa1fe2664c91111f3072484245618a1e426a0aac1c9120e24444818269016a00e400180010e6a13c40578155123e431c44284790b0a379c262891d11021d8441f8247060e1e8c44c8eed05a1055648180af09e21cd40e4890702ea09a447c871f011611d406c8807100a2d8c5698c131992091c7b384c70ac215940aa50a58cbe0ae25b3c08b09d62d9c66450918e961d1c32c82b89ef314047bc4f818f0e1d9444c4d5f88ee1c7c2758cc90b1a357a0e4c9050002000c86888ed05ca1d9485289190f12154c74180111d2e23340e4891d1206004c00789111f02424446590d9096e11ec48684f12159436613689110aa619ec05a8039000600f4000890b0af21c7c04590d91246120c3a3870b0c2617344898c95992a088a7c0c91105ca1d943c485531d06000400180111d2e233405a8039007a138c7c089231ee2143c289826d121615e4484871f0116120c38590e10e920acc45d845b12261a3c850445b81161c7c22d50e18cf6184c2e6891306ee2b7424d4f8189c60b943b287890aa6000400180111d2e233485688fd056a147428f890b1f022422856c5890eca1cbc05a8003000209b405790d9123e431c442875d08f2131443c8881107e091c44190aca1b31c7c86c50df9b9e359a86ec4fd1221436e06d8d11049143662c49088a1a719743a850d18392433e48e87ad12213e7632f8f9ca19b067c30850cb8f62002a248c4911b994326389901ea18f004c00790c58ad642ce23e84b8a15b14d418390a782160b2a852c1c92166247284dc47b1aa13e063c487870aa61d2423a8589214a3e02848c00f001a000415a8e63021204140be80d09c43373441b8244839342440e44c63847a0d1c11f41c9839234ac4824ad18ec242b248ac60f122923fe380879e91f732dc70d4843816213120e4c1c9120202d40078011047e0b7c48242db8fe2210c16d41c98006000447d90c3063e072471089228393000c000890311f62b44861909b11ae01640068011214e184c63189170d6a386c0d1862511fe080c0e44c638c26004c00886290c3a318a85fcad50f1142ee2ce8546a14f426c001800111ae1ca4389826f097a38a43a188d521ba373284dc31f000600043d185830b42059c0ae8911121a429c46584f11ace220441f80af0e6a000c000909b119a09b412450418c5a4102853c00f001a0ad407f509b816a003c00890cc95a3000c0008473217e23ec5689069863e1e8a7f7c05921352b4600180010b3a168486448fb8d52240c863805d0d7a0c7436081e303ce430c86288fb0006000470d800b12063fbc46b87a321a2187423986f50e66000c00090a7123e35442718ad09fdf11cc00780030002004474e87a31176429c48f8d511fde3c7c271850f1212232c488890d08ba41a247dd0dd0006000470d8733001602d447d803b001a00f400890cb0e0a1e8c86786a30b9a388c86b81c9119a22ec31090bb0e261c7c48c891f1e8e2dec2d250cfa1ba000c0008e1b0e66002c05a88fb002600442f4861321a6246485d90cf11da388c86b88cd0e3e247c6a88b7b0a1e1692869c00300021ef447690d721b22332865c0030002386c86e800b0d5200ec009803d0022432c39980b50026000c000801121ae1c2c2f288cd0c26436448c8e9d1176434c85d85ef0e3e22c448f883f08f63c7c124890d015e232a86cc6130e661c4c85d50c5a18a431c35e86c10006017486185bd21b2436c86ec0b5000600043ab88ed1c46226286dc9130006000470d800b1206436c86e891f08fa11ec2d250dd8c2a1ccc38d90baa1b702d438550d9816a11cc38550a78006000423b8475214d388e18a8e22a1af02d4007801121ab0bd411f50d1816a099c13790d0a1a702d4133826b21a3169c48050cf8c261ccc05a800f00221d5c3de891921761c6448090cd855208f2865c6a30bcd432644284791219431e02f8453218b430c84887a2a1871da448250c185be0b2285fc7610ece221423b8ee3123d089e39990ba816b000c00080b511ae089c00590bd8f92244285dc6ab1b4542e60f18206a16f1c446a450b18a2a136a855c2b11dd1429e49185971109421e3de800a9d573aac005507982aa131a809c6c100bd))) (q (q (ReplayFast.packedGroup 6 0x30fc2ce848c801b15846a8876102aa003c24d84bd007600e4009800d000600f470587a11db23d4c192831b088a166c17f83f90f1214642bc400f8ac2126c0078ad51226000c00089090d9e247c863888508f224442c288271c360e8430c9035196d209e41389070ac224443e789170f76247401e88f311fa111423548fd8ac2209c483908f123224443dd891d0ec21f3c48b81550076191400886b50f421bb41958204904f000400185611212126c0078ad51226055486b88cd11fa099c14e829b0532235c46588bb0e4e18bc593801f104d23f600080030d9e247c48290fb11f9241600080030d9e247c47e849b097a003c0aa80b51f521d247fe8911217e2b4412f89170c8a41da367c90915aa244c00180010d9e235c317849b0e4e0ddc23a871b0ac2003c0aa8cc904ce1d0c46a8b63093e423c48d90d7053624144664cc98006000436788fd91ae244402fc561000600043e687b300bd1b3e56a891306ee126c23a871b001e055400180010d9e23f415188010c2624445688917213e191444d88a31c36304c5a183a1196e16bc1eb4ad18ac2000c00087cf0f6e017e48d805f12391b3e00080031aa2233456a891306ee126c23a871b001e022c24f86cf222e22ea367c87115ee21ac590815515aa244c1bb871b0936000c00080110542386c3a483a10e62186432f85c30bda1b3c00545618006000447685611991242e23a85a78116445a2b0c001000623b4867891102aa0c6c000800311da126c25e800f016a1efc3e18919122e0a747ce825d04be404c380876716a23b8c32e8645217e43dc485449b82aa00ec01c80030002248c488909b122e126c47687bf0f8e1eb448c891b123a0a7418d85a721f2425c0c08d0506b234ac181449b8002000c49189110936241c3dd90eb1239126e00080031246426c48b891102aa126c46b87b3123a31042d08d0515a1126e000800321ae2334491909b122e003c0aa8561053a242c2bf8b511ee23e74484849b050622ea84dc91102aa000c00087c90f861f3c3db891911da246c48e829d00bd425e0aa80b50632032412f4fb78cbe1d42007c15500060004271800f11fa426c46b90dd12463edc14d9096a1bb000c000909b11ae12f4714509b801e23f42718f2102a924363e2800a801f003c86e890a801f138c0018001213638a448690fd001e246287ec4e30006000471490fd1231003e2718155122213c447e82a3001d446e38785c4a233057c06651178e3a0ddc5b78f4aa00b1c74802511588f216142615113877e1382888c0c904c9404e3d087a302ce404a887c30f19e9017e0aa80b50636310402f816704bd44360ef835c80bf055405a831b18821d8412e87a103ce017a884cbc90b9143c623c9108a17f055401d8001019a096c02c815903420d7432282069ffb055405a800104ba098418c80cc9f53000c00080111f3a386c878800a8937244456a89130002000c2d388cd0e3a184c1bb849b117644347d488a316e612642a985550ac622144768763217d3ea656a8f4b1225126e56a891306ee244400080030b4e233438e80111f3a386c005845d1ffa2b5448983770002000c2d388cd0e3a228c4528b7316862dfc1eb83a1124643e4465808b0936154c2aa8563110a23b47d48220a21b2b5448980010006169c466847508b6248c87c88fc9d6f3adc12e4f539ea60552885d10511a944262c684c4a20f05d406c510597922c72007c039001e003454d5103864a34aa880c4790b0a1312878cad5122618542b0890d0e620004001891121fa146448483a121e223b4863888508f2161487fc4c3206b21f457e9034a1fb3ef40aa50fb9e46055287bce1b21ee242287cc1550a2e3eda87bcad5122618640aa80b504be02ac060890d08ea43d61d0906ca027404c75b405f88a6017a879c377210b158c6514fa38e5a3e8a2d3c0b50b4d00460aa800d002240c632690309e9b11342084b75853603045da4ad5800600047a688d716ea000c0008f4d11ae004c00890bd122e1a3c2f386ff0f0e423c56a891a9ea70cac196805e9e9b05540018001210a002c7a6829d1ea53d360018001210a002c7a690f31ea6000c000800b02aa02d448887b7123a1d84620831b0f4209740f384530d8d43ce0018001210a002c47690f18f862442842c1550026000c00080111f822d14483868f2109420665784c6a0ef07940d04f4d802600447a64eb783ce06826a8c155016a003c00882970479319657e8ad6922b0c6c3d049058116232a480cad7001510de21b846083930bac11f415582aa24040e48907016a003c001800100222264488823f05d61f1c4764903887e1fb247dc8d511f31d5c6e648c189d6359a112c4770aba12720aac91102aa23e448e4155844a2434488815511fa0724483800f001a000c00088990ed2241483b8903107a21fc47d890b118211d427283270652017c068810101fe147c15b87451212067c632879f0b06113c65b891498cb000c0008d050ff123ee482815511fa14746a848c191f6000400188990ed223043d148fb920620f443f81c90002000c44c890520ee1da4112890d02aa23f4007800d01a20404271851d0a3e242c4848d2b0f4611d4809858311f5240e0e48001000622644829077001e055447e800d1d6e03fc080851f056e22ec63289090a3a138c4818907044a243439a826916e2) (ReplayFast.packedGroup 6 0x1cd412480af048a054446c882307421fd43f18f968def1bdc2f850eb99be284a86ec26120ee097a86bc1411902002405250c7847a08e409f90c6a19f083c11c90cb85ce0ba402250c783b6011285fc217121d42f63268b60828b0b8c0898144a16b148c01383fa9adb13ac6b64e7b83d239ec19c509f89ea37da660c67d1981425e23d9096a137122c2cc81170a95425e28784b2a11f10c40a18044a0ff083c838507d8a8e15243b5815702620472839c2ed0f0d41963b287890f0a0bbc5a9506388ee13fc82ecdcd11aa2c9a340c6f30d02101433c50498f121e3438087030972177c11f50359a2a27ca0bdd02906b205ec022502984020d5a809c3ad0c1940063b08bdd1ff63e9c7fec5a120d13fee3b08fa98d820c743d04fa792a60014003890e9f3b080c3774f8d9f12289c3da8a969f131ea43e08a289f0311f483f8c8e9ee3251c003800511953d7e39a871d11bd3d4e13482449e33100483283fc9def04fc05146cf939a276c36789d09de71aac69f4ee394061cd41224ee187e232026b4c6590cbe00d401b86a0994f00d4019831b064a0bfa58fcd69194d00060008b1e9dbf000482e4ebf8002418a717c00120512e7e0008b9e984f00046134bad80022eb258bc001162d36a60008fa698b3000462c4d5180023e22682c0011ebd33ae0008f8c999300046d4405580020152646c0011d7d014e0008052802f000400b40578002015a00cc001003131fe0008ede8037000400d4c5d800231fa5f5c0011ded2f1e0008bc6972f00047174af380022bca34fc0010d3d2dde0009000918b00044624b6b800232325a9c00117d52d3e0008b969623000462e4ae580022dda493c001124d2b6e0008ada95a30004588491780022b92022c0010089244e0a18137059924261359048802300043818e17122e004428c88e511ae24240058b970f9a246a484c9170022146448441558f922392008c9130e061e24384891302aa004456a84b9122e385c568813f045e002c051851d121324244724ad5885e0e52568c7090d2a301c1ca84b8923b1f2400549178002004448981550e061c2470b84b3085e0e545688beb122e1e22008c01115a91b3e30f86ab1bed004600089130e12004446b8fd9119e1b3c49181550d1e002c70b8b9f0e0e006400d84e311ca117448e84b906ea17643068e1b0c3e0e846758b52923b1c0c48e4ad58002055470b8b9f15a3244c3818709096a247609f87888023244c0aa86990d1e004248cc4250821245e0ed87090d422e441c584b30972146c11780a2922700040aa8e170e061e0c646800b11ca15ac4898ee10f9e1edc48d88d1016a3104779821892271b3c48449118a3604020aac91111ca15cc0aa800b1c2e244c3e7891a8d9f000438486ce922700043818f1892231c0c3c2490783a60822367c50f1dbd055638181550f09126e09a811c82ab000470b8703191a000470b8af305da226205ac00102aa0bd402a80b509360a9410381d51f01126e00080b502aa0bd402a8e1709361b3c381878703aa10c410380450d4205040c582408d9f000400580551c2e08e411d81d10282081c02281c111ca10c43c387491891126e00080b502aa0bd402a878920e61c0c3b08207047223440e08b9b2196235a05ac00105ea014c00c801700aa126c05a87890e062d3c36740b58002006400b80b5120e0834130490780020bd405a835f1c2e241c24d81550016014c02a86cf0f0e2e7c21886a103b209040c080f511ca2f3c484c7c911ad02d600082f50936014c02a82a90522235c36780b4920f000424d82f500a601541a7835f05520a4446b86cf11ba02d63c380b511a20c5444c46cf8ec21b3a1a7c2f5069e04f409c878911fb1c0c11d449b85ea0d5c1ad82a7093604c4494889889370004029818082ab000417a805300aa055424d82a7052223f401f8697104e06041ad48fd8002055414882a509360bd402980551c2e23f43c6878917d61a3c38187610eca064419c823f120b04e41ad48fd80020554148890f0552235c39482a711960a9445d82671c2e249c442849b05ea014c02a8af311ca247c28484770e2215841ad88270d1e23243af8631156d209e5ae87870d9f1d9419c4561827a060224dc00102aa385c4938053069a22643b2892911ba123609b811e82ab000470b82f500a6006400b805502aa080c1008f8100022fac34781911d6208e40a087030f11055600082f51c5e0d5c1af8155178e2fac3818139047505565ae87870e06098419c40b5a0fa000470b80b517d6432a05ac77d0f0604dc167889880bf08ec11f82ad032100f63b088dc80770e341fd40398aa62daa008c00b0002385c3d887bd0f962344476891b0ec23fea007c31b001b0a641314003815e0362000c0010006003448e90b5001a2474007815500060004008891b16a2197485089108023003448e87bb122100362b08155000600043b0800d1222004446b90bd0f9a245c83d891a8023244400685610ec20554007803b0022192c5a889070f9e245c35a87a11ea60cac1028c42801b15843b08155093612f405a80030002244400688d7217a1f3402f891712360a6c14c8c4106363aec3d0826500271af40d0400d922205540018001001a004c00587cf15a20a7448d40138ac21d840aa800f093612f456a80b50006000432e8d050e8e16f419685190e16)) (q (ReplayFast.packedGroup 6 0x332c4a943d38fee261c683897b0cfa33544af8da712ce192c59a89630e3601bc03482751ac234844a983fb186602bc1ba82491a3e172a13accd512be2cd41e980851926253c2df827522bb083414b8bb684eb33544af8da712ce25bc59a896309fa013c4a98c33015e067c13a4d21966a258c66a895f1b4e259c23a896f09fa35844a98c33199602bc6c78d209b87319c0378069006e18245ec83ad0a4a0e642004c93966a258c0458cd512be1fdc4c3896f07a625fc649894b0c9e2ccc6fe43d392c61c6c2df806f00d200dc6d3864b12ce0f4c8b3840099270a0c4b78b3512c613f438d8cd512be18c48ae88a515ee2dfc46c8c930e852cd666a895f0fee261c4b7806f00da370c4bf87c9166a25ea8aec7f7130e01bc0368ddd0b8a25ec33d86b50c8e1ba287fc47f07023b326e1ccd522ca257a66ac96f22ba25ec6e1916d12fe45744bd90ff0fee261c69d895319962e744a5801f19aa2e744a5806d00d6013c026805106ba0aa47e4916f8e3a37cc6ee4cd58fee33528b6c96f22ba37f28b5c7670f3d45763fb89871a0e25fc35a90ff00de01b4376864912960a3c00f8df322b945a62d288fea2bb01b403787f7130e1ad4375867b1a0e25fc38785c521ff1fdc4c3862f0c5625fc683897a9a6725bc3e18cf29a430e741d984c712cd332e139827704f6256c4a58b9d12fd09d64b1871b18ce1fdc4c38b010b7e17ac13a8035006e369c32589670c1a11d41ce86a1098e21e46e687530eae43fa619c7350e52259c6d3897e96031ad461944918922088a4a1c6830b8d1fde3fb8d3312fd23ae5e485c28fef45744ad87f70e2a1c7466589828fef2c043fb89630c0645744ad85bf006600dc475894298d712ec25a847f07292f161248bc5035923ae3fb89630a1e259c6358b0112be45744ad878f173a252c31988ea98d72c044af87f712c645744ad878f0b7e25dc30c8c6b12ce23ac58085bf22ba256c3fb89630c0600cc01b8943928634841ca847f19b212d2694c47911bd348625d8cd99e3e2f3c0514943801212044a14c6b8c0600cc01b8e370a1e425c7318bcf072a307600480a296633ef473180ca96031fdc4b1878f12de2c04635857f18392c063fb916512c51fde4b787f7160225dc8ae895b173a252c028804f009a2cc47e48d2100da01ac66c871b04ce0a7415a8953128e116c66b895f1052369c5698d2912cd2c068ae895b19fa260c69086b30e5601b40358b0119b333641af4b0184ce0a7415989531296186c580516787fe0d841cc51658a323c6a8b1c20d206545863b28834a2bf064411c4fa389ca3e8a65ac715196945763dd896ea2b709c4397861b0bde22c441f8ab8a2b306540e7515786d20efa8aac4870e15454e3978ab8a2a319340d181c495870e84561514f80d601a40198109020e01c4053514d8342098a8a5c31b0f45452640780daa28f18fc3a44c198742306442b5145864a097a8a1c29918e54506245811b0ed6152a89fc639227b007c1448c10a277029411f4aaf8c862aba89cc0370b7e1a821b2c3650e152bd65698af4a26f08f403888c4a26b40843c2513386da0f12678cbc919e144c608d82cea25f0ddc4af40fb81f602a2896c0930a4d3b3676684b2a25713cc6fb45f5915617d2894c4751bed3b3676684b8a1ff1e144c14e098a3e14640544e0386ce0e62660c71b0c563302684c11b0a9d336e1b38394999b01b40358ccc92131ccc4844c679a123824684897b006a00dc63389830dfe336c4bf86030f0a1a842e687491c061e243d0834712b61f3c4b74dc18c3e427a684cc6713061bfc66d897f0c061e143828deb1b82261c68486d50e8e3b3468b89630a32449c25c4d179a0e25dc12a89671bd625cc38d8d169a13319c4c18cdb12fe37044c38d0712ee37ac12a89671a1225cc37f86030f0a19ec382806f00da1e7c37685830c2619744af83a121fe25bc27691270966258c38d847506ee130c2e18bc910f1449e1b38ad4a1ff336c4bf8c67130637044c3825512ce341c4bb806d00de1bb432e895f0742184c37f879f0b0637ac684897309c6343437a90fe9b83319c4c18cdb12fe1bfc301878912de1eec691ccd912b5336e633898319b6261c3d8897b1a4616dc6e04d2399b6261c3da895b18ce260c37f885119b21e2266dcc6713061c1c37f8d2312b6388c4ab4c6780de01b401a80370ede33f44c38c670b6e1a94893897f0f7a336c4bd512798ce1dbc8938cf89f7715746bd4c6799f2319c6124e259b9a20dc57a4c6799fa261c633895b18d31f1c4b74c6780da01ac633894f05520d7c16f895698cf25dc3b7806d00d600d4019821b1c4a259c6338c69193f0d7418a830298cf15fc4af8e63128e34ec4a9826d0e66319c30186ff00da01ac159894b0c4e327c1ad87a105a61aa42f788a9179a3f941108fbb12c538964bb8d3b12a6180c38286ff009e01340288037097a44a423a847912c625ac60e8f1f12be251c1d084f51cce160c7128546a25334ec4a9873318ce1bfc036806b193e0d743d182b5128e23e4894858310f2359a894c4f112dd449e2db864518dd01f603e80d0a24b1c4c11151238212041c03880d0a2431c3c2e4511f890211fc70b511d813e12d282ac3ff20aa100288bc291047543f610186e6a1f7197c87cc2a10e9135be1758d6ea1ef19f433c44c18e6a13027cbc8d315a6) (q (ReplayFast.packedGroup 6 0xcc028804f009a3f2403789630e2e25bc3b7887516fe1f1c3d6895b130e22cc4a58ccd114e0b4c15a8fe5128d00ce4ab8cc512fe0144027804d1f9200cc03789630e2e25bc2b1876f18ce1f1c4ad806b0f5a261c38588a708e60ad4663894680d725bc3b48274806725bc66885cb006501a6045826d044100ce67f8032806b00dc4b9896f0f861f1c4bd8c4d12b500ce4bb896f00de258c2b1803712e6319c027804d00a23f246cb8033128e13f404580350bca0dd47a88033128e01bc4b18051009e01344618fc8806b00dc4b9865119f100ce037896f0ede2ccc01980a700da01ac0348035056a03fc4a9825904260c0c1aa49538066029c0358069009a254a4bbc03712e631a474e895a91871c5c66b826d118522ce45982b3114d254e8a78b0b01fd01be4b78275006e25cc662897f0c0601bc88f84b90712319c58f89530e15172e10b895680df33144bf806f12ee22cc63380330146172c24080750e162c7e3b4895692ef00dc4b989678cb21fda459c03712e6196403680691165257e155823c92a7255c10b8e169167062c67447f78a3a17ce15b874c8b8f1da4385406f92de33444a5806f0be625dc01b89731166257c31c85c68fb30c2c7a945f3806e25cc312862712fe22cc4af406f92de01bc66844c18982359a13ac7ad130d01be13a806f12ee334c2e3c97b1a0e172a037ccf9006e25cc459895f0a1e259c1d087310b8e251c037806d0ca231a44ad8fc10e921bb44a982670d5202bc2f98cad11611a9e31f874c84eb00dc13a89728b9733f44c345c7806e25cc28e827599a625ec03ec6510e8d00de58f85cb0b8e09d44a387f7130e25bc027804d00a201f44c187d91f921a9c6838c6f0cbe19744bb894b12be3a6c4518b73006e138c28e851712c643cc4b340378b9601f43ec898304ea251c4b78037229e0ad4599c7c712b500de58f8051009e01343ec8fc900fa1a9c63785cb0cbe252c3fb89871a0e25dc74d88a516fe197430185c70b7e00dc635874b010a4132353c07d12f61fdc4c385cb0c0616fc01a80370d4e34ca3ecc07d13062c7c2e585c704ea251c4b78dd71842308c4b1861309c6145c28f856312ce257c23a8c9a8f0321c457b8f8480fb1fdc4c385cb04ea251c59a807d1bae308c68b896280fb172c3fb8987166a09544b38d0712ee1f6463387610e16171c13a894700d601a402687811666252c30d8d0d1e4201f408047818b961fdc4c38b3504aa1d8430187850fb2319c385804d00a21e046b1874708fa1b548b44b35806a1fdc4c387610b96180c89c878496671fdc4c387610b96180c3c28275128e0adc6194b1f8b96180c3fb89870cf61a0c67947d999fe1f62585c51701a11f6638185cb0c062c7c3c48d230e062c7c2e586030fee261c3c482d30f0a19ec028804f009a3f243ec89530b7e00d401b8269032a2c2c4a5893712ee341c3504b1f9306172c13a89470fee261c3418b1f12b60ad44534b1f80a2013c0268fc90fb2254c2e585c70fee261c2df803504d20b5c0ca8b0b129624dc10f8977105e341c57b897b0c5a1712585c5cb04ea251c0368069009e0adc8a881ce929f0bac3c545cb92fe1fdc4c385cb0c2618a458f8b0a8b9725fc2e58d1a9243120c5ab48a780da01ac01a8033193e0d7a428c2ab0a36027c73b45cb92fe25bc6fe896f0b9625dc3fb89871666191c4af850500da01bc35a86eb0cf61d843d085bf10a2171c3c48cbb12de229c01e8dfa914f013c02680511f92329c6cd89530e522c9a2e5c7f7130e1d842df88510b8e25bc633804f009a01442f585cb09c613ec277850512c6259c4af847b114e1e2487f870b096a22941698921010a2dfc7e48d9b0441172e3fb89870ec216fc42885c70b9623545e491348b97171c3fb898712de338c6508dfa84eb09d42e3c7150e3a260c59a894e84eb09d44bb85cb0b8e184c30a8b0b98de25ea2e3c7f7130e25bc2e385cb13061efc4bf88a50fbe1f0c3e3897b12b631bc69d865f0cba254c4a5895f04ee384a2e5c5c715ee236413a897712de172c4bf85090c2e2c2c67145cb8fee261c3b085bf10a2171c4528b7f009e013402887850f120b4c2e58b35043e3f222e3cc9312f6171c4c187150d063c946374925862a1e822e3c27512ee324c4bd8925114e257c30c87f7130e1d842df88510f0a19ec4b7804f009a01442e285c70dea1c3c1ba897f1d9a095423e896712d616942c2879f0d52427a453c7f7130e1d842df88510f0a19ec4bb88a70a3225fc38786170b89229e61287f7130e1d842df88510f0a19ec4bb806f00d21d1c20088a712fe0dd4707870f0b8530962df88510fee261c3b087850cf6184c32e911b12fd24962df8c2510a2258c649897b184a09d44bb892512fe185c38d85c50fee261c33d8d36924b1fdc4c3871b124a345c33d8ccb0e8d30964b1871b192625ec4c18c250d0631bc665c6130cba44bc2e14c6f8b7e31ba649c27512ee324c4c186150e2a392a649c27512ee18543fb89870b7e21443b08785166a19ec027804d00a236b47e44c339ad21d2259ac7f7130e1d842df88511a061e222e5c2670e92172c4ad82891ad2252a2e5c04f009a014469d82f512a609b47e443d38c2a171213ac96f19aa257c13a897f07a6191c6fe43d384ea25fc59a8cd512be1fdc4c380d30b7e25bc6e186b51bf909d613a83d31ac2) (ReplayFast.packedGroup 6 0x5ea847c033211d431e01990c6a19f00cc86750b5806642d2832c03320c9000601980009dbf00cc76f4ebf80663afa717c0331c5d2e7e0198b9e984f00cc6134bad80662eb258bc033162d36a60198da896f700cc5bd4c59806631626a8c0331aa133ae0198cea999300cc664400580660012003c033000d3bee0198efa972f00cc5cb4af380662bca34fc0330d3d2dde0198b76980f00cc6034933806624ca5b5c03316d52d4e0198b52987300cc61c4b4f80662d3a588c0331621320e0198c8295cb00cc57249278066249a56dc03315b52bbe0198aee95a300cc56840278066009a014c03300512afe0198abe808b00cc022448d859e0b240b0848ca38f1d9418a8e590591471632386b723870ec430751c18066341400280070036183a8dfc6b5160218241d8860296730a7c59c51bd806615b42b48044a37711e42c28cb6a37311ec28884b6a36f11fc2408016a36b027c09d813d20e21c2425a51b38ec21d8c53651b183ae06528d7c135023d46b60198ebf0f0e46ae0ec823ea35300cc00388d69c4f00cc2cd859d1c4d469601991a50b42167c00251a78b061e8a8d2c0331df6235a8d1c7a11a0e09928d0c03315e61a8a8cfc705085e10c425c519d8066062c82285e5085e431a8cdc733164245a28ccc733182e2bfc1235197890e032a865c033219546560ed81d90481464e04d82a71d610fde019864b07f60fdc28f8026a323136427085150195463e0198007117546360198ebf0d1e2fda691c03304c21834691860aa317113424185511242151c8c4c1371d49461e8c387bd0f7e29ca8c3ca750f862a328c2c7bd0f82288a8c1d18109b611ec24380a4a30301c40654e6582d2399219ecdf31c390b7613587330c361c742e4889b114a2c8456987df16fe17bc2f88245049206a410f8223087a054419e812d0fea0b728bfc7070c1a3ad48bec1e7033d3f867f084c6965f0854597829700e22eda8bdc4ed196d45e62b4854ea2ef45dc54b875914d945de3aa875d14d545d63e789fca2e700cc002800711313e367c68a92a2e300cc3478bf7184d45b6019838f1f6a17842f28ea90862076402251698c4e17c27dbc2b31f6d459e1d084f50e622e2c8abccaf0991206e383870502ce206a59dc64f167545460638264a29f002406651398d821e9a752c15f1d49362e2a584231b1544d63d489dea25f18f4305512b82260b3a893c6611a19447e13d89c6a237046c02b51198eae441e23b8dcca1ff07d43754b5b96b61e52614cc290e8543ce0628052838700cc0e180269f9711047e550f18f8e272a85bc51316e142260ce860aa0c737344778794a0b71f0c4ea505793b61ab44f0504d8d66456a812c29d04b93f96057906c9fbf180c3d04fa386ee139c23a8cb710f22f245b185c30eea12627ccc6831a8136661bb8d989f0b11d427389349ea3283450489ad1416255448489e29e9f09a413e89aa9e5305941974f258aa2151c09b811c9dff39c426d4ecd807e1602752c079023939c601987a31a461e7a725c6190c2a28da722c033000a38ba67eccfd14e1388e4ed86ab13b1385e7388a430aba2982709c0bb014e0422707d10510b137f621184109bf7110420f846c9bd732442a885471bc704dc21685809baf02fc26d4dc38ebe36d66e98c169b4f065c12e4d9b811609fc88341858306061409c80250209365e23a86fd107e3a8a6c2c1671a0d35be27284750c2a0e841bb845d1fc232da6b4c7cf144d358e0f486c69ac309a427280af011605d455d8d1101b135660198007000a23b269dc3fd07fe109c1cc4d358f862922699c7c314f934be3e38a149a47059455f4d218f8e27ba68fc37507f9346e13e89369a2f00940e74d0d804a0732683c1e71a0b00cc6824d038066168477d80051f4e006400b826499ff1f0c5424cfd8f8e2882484c6891211089e310822699f30a0c22d434389ea0d0a656c63f195933ce1368aba8d8b1cac69746c3842a3a922bdc6c300ba1b122bbc577008215ea674c71d1b69335638f906295eb1cd457a434384e20d0a669c71f1e9d3346311912a999b1aac6e048eb8e3623aa5b3c71f16cd332e38f9056998f1c7c8444cc584da3562025c063009532b67e78f988df71cd437d4ca788fe3bfa650c71f19ad0e7e396839e993f1a448124c9b8e3e331a22cc4ed08b12fae3828bea99271da47114c6f89d242da112c717044931ae39690f098d31c741114c678ed2391262ec7651add30ce14c8fde984b16e47944b718892455a2e9c5d3224d10ee03c843a96af114c3d14983864a282a4bfc033000a001c70d49738f8627ba4b7c033000a001c48d495b80f244624abc033000a001c62e48a19382066c54346038066228201aca4d152e3e8c52e4033806a25bc0198de2806f203c43a403392de00d401b89730066260c6f58d84809f0a8c49c4035809e00d44bf895b0c06255c59ac2e51d3d2cce0d181cc806b013c4ab895b006a34d258fc38f09712c2e148831b04b9261e2b1893a92f71d8c7214977852e1d224b1c71920b5254e134821e9297067c306494788f61c2a461c7650f0d22ce00f82890361229e61085228b97084c192825c84eb0834060829504c101be0c785e680db20fc5b887a080d71c7c00f8ba719ad0146106913721b9013e0198982809b190479e403585ca3332019ccc512fe00d4662897f12ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67439b816319d600146a88a791c7e111422984dd0f921efc5488a97130604845a987650dca2d3c3238528930704dc09a878d13060d6a5c2c19d04be2ed40b0860319d638bc6a88453024200fc09b8135026229e41af87bf242e2a5c3c689838dbe182437f878889ab1c9439187271306297c54584d51b6e2e140b48f0d064248825c2c4d7170936de39189830e4e297c9218eeb1b6e23440638b849b6f260c391872515161c9c52f92431dd648fc26a8db7041a16ec92381672492391422584531dca184475a8257226e2edc53c87cd0f7e28a454b8bbb0272060289bcc250bba44da924ca8b041a067412e86110522493c92452478e46260c3938a5f24862e14775c7231b6e260c4d3872714be13540b492470c0629e4284825b0e4a2a2c0ce8ceb14da066c013844504a6493410687370df213749288eb50c1223442db8bbd15063bac52785290aaa0fec1ba8d7aa4a31c8c53c872515161cdc2fd92510f922a42928c63d0c8e14a45de8bb711a212bc77252478e46260c26a924d0e4a2a2c3938a5f041a18442dd88d1018e491c13051e3a3c61e22926c16908a607a47d6c005000e23420b8c1711f592e96063848709c1135639189830e4e297c3928a8b09aa083439b924d248613840b280c7101648cc5488ba50e1549364c187230e4e297c3928a8b09aa0eec53c87cd14523e9618c8603041a0a4418b8e4504c1202e063825b249e48cc30844d58e461c944c18a8b0e4e297c106880b09aa493406392330e16031c7d2524d89c2490e2438fa5890a234226ac20d07721354132860522aa234226ac20d018e1354919870a90171c8c4c1872515161c9c52f880b24861c0439b924d09c23e94927c6b70d723912926c20d0776181c132825d1c8a0a4435c924994521f2c548480b8e46260c6db872714be1c94545820d10160974923c291243d202e38089a7248638bc0ce86ff1aa2095c91f89c5051e083439b880b1f4b2a445d2cc4914f1202e26c84e30c12184c05589c5134e3e9431e8a3d176e007c04280db174a202a921c0c9170b2e1490f4afb8dda1b940ea8204930708343928983065a490c0648be904ca491c510924b15f627f2923c9832486491c2d0832d2491492e2d080c900b2181c91384e1090e014a924c7cb0f821e8c3b08a8ea48f260c92185a1065a1c9461f87c10f4a1ad454452458d3e1ba2921c983065a1c9c9218a5d187e058c4948a02a487260c19687270e4a295c3e08a19170a059c92087bd14b1490635a87a4a47f08341498c729e1b0ee41dd80050035260e78683250e4a260c505523d800e00144915229841a0a4c90349838e4e260c5f48f0d065648ac91488ff0b3e3bec81b92398f9a25ba914cabf0d7e1ad491391afa06e001448e48ff8f3e23fc37f84e10776255a786c9831b6e0834392872704ca48e40ce8d050d7e1e942cf8f0c9c5f06746a884e0930748a44c18e2f0ed2031c106923d0b2e0b448d78ddaa47b1da43d1523994e21efc3e68a8914420a4491c4e2f8e4a38bc505523b85e6060291cc2f5007a15841ac4e478ece391a4c1c7251c5e260a91bc141014910de1ec843707b908260e681cb03a20822717d229018e488c7179235a46618441dc8016a46716ec00b4e2fa44648a4063825b033a38bc2cf87a4a4632314052803f032148a63939229245748ac50c522f8ed2280a916cd89097148ae3e68a52a4531c9c3928a5724460c6c786cf0d14a548960e88206a2d7110c1de4db7a2d61c9c6db80c11405488e35f86c11c893c363df8f0d0f4145ae912916b244636dc14a820d0e4e098412f819d065a006430183b71406489e77d848509c148968b587250e4e295c13a9225090a0062912c7250e4e295c9118295041a3ce4196832b12fe167c060827522d613841da8018a2d7488c6db8295041a1c9439380b90122098412f832d0c06489452b90dd090e167c04184e108a245ac0db823ca44b488c6db87270172083414a826104be0cac1968603244a280a8b5c0ff026245ac0905225890e35442cf84e0a44736dc910c723142536de14a820d0e4a1c8c3938db714be3ce4187921f94521f3453c4db7852a083419287690b96097c79c80bd0172295c0ce8d050d7e48742cd8ddb05d236da90ec3250ed21e9a90dc61704de1d0a90cc4750e5a237a90bc1df040d1df63be921706b60d5c15a8e3f0599485e218877d03aa244c022521585660d5c1ac81fd027a0112909c29b176948463248f9ca41f0c7c3d0520d98ce1e8435d8e44a4131e0c904520b813608ea904c23b01362d4a903c19b04c1481617982f10089480e71b9097027e48062178044a3ff12242458e1aa3fb3084611851f0cd147ee2c3847909e2379a8fcc50f1bfd47de331851905421d328fac7250e5227ca8f9c75f140947c65b591e323d947be28c8bc2a3db1e1c3c285731d7d47ae3b2870a990b066c18d800f190a02f43838ac915de2f928f4c32b033a44e4381825ca3cf192c3a451e58f121e148f1c6951d7d3cc63058f310c19478623d848108fe248a8efc2cf02c2047a8eec709014208fa8edc2e305c201128ecc2ef05da01128ebc7890f0a0bbc5cf51d5880a1fb28e9c2ed15e54746187825ca39f09c48a94e0186ee38028e6c7150e32275a8e5d1cb1376189453d51cb8c2e18c44de51c9950218c44e1417b94ea155453440338066) (ReplayFast.packedGroup 6 0x1302394c47d1f0236242a747238ad611f46d48785173e04d409f8f81245a153a01cc0390e521c8a7c4cf89144a1ebc54a52619946126423b8a50a4170dfc1fd841f06e547d6022920524154006216920497af11e42c284ef09851c8e93089f517ae1c8c4fd91f524d640043de89f8a4eb1c1c11e526f8b6e49ba939c487018a1382938c211174949be30886090c86067a936c187048149ae394803924c227d43e589e4a4d31f244fa5267813e46e2932c9f10cfa27d2931c5b70c86182a930c7230e5200e44fd8bd723ea1ad493089e524c61bfc5ee87a1241e0c747d352638e5200e45eb872313f647d493089e50d6a498c9208c45063e3e9c1dd8c2b0c2219240cf52638e5200e45eb872313f616842cf8fa718ce278a930c72900721c9247fc1e5033d1c9e2d087268f331d848f847278b3e3412392c7cd13dd00e639380390e4a1e6447f8efaa4bf0854008524b8b6e19048b6522f82c61f7277dcefb0d6a3e6e52c87c914a53bee3d0831b245523fe3cc8727245e00e23ccc72500723bec37f87010e06497c557832b065a1e6447f825b1f352abe3d28aaf04ca492c717525f8dfe16842cf879b0f2e260c4ab525d937218dc53949838b42167c92c819d13061c1c5d28610930706744c15259842a00140ce91509df749642cf85a11df6031c10a80050656468a77dd2590b3e168477d87a1064a496e19591729df749642cf85a10d821ad477d800b0f9240da92ccbdd0f46495e192832b249b0cb48b947258e4a29c4926872500721efc3e68a891882288292ac7eb10220432929c76905a149363928a71249a49463df8a88a49b00e4392872714ae167c2d0897f065629c491a87c91509492669b878905f22e7a923c5551935490e060829b04c548d63b092278d7a1e82910c18106b9484e195832d000d470e25b8ea9014545860cb8262a29312e407384b2a26f193c1d68ac8a223193c61a50c38ec21c2a7cdc73d13060cac3cc8f0d0c213e3e2b18cd29e97001c1da92269aa329c4675c7cd144132567cd849e986b1afc8e14be3865a02f41314ba78d6a430a5d2c3b900352abe064922293071cf41329151244648d2405c50309fe264a39ec32d222100e6391872714be490c01c473b853e00ac08047398b6e2aba26ad137149d0d161dc861080731c8c6758723007237d206cc299240d00e6391880b149e0364042873d0e7613544f086f90de200e4391880b149e0364042873d0e761ce426a89e10e4a2a2c3938a5f0df21bc41a289c5174e1e34169813f044202a441788311f162bdc5b98a3d1e96127c54183750b6e18f479e43458e46202c527872515161c9c1a28a5e90171c8c90f80d9010a1cf439c84d50e4627843928a8b0e4e297c53c87c90f7e2a4454b8b4f0dfe1c0c405829b13062e945d3878d1dee0d1c8a84ba78de219ec3478c9515052e960a084ad0146031c8a884dd16df0c6418b8f0c93072d3c37f870310160a6c4d38983138a249c04289e116de095c5a68a3d003e2e9404b8b53174e1e342568af309b60804774835a974f1bc41698ba704412e964d38b4d147a007c05188d100820ee45f184e106e63b94209480b9306271404289e110162dbc79c86c31dee028c09c835896df0674378825b06322d346a88a3d171e269c00f8c349017098412e80c9062e202c1dd8e449307066c14c864916dd03663918725151603644e28983174a37d654b87bf14f136de0639232974b487c14c819b14f21f245488649169e1bfc3818b6f9a46450a4c1c7230e4a2a2c06c89c50e4e297c5278345868a3e3c46880c7240e0a6490f43458e461c94545819b0e7613544f0872714be16ec1dc8b3b0c22183451e86430c922a0c54887cb14520d14270924d00190d161bb86f90de203044d3808b16de330206cc73d0e761ce426a872313c21c94545872714be06944c180ab018203240639233134e009c5d2825b04ae06746828d5111a203645418db7149e022c6fa83449dd71ef45484df58df21bc41ba8383093e28f443a801f22910d160d2872309aa1c945458f3d0c7a2a443de83449b6f0e2479e863d19d72a443e48a7881b31bc406c8bc9179a171410f8777068b33ac54b40d9900e207c0d681a9003e07b451e8db7149e022c06c816d068a0d745144db79bc214342228df4974b1c8c3938a5f1306031c3928a8b246603246db8a91249e2e943084db78e461c9c52f8983018e1c9454592330f7a2a5c3918ceba2c2284a4c1c7231306084c50949838e46487c391898319d6269c39e84d513c21c94545872714be1be446885bb0772138426e8db704ca067453c87c915223bac5a68647149e30ac003859914da44de2aa8cd29dd71c8c53c87bf152e1f24548872714be1c9454583b90b76269c39e87390e6e28f4294801f169e1d8c5f18ee506e612e4211841297c71bc41ba838917c536de393872314be1c9454583b90b76269c39e87390e6e1bc418c8317249a001c75a8ee508960dd41f88529147a309400f8be395062f8c0d64ceb8e46487c9098a12974b0ee44684b8583c21baa4c1c1a50e461c94545872714be020c4c1921f05362e1413049838e461c94545872714be487c4c1915104c205841878347062e00147868ba5249a16543088a7902421bfc3df81370f122a5a4c1c7230e4e297c3928a8b034a487c5c28253130638bc08a8a129307)) (q (ReplayFast.packedGroup 6 0x166c3ce935b22e64d960f0831d0dd64d7a9b1d29b14461f1c53952dd941a4b749b0ca3313e229ec52a931713394b7676487150b86226c59092dca6bf284494d8a0ca6bb0aac11d535b87de109c23553598a8a1d9c394816125e211f42a3842106c60e546c1c3f1096915162a293251b054d560c981dca64b1dac3c24d839b06151499293552609433632690cca6af13e452950a991da42a446853558a8a360c9aa932525321dac64892f726420dd4309865d0cbe19141cb839b0912001c02185470b2a114c0c885830dd608141878e9725764b1c9a1c7ad2686290a9aacdf5264b4a643b58c9125ee4c241ba8613064a0c549a68fa712de001c0028e451ab20e5c46489210d0648f4765873511362c843e091a90cba192c0058ad712fd360e2a2876b192207a419381e1265a153c160878d1b052aa655489f704d22892554caa31551360e99086eb2609151699285450f0a360a9a9cc5906694d463d98a72a69f083461e52f3952229e43e48a949b07324497b86131b064bcc9918df50cba4bd2979cc910a9e15242448483091632322a2c7630a89360e648934d06ea360c979534d8b36151c9a3c4890916015a979d2992516153c00380051ab211cc241891f124640dc46484e50ac6325c4a14545a64a4c849848c910ece4d1c0b085452646360c22a92f30cba192c2bd534b8f7e281a6c1c007000a360c1cc53478ece4c94648854902d20ce419a932b268e0fc47de5347a64a1d9c648854902d24cac2c18375072e001c2ca93470ece4bd29a4ca070f862832955ca9725562a429a3c3070c261b1632286c49cdb4d1c7368a4ca68f4d0c5085345874248629a1c7ad146229c45378fa314a51b1699986c514214cae3b38df4a5e71d9c9795325a6561e1499253418e361c4453f533f8eb6284a99dc03926762a52997c039150e1cac54a5325a6564c94997533d88ea4102978c07325e14cbe648932d0a9e151c99792f4a6771cb452d532fa666016499183f1060e184c1958597251e192c9975339951e4cde51393358f9e29da999c75714214cbe94c932f14214cc623a8226a65f0dd476492950e96099c99789f114f629546cb8a44a65f4b3481d532d8912122c02a532b8ece1d8c9929304a6174c2c50952f5a5ea4aca994c9fd264f28443e38a06a53b1cac52389bd14f628d44ec8cf9133d3bae94e8eeb152a1eac546532583d2078499086eaa6470e5c1cd80091b054c861f7842707350c06020804306014c261f18361072d4aa69549309152d4aa69548a910f8a28a298fca8313c227ec4e28a8b14523b5413582d7126d4bee97d89fb0e662a2a98eca3b1512297454789a5262e27e298dca85146e27d44d0909514b13bae3d48eeaa6331bac9475317815e459a988d311262b1c3438c89dca627133c1de531195261c4c4ef530f82d205846c48548a60f3b249838a80a61b00e439789f6a6174aa4984ca8f0f72289a954c7ab25514c1e33e8a8ea60b4ac495953038d5a456a97ec75725f94c06386871714954bfe75e92fd8eb62a5a97dc72b0e5e27ca97cc22713f54a6694c8a810e36293297bc16902c215262a487010a994bd650987ab14194bce3b18df4a5e304cc08e52ef8ca24bb65098a070f6e2832975c9d525d327843db89daa5cf113437552e5954e28e452d84ed14e937d695f8df4a5c72f4452f8a8b17ce28f2953d1cd1dae4a9c970c7ad14dd4b7e4ea87ad13c11b165e886c514254b764ff8a031716282a96dc9d913a22e2c4e652d9820a041c09c80a6a5af00e49648a5aa5ab292423a8a58a5a7120c26c52d1a40a4b3e1488238a59b280c23a8a00a5970fc41f184d8a59300e43988a86a53f4a7c522528b8ece166c2a64fa18ece4a2a362cfa1113e22ac4a186c4a58f28f44e28a971506297c54589fb0742250c8cd889a9f4323c43ca87ad1f414a9e8e685c88d8b295453d8a3307421b125e8d2a717a2297a962c70d0e1e2a02961c34d0dd54afe96192bf15254b0e3d487b314ed3e3615390709f133e247c64df59bea2a52960c6b314f54a2e2cd86bb25154afe3d68a74a57b4ab47648a91150a29f452c92b517a21acc38a8d40a5772a044c08a89138627e416e89dea55f4abc54752b9952e29742c48a76a5434a8452a52b7952229642c48a72a56b2a141d08a3697a31cac5e852b3951e2a5c3db8a76a5634ab454892af8f5a29ca956c7ab25571f0c53c52a995221ebc511498794be29e44c38a4ea54f1cc45e852a594b6162453a52a383fa07727e3ca791f8e2a52950c58914dd4a7e2b18a6ea53b2a3c54b87b115254a6e3e287c314394a6638a871714894a5e94b9299132a13c4521529989ca13ac4cd529794a628fc27e8996a52b4a5439a873314ad4a564f5873113e54a4e160878aa52325cc4fa528fa30e2a3c54987c914ed4a3601c89f70e6a296a945c54708fa0e641cb842707c61152944c3ed250f109c1c9512ba19644aa942c15f00f2034261bc6ff0c8a30da941c04100860c0a940c27d035949fe3298bf0a4fb085c1684af989162be293dc18b054a090293cc039050e188c3a1527783ee49ae18b835c9f2f080c32481cc90a72b6c17b857111ee0c3c08c843d86ae0d6c14d8180874b0bec34b87868393083c0e4415191b22bf42f7843d11a62b4c7cb8249048a0e940a88852997f1c6c65f522d8e1e338a260c879106e) (ReplayFast.packedGroup 6 0x4d4e2168fe70aa61d9c96992d726a64f069aa93bf8ece2c429aaca9d06ea00049d49355277b29d454687cf14494d569158f0726a94ea6524936594861f3c50b53558e2230a46515353885a3f9c9475185a6aa46149a95355944e2a4c3e58a8ea6a72a343e28a2487eb0a549bb4259819a4d4c25583f526aa05a49b293a9019a0fd49a9856b04b24c129d3d205047509669aa859502d20334216900726a611f4255936509ba39140f4935b0a760fd48de865d202e336c9bf825906612e160f48b84a6ab0fd406693530ad64d949d39365019a10b49a9847d09560fd42b591bd1fe60e5400493590aa24c1432f888f04021d2c5e7834726a9223e44793bba6de4ee653b87bb144d4dbe3d787ad14394d961fa80cd26a64c662b58df4a11b017419c43f5819a4d4c2b584ab096215b423e842d0ece4d940b4879d0b2e166c9b7860326b64c641fa8007000a356481b83950cba42321fac74b03c20cac18e86eb03060fd4004838106ce1c2c3088219055a19a21fac39507ea198c32585bd276b1c2c02a8ea700f64ece08082b8a633166c3ce816926324ec66ac8e27275b001c3df9036a6cb1d9c9a9847d019a4d94004836327614d969a9847d0ece4ebc06691bd0ad615b4216839507de4d949d993ad0c961e7c2268551193204729d6d3ad276a4a3a9dbca7709de29729dac6bb202d4eb63b3832f275a1e7c35f844d1b1a4ec2962d2c514fe1c5454953b3a75e362400293b1a6b215429d7c05b02c236242a853ad8e16085444c53658ece07a43cf5353819a10b4648930918f2380c1cd800909120fc49ac93650ec64d4c2a853a98b56017419a8fbd06714d4e9d4816909124d4c0b4805d0b564eac62c8330a75725ec12c84dca7531d8c24480090b36484c3c393a39d7e355a9b2c0cd085a32449908c7907364d949d193a78cba4c129d1cdf526cb00249ac84890ece15440b4879d0b364d940035359826e058408e5077a19608fa7c4c48320ed360e23e85470a963fcc9788d82857b1c4c38789d6819b0af43b58785019a0af43b585cf1f1211f4394930f858a1c2a7c4c0cd0bba0af47c4930f26b2194432b930b260a34243b58315269a25bc003890d921a35629acc2bd274637d257cc76b15f24d642a353a3862a4e8a7c4c76b00ba07849968d891a12153c02a82c102260e1c7c453a5800a112c6845385a70a1c2a684c76b091634229d1d30f064e4e8c2cd8e2712de1f046ac53a3864e1dac9878af926b24d344b78d590f8246a215eccfb05794e861d08c169b6348141088db0a73f1944982539d99be2a229cdd39b149a1c7c4ef539b8e321c5c4e75399a59a278c50589ad044e28329cbc4e109b2145c21d53718472090438192f10a9d4c365099371141d43ae8758a0a8a8b00e49868a94857b0af406692ef0a894e363648956a7174e2c527530b88420d8c1c945459bea0af615e80cd0ece4c2c23e838f07221ca498792f1057a0c7418d8767019a17742e785450e16166c3ce807f12ae4d6c10c9205048249ec96182a90cd94c2e18e831b2666173c9c6930aa72b194c947539394e64e4656b8a70a71f481411f538d8912122c44c530b8ece4c3c1ba85450b36165c7d38007000a356481b923d0e6a247c272856308ea1c5c6b98ca2857b33ec15e4f8983ba011215ec2bd019a3e24328930aa71728f42738a5e9de728f45488a5f15160e8423a8ef29f130af47c453898e221c34526525b812a020a15ec0cd0b9e1d9c15e838908fa1ca4385807f11310af63b3930f019a17742e782bd0b361e742cb87851b12180c9b7861124b6194432c8657270a1c2c2a7807f25e23b4402081351fce484c10c8241055e4b344fe8a0313c627fc50589ad0686263a9c2c48909164d8c476525b857a03342e7879d261e166c9ad8d890ece1e149c2870b0a9e01fc9c4925b04314e262e78d79065e4c660f09318a70f286450a8a211716288a9c2c48909164dee48d937b11d94e0e54b872b15110af63b382bd27061224245932d00a60cba9c1c54b0a8e05846c4937980ba0cba15ec767019a17742e7832d0a8a1c24244848b0032005400b935904c21524978811d008204d409883931fce08fc1f8865b02020af22a2c70b0a96151c03f9358819b151423e930f019a1dac394811b0582044c3c593590a8e4de4188830f062a4e0c6fa92bd86ea184c2d58c8d08a6113c2228381070a0d9c02290cd202e4af495953838b2a3eb40038d5926fb1eb447253798a8a11f4066876b0e52046c9ac854705821e2c162930f26f24df419b805506ce4dfa9c0c6b30f294dfe23e870aa6fb1dac193934d000e35644b7937b8f8e23929bcc76b064a11f47c4870b06ce32342878c7ea6b336241b18056819b33ec9ac80cd26094dde106823ca6eb47349ba4bcb97963d729b9c6b313b14dc63d48a10a6db27ec13789e08d8b0e846a040cda6b24c3c0669367067103369b693590a8a4c3c18383750c2603342c1937107e24dcc3628df4a6eb2a0438e89dea6e70c5c2ca9172a6e33ef46fa50778b2a001c0028c7e819b4c3c23e8df50cba197c3228ff320ee3ef42a38549095e1c0c066536f87c64daa9b6d30f26b24db419a530f80b64c3a9b6d35926ce4c129b5c3610779033671b851d0e8a098403c80cca6cf07840f4805d26cd4da63598a88a6cf4d6c37553598a8a1d9c394816126b2))) (q (q (ReplayFast.packedGroup 6 0x50ee5238a3f148645ec5154905827e2412980d30127122a4aa1cca530ac628faa18d431251d50de2b18a00a86b0d5c1ad82b11c7d50ce6c494190b361e92a18c767049a194c98583930a8e153c02084270b360b0435e86eb03f64fbaa17c70f148950b615d8bb6849b4384126542b854a08f2a14c26f050e2632488c911020a0ac40c15427842a014aa12c6c103321842a11c079002d0936126928ea843061c11c541f80e2005aa0ec1f706ad506e23a903aa30b1b043d042bf857e1ca48c284b4a83311346c454178ece0afc39484b50b3a4bc2a0aca830e1e2a52a09ca7f0e3a2772a00c9fd0616278a9ffc35b06ae0a9c2b053fba2b63e9a9fcc547230a153a9b3ca5d151232dc51d50eb915243aa987c7630e523fa48c2c16325e1093612690e187de33ea85dc19126e136766ce87949f4329d44d184fd14952a8e5518aa9138d2ef60848bbd21c20412126c24d1be936f67f98395085a151a126c0cd0ece093423e87a318f234dc99683c0849b093469b83ef8ad631e2126c24d07de03349f782e10782360e35e847183f61baa1e0c59b0b3a4ec2170c7670f450b06002811c857f151c6c1805b1b110936066824d0ece3fcc1ca83970cd60104213842d22f23e8485d811d000a1af40fc86ea849b1d9c5cc40cd819a10b4126876b230a0afc244836306ce4ebc16085dd0712194441a83c108e200fc17083371d06160229fc6ad0d662a12170c31128020bb495442c1849a1dac15f8489275e0d9c1b180cd0a7e15ac16083c126090b06126876b230a0afc2448367019a14fc41a91bd09624ebc1b083630cbe36f49b3833705c20b04a088193257b0aa411d42c1819a14fc8de824d0ed6461415f848906ce20d49d7836306c236f49b3833709564fdc2b5856d00124af41604dbd8ed60c9c9ff94070f3e111c003453f849a1dac15f8489275e0d9c1b19185019a10b41cd865d078211c401f876b20e61602238cadb26090f06244876b280e4c3a15fc0cd085a46149f8824d0ed60afc2e785dd0cb23f9c23e856b237a4ebc9fc883527f60cdc17094130a7e11f43b5863f0ad620d4a0991bd066e0b8432b8471078236f42bd8455125a42a2a09c21721514fde23e91f927ee13729fdd185019a10b415f85cf0bba3f9c23e93fb23790f063b583c1077e165498753f9864e0c5410593f8857f0334216918527e209341cc839508fa15ac8de86630c964c143b58327062a082c15f8d252823083c0c942bf8ed60afc69253f18ca219741ca5185849a03348c293f1281f2b6ca06c2ed1b5150060f081dc858312243b58551058207743719400a817084c16754098aa204dc2c05185819a0934a019184a7c731649e15185849a4f8c77583152309501e193859b000d4c3e9878550a80b27c413789d6a7c703349f1856b27e309349f88df4a7c74f8c12680cd28072b6c176876b0f0d303e6078cdea80307745c286db08aa001a9f1c24d27c60d8c1b093211bea4ffe1938329000e166c9fec6bb08a94fee2ee85cf049a1dac0f093f9857e1c2a9fbc5951c894fd6385821718fd4fce10081dca7c703349f1856b27e637d29d7c169275d4fce06693e30ad609349f8c31527df4fac53b8a930f9a289a9f6ca5d13be27e467989a4a7d74fa451287c714e94fa63df93e58f822872969c59725a541de1079076a7c703341268c791902194c9f193e518f14f9e0b28e44a7cb1dac9ef53e3819a31e464086530cb617749f1824c857f0afc0ee53e3864e0c54105928f15b60bb40ee42598b2e09629f0ca0713c6284c4e489ff1416280c4c7858909da4252770c4ab1dc14f7e6fa8b1127854eae11c82410422029212ccc811dc20f8c969424d84b24eac977824ca7870cd49e0d35314e61ee450e53538f6e1eec511433594f22a44198c7cf145109369d5825926a605a4066853b049a37d42d5805d16220cd2126d3ab04b209349a98169019a14ec2ca800726b64f041988317170a4bcc9e193dd951a4f6e3db8a74a7871ed43d88a22a7834eac6fa53b582d21654301800703d218429d5c259049a0e241c1836100124d4c0b480cd0a7614dc2c185dd0b9e10b42cb879d0b361c2c9098603000e4d6c10c8611063a2e1400085810282050c120928f055e4d8c98e424d84b20934977824d019a4c649d5424d819a4eac8de856b095612c42b68259071e4d4c29d85370bba173c2cd935b278219643a5802b049a0d1c1a681dc849b1c2c126816920ea4ed419753c18f3a4a3c0b49017170a001481b923923514eae9a980cd0a7614dc12c85dd0b9e10b42a9861319023b847f383e30c82196c32993c11dd60cc49d593c286632c4419853d9949a11d452e53d1842231fa9e0c53b0aa6165c96b93c1251d4d4e0669353001212241b193590aa21d9c3b193d125e94f4e11f8239052a02929e8d35309120d8c066800926b215443b1876727a14f3e0a08143047d4d4e0669353279e4f4c2b59304a11b016c84653d785264dda9eac0c7002d4f4e9e780cd26a615ac9e8c2590ca237d29e7c0cd26a615b412c847d0b9e1d9c9d7870b1c3215446c4844d0f3d4f362b5928ea797280c057898ea79328ec52e8a8917162a3a9e3d20524f54d4e12c85dd0b9e033421685530c2632047708fe707c6190432d865326a63bac3b192d327872c449e153c58e261c444e753c3a65e4d52968c20d25a1) (ReplayFast.packedGroup 6 0x523654a8a2529171eec53a521fa43e1ed43d98a1ca91310841b1876b290f12240bb8df5290b4a3c2cd800727de4d6c6c1548189fe28c26a0c475196d30160cf91fe95bb111422986ea88432d9456e8af916ca1dac6028785084203341ba8f5b1a1252042cb8d40a907276c5398a59149238644fa8cc71341350646688ed11ca248c38c87c31a82002aa40cb650ed61e147ad8d0926f93bce9c58ef2a8ff1eb466f8a70a6fb23b49be88d0a8fb29f454187b714dd386e02a863f0d8e34aa6a0c6130ca2197432288c9119e386c695868307421cc43548d40a70b31fc6464c0595ba2d9457c8f5b1a12301446b906528f930165b28add15f23d6c6848c04a6c3007c0578bc4a3ff113c229861082ab05540054d25930a2a0c4e289e105ba27ea56ecd2508fa47fc1cb865d16ca1dac1ba878508fa122c241861315b947fe5b2876b0f0a349423e913b0cae1944210861323fd4be654892f913894c967028c03279147fe23e939b0916120c23988cf11da47fc491800b07421cc43ab8db4a27718fc32583969d97015402b8053271930166028eaa9c3338645244d25980a122ca3f4c05a64a2d92210cb650ed603341078c05084211f45b2820f0ed603341ba8613129e520489d8d2507e212bc28787451fe60e546de823d1a1205dc0218191119e015446488ed00ae248c646864d0cbe25fc38a87311a56002c1d086a90d123502692cb650ed6108423e94812276253c1ba8613096a447404c8d250c961914326800b1176233c46488ed11ca232c344845d0a0e1c545e58eca9a4b108423e8b650ed644ec23e876b041e3492984d36114f944ee10790e18b9e1c2a854c20f05be3e32842c683143d250e5e489429c87083c870442196ca083c3b580cd0842301621690e088432d943b5820f019a108484283f1072e173c7218d09072601042ee8c05129e14843289384a10b2d9406684211a121dac4a783750c2644ec1cb93092902197485492d315bb4a6448f88c9001623b447289230d12139456e90849d573aac46b548196ca1dac4a780cd08423424a3fc8d728fb23b43df88e4a09b291c4d98a17209a27a289dcb650b9e177489d86511d2e1dac4a7820f270951ee4f4871713f144ee5b280cd08421dac4a7947b1a121774329839300824fbc602c20f05be301489d547b96ca1dac4a7928e8843083c3b5842121c3432c1644b65849a43845b2547992aa28244d68a0b05ba278aa3bca0728eb1eec4fe4ec180ba3b02a39d3bb258d09663818258a8e32a245408a8f1386289c98189f8a8d3191497a5455a83e4372a1cc5ef14ad3bce7798a4ea63728dc52c89db134213d498d4b6596ca50cea2a8a12a5df12bc420424d849a4bbc5b2c24d019a1d9ca198b650c7e192c7f98395072e0104216847d04b21c2c2fb87a0a8671d9c1268b7b0f0a1e1c2168c7915b6075c2e78fe696cb033412687670c262d9423e9433287251a41f883e30cc64ca4969874b1e3e099c154829d0f46160c7a88a8114ee29744ef89f928e226927a8cf51139151c62788e6719d21302a34c47d0ece3fcc1ca8dbd008245e464c8ed0a87311f43b3865d27e21e8c7f9804122f21e842ce859b0d7a0b02a19c24d16ca11f406687670b9e194432b870b28723c7c3d185830b2e50cc7de931793fe282c98b8a0ca8671d9c77087452866096473a854ea87309343289356a62f280c4c7931713c52d961ba861316ca0e5c98483f125a64fcea1b8a09140e2804501939588ea13946bd4b658c260dd4066824d0ca2195c3b385cf19024c2c2ee8fe70082096438584830cb2122c5b283d7a7363cd44ff8a11140e282c5008a0d07ae280a9abd36326713cd679a8a2d26ae28fa9aad43914b93866547856314e52d96021804116b20c041548bcf0f4208f446280f521720d725acc23f04720abc05242598e12153c0bb8e18849b09345b28b590ec615ac640865327be09345b28b590ad63204329865b0c821d8c2a98613277e096496b935496b309345ac863d251d2d665ac8df49b6336c446b4b5996ca3b84216824d0bba03343098767272a11f41c7856d237a51a497292d7251e4fbc32a94710d521af435d93f3286648149888b591c4e1544160811711ad2d66a3987bf151229744e18a3b16b2277aa39ca3114a629c44dc8b5913a951c680b87a5088a4d6aa37c29b1dd2452aa36ca0728d71f1c4fe5469a5a6391c22883be9c0b2a2452e8a8f14ee381451d5441a88227229cad3951901519e3f0886aa8cb4cb49a386c696cb33ec5b2525fa4be1c2aa31c05d03412d6614283a116b151866828e4504c5517e3598a0aa8bb113c1df4b6596ca37d25c1c483170550de5089437140d51660b39458a54b4a9454a545b82be1382a2cc15f0a913e567ca8a4ea8af2a543868a96a8ab2844a29c7ad140d51460988e18a89f07f41ad544d83e60772006c01700320032a25c20d052608e2a24c1351c31511e683826296cb1d9c3c28b64a88b1d9c2a5854f0b363622a21ca71181628c2a18c22713112eae5218a5313aa2eac4cd4b65a88650c21ebc45d074242145b283d6a887167402d87671b12151c2458052a8830b5c4fe5431a8624a3a73ac1351ce950c6a1887670e5211f412685cf019a4fbca1fc70b0f42386436d813502620d6aa18c0cd2862122c170928f0b361d9c3d086bd235240dca1ec7bf1ab1)) (q (ReplayFast.packedGroup 6 0x14de019842d03e223a4598853d0a7614dc2a980cd06ea184c814873b1c060e6c1cc83f10cc600249f98adb18b200043c3874b1dc24ea416993a304ce0a8c8ab940f1da21f3c4c88ccb13951cee814859b0b3a0334019853b03e21e8468386a9085a23a4598853d0a6e160c1ba86130b9e177432c86571fce3cd400493f315b615c462c80010f0e3b8483a93a9014e0b4c9d18e1b0e7602aca0887cf1432285471e8a20a823294c5188a711c7b1cc471e473b84c6099c3a2873b281e1f3c50c8a151322288423a8ccca81f294c4ea8ccb1335386e70d8a58a7e716049ab803f027a050c9925029806610b40f888e9194f2cc45b2d3e326092cc6328865d073523a60f880330a7610b406684ab096215ac5b288e90b2e166482c930527e200245988ca696cb18fc3258645072a42ac98248e9806615ac25581f10a7a14ec21680cd27e61d2c814935711d20acc334838126462d92814d02927e14fce019856b237a41649828ec104022b749ad86cb202d4f4ea4e8a08a6e32a3c38a8a7ca647476c166515794b229544da8a5713a219f449b4ed1949229f49ca8a729c7b302c1d091569c372a1496a92b51a7d23a6019859b019a07c429d853721c20e245b282171c3507d671e89cf0e36275a0f8ced1006623a42b88adb03ea14f429d842d019a4dc40f893e32157166c2ce9185000d07c633381f114ea2a343e78a2503fa42aa0f8d35125e6166c2ce80071dc207c499190ab95ca0d6c8558356a6a31ec49a8537180662b6c6d48b7705da4d0e9de9323940e1f3498cc7c9144543fe56d853d0a763b82768c8e91da241f6493921e9dc30bb41664ed1806623a456d81f50b3616749ad80070d7a43fa4a1c20d27a523a60fa8df50b3a5212447d319006510869a0942f149507d601980cd16ca07d4a0783ee83eb14f4770853b0a6e0b4410b805507824e12019c0cd084212241b1948719f607d42a3803307af1d9c982403386c612242a3876715f215241b083750ca21974019932328b22e0c30986510cba191494c8a1314224d0ca3f92a1128622a2019c3630912151c57c8549001241f41c2888f0cbe194478f80331fa212d43a28e7506b20d740e9804483eb07d421094870912002406683750c2623a4a08859b0b3a165c00383d71da20e049f9532586b64b7685c87a09da3511476880410b2e16742cd87670b060dd4309839b282e138c28e87451d761e848c28d07264a098c96e43d78b3a1224a22800909360d8c3b385970b060d9c1ba85dd07060e2431f90e126e235e4309863f07ad4dc610c9371055e4c5aa08c1f52609430663893331426430450653f7855208e29aac5950b32001a963c72d140539b628793f699b3114c36448e983ea10841b19487091203341ba86130ed6153c0bb8113260a4d5c695859b0b2e1aa468380071cda3e8c8c281e3260e4dd49638cd9286a198c159882b05a63cd42e59325252a4cf42e1889b15ee2c844748d1926aa158ca21533d9a6629ba98fc20f0e15336673681930cd20dfc66c52c787020e1478f866923b638fca4a52a7949229644fa8cc5134143063d58a4d13862974540933d13bd42ee334870b058650440ee81e303be18427d1c20f218139b62ee838719b3476ca26804483eb33ec0fa94870c8a197c32e86510b0610841b183610912002406683750c264ccc814905919b24a641cd80411cda293c54b8a3d14f22a0c5458ed70d06158c7d18af714be23a42ca85991cc61dec003818105a607ec1ad4e6d8082010c0c88259253241642c1861321760aa44628e6d179d42ee020905925064a9c7de90baa54f4a642c186130e8a0d647748e6d8a2e39b285dd0590e960ad49f08599258d3366814905906ce0d841b1848900120e1466c50298ece4a9a66cc65f0ca200cc66c8767288a1674a1f4cd9a63e3ef414e8f230a1e336475d854f0e06097a019d205055240a401990baa63f191432e931f0a3a143c9f0531f8c8a197425a874b056a526c0fd93e10b324fda953c59b0b3a1e8435e800699b339d476841f58ed61e14a4386450cbe1944210836706c6122406683750c261dac2a78177293e4bf40fa929919b21d1441a870b25f6083c16192bb254e226c5908cb128fe3e5498f85171c7e0d6266cc42109120d8c3b58177293e336482cd3bb20b22a5a66cd4870ca207d494c842106c61dac2448177293e191432e858306c200243098cd9149e2a5c51e8a8315163e8c9638a5e99b3521c32f8651084219740fa839b0086064474b848906c61dac0bb949f0c8a0d8400480cd06ea184c66c92c79662137266cd2990b0616ac02e81a126864aec109902483eb1084a43848906c61dac0bb949f0a9e044c1b386450cbe197432883750c260e1441a804503ea143c96385ab15ba08049dd41f588420d8c244876b0a9e044c1c2804506ce521c41a8177293e191432f865d0ca20d8400483750c2612d40fa8cd928e5527e2cd8c67000d07d63b593f70e1607d4161941103b9527638a8a10a937241466c549989ce13ac4c953459466291452a934514f5521e210948706c612242a387670ec62be498654898d062822a43c42106c612240049489290e1d8c2a7817709361e32a43d32b08420d8ca43549794561414521549583ee0d6aa49cd671335394672889e8a92313ec503548f86b607ec00354898ed61e14a44521fa43e) (q (ReplayFast.packedGroup 6 0x2572a6fc325241a468aa6ec0071191536619287a2a993165ca6c94c8a9af535c51954db810a4492a65ca2714ee27e452e94cb13492f9e51d8be714b919c633885eea9b31d9c24194bf08c22c0c3d186bd27cd535e53d8a451a822952a6aca0b140627fc9668cb6a9832b6c34b94c0a9a71aa435e897f000a001c91e8c0b119d534602d805d0d760cbc3d24d3d8582001c69e5105941227fc8828a00a99f382c36a8d36a9931d9c2418597297e2c0c3d186bd299237daa66cb0329994b4e19587a09dff1d9c2718a9d25a6120c2cb8efea99b1e7c3d186bd065a3562a64c5970ece05940b094c90aa1532e0ba8002a993118476654c788fa41f4a5f8905216612d41f885270cd605fca62c2b106b9530e23e87670a964bc425c54c195b615bc0ff846b0dd50f6601f83d883d70c740f554bf8ece165c3cf54bd863e16743d254bb865252e60038005123d52de05d8016a0fb41f4a59d4b325e552d601282b10a2a4b62a59d07d26a24f72a58c56b08fa1d8c3c4878505d63afc217842527f242caa57c2d30f19140e2848503148552b656d81fd06ad52ae4158a00a95309bc4fa54a78a3612caa52c2eb141d528e15282f50ade2b6c0c381fd28fe4b440d193d183ca0d5a9d5c2a505ea15ac56d8571111b061c9d547e5881610341e24593a32a46f20a5c7eb0fa622343f285930046052a445c51524ce222c1c093d0a0031eac539488ba4ce52748008f8c8acf00c44458566a94304e409d823a9c5738ac524543585ca0c44a1a82caa93f1e341af817f16a5527628d911c9ec305a47b054098eb609aca044cab86ea40ea2a6c54719561532a4dcd531d35525e5b68e9aa92b1d8c2b58b6b0f0a2d4c60381350e5242caa43c69705ee1e32a42c007206d52068ed831106b55026a04849197922f342484c1fa4f2022c60f88d4a8ff0a940c381c4a8e7363410b870aa8d311f4259545980ce01844b283a107b5515602b8410a89f0ddc50b544d82261542895c20f22560112a1fcebf0f1138ee71d8cdea31f00148c7542f9d7e1e2aa0bc1d3040950461bc868d0b85503ea0188d4a81b500ca04c8a919bd500e5e48cb4a7e70eac00d480b901626542858a2a851b0a2c1468988a7c7063456d878aa7bf146c3ea50bf8172005a7f8c20d0bce08f42dc94549557026c12047d588fa2aaa230c4e107d6136a20ed32b237a3fc21ecc47d014242fa0a9c7d510d20f620a5c153029603721ecc3d907b6107423053ad935a09e44f141dd8bb207729adcad7150d4d3610782cea65746f464752cba59628ea990c4111a114b2e5158563146107ae35e81fb03d5329e653934ca54714f41684b038b362c0a8faca3b074229728d4c00722630b142078550a0fb41f46fa511399be2bfc8a950c1842e44c285fd1bd097142ee15391f4a05300148d45017842642fa766cb7109c137de0038e452225378e2738df6999712cc25c809f0a4d2fe610b8bf8994f103c02b4c91881e001a447c0431d990f5ea4b84fb29010b8627080cd8b72005a019c033085a077417086450e7615ac1eb80cc83e30aa45db40cd83e203343d181dd05c200cc216873b111e15aca34488f83ba0b84019842d0e7611f431f864b19b63fcc0f88551072a15ac8de90070c9a191441a90bb219a2cc435f930485c307c406682e1111d2cc6244800702321542447c1dd006610b46fa856b111e0e6c32393e2911f37d43b181dd0c7a4f7a105d08711ad07760f880cd04161d8c3d181dd111e00cc2168ca683bb07c41058763019a1e8c44781dd192200cc2168399091207c410587630aa215c456d8009019a2cc408e81571996199c90f8ae5289d332e44781dd192200cc2168399091207c410587630aa200242b88b31023a016402d8adb26421b2c80b921e966300cca01820a849b41cc56d420b806610b444781dd073212240f8820b0ece37aa105c1f1111e00cc21681dd07360e64244820b2596198c59883f1049a4aa47de8bcf218109364478033085a07741cc848903e21dac6f5420ba656223c0ee8033085a0e6424481f11bd507760f880cd25461d8c3d180332546223c814824d03e212241b08de30ae20d8c3b185511d4a13842168b3118b21964004811d00b2082c56d85dd0b9e03341ba81dd05a63afc97593a3229a099c1518a011406332c4c752a3a05209341b18489111e07c4019842d25461d9ca0452a39bc600cc216888f16624c126f1d2a3019a07c46f187630f454a8e019842d0bba40a412683831bc62b6c90f892715ca4a8c336530d915a51826f1cde30ece40a4986501da03a01126f1d029049a0d8c24481f10066223c6f18550a05307c4066876b0f4640a2998c039150e1ccc4fb530b948611745155029a0522d928abca4313724cc44f750298ed6223c0f88033085a194c98583930912154409b8045281a223c019842d0ed6194c98581f107261224a04488f83e2223c3b380cd0f45223e5b2888f006615ac25581f1085a194432e900723f240a43b590591f7a3c7c5e793e0a053223c0f88033085a19449f880090cba3fcc2b591bd0ada11f406685512052047402d805926b61b2c80b93bb142540a682c820123b60d6c1ab82b51c7d3f9e35d87a4911f223c066876703e21e8a70dd3ad235123a68cd88d28a6f006c00b84de83e300cc21681f111d21cec81485970a6d1cee31f864b0735) (ReplayFast.packedGroup 6 0x383c3b186650f46382c62c8c831eea0c7c6b1844d088e4bdc56d878303aa533c3a282b5004e0fe463c84890239533e3a5835f0a3e06029d9d4531c1e19942308e0b0ec61e8c0f4865d04aa249c74c802b299e15bc2b8924d065e3ca40ad81612946029caa68745276555363a580ff0a45528e004848b1e9a1542a29c4611c1e1d8c33287a31c1654e46b1844d25ee15bc7d88ebf28a64eaca25951ca8a7383c33284612a72382c3b187a31ac6113497b8fb123fa54d4a8e829700a14bde3b187a30f0a2e4497b4fb18ec615bc56d8ebf03b21e1a230ce0f0cca3ec42305303818e43727d8c763162219449e149198ec636a46718ebe88c33ec470787630cca528c23086630cbe54a4a2987450a2e00a448c954d1419246656d856f18b22b940fe81d9295a0714446c35f211a056c3014461a946120c3328fb11c1e1d8c446865d08c2144c8c484d906d2112448c8a09142626b44f189fd14164c0c506491992323162446c66529462234707876328a6145caa1554f93c228f44e28cf9134d54f63dd8a15135e272c67c8990a9471994a51865d2a7654f454254a3a946282aaa6c6cd2785552e56d85710ade0a8457281fd295a0d7c18c8180aa9325b4518812f14a53ec6a9d8fb0aa8f0da400d553f8a3e3c82a9dd53f14253ec63328fb10cbe28327d8ca0b0cca54f4a9d86651f622234aa1d543141155166b98498aa87272450089ad13fe33e44c7553d8cca528ca9dc65d1419528e3098f351426280c96689ff140e0e842c4945f1a7d51f651e8f951139431e5278e0194861eec50b488d9c1e199430990c72a7a51f4331888d141654e4700547daa76282a700ce0128f94eae156876318b223749d594a315b6308c07c91949c033cd4a9f8a5f147a293c53c83a11c02550642b8b2125c554fe3db8a06911b199415686631c1e1d8ca9494530ade15c456d85171d7e223297bd2f70a9954ee3328e0f2a72431c506953b2a6b54e43b18c5905523dd417a88dd15b647f40ec91952a6a08e2863c6651c1e54e486393c2aa7b383ca9c8a0ca18f083414b876318b2237421890c703b22b6aa9dca13141226b44f1930313f954e63b183a515b64792a9bc659052e3fc46bc553580ea029282dd05b13b554ce1358283131954c63988a029817374c605552f8d3a00ca8ccc26d233136663988d98aa5b0eac29b552b86ee40eaa94c4830a96151c5b89396aa4f29645248a7d1f0a28daa92c1e50345548e54786af152d53bea7789a4aa4329244df89f51342276c592c08b1649533645594cd2871547e029805700aa34f2a8ec7a30f3e4de46b14ff18ba217347f850678a322102819c20d00b20c640d090328bdb419c2f64e719ce21362a8dd41f176d1b161bb8a3c8d1707440e9823e825f11d4398837709ce302c36288a90d1604ba707d51b1421381653b8a5d09ca28ec1bb8e0f1c09546e47593489a6b34d452154dd800a53725dec09f055e14745de551799d222a26f2cb07015e09dc6f2551382ca0d625f9c377047602145f954538906544c26d48eb942223aca298a12a54329c454587ad15113b5e79a8ed7150629547cc92a122513b5e5e8929906ee545c76b55198b1224aaa8bd2990d061acc36287ad14a53b5e4c38b6d1dad04be5b1812f1945545600480ca825f04bc24f551389b22dc48c4550d8d66297aa82d37313c14b063598a3c9f334b0454148eb8cca194432e86130ece1e8ca648b030f3e1aa435e86d5006623ac23e94e70ad215b469e832d063e058494a85510806282c5018f991421533645595049f333e6445488b515c628227ccd443181634ba475c6650ece1e7c35e86a9160653243d186510cba184c94c88eb299a0cb4909897f247a001439888cf1192247c1d083771f3123ae32892990d524ccc32e861311d6543450548eba52a1aa45168a5d147e2954a1c868306ee23ac454550da52a4b343f98afd2a0b302c4ff4155863e00140038154a06f07440eb835a9c371e949f78c45297a53d4614c0051c35199e2748c2918dd19969a594c10cca541481b8666aa0b283c9a5892729db281c3e689fca98311f42b58b168ccb19943308aa3141d4d0e3e587cd14e54c6698c8a1c954728343e48a068ccb4d2c5518665206f2ddc9a14d518ece1e7ca8287a299c71a642b787849547283c83e934b0caa10841eb8ce3124e2a8c6a84ce38ece53b4a868e99187e1f341969213206d2a8e83e934b2992249c915907d2696532496b87670c26533ca688adb29820e943548aa319c6236457e944318161f3450a551194ba1efc529550f93f21efc4f7534b941e49469a58a108acf4944538412f825e159aa86c767229653b43d18b03065a25baa85ca0d0f7a2842a84cfef2979541e13589dcaa0b462c6b151898a8e46242a85503815e09dc1245501863a0c7c8144f65a5ae3d9452d54ff831a179a9d0ca0b141a27fc9d08a02a7af062c9eb54fd8b72355aa7dc6ab10894de602d9378823b016c004840f023a1542a7cc9ef13d2271c64d898ca9ef00fc0c7518b8ece11448c553a7854a4e9aa7ac31d063e3562a79c1fd06a953c602084310a9953be5268a5d1ada277aa76c32b0f4553ae3b3832917f2014a098c15702620b02a74c4230aa153363b394cca9cf323c859816125e1539664792f12165538e18e9234a9c30c7c8b954df8426537a4bac97528b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7a19ec61b06794c0e10a93029fe316dc7f846678072199a987cf0f2959444e13e9112a4374c3c9a149838d82260a906c7692419427623a909c8f071ccc90d477d8f061df28d6c0432359340e2cf8d02a32700fc8c94c9d8e3e32726ccc71b1b31537e3b494dea54714ec9514fa386223e8aa08c71528212cc63b58b309c87010c72150ab8ece42aa9dac5bb276949e628085a68a17142c93c51698e6645a26cdc4fd1b35471e17291c6a37f191c8df4edf8ec63b7a652c0391949222e23d888a9a83139c6a0547f8ed25362a34c1fd28fd44ae3b5912a96071d9c5814ca78ece329a170c70505c13b863b28ee0a74b4e948a0540782d2501a5ebc03917ad480e0ed9202a48f11dc9235277853249da916c6172459468621891a0a37713b48dd517988fa45e2a28c76119052c9e01c8b268e8700e43a15449867655ea9a1c56b28d14c669a1931899c71d8c67150c18ed64302554c21b15514d3e148934ea627113c98947238ec61c8a4a7c765129d435e25890d6993f16dc64f42c385865122847c15728a13c3e0ed908e9a2f0ac468b4c6f811a159463749038e22185c7878902a9e33a647058c3f0d7a49329ccc32d1a7942de3478784a16b0c1c61f4f2f89b642dc2704e31a52e4b5452c89a1256e3cba588c4250d41223607390dc86df293caa88a90868f145c3a641c3868e070c230836f0a9b2d449e1436faad21d8c4468785162e1e242a68ce3173e04d49a3836e8a9b55a42308b170e8e1d243b187850f12076c244848303862e443508b13085e10ac2a6805b078a2c4455982af055a42d2588c2b5056642d2446c3472ad21d8c230856f0ae22b6c4468b111b522e7c0eb8c270bd216e43a38c810a26147c718488daad2070c1a3846129e2308499f81f52786398c4469398aaa32a0c52f8a8b14f23e545748a3ca9e355a40e1834708c253c46a59535278553c61a381c32ad21184a78888d2aa2557c3a3559194fa276c4d08a3719f226faaa7d54f150555460fa933f2731223656d8c5903aa07642b78ae5056652b444681c6a9e30d1c9e181c3aad211843a392890386120c2bf951d162d4a263b18da90d1e56443c285b915b6075c0e98b4525121bba0e1d56908c253c43a48267100254e43b181c30aa615c45a9878705a6280450189c916ce263aa78d56908c253c4aa8951d2b27147c3a35551924e1d8c3c28b170f122d4c34a8489026a1d242a4836f056e3d3402e844115f554763b1856f0ae22b6c5a9878703a653f2945c1f525f64a2c53854f1aad2249ca9c846129e2120c2bf8749162e0ae42b7857115b607fc5a994fd8dde3a1c23554f1aad20d1c4938e30a74728643dd8a5283871d8c3c28b170f122d4c34a8489026a1d243a383990a920dbc2918c47089211040e183fa9c6328045038a03259a27f4509898f13c6162484e4d5193aa272c3dd89e0868f55a41a38c411c62556a1f7d55313b50d1eab484610e8e38c46a887490ec61e8c705951d1ac63fbc5bb8c5905660ad46418347088e1134a7880270a461e241fd955126b20fbc24485509c6355a470587630f4607a4581924d2ad2249ca9c825508c21d1c3a48e0b0ec61e8c0f483070ede0cbc0b093a30e0a5644a7e82b70a3e28044aa8a0b141227244f189ad1c620b72ac8c76319c61a3c61354fd9402281c50189fd1392263c6b089e29c9f393c51f53a38ec62c0c58b855129fa15bc2b8955108222d4c1b893a316b9563e57f8cdeab1b11843a38d511d9b1d9c3cf87a316061af4766558bab16189c30f89beab1728dc31089b0ab13062c0e781cb03ee068aac3cd070399561621685e0ab0709b466955818a3e3ccaabfc1e90d9555f60c582ad039e072c0fc81a2aaf755b4139898aaaf3074437755779002148aabac8a70e8d55ce15b8748aae34de43d3556f856e24e29d7c7670f4611843a4879f0d764ebc245848900a54ebe0b093af0a96154421184110b721c2c11485e4a9fb152c2a884230822528ca7e490b94ae526452b89d9137a267c4858a34aadb09a41368990aad32844ab493489c0b2a2454786150a2e147c702556b946a147c4cf5569a8661d9c3cf87a316061af4a7093289d9b1d9c24185131bee05840b28ecd0aa1400653b900114f1559e0eb8044aabf144caa155198f5a284a099c07302660292a32c61b1969514ea358a10964b2a0c4e289a713f6186c59253bf86ee551297bc9fb13ce27aca8c89f0a51729bc5218a7913aa26e44f7861b2811441621884290ddd383e31389ba8ccb4ae49b344618cca383c5bd8e0f0cca1184882865125ee1d8c6718da90f46382c58b878509122e7c7a68d63026a4a2a97bc665220a195c32884611aa2383c6d48659277e07743b187a31c161aa43098adb0f06075c2f38d632a3a5194383844d231243741518a0d1416280c3988f350bdb281c50189ad13fe263c1d0845d003e17b2882d45308c24bdc882955eaacb287c3e78a6e95d30e8422e8ae8aabf199432f8e0f0ec6557cab1c7850f12558655981db0d41557e3328e0f0ec61e8c32f8e0b0ade358caa8844d26b251942a851058cca4bdc32f84610cc635447078e0b0d52184c6209295141617bc88288a8aabb549c54253b384d6334a591cb2312a54bde97b93b32ab72834aacd175140d555e53895558f9e2882aa9c9cb0f9e2752aa8cc9929454bde9d9866908c2) (ReplayFast.packedGroup 6 0x44ae39b8c99003a246472595270ca2319c3e99575160644ac2dc94eb1d7944ae872912b2a931a445fb5527803a24649ab54bb808200fc35150e5807e063456850cf874245a280bc7171b994036359862722513ebe7d787489ecf1964156919c9da3083c86590cf0476063404d804496b343045ac404f9e6a013c94b4ec799fa2a226b5cd05000e39147d390171ad5007600e873719323b1c50e882d144e1eb451493570fa71dac6338b032bca1f4c4b74ec7803a1cdc64c876b1d8e392c416935718ce2c0c66b94849d8f007439b8c990ed63b1c41687c726ae2c0c6338cd71ab13b1e00e8e4ba0b24a249e14db5842609726d6c3a11d8d35863b790589a9b1dac4d08c671606335c7b84d1b8ed6276c6338b031f92335e2ce8b8986521e8a54cc7b7149d21964d9827d22a627a2416cda919c64762402c76b18ce2c0ca5d94b90fa716743d1401dabc600749e143d389ca366c8068f6682df084c54c401dabc6007450f8a6f02971f3c53e401dabc60fbcaf387371932093433d95e30ed614ac9d4814b1442286450e8a230e621854355801d135e2e24802401d9442288c3558d99142a139423a86150e62198c87c95690e9227944c88267015e022c7d58cbf0b060dd470587a31fde2afc1838d63048e111c41e83fb101a007406d414ba7521e3c3b781f502de29c4529849512da29cc2a087310c2a11d40979549029641044dc414b94a611d430a873112da069433190f92ad21d244f7899b252e099c0578cb11b9a40ec6da8829100a21e41bc83a305aa052c7b3416f82de1f3c52c416fa75207d41e988930f9e05ba21fcbc91b5905be542816f0aa61e2416987d3087e346c4df47d3ab5a28dc2c18d4d1b3110fe87c956913ea26849538d610b0643920b7c4e508ea3e1441689bf1d36226c4518b2118262dcc046861b12f2139423a8ed106f210fc3e98abd10ca05bc2c5845f0b6920b6a9395ed21f255a443a89f51342203c0578d9a87a7227c4168e4b07a6401466089bd146a335cab4899e9c9720b444f8a851d3626fc6d68e4b19ae57aaaf6cd6d2a4e57aeab489a0849b1dac1268784abd31f0c4ed55e7abc64d5aaf2c327065225baa5dc3272975578e39b8c990ed64e84832856f0ae247645a98786a743416439b8c990ed6319c58193a118ce1e8c19495e31ab13b5e30c8ed6a74316749d055e398ce1e8c19495e192de1f1ca424e2b9c56293aaefc6592089326664c8a0ea44f1d9caef8b031c4e540491355df8ece1e8c5819500abbb115c2da53e38d1e1d8c2f1918d27c557460c594d5839e072c0ef81a2a3c7478c69b4c9999325354ae855db815e363a8abd15714e553564e494d5275650ca86fd0df131d56eeadc89a4aa6b21bc24e54d5a75656eca6a8a0ca7572ddc9d59534abb322a48b455d78a3e2672aeacd35149956eeadd81c2aba33264ae889c8aba71d9c2cd859d2b9645caae8ca0713fa57443e78a0caba3281c4fe95390f8e2842ad6ca7d0e3656b2ae7c2ad1cad573633d86e6ab970cac91355c983ce1e8264ccc99141d458614f9160ab8f0acc63d55c5837e063a2f9c65f0be5570e4fe87af142132765148c9d134d57066c38cf2ab7f0acc1018e890b5605a4734559d8dda0f261e486e6a74325bc75ed4850f8e356264cca0b2b3a4e8464c8ebd25d935be3db8a12993316742cd8ebd0b0628045018a0d140e45cc64c82b529aa2ddc3a58a090a3e35bc4ff4c99a9aa32647ba8180a9ab281c996c7c31421326662c8b770ece0c743d081e306b62b947878425265a126e2a78c9909353af675e8bd10e622c0c3b3859d28da48f275ec21b124e4e6c2c18a0314224b345008a07286e1394add8ebd2b7a263cadc8dcf29a956f66b98c9aab771d9c2cd859d28da45caadcc2b52b6f147c86955b59ada269aad9c9a71ace27eaad8c29d06365182a36c31d244d4e86a36955a995f32bc9d055ad94fa392cad655af800a001c46755ad94fa28dc1bb8d41125656b443c4fab998a3eac66355ab84fe2632a3cc2b71c5943e633190f8a8db5674a368a031422280450389fd251251e4ad555ad9792170c2a9867b0f0956ae50387bb142551e65048a110b3616748b99235060e0cac4f18d61131e564cab989ff06ee51e29d1d3a314bd56a64cd87bb134d4a2632892890e8d55ce32f9572ab271974ac955a780120862ad2c42b08d9568e6978a30ab43266c3e38990ab3f285c3e38a42ab3b070c507559b83fa062468b40698e3e01a25f7c38d008915962348bee811b1c7c04685650939335e38f8cd682a3186c0a8412f8e3604baaccc61b0b890afe23e82bea8131c7ca044911804a2442574c47515d1307e27f8c1ea86b1d94a1a4ff18b9e3fc2333c7110ccd486e2b5921a9f1316647c449838656260aacbc169245d1e0e38787828efb1df474151718ca645c28c6c6532319464e1799192ab2b18645614bf98ed62fe29dac3b9276955ee31094fa8a171c4c28552039e1e480a8a8c21522a155a6331851f0be5557e398824499af09fc66b555184da32826cbc7351b2d05463998150825f18ac09744918e3a124215fc2bf0965432601c90c898171cc460554098e665022488c51b1221335601c8cd495d313e457455379aea54da60fc71f183d50d60fb94349bcb1cd46f24f938e3e3e4aa1cd29528712eae94b8baa80d70a0c03554ad8ed2)) (q (ReplayFast.packedGroup 6 0x4be06082a3025e3ce28adc1f92257065c0e64f8995123e245404e4ba78644ac00e95f3038616549e18e4b20b24a243b1857f2bf215bc2b88adb2a3a11ac5a9865f0f0e074c37586a91426456c50555f98ec6120c3c4878515662d4c09a854f082200241b8821912f554f632f958a9c97392caf993c3003a43ec2bf8f911426431c504953d140d57deaa78a4ea09b413452255f593be289c3ec89f8abe74f0caf6c24d20b157ae21495e38dde1b940f18204aba30dc41b69396ab9b29c44dc862719bd093612690650ae22d4a95dca4d150228ec1bb92ba9c9331fc0658e48a72f120c9cb85509f13186458e416f8542369c7c482a11b4e05ba8abc68313ad381624184d909b638141d79156ab7756ec51584fd132556ee27c8507132956b634f85e0ab170adc1a3558187fe0ff4213846ca2b727f44d68a0922b6278aabac2af068d557665089c8aa73196415695d0aa1329bc5398cc11461524e6828208a7430a8463d5325ab162a144de863914694b8e88989f8a597050405452a1854238b28abc43b1bfb15446fe854aa0f34d542de416f8b2a16642688d0502dd3ebe1fe83671a75369e10983211b4d3b5e134827113513a5e8ec90c09cfb06242f14e058906136426d8369087615426a6c1e3039904ce10980c105464372097c60304c1007639b8c99003a04bc52981332742214c52c87c314b9333e1ae8bab86ae2b8e09d8180826704bc529801d14be2b8c493813295c704bc52f8a53100b1edc52c466586be0c4c2b041338f5a2972097c01d0e6e32643b58665041e0b7c667801d025e249c950801d025e249c73e8665003a0aa439b8c99041e0b7c11d876b025e249c7d7880514de29e453b82cf0d661a0c0998d992b7228c2402c4750cca007415487371932083c16f823b0ed604bc7d789272532139416781332b7220148ab87551c0920165408a3b0eab18645f94665803a04bc49386cd1f5e1cdc64c876b0cca0c54402946d16061e8c68d8cd712fe35642c18d6b29ba52142b1892b198e56bcadc8d4c8ccb007409789272542007409789271f5e3a5c73e92fd17a24a6423a866513aa25b45378a7914ee4a2c4f786b30d063edc6cc84e311f21fcc37e8cb1146220dc43c88b916fe21acadc8ae31756266c20d826d015e359c55d808720f1199623a92fd17a24a6427286650ac61d543d689e11daa24d46588a3d10d656e4ada4e97803a04bc4938e7d003a04bc96589271f5e3a5c5378a771dae28c2965c65d16a13a5e39b8c9904260074187829d04be02ac09789271d2e2d428abc7ad15053a5e27284750c26197483683a1147638163d68a3c8eab158c27289d713e22a0c3aa8589198e2674adc93448ccb139423a89df15024ae48ab95b9147619941bb861910f24aec8948bc90406197c35495cd0b8504be00e873719321dac0978e9705be0aa470283150e923e8c1ab81c12449381600e812f27564c12097cfaf003a1cdc64c876b03ea04bc18a87a32a1234ac2c1859b0d52341c36395e303c64a544299307259611d47028a7113aa25b45378a7314ee27bc6cc8909146226e447c956910f24a5ca4952cb948e258441589cf148a292452689b3121227a2702c3150f46160caba8e05056a520c3e189df22af27e48ab89a49c0b139498383151a561aa43a4874b06ae0d7430982e3030244a4702851f25961f0caae4853862a0dbe3be8b34825f4c147d7801d0e6e3264295876f18b20b9459a8f7515b60754429836f14e2290c4b68a6f14e61504945812f05664c3c518835f062655a40c0436f86de2a6654c8a4886df007439b8c99166a316456d81d510a6154c7ba8faf0ed611d427292e313c20dbc9928267056a533e66989a6a64b2cd462c8adb03aa0b947ba83570626533a971c1f50b124b8c15a87b713b627d47d589a0a5c70b941ab835f060e0c4c0c087b7150a1d6c4ed858925c656b4ab489bf04d6365a971c7b713e9455e23a88c110f22f34aa84faf803a455c626801d22ae0aa439b8c99041e0b7c11d8e97031a32a43b59539179e0c5499280f51f5d455e00e8b770e6e32643b591570d9a19449718315100a51b468d874916061e8c66b82b50b0635ac6ac94851ee2158c66352e3803a455c5bb95ed1cfa3f0494a8651273611d49718a7113aa29e453b89b913de23e413588371152092466f80af0c4e266cac08a30a5c73f049cd84e52b764b8c3d68a8aa5c74e6c7e084e52b7611d494a86512bd64b7c3d689c511f209ac41b88a9049202bc4d39581147a189c97155f18e8e57be15a8522abdb3a7400e55eb9f82579e3d689faab7711d497e9295257227e4463887f0cca2304add5157803a2ddcaea801d16ee455c5389575950a1f0c54451578e6e326400e95392a120c54695876b0f46166c68395e31d3a2ddc9cd9575092a455aabac4750e6e326400e95392a120c54695876b0f46166c68395e3252a1aa42c18b7727361394aba87c3290624e43ab92b511bd578e14e85caaaeb11d474e89df151e270c31091291476195c49c8b51134a54cc4fc80af0df6089aa9cc01d2a4f2ddc9824939856a24e29d0cc671606335c91e4b598f8e286200ec01d16b254e49d04cd78ed6335a895d53920b12d668958737193200745ac93569f63256c1684b59841e1dac17587870f122e447d88b58a9d72c84abd4c1588ea3052702ce051501) (q (ReplayFast.packedGroup 6 0x10b41cd50cd822643340b495870a8543362a18113001a4c141b7830f06224e3466c844f219a3b2aa26cf952a4d4ed620693229dc3289c18589f88a8757b42a14ecb889e114c3044543801a4aa4aa3944d001a4aa4aa3952902261dac41a854300b2014c3648ee11d964332770c76b2552044ca948543001a551c02995231d970da40bb856f23b242ba39dca91150618ac51e4543801a1dac08995472bf63b2c2d58ba5276a150c77082cd15b657f48ec4543801a14f42a18cfb06e610bc39d55fd881a153aafdc5ab174a50caafcc1e303be182aa94c1130ed6003402e91ff089e114c304864d268e54a2af9c9d714aa27c4679899cab6b29f44d089bf24f228daad5c377145a35b44c95529906a067aa4cd499194544c67288a3e9eff293cada8a5e8af71ab451b42c59efe2a0a089c76b001a0b1412681130e0a15ec08d9141125a15442058580925b1dac08d892d2281446e30386e89d2f3a5c5264e8f80823a3a74bca7709ca2972089c00d058a19143b5948f02261adca0e86090aa20edc88d4113858a0934089800d0c8a42841899058858b1dac00682c522621c142dd8057023645042a884231d2e16062c0814321813a5e162876b22621c1400685bb00ae046c2a8914108463a5aa74d005136947ae15a893ea263044c1629305268e1dacaa391eb2262015a162c2c5260924b6a74892ca91f122424595f4a14350cc3018abf0c150b16089800d058a16ec9e18313062252147d6800521410b16089800d2a8e5134aa395290ed647ac41a82c50aa23b2c1b4948f03d2079430855478916085c8f555298ed657d424491eb058a15441b49522822756ac1268bf9001a19142bd81130d6e54a4304537d86ee28b22bdc5bb26f9044e0898bf9001a1914afa84892a8e15eca198007075a07ec35c959c822709345fc800d0c8a1dacafa84892a8e57cc1b48b310aa21ae4089860b0b02077c21884290dd157d600c801b0c19551e3b585470a960464aa39432abe7093400686450ed6183430480191a0e122408c931f1d220b32ae8c3b107ed2b061db8ac0ab574f0cac3c36f2609553e5408a8f138641044ef554b8f6e28daaa1c007119d54a61db801aaa4f293c51e89e1138a269c93c8a82aa47183430481e70d91548632681990c1954761d6917ea91f1b24866539586ee4e527cfcf9f14f151362448ecaa86718346838608a72f19349cb541d889a112430453ab8c1611443065397877a00643065385a89256aa486c329064e579400380051219343633182b71a194d561d08f5ea5834b0451a4da78542369a987c2eb0f114bd617382ce97632a2454b8a8f2bea270ca91883b0c422ec295dc1a104b94a2e50c89e51322383e23a88c098a331447078a32a19f29545198a7b13e2433c4dd4e0f9c1e29ea8d4ca21135e272ca0489e4a2533f248c7896f12fe444c7d3507983b20652806ca4f14be27ec4f08cc5134d3edea5c8fad247a56bc4bf900d231d3e8e159941c9eeb08ec0228f2f82720d7a766d1291c7f242c53d4df78052073a6f2cc470bc210940224ccf87423792623c5e503b217821a1ca5d151228ec4d289c3068627e2592c18d047d070e15b8e94803b198cac5400d803a00342cb87670386353c59294c91d9a1d1a592c01d001a165c0e193570ece165c70587a319ae0c946b18abf089a4e5a54cc39d2b01126e1598fb70406197c28b959d0052561a006c01d001a126c2bf92f51532392c00e849b0a2600349d58fbd2b8e1d1c3098a011426282450589c9135a50244f14a999c96007424d857f2a4d126e0068e4b0936249ca19449b803a00340e185991c96120c54c930518b24eac7ba8e631dd2126c56d8f0f03aa0d7c159954289371d8c3c482f71622126a54cd5271c950b0e0fd8317199d003600e800d153215fc982416f8c365022006ce4b05861dac00e8483164a00341078fa320f21c2a006c00d003a392c0b78a991cc62c9495d928b1cde1eb4aa74b25803a392c0b78a9905864c14731876b0906194462687490e8e134407d937d26aa16e418881fb1e7a0e1ca408e3f264503ee3b582170236020c167813f01f519964b887ec8587392c5928a990ed60074006952909061994a398e630ed6120c46795d10e160b0c189831123510b0e24188cf0ed615ec2b080cb1e5e13842a883b50586523a332c01d1cc61daca9484830ca21d24332834d06260c448828df70b02311ca264b2595324c12467c01b002e1382465d3850a2e247c45d88cf1192232c67c88cc953300343b58e4b003a120c5bb836f1cc651cc1898a990a26392254cc00d003a392c731816f06de0c4c2418b770ed651cc06583112756249c9928a99073a13842ca94b91f4e3eb48c794dd1f9250244bf4a999c96249c0b793ab16ee00349458a991c96249c0b7932527562ddc006928b003a398c5928db5950a1edc5454b2583ea54843db8b2513c105be00e8e4b02de3a349824665803a120c3b58bf90af6032c79784e10aa2006c08995d106c2160421885e08af71dac02d80590232014c5988423264505be1598c5905ca2cd47318adb261e07f4332400d9c960c3c0068213053a007479c8db50ed606840ef82d11c7e0d72006c01d1c960a745da80c9061e1b0c6da82131e721dac241816f1b4e3414006840f076a15442a381132a961604214843108aa15ec101865f0ddd) (ReplayFast.packedGroup 6 0x524c6838d4c9aaf11f46ab47d5812612da2c9c51d08fa447404f82af0b26147415787d500661d326abd3f90969346e38a8a54926f00a4a9c490d8a322f021b8c40f06e2166c58187d291d714747b947d3a9824d5a2f6d22115090dc620787670bda0dc4363879f0f4216748b987d30a3a3c5448647d3800a103c3b38ebb12190dc62f6840f0d9a52546ab83710a3a3dcc61187470e96194413388eb19ae1f4c68d897f1ab2463ca6e82d70d0624da475cd5706e214743a394950bda103c4758a110b3a57826abd4c91e8d0dc62f683710486355c66b8d6a9aaf1d9c92695d30f450dc6a4a85ed081e0dc466b8ebd0fa50dc62f6840f08fa1d9c79290250dba459c3b3832f0f3a05842a88dfd00120dc46ab5025881e17b47928767204a19443a482b920b6459e3d1859d22e5416e197879d275d409620785ed1e4a1aa4a4a9333252a47bc23e876718a228448b9859d0f4605842a884031406282ca6688b71f0219e477795a32b421f1c67289b89e4b1d9c3cf87a10b3a0cba2f6c40f0bda319c7924fa3ab3a11f4375803308d612e420f93f89f0328844c88a19142a26bc67289e49e4b52549944bf98ba600ca2f6c40f0ece2fe43d083270bd92fe62078bf90a3a4d5c78acedf26853bde1c48f3d0e8a470a5fcc76703d22fe475d840f26ad3aee23e856b29621e2476f8ef709712fe65fc8c389cdb146433187469b1b11f4a2290b29873103c2f6cb7b26bd103e20785ed12471d9c2cd8bda8bdb1d9c2078fa91e4a248c8739485000a001c205440f9246439c78f8767081e01742cd8d4f22961e7cac684610d521d243a382b309c614645018c390bd9340667289a48bdb282c2f689bf134228dc67289f48bdb4a542f6440f881e3404383892321ce3c7c3b38005063a1e8c3d08d8d0b06165c6838bf90a72409498b45398cae2d02207d0e708fa1d9c2078d011246439c78f87671d7639b402a8d010ece3c7c87389231d7639b418e87a30b2e44cc3d081e30d52160c7d18f2508fa16e478a8539167a416a792c853199139b600385bd1d3a39b2680c76708fa1c2c792807f1a02166c7c0879f0ad2528a680c47d21ce3c943b3870b00fe085c5bd80751fae3a9c00489231e3e00146fe831d0b06165c3d08fa30d52078c68087470a32416c79e84ab0e51340623e8d0103ba54ba680c4b9096e15846804f25a1ce11f43b39167081f166c02b840f1a9e3c928b3cf1f1d76459a6d6c4f10c4236b275dd0e70ece452c18d829d0b2e1e8475d9446a2cf248c8738f1f0ece48c4159874b0a1e14647d180071ee225fc3638fa7247a56bc005879f015e160c8b34fa385660c747d181f70f460d7409d8ee8a4631d9c23e870b1246439c78f8e6d063a01543d187a10b06165c35481e31e2a0f0c29c8b3d0432214c82d83891e79416e98e931b264a4c24983905b0f8626e282dd2212522211482d88a917923a6a910c7c314e114e623e8669184a077429c84b9096624143a292209e2b3c7c1c08519179e470a736d18f000e3dc44bf86c71f4e002cabd87a10e6609dc45883071e29248e8738f1f0ece2c0c8f7946d1d1a463c7228007000a56bc7b8801b1cda248c465897f22723394487513986360a748a64ce587421cc467248cb8c8a232a672d16904ee3392873c7670b3a41a2866c2110e1542ae1de94329d23217c79e818f00860e4a747c19b0542348c6394deb93fe283431c89ac991b50741b49432965348c45db491b94024b344ff952b141123965018a01259a278c460898e91a34a2c50b411d8aa2151c09b811c846b03ec66b80fb001a08d43228c671606232e35a91c0846b08d407d876b001a0c544298d4f230a42ac2cd9485000a102e00587c31ab108d607d82350b36102c002832717f11606157893e881703ec11a859b0ed600344658337864e461211ac40b046a003431f840b066e102c006876b01f6126c2c088cb800e223ea4287f912dd160607d876b001a1afc9a380571582382c6f5440b801a1dac07d849b0916046c8a080050aa21afc2058e0b0b01126e1939138846b03ec3b5800d046a0cde2dd800b12361f3c4724235abea044c8509139000d044e35f83b70c1103ee3b5800d0226126c2dd80fb023205a493e40fb801a433432280fb16a203ec866824d001a191424d85bb022608d42ca8337000a0c8492c43378b764dea11ac76b0b563b04646844f088a114c08d93a50c1e223c0cd820528163c3c37440fb801a4334322849b0e0a044c11a8e8d167a1d243a382b5066e232c26880fa919716ac7608523033e471219bc5b70b761c149198c8d00322ca44654235a19a09340068645093616ec383870502261dac468811b066e017435c8ec1059e3a3c11a860f0c062fe211ac4d7099e020c11a874c9d1f3a3c748932081d716dc38283b30a263ebc26e874d01d6009a468c5bb11a2439c48d50cda786003424d8113219a1654a9480050622561aa94c5bb11ca002c3db88d0a19b00349e1849b0b76044c646930505ca430219bc33705a1150e5898d08893700348668645291e00343b58543219a126c02c81130b3204640b486452b7e20d4a94927c998b33144cd527da4fa014aa94c645033e18341d68bd5271b57bc3a4449b801a044c86686451d9616ac2418543001a433432281131d9650cc2d584cf168e0ecc24d83b921422cf45fc88ca8737)))) (q (q (ReplayFast.packedGroup 6 0x530405188cfa7de1ca63b38d4e8cd718743118a36857f028c91341eb83fe061c0e741bd805603fa03fc6170c4628ca019c07f0146166c2ce8337292a00cc2b691bd0ad211ac9f793b104021ca418e8d831e1e1a7c1ab866b037a07aa019c337292a16742cd80a327620cdca4a80a327de233c2cd859700fe1d9c35e872903f60c747d182bf00661a7c48290b2857f11f433594c7057e149c158835d06ae03d40ed92010971233e19b94950b3a166c05193b118ce0cda394c6bd03f656721b8c1ff039e0764374433781464a3c39180a3279a0cdc0518767251e33243c287892962558219bc0a3279a028c9478b35023b4c649de407f866e165c23e811d0b6e01fc35a863d1c8e30ac39490a080ff0cdc08e8ce70d7e1b0446787670b2e0dc42db847d0e16151c2a5941900fe53945d2945a919f1d9c2db847d0e16165c10b8ad9119d047608e83370d6a52fa5c1c1171bf9047608e83718ad60dc208ec11d066e165c23e87670a8e152c7f994e52136057c5d28b8299cf52fc19b4ca78c6a28ca394c05b261117de3158a7e8bb316ec02940338bb200ca19bc3370ece3bdc05193cd0ece11f419b85470a96028c2fb8ca70ece248c3d18161000a1ca2653c337298117de3b391e8866f166c2ce833722e61d9c05185f7292a30e67d493ee8bef329c2dd85f70b3a166c0028c39001517de2cd8ca70b760ef42fb859d0ece1b047ef860e994f17dc2ce859b0ece50cc8508aef0f4117de05193cd0b36167419b85f722e53246212878a9873028c713859b0b3a2fe63e494848bef0cdc05187670bee16ec2db8bf9057e015489690b28bef0dc43608337014611f43b3921b218617dca128fd30cde30e4008807500fe363261cc0090712332c10c45f788fa4c4c1b0836927f2431219bc767066e1ad42fb879e958316ec56080068bef0cdc051859b0b3a30e42b585f727620c9c9518054987316742cd83370146419463393b0961b50f4a4245f7a80e39fa19bc0a308fa1d9c19b849b023a16dc38582170bee15aca5686bf15b23aaa2fbc76708fa1c2c586854a823b0cdc08e847d0ece17dc0198ff31ab61a72394cc91194e1ca22fbc0a318724f340518767066e126c08e847d0a8e152c8a081190bee52b435f87288bef00442e385f728aa1e9c212929298731d9c19b849b08fa16ec5608ad999ae001a19bc0a30b3a166c19b8e2722ce46ba19bc767066d24b62db838915b21c2a08ec767023a126c61c892d0d6a1e9c19491c10226339c8a08ca699cf470423e91bd00ae046c2a884410892183c0cf81ff0dd2076c86041138b76044a61cc7670936090c90e832504261afc7768d6a95b3085cafa492d823a53041b8488f82fa339a394d029210e356208ec7670b36167408e86b515b1103e53f868315250b0631786311361047608e82c1166a0dc6051928e85830c543b385690a7a4c8a08ec59b0b3a028c3b38ad90d824c6471340a38146146478d837081470dc423e87670146165c58a91f907760ee408e9189082237f40208ea4823b0dc42cb91f907720eec287847d125a31fa051c11d06e2103c23e87671f620b042db863f0e16028c3948389111e484c6fe936b215601fc3068059272e067a447c59b0b3a42aa394c47d188e17948de82290972107603a821881471d9c23e83710b6e1c2c31f882d263e085cafa8389188e17942f08f3d237a06d44b384b9174e52ec05142c1823a0dc4207888f249a223c20e8fb1023a0dc423e87671a120b048308dbd001216ec385917f055a0862160c41d1a12223c7f9811d06e2103c3b3859b0b3a4daca198c3919b61ca46ab804105821b043e9488f86e2223c5ea841d1a12223c3a34d0980663b7c34e4c398ad215ac66d869d006650ca447c76708fa0dc420e8ff31f62103c3a284ab1246335c6848af915b21b0435a888e883b04741b8840f083a30e4926c6450d6a1f4c3a351798332183a61cc41d18711f4e49187670f3e1e842ce832f03ca45e4850441d86e21d9c20e8b030c8a1ad466b8ad8883b1f4c7d8840f249a1072951c217254549362ce859b0ece0dc4207874515b21b049264ad995b2470297ac20f25e94c263b387a702c237f42a8928b86d23ad27d8c3711a2a3ec2909c6bf2ae147a6360879e9f633ec461c50ef8b761c2a7d8c3711f62166c2ce90ef18ce232a877cfb10b3a166c3b391e9042e046c8778004a3d31d9c1b8840f066e223e2ce859b22ce223a8bcc60f0b764c4a7d8c3710ece1f4c77bc6b50f3d1f4e20787d28ff319343a4441da6864d5a08ec76708fa0dc47d882a305420a5c08e85b70c7e3f5c77b95f4823b3ec41b8847d0ece10747f987f9023a166c2ce936b23d201048bc9231058147a61ca8cdb22ce1b047e9411d9fe61d9c6de811d24261e8a3fccff30ece11f41b88243106a16ec66d8dbd0ad2166c2ce8d0900aa35aa20ec29705461d9c1b8840f23d2248c918841d0b3a459c002896f290a232c3fc441d8ece0dc4918892308fa10743d18043007e4e628f4c24306e21d9c4918cd7246235aa7d8c76706e23c8c7d8840f23d21d242ce859b0ece1914918924da2ce25bca4280050ff148c61959184a3d30dc48f483710ece248c92687a2a44317ec1304fb1864a084c7d8825e883b11f420e51678b361674003506186c236f282dd51722d14096002800700153af6a0190609a9b) (ReplayFast.packedGroup 6 0x9490292130406486c1fd83990012544c068521b8a2a11b402d921b01a2487610893a6a43708349d35213a40207341aa825b0345480602e805903ee07343018354a36b0ac40128e7707fe0ff40bf8427235f481493680449dd73bac8c5c0bb0756005a775c2b1004a3bac0e6918b208a22b405c81971c8a0ea400b50458346017402c9044a317084410681a300b20342775c2b1004a352c7758211041a5354068822d02ca05f41ac4eeb84060ac461e8eeaa2cf30f4947511f86720d72873c0330b4a1e92859c42f0dde4a3a822c3c51e4b00240684eff816e05f47294e93875a482a719c7030dfe31cc0cd8d2299cf57e4374410981420abc28e91b50211335e6728a5e987332642f0805d03c630e43724c998bc23a1c3778c3987da3cea58dc271163621125b3c6ab15152c0e23b8a6c95b303ec50944d593c213544d34aa38a222ac2491c0331409248613f82d70aba2d9a467c4791d251f4e5d284e08ecf00cca5946c5a6a24bca2cec5b70c8650ca2cdca4f0d8a2a0a2cbd0b314950f060ea81db06b50936321904482ab263c03489c8806700cc3b381550906165c3cf87a303d2248488f918b160608d418a811c82ab00cc3b38155049a003449183c1081616748738ef726ad102e0028007290a232c20543c19f52461436081e503c24d5c3228ad8849b055412680330fa60f042cd48cd82fa53121e0c3c1119d1f4e0aa93ef251e1d9ca36459ba4a23262126d3ef251e1d9c61c89231dee489c2ce8b0c82ab00cc3b38155049a166c00689232462232c0028007290a002c3e795b112dd166e0aa87d3124e05543e98c410b361d9c18d87a1119a1b1c6738aa28fa709343b3811d1606572c8c4424d8ece16747194155806609340aa800d12461f4c8738ffb22e51f4e0198155001a248c126876719ae19145ea8ef70d6a1f4c2ce8f250f42180c0f08c751ad70f943074905920a296266bc24d2ab51ca62718f1b1e69055639489270e52335c0aa824d154700cc55141558ece248c4798ffb0f460554a804cd78e52249c12680330e522334551caa319311e0e46a8782919b16742cd8ffb22ce40a400294850f92249c0054729849a27f450387cd141d09360198235105a3bfc9468cd7049a1ca42cd859d19ce459ca6e90291ad652e40029485247a25fc42380b5119a240e23a878311aa23644698b6315fa304c637858b120509360198235049a04728c4d0292472521266bc033046a248c66b91891ff61ca418a916720520014a428e7f123946268c48d2b064e57948d5d0290f9a52128c4c6c10d6a4c64814517f8c9a352a8bcca191c4b1cd4712514190fe131a897c1191bf91a4e34986e8a25b16dc31e8608a163083c11d45038a06265427d899a9b1702fc858492189061d9c0b281611b16248288fc0052a8523ee01c88faa1ff27d413789daa18b292461f8e99065a52e2860c3072abd40463d18bdb062a53827d8c19b24c518de31a863713613ace6538a8d1f6229f2653ceb3202227022fbc5f7151a29f43178a368bef329c2fb8a38a16728e41bb8a7e958b290c5628a6e9d3f002474f5087a9222802830c5b7225d329e3148ca69e7f27fc6608a089d3f0eac8c8484394e21874539458b8b16210a70dcaff2af5381611a91729b1318fc2db94329a9335ac8b9413b86ae0d748ed920503b604ec1814d3d85a63cfa673c31d05ca43fc74f4ad997aa183cace83e518e9254e5388623146101fe03f8a350c5e29ea482c73513e91f9616989528adb193c8bc453d94de275480289b8866f4dac79e413194e2290c5188d4114a5045ea848a428147290c6a48a5280670cdca4a8033014611f43b393ef022e42cc62289050a7a0e041c58ad9240a151c2a8856d237a080467381308a7b0cdca4a90b3120a028c9f787672296311408b803308fa0f649ef8e1b1c0a1ad435d853d0ad241a469e453d88c24f7c1ec847d29ca151c2a594e702ae1f9208bc337292a028c9f7803308fa1d9c29e8381071642cc622890515b2151c2b691bd0402045c673c3370066339c6214ad980660e2c1c78337292a362467390868a7b028c29e8905141e14f456c4b8380122e0a723ca6f0f7e2a0270dc905066e525405193ef188a386c8308ce79246118229ecce70a7a0cdca4a80a3269503ce1ad80f306ad14f629e8569066e525405193ef0ece391a673c0330ece339c859c337292a028c9f7859b0b3a489c85986bd161942ce2ce859b066e525405193ef0ece489c3d0831d161904c65c1813126b20d6a80ec56106b51f963f2920520391f9623484250fca1bbc1fd8203004d426e0e886e8a10f50646c4846718861b9410086a4a0c30cdc019847d0ece52f4a61856d237a15a41008c431a792e0e5c18d3ca05b066c61a4d8b9b161542702c0330ece14347024ff38a3640b27efc19d16013f4e35a86470c1d3ec631889be9f473c3c8d54aa994ba26944ef89f9050e33b2552caa9154a2772776d429223e262a08bcd3d1bfa045ca8f4edf8c8216dc6234d8b8892362a3d3cfef02c21e9a742c2b11d09339e23e94a719cd3aae0ba82730005391e18a93229c4f0fac61245c78b6e171a6dec20f141d3636a0190509ab70eb41b94d578b760152684c64f038d339e23e854b1fa242ca664ca532b2a29ba15fc3a1140500ce051803329824a3c9f782bf00662b66a609251120b)) (q (ReplayFast.packedGroup 6 0x46bc02280f5030e51a4775944b2a490f9e17a82b107ce30f447e8211016a0ea42118c9087cf024405a80f505ea0ac40e082390e0e1c243818f1087531c1c3848372838307041af43558416118c17a8851016e147c158802507ce07f40fb80451662024407a80b5111e0dfc6c083a907f60dac599835518930c7c1ac4b33841a08c4a6a4b31802e0ac40128c3d1ca608440be83a901690f9e10582f5056200940e683e7269e4f4413a43e790a2345c0c38045056200940e6820b05ea02dc04880f5003248041f383a8911f0bd41f683e51bf610a4215878b0dfe1c0447e83730b3b024405a446385ea214405b851b0562080c330892716a6527c7ce84290af10ea61bf80070752404a105c0b70a3e005c10583eb07ca4a3c1018df517d237bc13a43e783660f9c0d1420b816e118c07a88510b3a082c02e851f2436493413a8d17046e3472231c8510b3a082c05b851f056200948d7921b249a118c85983fa90a3005c158809b02fe394a2cec017004a0ac40be80ff00b202dc28f921b249a345c13a823707cf0c64447427585620094599420b816e147c15880250416024400291af03ee486c0e68d07251e11a4374842f07f5082e05b851f243602dc28f928f01e70ac401281eb008a0ac4012820308d2449c1fd837f003102de00b82b1004a04141f38091016e082c13a8b3101e621440798275002e3a140be80250562041404f864f0b3a4c240038d3a90a3214482a83fd2b02109c0f5804481e702dc42880171d0a00941588105012209d40be801b075a001c61981f729aa073411b860301e52cc6a9684de8b4b061c0fe8d1684eb55a405b8017004a0ac4082809124364a3c15880250406119c0e683ff07520062105c0b7004a082c4288ef88417005c742817d004a0ac4082809101ce4fcc00b8e8502fa039c2d280b7004a0ac400b81050122027c5f5801911da2cec13a8b310cc2198c1054b31ab1234ea2d2c0e7090a13720e2c3ab0752039e2d280330b5502de01282b1002e041404880b505ea3a140be80b70752001c0fb80e7224e079461840e7802e00941588105012202d4742817d0752001c0fb836d06d6039c18e86031a1a071411883558e160d463628a8d189229d2073c0171d0a00941588105012202d40be83a9000e07dc17a80f2816f00941588017020a02441f380b505ea02dc022818728d207f49688d170c9e068c0f280f2816f0dfc1fe83f90cc2118c6fd95a508523eba00bc3550176030405f8017075612148c880e7016e0d4433183e306aa222c1f38b310176005c1d58e81017e030401285a900ba11140d183f928d20dfc0224e8185ea00f43b089438f0e1186218857887cf0ac404d817f1ced0da69ad8a8c86ab0d4407382b1004a0da405c820d07ce118404d80e116620bd44a1941f030e0704022835506fe3e941d48e8096630d44428c663243511861b483510cc619849a7928e87cf039c04f91b7096e4e9c216949c86d3039c1b48851013e46dc0be84b7293a0344216921c86d30d44331866101ce0ac4012836922460344070916687c700cc83e436986a2196c9428661016e039c158802500b601640b2817d02ce39dc04d904507c60f9c1e283692316118459889290aed1186230912b0aed462e0b28eeb08661a74895c2f506b141160b28eeb0cc61984a0f837f07f210a4215841f251e0bd47d7c78b0dfe1c041b94eff9782489c24e4bc188ee11d4528435181ce0ac41a8817d1cee02dc05e802502ca535411b835886a302dc07382b1004a3bfc73b91b517823ebc7228ef90752114400b8211017230f40d181cd06a21e946fa4faf81ce46d405b82b1004a07dc0e681972316411277fc0b701ce0ac4012809101360384a0f8eff07fa0ea41d58e4501a207dc8954effa83e0dfc902804503fa484a05bc0e7056200943279309016e39141d891b507fe0ff404f8091283e111c1c18faf17ca2f6406840b78c9e0ac401280e7016e05940be80531cee0eb404d83ff07fa109c775d20529e60112073c0250a3e3bac32780e700b64a4c17a92051dfe4a8a073c02505623bac327930901ce03a472283b12636481499082410366183438393a6a64348141af531b9dd6193c0128eff223d4c260cc81f703994a8e05b8053075a0fec234928ea527039c775864f0562009407482412402391405b816500a648cc1aa83ad0366183288fc3b12027118c1fd4eff81ce3bac80982b1004a03a428f837f002e084477f80b9187a08ec32782df249a07340cc911ea0273bac32780e70a3e0ac480982411a2e0bd4926c203251d404e28f8eeb0c9e0ac401280e9249a0bd4902929303ee06cc80952938c9e07340cc9293063e0d72949ce4524460ec423183fb085e1ba4947524d9dd6193c158802501d2480480981b306bd404e61a8e45016e014c91990129dd73bac158851f01ce1454074924d17020d6418f831b01a2459e1089166a49b3bac15880e90a3e0bd490d928f0406310c8938c09063e180a90dc661251d3bae15880e70a3e3bac120920b85ea37d2775c2b10a3e039c28a924d241637d49028c3d269e08440688165111e0704775921aa49b1c1c91c520b8a3e37d492680170a2a039c158802505ea30f49a7870901a2059444781c11dd6482a926c0e70a3e0ac41089239987a37d2913ce170aaa29aa90dc5150316039c074851b0562) (q (ReplayFast.packedGroup 6 0x138c58d902511ae2f54894545da88a3dc42718007000a00547228107020a04e40c15445800a001c271945b208a48f4278948496372c6cad7945b09c6001c002904528894fee3af904096375174570945b09c6001c00285391cda3c6c464918f12fe2c6c6ac949115c2138c0038005108e2f3c14e93faa9231f144b753fb9f4e24247e44b1ba7f6138c570945b1e3625fc00380051cda463c722801b166e48f446b948501ce13c47058f710d523c7ca9f896f1f4e07bc58d53fb89c6516c5708f1b12fe39b48c78007000a14e44648e4500362cdc91e8fad0d5e52142788f711e3e54fc9fd896ea8eb11e4820545d95c2138c3a5545b800e001448f945b247a1394a4244938926088aa2dcae109c6001c002874b290a516c27e800b1ee21f3c15a896ea8b72b84a4284f928ab15fcad742cb862a0b2a5fccbf9205138a65e48e1c95c340a457095af0a0a5212570d029000e001400d8e45290a38a427d8b37123d235e2718007000a006c00a861311ae25fc57090290c2e188ca2a5445a47a2fae276948491af184c2718007000a2fac3a388d697d700146828e45000e006c2718613288a2fac3065455a9ba56bc1fe838f123e13eca42544783165372a22c007000a38a2a14c7b32909509607d8a10a84329dc3e78a8ea833007c94042cd896e10b471b42c7859a1c0c163540f949e158c54b5407841a46727f6cf671fda29aa9afd59d26be2bea1e4d1912bf21ae41e444d789ae059ca1954038ec200f45958461972211825e5c3770c6613f422e8bcb198142ce1068c8b174a42caa00c7c314d53a3e326820d245236dc74753f98b6e3cb49f9d17d0c194f7e39c83b90336190c2db91512be92fb617a8beca7a30a8474a53cd88fe0e2425c8f0f0bcd4ef6a078742a76325a40198984a75f16242c289fb006627b29d2c7691a9d4e6623d8e37096e0e442be4d459a8a36b29cbc47b0a3a04242c99267223a4e56216857ca6f73cb41dc8fcf0b6e18fc65681b51d214d7e235804304094d6e3b482cea6b300fc2be53519ce626729a5c477142208d453551c18bb2355c02b91c0a68f19144bb5329976e01c45945321846a343298dc9a5138629dc51389f914d628ec52e81751ce6007c057900e960316ec98d4af594da27b44cc8a1b160209cc57a531b86c21f6a720d1e50e061e3434b8b530142017a57ac4e31afa27b45288999143626dc750801f15ea05d472051e38aa600cc686876123c521a64348436a547290c5628c9109314a163228b3d250a4164949c20f0eca41941758787209e2d4a942c645167a496e503924da8ea284a922ca5308ea290a7cacf950066181a3bcc3bd22d601743bc4bc1833e183a303c607178228fa913d40114253bbe77789f8a43b4f2c1254ed59daa2a5a909ca630d0629aa900cea114a13d9e51d837715013cae1bb8cbe9b5f02940a0878c960327b41858a1a8ef31adc57d4607978236ba1f0c3e10b6e191459e89771a961de41b083ad076e17843478f3b23222bec35a905887c316dc32295f504223d9c30389770e8e1de4900851907c23cac5805201a2d60ef48c891b5833e4eaa580c6450b6e57d41088f6712ee1de43a38c210c0e2cf429183e52322067c5809058a32357e463a47798b6e1de4896518ba25a1adc6c446078c8a16dcafa8c2b2316181ca1980051a0e0eccafc959c85d30ba41634607890e19142db8c2b04223d9c8728b3d00b20314102860723223f3c79d9244a31719142db95f5090e182c30686b91e1a03148c8869f23154646108810f24b5462e2db8645076630ac1088f6721ca2cf479d95e2a2cf00dc06f4607818a181c0cf927302d22ea286dc08521b5448e11a8a06a23f197c5b04bfd9f5e2ff402d9180991f1dac647511b93de161c4f650b382ce1362755c47b09ba13640b38eaaa0fb3bac8c050558a1e411623d8c7e9f2f143c7408f971f5d409ea1080449f5f143c23d8faea027143c23d8e6d1e8e1d2c47586590c9a0ab41508e811f2e3ebe8138b149f2f143c23d8eab1dd7016c0b38bfd23f13aae8c080cb096a00242b983949d0311ec25b91c300e2002458a945d09b939ce057873509e244023eac51d09021f526fdc49f011655cc4d34defa37629b26c0c9fb25f609226a2c857182646ea69dc18d0089347e3b28a129677066c59d4d118d1e49fa06ac89b114a2b4c3ef8b7f049206b406a822282f705ec5254d0d9c2e29ac53b855514993246add8a310a02266a5fbc26f0c5e33525f7ccf309e234447554b33873a347a598c085176d223ea9f8c211e4628dc3098a490aaa4e52428c71b1a89169629584e30a3e147451b8a4906ee1c6c2aa926088c7284c50189e3140e2724739898e8847507420843eb82ce039a1f3d59b17dd0d5618f90a0841716dc5f2873906322afa079c3ad07060fea05bc045173e2fda00cc02505624c241018f971a2e34140be801903ae0d7a00cc025002e080c1588f971a2e00640be8045119a0d7c0b2813f01fd0066020804308d206541c6869f22360fea00bc2b1004a005c428820b0c9e4c241aa8045016e080c7cb83e71a0a05f407f809101e60eb400c43e788d2447c35b842f0dd102de05b851f251e21441aa804504160ac4012864f261202dc231888f1662024405a83ad06fe0fea1aac20b0c9e1692105c851016e0ac4012820b05ea0d541f883eb07ce) (ReplayFast.packedGroup 6 0x10491e93c71f922cdc923891e98ff17ac7228d05001e52141239029000e001413a8203123914de4698c1311aa2f345b1803312d6521446b824720520f440038005003639148dd923d18fe3dc45c7891f0aaa11dc24c837729ba1f2481282030caa14da165c7090e020b2a63fc8d3182600cc4b59485237648f41e388d516c6235c12383d1000e00140698dc3123e14a42aa924708ee31fc24e84991f921c240428377288e50aa6e1d485048e40a40038005123a091c8148d5f961a35263b08b4e99871d748834b23848e50a481448d7848e40a400380050e1a1c4c47680b51f9118761239029000e001400d8d050c2618a430e94dd12fe232e2db860c8a6f001c00280151a0a073413382a505623f246508f70848f001c0028247001614dc4658fac8a6f00140038247001614dc205824b048e039c66148bb90fe131229bcd590f865212205c007000a235c7d68b231a9225bc45d864d231e14dc7e480b5081522ee6a4896f1646235c7d68007000a2cf47e48537173a22ea6a4c007000a091c00587cf29092c8e46b8d491f59235e0038005048e002c465c7b72909221630f83a11b851f9643e8afd171514de125923d0e6a001c002801b1b122324123800b006625ac23c93fa849714dc7d3824b290a145c7b88007000a415448f824700161f3c3db87c312de3eb44768033016a25ac7e484770aaa560a29bd485000a001c123800b1c8a34143e787b712de3eb41c9c29d05c30c6c131424b800e0014a4282470016092c3e7896e8497001c0028c7f090625ac82a891f290a15542398e63179e1d2c7b88fc904ce334a123c53711ae3e9c91e8735000e001412395af01ce0b844b78393231e09c4a4287e50a3e3dc405787bb1f5a00cc4b58e7311021f1c41f88ed216a092a3f2c247178656ba1c9c2472b5e14dc91e83932ad23dc229bc24728a90e4e00380050726247ca4282e112de235c7d387bb1f5a00cc36e896b17d63f221c9c24723de56ba123c2471f5a0b84a2e896e848f0e4c1e382e112de235c7d38007000a00cc465896b20aa25fc91e929508f20e8429b88ed0ec22dac8f882d31f9209a43f288c90c321c741238f7111d6463c5919168848f0f1c58380af10fa220457e883f29a6371c12347e58ec247c4328868f0e8e1d243c2851d15e615cc15c81ff29f9109e6e78b0687270f440038005123e0e4c4648377084e184c322800d12d611dc7dd8007000a0e4c46484270c8a25fc32f918f123e0ddc46b8fa7108e23b444c82dd25263f22213c007000a247c1c988c90e360ddc46b8fa707a2109c702896b08ee1f944bf8733110a3eb46af923d04aa35643ac855d2a89357e1e384bd2ae62c6e2918746910b109c702896b0eba001c00283931192247c1bb871b0fca25fc46b8fa70e6611dc1e88b1a8fcb11dc46b8fa707a2232c7d686dd0e5e1d747e48749056e32c47b8886b1fed109e0038005084e221401980fb1131109e0038005072623248c78633123e1c6c1bb83c705c225bc46b8fa707a211dca42935f0aaa1aa424c886b16421eec7d688cb108a25fa1c9c007000a247c1e382e111ae3e9c00d8015231619444bf800d12d611dc3f28fc92afa0e4c6ac87590e2e463c3138733078e4d7c3548dd310890e4e328868f04660e4c21380432bc508ce2f085e90dfe1d2411987868fcb001c002801b231600344b58651123e0b8410d87e50aa61574476868f20ca1e343c28ab30dfe0e4c2f047e5800e001448f801b231600344b5847711ae3e9c4bf87330ca20b844b783d10a6e23b4347875f0fb71c7c37e954516fe0dd42f086ff0fca1e1a29bd5e105c3235c7d38007000a0b8401988cb12d625fc39987db167a3f2429b923d1e8e095448f8d59273611dc2ae87591cc63dc4ade94848a6f0b843ed8b3d1f9200cc4b588d71f4e001c00285372b5e47bcadc9485123e3dc45f5c5550b0a331a29bc2e10fb6235c7d388cb12fe34140038005002a14dc8c78ce51ee22df615a87488fb7235c7d382e1119625fc399803312d6184c32e95af0fb648f41d085f1115e21fc8dd94848fb70b84465897f000e001432888c90cba56bc46b8fa70e6600cc4b583d104aa41546ac891f25321d6423b855d277d0b866828007000a005429b82e11f923eb405a8d590f5a521229bc65f16f90b8646b8fa71f5a1cbc1e88007000a006c8b987db01f625ac3ae853705c248f42c68beb29ba462c7db4bebab5e001c002891f08ee1c7c1e8837716375214570c5552a890b8629b95af000e00147d687db123e45cc07d896b08ee463c10d80151c8a0b8446492791ee20ad428b92d885c3001c002801b05c114de8b98fad0fb603ec4b58007000a247c46b8fa72b7252142d48f710aaa357c91e85130a6d1f6ea4291ef2b5e3c7c7b88005000e415491e88d71f4e0f4400d8589212a25fc32287db0dfe2d3c3d68d5891af3914003800511ae0a745da889885c3194474885a905c1235e46b896f28ba3eb246bc007000a537c44c43d195c2516ca228f711e4651147b88b1b204a001400384e315c2516c822923d11ae3e9c39a8beb12de44a47d688cb23de1d1c7b98c2312fe56bc328918f1f920e8446485f10e3a22a44588bc90fbe17241e8928097d751147b88b1b204a001400384e315c2516c822923d2b722facad7545d8f765212894cae128ba51147b882af056e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x44152823b01320664029c05300a906661528011047602648388057085e37e421884250b7611fc6ad837309662e9434e82a51a2a149a02bc2a51dea48148134011854a1c1c10880112bea015c0cc8389085e41bc8d7809f046230b20ccc0570022084438395f50e120a946fc869d0406066421284311ab612e404f82311bed066602b80111bf21a74101906f04221c1cafa8709054a48148d78045013e07ac0148d5b216a323202bc01104221c1cafa87030e120a945a780571bf22e4486b86a1235e076404f8198a1af10c489441998d4207f40e781c7005206641d68d5b0c12507436480330825015e1528389085e2e4435091af03b2027c61640118e060a94324864f0c8600442178057172246bc04f90d711b9015e32186490d3900463218649002210c4894869c80ab015c02a8004a2531c0c46e40118c86193432786490422083410782a5240a1a745c886a1002246bc0fe809f005251a430085ff075244548948767082544a68468356a22b1c24383803308263b9470550b586be056c09d4c2d885e0e04022802918594276152823b274e3c3c21784b8a12b12ec25c847b0a4d261e2cd8986a0ab476c189835aa08b293c4e289a713c20a0c650445b84d6116a816c2b5068d40a62df8a6d0aaa11dc2478a3d0b3613e449a95450cf63a0c8bb502584d636527fbc71b277d3f263228b7c9f773e5452f8f7f15e256ca7dbc6b90d6e00127d8c58d14d53eb61d88ee69f4f373443c88e49ee31e3c9d190c70f1e3c04926898f143a42744f74ef9932e26d45168a3f24f22952722ca6f0c5a26e2702ca630c5a26da076c0ed0051378e2cf85a1076615b40024dd78e02375a6e9c2951e71373e9f78761243d372600a88ee9b87286423c91789abf1a3c6064d59945200cc50d4b3986560cb48168004830b00947a080c1167205740c24ce19f624f7c0cd8739157e059413083b9284d18762d0859f0c393356398911498ff0a9c8954bb985622ee262ec479181530a600d8b3c97f311dc2c68de296af1e142f08b23885a309a586ca37134255a44df4aab865a00124bfc6ab149125be9bc8b570f4125ae21784b28eab1c6c3aa495786ee264a48fc7bb14e124460ec819086cb0d942f0448d85d61d943c48911091a00cc48ec56b01f5244617587650f0e1e242188899041e243c022934d00e646b2487c03f0282017a246c2eb0eca1e24107848c91f7083c17582af20fe08ec11a809b0122083c175876523be3172464c883119123b628783b30c96378446bcef92b01232629a810b059d226617587650f0e1e245cf8833826e4d3200dc76105522cac17a803d00360bd43b08b2b055247f41e8cb9f0bb62aaa00dc01b06b21e8c09e8ee880370c7c18e856106be0754103400f85f61e1a005c67d1465001e33e8a44800b001c002800f0016091c5fc400f96463eb4019896b000e001400d861d12fe34143af88fb001e463c123902907a23f4c35a95af12ae44b431d86ff11921c3c3a188d516c62f3444c88ed11ae3f248f291f10aa620cc48f48d78c763354565891f05a62daa44cc2472052003c8c78d0516463eb40038005003618744bf8fd32b5e18ec47d83d10d6a44b4464870f27791ed63188cb482a7007c0a9461d848e40a405a896f0c3a1ed47d640b5800e00141239029001e463c31288d707a2226447680b51f920a143a188d915fa187466f8fac9133091c814861d0f523eb230ec00f231e091c81486250bd60f440038005006625ac44c88c90e1e23ec3a188d50c3a11cc23b891f290a50f400889038b7a430a47dc00f231e091c8148e45000e3414002828b11f625ba30ec007000a091c814889911921c3c01c803312d618746708d588c3b1d845e68bc9000e001444c88c9048e40a4007918f0c3a3f241428e9b1b922b2a30ec007000a02d430e490180720052467c043031d2266007918f048e40a4312803907a239140038d05000a233c4b788d711f61d0c44c88d915fa240c4768d491201240e1238c2891f7099c13c82e1121d22660038005123e22646ac803312d611dc467896f001e463c12390290c4a235c1e888fb0e8522661239029119e25bc0038005290a1f24812868f16ba0b9444c48cf848e46aa465c643119518761239188802b1d7c6e6400f848e46241239029290a003c3d98fac801f52141239029000e001400a8d05006625ac00786130c3a409410181cd04ce0a941588fc91ee214dc6af891e8a6f155423b8cd2801f3914682800f1f4e235c123902907a2001c00285370e8609bc58645379a0a52141239029000e001400d853712fe24741018fd3108f192435a959c8a6f211c29b95af11a6304c46a8b631c8a34140078fa7006625aca4282472052001c002801b1206233c7b849039c8a34140078fa7006625aca4282472052001c0028015002e3a1415880ff1f92145428d808504de48f448f85550ccd211e29b95af11aa2f347228d05001e3e9c12390291b863dc400b8fc904de536c00380050a6e56bc00b8fc902fe3914682800f1f4e5214123902900720f444238c7f11922444a5a891f120648f26e1c8d3182623545b18fa7006625aca4282472052001c002801b1c8a233e467923d166e247c9238b0d9f9202d45864c7f91a6304c46a8b631c8a34140078fa7006625aca4282472052001c002801b0cb631fc7b88181119e) (ReplayFast.packedGroup 6 0x37146da8acf231e298481c89d514e211dc38f87332051463e8fe83ef0486463c23b9215a312286a8bcd17921d947f685a899a9b8b46143578805046a15dc24687650aa6181c4608f1121691f5e33d8dc50fad477e41b955ea35f114c7f780e69e233c448d5ca5922231f3c50c4f119f560fba578c243100a08d42bb87650c9a1fe43a382b72356148c9e18af11a561e8c35f80e702c615dc3b2927d05a216ec1d687090c1a3c440dd857923b211b40798c7997221e1a578c329064e001435f911117b6113c222811324de06ec63c83fa91832754529899b1ada2bc446051ab846a15dc4028765278646765ee90d706520c9c00250d797ba435a8c2c8052751435e3d19185215b168400246af900a08d42bb86af148629042c38585149e28fc12a93a88d5f160c40282350aee12343b285530d5e382ca6c87a303d20c1c19480050d7e3a6486b8607252a42b481c89d513de29c45398a530e3e1bf43f9883f15fa33cc5c5899b2ad228c2856c6071e161c7c8c790ad233a26642c28996a33b181cab494791e6a3c5c24c8377145e161451650ad8e3e181c4358b73164243b485695690f9e4e1a8c7c71f193644ac5b987cf21d9435e6da8acf2116435c23b8a1b14c246263e78a66a1af435c5b983ef0e3e43b48569179207227bc5388733118d42b64cc898d215a267a8bcc7cf22571c7c5108a1b13ca1ccc894c75f2b7943b653389f5150a42b639990aca1af0fbc8138c9b216b26443e789a08d5f201411a8577091a3c043578a6d14f2278484589a72167491c84ec87516fe269c9e190fb2aa227ea357c2350aee3c045678db5100a12342a98f7508ee161c3ae89d50e3e1abc88d90338e5e40a66b990278e3e127424c808b158a51e44cd4acf9b6a138c7b98c908d5f08d47808db50aa643ec1508f91254229cc3fc8749254629c4309886b0e561abc5674f7594361eec5304db58cc62e32402c2350aee0acc1728e83086248542bc8315027a0d7c101880514da29843db8a66900b08d42bb848d10562e74741843105ca48541838315061e4bec1598579027a0d7c1018db50cf611dc4028a7914e640e44ea86af0e3e418c23b82b30aa63c046d98e6314623244716893514dd201611a8577091a20ac5ce8e8308620b9490a8315061e4bec1598579027a0d7c1018db5100a161c78089e11b661c7c8148e2d01b12016415880509fa034c11a85530aee12345ce8e8308620b9490a8307062a0c3c97d82b30af204f41af82031b6a3dd4478902713c21c7c7dd8db3205238b45415027a5f642727bac86f248e4ba2402c2350aee3a0c21882e5242a0c541598579027a0d7c101880513421edc4d34805905611dc11a8577173a3a0c21882e5242a0c1c18a830f25f60acc2bc813d06be080c6da95691cc63cd47808f7511e22014813887d15fa40cc84e8b8b152142763ae853f0f2940ceaa58a3ca04f130c8dd92b50f6e28f2402c80514bd3dd697d848d10f63dd47d0c9cd1a8227427bac4770e3e43b26dacdb514e1025e04b80529dff21ec43786071e6a04c477f943a9d4f26cc5229599148d133639993908813145c3a2850f0c7e00341068ff12606014481990dd00a606342ee84cd09a60dcca9b8e7b1d4e0c6c2044ea7a2c6485c1ae4e7ba9420602204c20d061e3e9418b8409244a1db475f8f74816b0c7c18e80b49a9b082402c8d4c89af137426b84d8813302640294e1f8a06138c240924b1d7137de2f185e1031a32ee1c88044846316dc2d68ea704611206240847f00a5121e242848700a5301635689a68a07140c7d0480b980a00122cececb286508c68598df6838328c42c38a3c81b32a0c537858714c50256189800480e301c404a82f5054a080c5a98b81027a527a02acba50c2201543014095854a01c406c82f5002208c404a820d033648a491f934f289603840e08d2284630bd4019803d086215e409cc14124f62e4204ac07105ea0a9404a8643172204e4381820f11ba10c48d7804503fa0d7c1ab80f102fa42343019468827300445ce80950c8610842a282a500e2036400b82f5187a08e4042809103b2014c3508b11085e10c446e87010ec60dcc1ce8ba51e6a3c04362817b14b6305452540d98e0e16ec2ce8c3c812b01c406c81d903161a8421880950dfe237206cc2f5054a090411c809b0e062374218804503fa073c078835e812b0bd415281d90316202c3508431166901c617a8011054a19ec09c8211187a08e404a807103b22d4c02280d9086200f446e8b350dfe08c4405c80b19760d5c0fb81b30c164eac3644cbb82b64234850480b86be0d640d98e7b0c1504e617a82a5027249ec47e88dd086246bc09e8b81172104e617a8011014a48dc09c880b1702190c5c8480b85ea0a9446e86ff0e0623f48ce80a5172252845c04231973a062c21086130c9e283c1188a830f6229f2118c80b197608c43a189a704f627ea6fbc709174a13726a3c48b199712240294c2d93da15544f7419989c2136c1d9852880ab05a470f40118022015c21784250862066402a80530b7611fc6ad837309662e946168b3d199530b615282f520e2193429342318f621c3c4fa89a104f61d0a02ac01100ae10bc218819900a907ae3248203038d066604c84810971015602a801100ae10bc6fc8425054a014c2dd847f1ab6427404f823700521a743248d4680ab)) (q (ReplayFast.packedGroup 6 0x2f741aa42d98076292c16c91848d0300cc94c940303e90b660198a41149600ec3258f6d16a21d245218267249d00ee525800d14822e2c01d942714860b643408a4f0e42144c28f925516a20c6c32b940125311c865e787470cae07d2340ca43007636ea16cca4b148e2e2c01d8a49136618843788ad7149600ec5c58a47001a2904524897f284e290c985942b0e9219a42df874b09c628ac4d98621115222bc45888b5168621fc3ef868123761f0c51f8e63132a007c16c884d0e420a0c0d6542b945626cc3108267056a0a744ca89e9003e50a658c957aa84f292c01d93a8a8031d848d7c7a3235e1e829c2c45301cd473e4d991cf13d142467418a00807700ec3a38651212100ee5c593850a2e00ec9748255218e3f0414e81f5277b4c0c1068b28a7231b7c1af403ba70a2e2c4d98a47007628ac313939119be293c12a939b149a4a64626959ea74f0c1c6955391971626cc9c28517132a27a413b8a47007628ac00f8627163145068b49141115d4e160068a41147e2e2c4d98a47007628ac31383a10de2290c83591baa5d34e6c94c90c58ca225da01dc6cd17160034520851f0a261974521802724aa25dc5a881f527361a3c7008a4f0ec234dcae590c516ba45c40a185b90af23b64234803aa4ab265492a89b297172e2c848d29903ea12345004b8ba54242447468b8b25b24e6c84895690afe1a3c4f4800d1482285c4ca8a3f148647ec5278a01004634da5c5cb8b21233a749d44b8b948e4b64a3c939b171628fc7468255218d2e2e4ca8a2b13d21bd425e83a1160e21f457e8b8b14923a342919090a5b319646a5525593d209dc927c9e9132a1bc451f9131238b361c739515b86b20d7c0f08206a28321fc8dd8a429a13085c0294bdf877a45ac5ef40c38186014a1f4d141118d0dc60cd864918e6481c0b28d23249e48cc30780c701720fa48b5802906e206540e543e98336192430791c5000a07e48ad8d0907d241e43744337a7560cdc306524d8e36172457b88d9091e35ec3a18a95001a29b42aa8a78a47b1c6c11147ef8c361fba8aaca7916ee29b42c284bd091e455451e8e9d138a461454591bb0742189c43e8ef315fa3f048b489faa30b18fc9c68b46a2ab2ddc536858509ca155425e848f0cae24e459e8b511f773eec4f0503394c21eb4536502788f211dc52e8f4714993e863cf87a118ce05a40024ecf992215fc94b4ea18986131c2c28ea09b4f0a645da41ef813a050c25a41a983de18b40d44d9ba3b215cc8324bef8a3a0abc04f810495930eec76591f891231f8c4f0486795ee3302402c55514d90f4e33183d31682293a1e9c6630fc6278453c848f1cae0a8415b82b30e8e27ec4d38a290a26022c52f8c7117de02bc91383d3046a3c023f3ca6d14f215544f08a5f091e269c2758fbb21f64f0a3f1c48d14251f6e56492068d5f138c3a34577a802299a299c21722a910666d98028826313e46bd40b1946e2e8453e4023900a08d42bb848d0eca154c357814b21f60f3c30380b1004629844ea89ef14a61c7c4608735056e55a43fc84350261008e05882350aa615dc3b2848d100a1abc0a583cf0c0e197c87d86cd034a14cc94b8cef004627b44e3898d29f2022c9c281750e8e21ac43a8b630a4621244078891078e037c20c85b48047154c11a8577091a33bc94b94490fb629444e88997248e022c0ba886b10ea21244078b7f0e8e366c06f82d50a4602b41e380230fc61d7c408810d20351f6e11a8577091a512494b86070d9a154c3ed898b13a602bc739817510f2220443d87471106203c449852301ba16d41e3841980461f9c3af88670a621064203845e8fb71cd411a8577252e181c2a9871f198e26644a2875f0fb62674463887f0b16369a3edc68f0fb5369e3af871f118e55145b9888906f2023492a901a99df28644e589e5198e2642299d573029510d600a887887ab3e844ec40b1846a154c2bb8765091a2014357814b079e181c32f90fb034a273c50b8a4113d255cc51f82691486258494b89951c9e359c0ba8879110221ec3a38883101e20fc449852301ba33bc05885b5078e008c3f188110fea043421a8532879f0954863865f0e8e138c3a4826704aa422c6da90fb079e298481c89d513de29e423b871f20650f3e1e789cb143627944c88a290e3e11dc923875d0e5e35ca1e7c8851aa256a43dd871f011605d45368a3d248e21c443a8b6315ee203c5bf889101be01a42da83cf07aa0b4c3c3867b0d1e3b3a442c7bb13f5052e4028885204e052c150918e8297409c11a85770296221440287652786463c6d394d90e4e172a813c2350aee052c8c28acf1b6a2214246855314c227544f784772542409c4388af7022d052e44291850d5e154c0a589ef14a643e415092a114621fe4537892b14e1052e4428805247a052c32687f90e8e0adc291523da1f2463e4fa90298f9e27920a5c80502963716aab8a8482973cd411a8607110a461435788050aa6463c8d5892b1b8a052c95089f49b8b32dc578c87d0f9e2bf49c34885a30a1abc40282350aee12342a98af11b8a55a48458f350c0e0fbcab4908b110a0adc814918f946e1f3c50a47d78e3e1f5c21f50298e3e38b40a5837724c221ac60991ab196e5554542414b8296287a442c243252a29844ea8a7114e6294c518871f110937165789185100a08d42bb848d0aa6) (ReplayFast.packedGroup 6 0x176440d8b8284671d240a18043220a15cc21483532bc6008c36e82fe837f194434783ed04661bfc3a487850f0e050c0e98353008a10b42148b45037e578a591cb230f0908ce1f686510d1e178c0e882332b8a1d221f6c68f0ca2326434786510dde1bfc3a387850f0e44140a194fd008a0fb40eb8b44993332643a34d0383ce077c3734bbb9932396c2f14ac78a26192c1d98ac708a6135a492c76912490b0e02c82c28843194caa4428d841a097c5dd81591cf509ee56b82671ac62624778828d04f608344d789b908421efc3d987c9138627144df8c4129c60c6c6814d6395ae26e43e687bf0f661f244d789c3138a26fc17a8c798ec21e1c5f6919316a52b5e13389a91e0a3c1c1438989137210843df87b30f9203044e189c5137e0b8462094e30e4d255e29a82d302160b1a44cc68313751f9e3b08c41115a1f8e9c287a08e2307ec935442193721efc3d987c9138627144df876118820c6cae589150d6a1aec1f5914c845b255c4ca403ba7e61822000c00100761c44980871f13ba226421041f592861e22027c2fd18f10006000803b0e3607d43f39298800308b401d871f009e4e6c00086cd07de214c4e4422d80761c7c02789d5045a0002263c9d11e16162401989e0845b1edc4f0404f809e00043669357045a125e32b8b3c881300cca1240d78b6e0ab40c5824d039e075406b422d80761c5c027822d144e4cd4000422d967a013c01d87171476000436686130c7e196454489c3045a269426387e305521d2c53b840908ba51ecabd8277003e140437888af116220345a187df107e3d740d78245092e07b41838f1d01bd1f8e01d8717009e19644e18613144e1f8c40e8b21009e184c01d87170c7e2a2400086f115ad1f8e01d8717134a44f400044c78076013c38b8a3b045a26942808659138618fc54480010d9a1bd43788a5d19ca0e84a3d8297041a437405584c70b9b21f457e93c8845b00ec38b804f0c7e2a243098a3b0de2350c52e84e7074241ac01d8717001a29ac5448cd514ed013e02785cd1a8608b22edc09b1f85173659e85cc81af062c06b44df91ae560426c84df00b6465a223c5130cae36941d98fcf088e56022e6c48d2ab20002197c48d065e382a117c6f1048908b62468001045a0aa4aac422d891a000411686ff0b9a2cacaac422d809e121c6b187e30e1608440298211045a176c11792370f11176e1208daf05fa2e7c3c2422d8bb608b43c34daf84823afc78783870bcd1f8e32c86570c7e184c24680010ec21f8c4d38a8b147a27144fd801f04ee50a26b1c04f090e196400086cd1af21d84420840927850d9611b8dae819b02e4066836500a5013e027848d0fc7281c3db8000809f1234501804f0c7e25dc027863f18421d24133917f0e52246424693f9073a281c37886f51d42220441f89e3131e1bc4676404f891a0004366804f0fc61d84a0092d9185225bc6b18e0b15e305a4073404fa5420004366803b009e30a48aa404f809e083414b800d091a00044bb86130cae437405589ff15e21bd4378854114e2510c1d0908095e31bd43788af121ea2992578c6cd15e244026f3cf011de51f4e2468a04800300ec38b87110e3e000454689db151e1234506432f8f4607a4197829712de3ca436385b7090e43343e9432f83d21d24243863f1fde0cbc7f88d78800300046f34f2f80860642758c2f516a61a5c36f8f2f1d61379e01d871b253207d43888a7f0fcf12345044001800200ec38b939b0e222a4c3288b3d0fcd30e60578e7304ee363a3f3cc3928f600ec38b8a770fce4e6c3888a9307c2003453586f1144e564c36e857f134a3abc52e8d5f815e32066c78e72987300ec38b939b0e22431454947e780761c5c51d939b0e222a4c1f08a890ca21bc4974947b1842269401495391386007c3138ce504ee297462690590fce20ec508824518ce1da4183861d0f451f9e4118afd035e21140f686a92b3a167c3cf876929a1000601d87110e3e1a3c00089dd0ca21f9c7bb8c810dfe178c3a387492ae6326461c82b51abd1f9e01d87110e3e277494486510d1e49542bf8f5721f6271c943838d00761c7c4c589d109d61c444ee86f513aa3cdc785876117361f9c6f389caa50f19443478b450bc2062437f8e8d0f0a1e1c011814305fd3d5e347803b0e221c7c4ee8651250e2d142f086ff1ead4a1e92a838d00761c7c38889dd251219443478f370dfe4a1c2f14f378f0a3cdc3c352878bae493c8b8525580761c7c38889dd24aa3206328868f0f0a1e1c6408ae505ee10b42148b451f3a063a640c68f0f0e1e143288c8105da476401195ea99031a3c3c281430ca22acc17f8c2703ae16e46408b44a4ab1c7c927c7651391396e61c8d5f83a20812000c03b0e22000437f8765141e08ce6af868f189a19443a390e5193230e410240018d1e396c328800104652de62db8b789cb700ec38888989b7708143744b8b8422014a4bfc94f141d226644c8a0e909b026c14a823a8d031f3450b42d987be4a1a01dc03b0e6e10849e293891132280201dca4b00760b64524868127360f8494c4721833e0cda340ca4b00760b645248a0117aa1914832848d0eca008c0fa85b70d1e326474187871872505a16cc6cd05b24ea21aac5b71e7a1d2415c8f6d27f23a441db936a85b31b3472d8a4b00761a042db863f167a4e6c3b082d921ae))) (q (q (ReplayFast.packedGroup 6 0x16ec8e0839d23e6020c6c880ab000232641f483b687973c04303829d069a0ad4638836f23e60edc1e5829d0002271c4f78f7b2b7a27a21e5c00121bd0ede00089d1147e294cade8996818b086406586e10db22d4c09e81370d2e2bcc56d81bf0aa61a5433d857f0e921d1c4688517076e0a7474681fb069a0dbc48795f717060f2c49880c526262f021e5d1f318a228041e58d6b14dd0f2e628841513ae274c1e589cc882b3144000841508ee56f41fb899c882b298c5329409136d03164998415197a00140b584d3018a48cc30443b78e8e145c27188d10e9215fc10c869715e62b6c2a983b71cb638241e74e5b8e8e145c46887490196086434b82050572017402c81e106d649646ab95f89c131d6c2a982a1177d0ede2bf81bf13c229e45278a6d134e2c0c85995268197086434b8af300022b6c0df85530e921d1c27188d1019655cc01182a11d1a47cc1db88e50a260f3c5df89e1149e2c0c2cd909d1bf52efe0df800122361cbc7ba858714862b1423b954491cb3dc450943b784321a5c56d8af30196008c8f988d10e920a84ab982670002154c3c782551aa23e5470180ef0d6a4a546e688c7106e21e45b994f911ca160c3d18307243903be3d081691c15032e4688749037e086407780cb04aa35441db9593177e380e00280e70d7a1e7a5dfc69715e62d4c09e813715b63c3c33d8daf05722efc5b6ca0b141228044e489ad140e28144c78e9b16da491a6d7c31f06b50ede0658d5104aa03bc3a3874904321a5c5798b530cf6148c151959d0d7a001412a81bf15e62b6c6d787a306520eda6d7c16912260eda6a8ce891d310ede94a8c51000247cc48d40cb843206fc07788d10e8e138c3a4869715e600045a9813d15b63c3c2a986950cf60dac97d83b718a2032c15a85170c0e3c04580904d0eb61ae49a283ed061646a235cc9f325ee27ba1f6c00120c64d14aa283772581032e3a482b906b60fb484687470196148a1f6d57f2b39032e1ad8307290241540028e8907da11cca3980cb09c2110c55f86ec87db4bec5ad43b7a5f606fc3a387490d2e2bcc0008b53027a2b6c78785530d2a19ec289851f0c0e3c041db82b907da1d6c1ad948120aa0c1c00284670dda1aa4831436b843206fc46887470d2e2bcc5a9813715b63c3c2a9867b16a220041b58513076e1d6c6a883b71ac62f4430380010d72526c4d787bb13710ede4f089c515062a2ca4b8f7e86d70dac37c929d2a4d0dae62883b71606358c6b5940b06d627fa6b5ca6114620f2c52143b7a8160eda6b1ca6f0f76287a5add5270eb631440008dcd11de0fdc7cc80d90f290fde0008d54876f138c5048a0b13fe24d450040ef84321a5c7878b53026e1d24077940b10022d444688747028204f45798adb037e154c34a83b70a460fdc573d5cb0d6a23cc621800502d21e821fbc5230c0e47cc1338f010b46326457383f7075a0f943768fb7018605aa1fbd09307ee3b9c3078eb50e0a470412b808287ef1b5c7db83f702d6380c12b860c95cf0004183825315ce1aa45ad4c99993229e43968a5299333c4c64c872d13a2334c4cb4c99a99e27825add06314252b9e6b586ec876f1a5c5798adb037e154c33d82550a2657dc50383b714120dae1b589ac876f1eec50a436b8c6600042e288a316e628145d08a0081df23443a482670e8e08645a9813d026e1a5c5798adb037e3c3c2a9867b01de0ae41ad830706d612f42898255076e1aa47db831323e6243c5c18ae714c226e45188a6f1932290a573d5f7170600045738a41148a26cc51585870c662d6a573cae708ee274c5318999145e116c4db4ae79ac6275c06c8f6f0f2a2b9c64d4d639ac626a44e98c991399358e6b195bd1311358e669899913263266319903c97071be43979526921f271c4f889ab1ef6279c67c89e8876f567402e83bb17810dae271852306d61bb41f288ff0c1d0dae30383070d521ad47db8f0118e20c4c8f98fbb042f000483140ef8e8e138c3a480010a2e3db4077860706d61c1c48782170076014c1db959d0d521ad47db8f0118e2168c0b5830716021d6c8314b01938a2a0c5278c6d28f90dae58085bb0e160dac01d4b0197be00ec3828d9100a5243e38395a717be3cc48be860891a31d1c271874904ce086434b8af315b606fc787855316a61a5459e8297091a1b7461088d10f1e09544b78f950a46243c20987070e1208440298b831602356a5c1d1f3252a000437e88c7107e2dcc43f8a07140639449308ea106ea0e741d448d189c6154c942933f11a2144c5c18b03209a11dc7ba4b039606293a5c1d2fb267e489c00086fd107e284c4ff8b83048a446a5c1d2fb267e000450987fb11e2489c3ca90c7277e3e62468d2fb00023c043038a13118e21fc4688b458f76281a35cc91f14410fb6000933f0ff6231c478887f11ca56e49138a0b2702284a1a9c9c51506293c545900d0c3656e4a3e41bd837a148a17fca570b1a2992119c9c713e21c7410f421985fe1e143c381430e921d1c1198267008a3afc57291d903a61bbc3738e870d5253f4289851f0a320f9479b80331c961ae430683530432093ea47870a8433093c10c435380664cfc7eb848b1706067c9138c710b060f4c3ca88f1107248744f142ff8f0a1e1c0a187050e8e08cc0228ebf15ca47640e986e71d0e53f428c8e091e6e00cc7258fb70d72) (ReplayFast.packedGroup 6 0x1974309860705aa28fc5158a4728760e8483542d595ce031432e8765121e181c000852d01a6191494a865f0c2606fc3b78af5146627344d8895d142a279c51a826b05ba0b54417882915ee2bf465886711d350b561bc82d50fae207c3f74af5818a197479a86450cbe06fc57a94d710fa2bf48674af595ce41942a980c50cba3cd44878607018a0ddc3098d7a95cf243c3038001018a191494a865d1402280c4ff8a0b1267139c1d091f311bd243e0628645292a0032296c0c50cbe0ae43a580c50cba14b429148e58bb227b2296c0c509c61974322865f0c2606fc39b836b27c21d844b78e0301de1aa42968d7d14a2206e4db899913da169e6728a648a5b47cc50482b90a5a271c81a89eb13ce1c7462e452da3e60f2e501847907950dae3b280cb9b362daa062c1bf018a1d4c3b087630eca1d243a382670196143c28e852d173643ec36e85a706d6489c5048b451322272c50d871d1b8514b606287630ec21d1c065850f0a3a1d243b287370a5a0a5c154881b2746281c50989e313fa47ec4c7481b95ea2982296c0c50eca06fc4e48a090e3a03143a380cb0a1e14743b187490a5a0a743b2851904ce1c044f18a03140e28144c78155103621e4739481b97922f342e485c504460dd433d808509722bcc2b9820129f914b629680c48b4f1d943b08a128a5b1d943b0925a8897280c20ac4791409032e062874709c61d243b281bf01960ad428b851f2ae62804a3b821d8ec246cc53c85551601032e06287490eca1d8410e80ca86d727943dd89ee819703143a3844b0196138c3a487650ec61d840df852d082a0dac2a585a714c628bc4db899919f229022d3c47714010dae2d3829d121e28042ec836b133a26244cd8993045a15543198d7a8dc3234437089d510362732468c9b91362206e2aa93be8dc3116c29b8a308bb3298c51789b713a6266422d8a408b4f358c50085a7145e26dc4e98cf91331169e2d389b91462266c93c89d48b4f26b44ff85550c662272296c0010e8e138c3a98b9b21f6284c6b189e30e5e14b44ca8999133608b423b8ae08a5b278c2968a0108ee28122a5c9d308ee273a296c9c90e5e00045a28a1d142e286c6b992468897032c58d43e99df227421b5c9c9140228244d685a713fd032e06287490eca1d84065821d8552496a065c0c50e8e144c3a482670eca1d8c3b08753019646cc4f08a79134e14dc52740cb9e02181c0009477053a31c47d340c5818a41948f2878905a61d243a3826706d60fa4289851f01961e3c99f92c7000227249668a01131e022c5d1821c8433016c02c86ca8197032c06291e50e9208645a9878905f21d1c1f4851f05720dac83286970cf606fc50980332b9608145738b6c87d30dac3a38749019608645a980c50f120be4832867b07d2112c28b82a3142600040df803312de47cc70180ef0d6a4a54628891a8897148c20ac25514250fa610c8b53018a1e2417c906528ed0f3e4c889cb24f2285a1b5c21916a603143c482f920ca51dc06580c523ca1d2410c8b530f120be43a3851d0572090c28c850f292a1a5c33d81bf06d6298c78b8a551506317c51984792b9608146a8935f0d521ad4628909f14f50daea4a836b131226dc4dc89c5136226d42c284792b9608146a8935f0d521ad4628909f13790daea4a91e506d627844e989d113aa3c2c4c589cd2b9611e431982051aa24d7c35486b5213e27621b5d49520ca1c745098a03140e28144ff81552b961714102889b1aa2304c9af91bb0d6a282a0aac9ad0c6627fa065d0fb043203143c48c0723ca419434a81bf019611cc0aa8e6d06d50556065847304322d4c062878905f2419487d8155267e1d1c271957323ca04d434a83e911ca2c0c2bf83cf177e14b47ba43cf818a41948f2821916a61e2417c90fb2ae605540658695026a11cc1f48b0311ca0f3c5038a010aaa1eec50d40838106014a208c81b0bb10fa6725854f0a96112c20885bb1a1d032e062878920ca43ec0aa933f2ae61d1c8f282d307d2144c28c8c7101950fa610c8b53018a1e2417c906521f6055499f874709c655cc8f282d3037e0fa420a89e30e5e032a20ac00113c2293c2cd8c9d16d237ea065c00101950fa610c80c50f12419487d91e5180e1a540df848106d505563a384e32ae603148f2906521f608645a98789180e0be41698695037e00cc12a896f23e6380c0aa80ef23de1ad41b58473076e0f2e4e48a031412282c5038a0513fe16149aa43b7a52a271c4f989f113de27ac4f383a10e3a4ebc46f436b89722b5466d8d0e82ab1e3c12a8f95000200cc8f9896f1c0603bc35a929501971bf45bf89e302aa2802062c2190d2e2bcc06586d9018a09543d08e0b01de1d241a681e101ce081401190fb12dd031606582190d2e2bcc56d80c506d6008c10190fb2ae623921b5c1bf04321a5c56d80c515e619ec1db836b11a2154c3a383cb17a23c04303841513c229b43af83e8882b181c000875b1b9a22a41f489d71352276430d8cde87d300046e6887909c60fa45378a4529ae56f4aeb43e980021fcc57b8ea7118e2dcc3f98af709c635b4aa2837707d23a6cab543e99312147c4d843cb94be274451f89b514aa295c0b789ea86d70dac1dbc2190d2e2b6c0628af30c0e032c36c8b53028204dc2a98d1517aa4a143948267079608140f081df2bf2183c48987050e0e)) (q (ReplayFast.packedGroup 6 0x184c0df814d016627845418a29138a4e2c2cd827d24990536247800114c629444db8a6506ee387444d8a611e02304c8bd40b3818a19141e6824304a2243c32e865f0c2606fc29690651e02154c6b1848f1e6a00041bb849910d621c46098af710ba1f5c4ba814d125602cc069890a829b387452b40b38eba123c0008377093221ac424901b18260e7c635814d016514b6062864517a209444878a030b1a14b450545a79c7e14b6247800112650f360628645079a031432f81bf0ede14b450f8959135e27944e5837705b914b60df80c50c26197c322890f0b4e08cc3e989d7137614b44f847d3921e1f4c88d89fa8fa71f4c4f0858713a91f4e062865f1dae0ddc32292fb091e00041288613037e1dbc3e989c50eba2c6e1858e208fa73b5c33891531a49169e53189b713da29945368a1b16d2274a128c90f018a1974322865f0c2606fc128860704aa2c0c2d388c516322c6c5ad8b5f08ee27b43e98e631a86286c2a58b6984e219c48a947d396be11dc5ad80c50cba243c128865f037e1f4c4724b5f96b60314322890f04a22c6c30382550cbe184c5af8b69142d2d7e4f48b03239e20ec57e8b5e96d30944062865f0c8a243c58d8b5b13d2197458c85a70c0e09543098e63097e09dc00f81ad103a2c845afce5d10892d6e0628645121e09440df865f0c0e3e445ad854b052e4ef25adc90f04a2181c7c884bf018a197458c81bf118a197c2d3861305062d6c58e8b5f19412d6e48782510c0e2d6c12a8e0116052d6e48782510c0e3e4425f80c50cbe169c32e8b190c8a06fc4628613053a4c0c1b2854b19f22d6c4878251018a06fc46286f50c262f24810909096b70a0c00f8d9e9637299423b8a46963328bc23b8a2a918b298c23b8a448b4f26dc23b89b2897f265423b8998882b010c01f8579290d0d969a7820d1d620d944624251837e12fc1288fbd082a4d3c17a8ae6882b243c1288d49097e3ef42878f2306d61be4062865d0c8a197c3098415145a26d452b899713a2007ca86828308972c642f74251897e112c2878473037e0314322865d1e462104740836b0e963ebc12885a716d61c2c5598cda8b4f112c06286450cba12fc791850f10823a041ba874b04ce095432f81bf1a3e1bd42d395a91321169e58d87bb143e26bc50a85a714412c6e4dc8a3114de29c42d3c01f0679112e1b5890f089512fe1b58473121e031432e865f0056191430981bf0b4e2c6c28e8b4514062ef423c823314c628bc4db89d313da299425f826b20b52d1628e80c5037e350c3a582330b062c546ff80e5096a12dc2b990069637031432e8645037e184c32f836b0b4e243c40d8a0304aa143c239874b04ce2bd41ce8b1b110b27bc44289e49637282c91386f9048a20ec57e8cdf1d892bd626c84dd1d56059c8c084b68b4f243c062865d0c8a197c0df8b4f1e3e169c40d8ab913a20aa45e782f511fa2b9e2568e4095733c7c062865d0c8a06fc2878bcf1f2d206e23c881b145d169e78f8d49121e031432e8645037e086c7cb88d10b4e247e4f5847913d9169e48780c50cba191432f86130b4e28b44da8a57132e09ac00f8b1919bd169e23c8a2f136e169c4cc48d194be11e453642d5818a191416a92fb00da1c74487861311a20dac48f48d1818a191416a92fb00da1c74119890f0c26234448fc7ef21d5234648780c50cba191432f81bf166a3a0c3be867b0dbe0c1c5cb82b516b50b56036871d0466243c062864504aa352442992950c0e0b5441b87efa3e637323ebc9b1136a32dc4de42d584aa243c1198d490c0e031432292950cbe214c036871d0cba0b541838f3523e637343eb887904d650ec46889b68faf4a5412242d584aa243c6a48607018a191494a865f10a61d8438e865d037e30fc3d0845301ce1b5436d815d1a6e47cc1ae85531962099c15a886b1df23944ad5949880db08cc48780c50cba191432f8613037e275c4dd89f1146629ec135873305aa2a0c12a87611a9229543038a4509ce0e846a08d3f11021aa403642d5837e03143228a7b0e66197c4dd826b05aa0914183836f14110b560df80c50c261914ac78a7a84670314322865f0c2606fc16a82550466275c4dd89f1143e29ec296d113150508ce062864505aa095411983cd94422a2c0628645123d08ce06286130cbe191432e82d504aa14b43b78233079a1f5c4ac89af13ca27f416e836b289d1f5e16a825504660f3406286130cbe191432e852d0fae27ec4f180c50cbe243c4f6861320ca0dac4f7855310ca11dc098c37702611f5e062865f1e9e191416a825525f619740df876f1572284c1b5859b1a490f36062865f0c8a4bec4f089c713960c2c76b82448467031432282d504aa4bec309883b15fa08cc4f093730bdd08ce06286130cbe191432e82d504aa14b4119871d10762bf44118837179226bc4f2916904d60f340d64233906e2f345e481bf018a184c32f86450cba0b5412a852d25f63d3c3eb89ab04663a6c169867b1186278a3ebc83911e2095448780c50cbe184c33889b7138a0c2c3ae93808ce31c7441d8afd104620dc5e4916925020f361e68e1c8a5b27344d88a1513ce28d48898a3c85ab031432e82d506d627fc16a836b14060b541b580c50c8a282c16a836b13c6031432f890f05aa0dac29683a122d226b2296c415115e21fc8bd8a0685ab03143229295121e) (q (ReplayFast.packedGroup 6 0x1b4128890f018a197432281bf017a276451a89f3148e1c747cb82d505fe2a2c6a487d2817b01b450089e3018a197c4d680c50cba27fc06286450cba06fc7cb80b3931e339450140a580da031432e86450cbe06fc4dd8a3314f629144f8899d1f2e339452a406d817a0edc0628645014a4bec059848f00020944487865d0cbe06fc10b806d01b2398c15a8f011e6a11c474187870f0a0b4c2a983530d723c0c16a93bf139903660df80c50cbe191432e8251017a0edc2479527014a243c472875d25f600046e6821d11521554ae68a3080db02f405283b7121e06fc06c806c843b06fc062865d04a202f41db865f091e549c052890f11ca1d74767864525f60004463954516e62b14116858700d9085e1db80c50c8a029497d848f0002094430987530eca373487540bd818a02cc247890f0cbe06fc15482f51d621e1c3818239082a0642052c0b3091e243c062865f037e0a7405e8703082a029417a915e814b02f43b280b31f7a138c24780c50cba191432f81bf042e0874a2f80a4842f031432281bf017a1d941db8251121e197432f86131f22085a052c0a5018a19140df80bd0e061d4c0598fbd09c60a741db848f00020944487865d0cbe2f447808523043a03a41ea825e814b031432281bf017a1c0c3a980b31f7a138c14e83b7091e0944487865d0cbe1c441b280a515ca0fb473183cd17a23c0410e84650342097413083491bd20fa21f6c90f0166031432f81bf014a0bd405e87650c8a0edc128865d0c26085e10b848f2a4e4a74247800128be17bc1cfc7ef1151085e53d839f1469029606280b3053a02f41b28fbd091e1974322865f0f1a085c0a083ed0a464c0c05243ed817a1c0c059829d1f7a0314322865f1119085e059829d06b20c1c06280bd06ca1e342a987650ea63ef427183b7091e0944487865d0cbe19140df934f042e398c5e88f0107da087210bc48f0002549c94e945f042d0d963bf9390817b0314059829d08e21e147de848f121e191432f80bd1f220b0c79b8b1308520d948a684d10192134c002856108aa1b6c1ae4365837e031432e8251017a3e441db865f091e02cc14e864526060d94a93890f08e23a0c781929d0f0a154c7de84e300020c1c1fb86a9042f085c06c88c72a8a2dcc1168ac4842f3c0c2478216845b123c1bb822d145e491c4e644718d2a1b7c57283cf978e0d7a05ec90f091e02cc14e8fbd076e031432e8f010b46148c1e7847101d202f438880050a5a0fdc34a86df15ca0d7a296c0b3053a031432283b717a23ef4271848f00020944487865d0cbe06fc1b7835906ba2b9437186df16261e1422a855323e62c041ce93452a8a48649be4471879e02cc14e848f121e0314322865f0a5a1e1479b83f7085211c48a6452d81663ef4062865d091e148c5a9817f018a1b7c059829d091e197432f802b2a9a301c1af43f78166123c48787870f0a3cdc1a48cf6879f02cc7de80c50cba123c291890f076e3c043228bd109c60a7400082510cbe00ac0df86a90daa1b6c74187870f0a154c1e791f316020fa48a6830706961e54aa688f1010a54d21f4c48f000203a41ae83d5860e418a1e7c1e903ce1c440748262879b001405e831922990ede05980c50c8a197c12a876128da0edc8a5891522721aec1f543b78ec202cc062865f037e0f3c15a83b71d622caa1dbc0c50166214c487876128da0f34002848f1d3247cc12a865d1e6a160c3229295000209440df8dcd076e21e416a83d4879f03140598853121e1d84a3683cd000a1aec3d0848f1d3247cc2c1844504aa191494a82510cba184c291874b179e4b0c036867b07ed0f3612a80c50c8a4a5432f80b310a61d84247800104a2243c32e81bf01de0c7c36a86db187e3cd45958d3723e6160c0ae855300da0d741db954504ce0ad42ec86e1045902ce247800104a2243c0628645037e02cc12a83cd079e1f5c1f492950fa6478c767852c87d302cc3b095cb07d21e8c74c8aaa87d302cc3eb83cf079a09542478251121e031432e86450cbe06fc2c185231082282c1f487310b4d1f5e1e783cd01661d8412a848f04a2031432e86450cbe184c0df92931d9e148c1f4874b0572536419285830f421aa476643cf81661d8412a87d725260f3c11985830f463a641948e028faf0f340598255091e094448780c50cba191479a8a0b23e654c43eb490b8f0e2acc79b47d79406123c0008a0b07421f5c3548e0b0b06237a3ebc48f0002184c60547d38ec20954128890f018a191430982330b061e7c35491f31406302c505452da3e64efc50443cd8166031432e83cd13fe031432e8255145a243c5178761252628c42c28233079f53641518213064a097c0b3920c879b031432e81bf1466243c5178a150cbe26c44c98289029a4a4c51889cd248e022c43a8b7f24790536062865d13fd02ce062865d016628f450a87bb146102ce059848d24b502ce2478251018a197432f81bf079a02cc7c895271ac60f340598f9104a2243c06286450cbe0e7c0a689b713a649e44cc439f93b226f493c899e829b06fc062865d04a2197c24783cd01663e44a93875d06ee0004395814d13522624280808b20110536128848f079a02cc7c883cf029a262c144801f06ee123c000833c829b0ddc247800124f238744c788a320ca2dcc4cd8553174102ce2478251121e031432e86450cbe) (ReplayFast.packedGroup 6 0x3436484250c7e1b8c38847278db6003431f87118ec6523c2a781351b511b2601986db01f61d8c03686c92ac51b8e2dd80528d9301b43b186c900822e44a1746c9884a1b6c006803301f61d8c12c8053091243ba212c7630f0a01b436d800d0ec600cc21286c90c7e1a840ed87888dc301b401993c28d931b2494591c108451b7e1dc8eb48d9311343648f4d00b2355c64646db96f61d8c2a14495892a00cc99f92fd0ea6150e019891d046a3c543c4851d23b2150c75d46d5856e1fe224ac495076d1ae63d18bdb23d2176619480048b47214c16a43b78eae0eda24ad1f30b46214c3af8a1b00da12541f445a7829a2bcc34d907280f3084c19294d90f42114c7f791a31bb60b441778079023d12563e784948b471d6c3af8a6c8a971ccc0368a2313b6299c4df8ed7002a444c41b88a9152209142f787611b7114ce3548da28a5b22a442244d580da29ca238c227135d11864d38b9d138a0a0c22aca79149e29b429b89a6883326e493c8a6e87ef28044c789ff135a49e450443ed934a29341f68a3a82e305c42af8aeb100d0fb64ef89c324f22a021f4c75f14cd0f363a390a50e950ede3af8a6a86cb27bc4dc822714e50d4e3e189a0865f29bc33e8a7285ff558c230890a84ab1ccc6d14209900a293a0d1d431133d01ee32c958b034601ec24280091b66144c1d582a109b213740b38e4880f7404c0368e9d275201b480986592b163a7403d800d034616e401482091b8a095425f84770a962c645338a1b04fe0bfc4178ca085ff187c37c8c6484ab1964ac590131d3a01b403d800d034616e4014820904aa0bfc1f791fd248e286c923918885ff095403690130cb2562c74e807b034616e401482091b8a3244242800114e6266c50e854114622754045827f2072187c24f83750bc219ec17f882f15fa22e433c840306e60e7460b8733254227ba12ac6592b163a7403d81a30b7200a4104887516fe09544cd8a1d13aa09fc17fcca113a909568098e9d00da01ec006825524290b563e78a1a84ab1964ac5806d1d3a42d474e806d00f6068c2dc86592b1600a4104855507de2dcc809800d00024a848bc42098cb254e415694068347068c12a8e9d06c9068e03d92a106a609541049013001a1964ac582d50ec2068ca9295c885ab000497d8a4f14da269c58189e10aaa44a212ad01304aa281a104ce9d0cb20bfc10482d5140d0826ac5806d054236cc01481cd041207848a8805285ab01b474e918f0cb2562c74e807b06a60e7c17f832f2026003416a439fa89255b44e5436b94ce268429b89da85ab0b544188b73057d0d96036935286a71964ac59539055a1062197d01314010bfe8098255804605363b291d680f716dc03d82ff00a601ec12887650cb216dcac5806d090a0ee475a88350c1a54840a642518eca46720a6c2170d92016c497407b8b6e3a7432c958b202601b40a6860d1e5a548439c8487158e00a406b8251042e1384197805324e601ec911897b04a90cbead3892f0e16016c3b0952285ff1d94299414d829a281a16ad55d131d053603690130cb2562c1d985b70772217c0c582d5077638440148d4d04ce28049e183ef0e8e00cc57785a1029a1f3c533853713410b561d990130b6e19641dc885f036a1fe212ac25516c6281c15fca051402263c92389c884ab20dc4f1944922a62c0c53684d514f10946036821709b201b40a693c2842f1c9c66c414d8ec20534510919d13f905362878761029a287428b8991142e17ac0198a1b1396155423b912b29b227f20a6c06d25b20cba062c20d04222e9401d40bd880e4752052ca590f9e294a036c0c50c8a0534505890f014a01b47de80bd0a1e352478080c5029a3c7c128865d13fe19143098a031426085c4c7423393162744a82909e817b02f40a6c06d014a0c3c3be906480db01b40a6825524b508b64c78507140d06fe40480dc80db053412a806d06d6431a0a6c0a500da094448780c50cba191432f8613037e05343b2906506d6290c79a8001148a28ac5208a47147e16148dd83a11a7e21e43548bc920423cdc02184290dd60814ae58e5c829b02940368251121e03143228613029a28145058a0114063c8c398898f09ea281c10ec58501b1085ea2f909e81b30e8484c40a5845a036410b836b140603641b5890f140a08b406c80c50cbe06fc32e802b014a085c5de823306d6383206cc22d01b20294036890f018a197432f8613037e29145158a41136627a450b821d147e09546a18a4f139e19c4432422d81b20294036890f018a197432f8e631e3e28ac52089b313d228fc10ec3a122810366052806d018a19145238f1f00da03143228a4706d6197451a81bf14f6029432f802b042e2ef406c89d915161c743e94217814a11ec5a240d980da03143228a47014a243c32e865f005606fc5de82ff046502960628645014a123450580a501b247c43b0822d110a0294062848d0cba27fc05280d923e21d84246822d244e03143228251121e197432f8217043a3e045018eaf07422c3c4c7422da3e21c0c0df82a905ea30f45738bce843b4bec4d682bf073e45a210bc0a501b247c43b0848d1572496a06cc0a5091a02f60368a00814b01b4128890f018a1974322865f0c2602941b58001145629044d98a4713d226544e787330506007c0d68bc5103e393c5e68dcd04aa1d7482240a5814a))))) (q (q (q (ReplayFast.packedGroup 6 0xe5a063c0c715221cbc4fa872d14b21cac5428039151a3a3c12b86ff0e0a16dc1cd897684af2a4439789f5033a4f0c18c872d14b21cac5428b6f00722a340638a4906d628dc4d0850104ae18fc306859d090e0e5e12d8e2e84af00e45468a910e5a29643958a850e5e27d4747820d052e031c524836b146e1be43788a7d18a62fcc17a9304833b031c548872f13ea1cb452c872b150a00e4546819d052e083474786c3165218fc4bb419d95221cb452c8039151a29cc12b80c714920dac51b89a10a021cbc4fa872b150a1be437889db090e093c045891b0b6e3cb431f89bf0c1a007c1418f3d033a0dd424f8875101e036c0558cd909c1095e548872f13ea1cac5428039151a0e5c12b8bfb0c02458a12bc9a104ae2a443958a8500722a34127863f0a75093e01c8a8d15221cb452c836b13b6031c524872f13ea1cac54286f9049e56d229dc72f13ea1cb452c872b150a16dc9ef8f3c872f2a443958a850e5a29641dc80c714921cbc4fa836b00722a3437c84d314e62ea45d289db0d86454448d87450c0a3a44ada425795221cac542872d14b20ee4063872f13ea0dac01c8a8d06ea0e5c89d85b727be095c2698ba91d21095e0638a4906d628dc2808a910e5e27d43958a8500722a3437c86f10d4e2fec13389db0116400c65040c795221cb452c872b150a00e4546825723f224bc0638ba484af2a443958a85125e031c3718039151a1cb452c847b0a1e1cbc4fa853b23fe0eec26e82570e9524ce1418ce91b3d14ee548892f018e00e4546872b150a1cb452c847b0a1e1cbc4fa8ba509ba0324548872f13ea14ec1098a0c8a7700e45468a910e5a29643958a85125e18fc53e864d137e1cbc4fa80c7126600140ce916313b61bc423d8ba51546268414186130a1e470c1ba85c9114a2dfc11180851c6e1b8c385853b0b5124ce371847b02d200140f48054818f00e4546872b150a18fc53e864d137e184c3968a5908f6143c39789f506d628dc063821509ba1804597915104c2276c5b78267054633a451189a1103e5062497ca910e5a296401c8f47151924760b490a086d700e4546836b15221cac396872f150a29644fa864b0a260ecc4978b3708f6031c371877e86d70dac542873114b200e4546873313ea144c0198a731f7a288c3e38a8f0ec201e4506436b80722a347c1836b00722a3487c890486d700e4546836b0a3224ca1b5c9bf00722a343258033149224744828b51144624cc28f89a114e60a244bb836a926700e478d8a8c923b00e448e8a8c925f00e4546872f125e4e844fa492f80722a34395872d150a296448ec64b01d6121c3bf48778aaa0ddc31988769237292448e89a11236022c27e86130c9a198c32c800d146e29f4533837708ee4f0c65f867b141a3a0c982491d856e36cc52485ab14ce11dc2aa8a910eba145c0e18001016221ac48e8a850e5632c248ec5170fa5246e3a48a9105664d4a487c09f1535239653886b314f122169b487151f31219668d8a5c80e701cc029485f8e0e36ac3714831973a1df2417cfb70c1d202683c8195008653f239cc64d0e7120164f793af13d51fbe3b5912e8faf14743e9c2b721b11dfe5638bd88db702e498240fb8db63a3407d477d806602e482c424f8c9a0a846d98029049d1ce6150824fa06232240e8819481f700cc07d80b92b86093a370c60b03721bb236dc00d006602e45ce92a88b5702e4019930489170a8486c44258002263c50389c9286e4b34ade439b852e0834594870b0bf62cba127c03315b102e6370824f017215bc56d855300da1b6c006803301f612545bb8c5915ca07545ce8259053a0aa4212839b1f061ce21cdcc71259a0e6a212c00114922a4453989a113ea276cac8872f2b7a3e0c96a439b941226b482089c884b30d7c1ab815b0ac1093e05c856f15b61b6c006803301f61d8c212824f0dc22ddc62c8e630e921d2c572839b0cf60754309835f06ae03d4074817d232a09642458709211e16ac19c908d2b4e3b046fe45ab8e120c5c7eb8ac100a5122e6a3870a84b3125400087070b5631c448d424f806601b415a93c28173351c245824f0db600343b180b90e16083412c40b985461c1c37180b904c217ec3a442598916093c15187490ec601b436d800d0e1600cc07d863f0f12558c57282f916260962245c033049e122c393ce6308551c4651487cf14f1122e12786db001a1b540198c71049e109436d80fb000201b424a86e116ee3164629867b123510ae03693c2884b01b436d800d006647ac9e14423949e1df4548424f849e002436d800d0ec61e14212863f0b6e338c5cf84230e4d10963b187850f12076c127848b162e1c4403686db001a00cc07d956316221a848bf8177085e10ac3bf8f8308491dfe03686db001a00cc38880fb0ec6558c8bf87388efb29e44d38a3d15062f2c4e24711849e122c03686db001a00cc07d876316ee31645ce867b17221e2458b802715ca2c4c217842b0a9e05dc12c8ea50e161c446d287388ea727545378a31204a27ba39cca01131e281c5068a09135a2f2c4ff47118b562e742128c71173a314c0008495123516ae14e922116a11096ae885aa849f01b436d800d006603ec3b184250dc6093c5bb8c5917220964665870a8d9327845488a8320822712127c6db001a1b8c212803301f61d8c364863f0e22096412747118db6) (ReplayFast.packedGroup 6 0x206040805280ef01dc029411f842a014a004c009023d048e004812286a70d4c4cd493b85122bb2497ca6b14ee161452e48fb9d3a4d5a474c7c7143522ee00e89a089d7181c53589f9149a4fb44d28a5d107a02bc275858d1175225e7708a96911f56ec6488a4290c7295c31089b4900718745c482468fcf29dc513817513491f563a292ba86870d0c513454b8552456a290ceaf132226bc13b89e488bf288450c8991135e27946678a1482930d7c0a483588873503c53c441b8ac6326a116c22d13fd0fa61ba902e87a310c41ac8357027a07540224211897a161410892b6816300e4318870f156d029e17a80710f0d012e25e801d151a02c428d928f0d8a1d8402589f505360c6c62087e70f42114c073820d042a0fac0be8c4906ba0bdc17c80a72171012e058851b1492007454686c50066299c2aa8585097a4b54000803907d22f5c025843907a10fa6058851b003a2a343628033097a4b54000803910fe0fa4463404b8162146c00e8a8d0d8a00cc25e92d5000200e4025886b07d232c2092c761007a10c43c3404b803a4a3c54686c50ec200cc058851b1492012c0928c6f13b60bd44a1803c8097007454680390d8a00cc53385850162146c52480010aaa24ec25e92d50096106c1e8c3e90a621fec443404b803a2a3401c84ef0d8a00cc53385850162146c52480010aaa12f496a858b078e0cec06989790096218c22f85b5112e2a345338bd7048625e487685eb1005087638390dc814f029c729414983c24892058c01d097a148405889bf0292007410e8a8d04f228dc31d84ef00724a3c362803307d2299c23c854b11a6304c5eb839d07a232c23c0c761013e00f415391ed232a2bca1e8c761003a2a34387871314fa276c15382f523da0f443c0454b8ec22c9c3a189db0e1e00f48f68a7d0aea2e7a10eca8d04f228dc31d84ef00722a1495a88e9164e1d0c91689db0dea4a3c53e80d9123216145334149946e00744fa8149150a2a3494786c50ec23104019831b0f42160c53386a908f233420a4c9f5053612f400e8a8d251e1b143b08c4106361e8435f80e702fa31241ae82f7217102c600e84bd0a4202c41588a8d09de4a3c36280331ff61d841f4814913b61c4c10e89f504de152c59386130bee16dc2d3878119064c4c23f95a721851e062db87610c12183435f8d071e7605f46248ae516261a641c885730865152e533853b88f2135601c8cb2843b0ac426a8c84829301c48f640b1946e007454684ef00722a1431186c50066299c23c821c803b14ec00e8a370292145c058800d150a138c5248a7314b2000453383a119aa21e43988495220d05260a4853b149202c40068a6708ee000454287471e421d2c7b98c230c2627d415a854a829314ec00e8a370f0229640588a850e6200345338a73029246ea3c0ce6326ad1b0e88c88788a7714ec2ffc51d0e8d14ee29d8a911e3e02c400e88eb0cd24d5c3b085a71419172e1d084790a871ccc00a95d88a773c7c9e042118066299a084c2af0c01034604f82af0a3a00ac0848dbf17de056429d8d4301a22ef4108839120e2559c11e453b97de0abc28e8dbf02b21f5493380d087eb027c1fa439b8e6211e406c436b84d6186c67442dd856a147c3a541498a7621e200ec51f02920072072c09f176d00769b18a8f0f022a3c1cd8a59003a26fc511827d04360dac28f80b1150a25e4a9f874b0e8e3ddc4fa861314fa283438e876505ba150c1ba8a670a9611cc23b8a4919d246e445480e50be20e745c7439b951e147c0588a85097a172c4ed839b00024b5400695692a7e27d43a386130a950e6e7918f7714fa1c7410d851f078e02c454280d313ea55a45868f150c36299c23c854a816302c4511839b15221eec53940b187362a4495780b10eca2832058c2b514e61d2430991e71e3e29240009147141a29f451b83771d062cd42a1867b0aa6299c55180b08b4b02e45708a6687371b0c547839b10a6283226ac31b0f4217fc35f8be328c10e6e24a839b0d862a3c36a8f6d00561b8c4978a230ec229640198a6708f2169433d878705a6135448289f521c61e064ed85cb91f6283226ac6c3151e1d843c3839b0dc629f40198a6714b20a8c791880109aa3cdc4478ab30b960c942ff87a08b4b1b0c5478f6d0daa0e6c3718c5314fa28dc0198a6712f63c8c79084d514921e042d24aa3a14621c24bdc39b0daa3db401586e3125e314c53e8a590066299c23c89051aa924be53e80010e3a3c8c5de89da8dc718fc40083548d874d8c361839b120a00cc53387590ede296423c82b51e3e451c0008a4914e64cf470c84e50dc61d4432593bf146d1b8e78f839b14b229cc0198a67056a451c99e80010d8624143ac84791ae61692361c03314ce1dbc1518f23228e00045248a7d260e4d8c5398f210a3e28dc43b89bf0c9a3212302c31506b10d565a394790c7e147461083548c0314743a5453b949200045339119151d0e6e12b8a0d072f1da48ce40bb817648ca12bc51702924f0a127c6e30bf202ec26e412f87724fe2063c039151a2a44395872d0e5e2a1452c89f5018e015624382a30a2e3d0455883bb033a05a402a8707025d06763618ba480ab145c55883bb1e8205a40978abf042a0152063ca910e5e27d43968a590e562a1401c8a8d033a031c243824f0b6e18fc12b83231419095e85093ab1d96)) (q (ReplayFast.packedGroup 6 0x11740eb8375135a37ac0c88f5d0722218490287df15da27f2353c29726ee083411d81d7217a1a9c0c84b5b890212da491c0ad052e3454506820d1082281c49184810972137c37f87b71426430c9964923815a0a5c68a8a0d140e0834256823b26ee075c579932c89bf083438584638b760262212c48109650cf69e58bca857f284c0368a11015a1914271851d0f5e27f474680ad08c60e7401d40d581aa2834503806d1422156450280332a310356a9d86cd140e03545008553015a00cc502855914221d843c2878922ca27fc15f851d131e0cf44fe803d173a0be44e489ad1bd62e7c141801f061b45bc50442bf81aa28045038033140a156450885530ec21e143c4920322ea02b43a3864d135a2d1c5048033140a280c23c8bcf1f7a27246278b5f208103562478a070aaa2e3ca1b40ad97e60cec5b4898f16b61b3406a89230cae10940068a0b12aa281c5d08267053a0aa415989e3057e26b4013873310d618845908ad30492301c75180ad0a26137c1868bd29743035449186570e912da64918f7701a92d6e4918a0d16d256e45ad4b6981aa281c5b48fc1067a27f25b4c9230afe278c2128a01131e281c0068a0500da28442ae80d512462da432b8a03198e1f1c4e48b3d13f9248e5f98a0b01aa248c5068fc113c61ccc212800d140a28040368a110aba4ccc4ff84770002281c27c8ba1131e31345de492393fe281c505861f084a28040068a0508ee00045af86ab12460a7412a89e29247282c2128a010f8628440068a050f6e284c06a8ba1131e13e42aa86cd08ee000471689ad003e30a44e482bf0506022c435887516022c84407816d2af6036c4f180ab06360b848869138884b03545058425135a02cc5f9829d1f82281c49e8a0d1742263c4918c0b8a1e3ef2491c92313fd233e9ea8fae88db0e3cad2846d119e17a2059c0b3141a10944d68c1713fa278c1388c0b1416188406a853913fe03444c7801f182253ac40e4c1781aa302c154893d13fe305c4c780b3141a10944d68a0b140e308c2878923940635bc6a2892298472f3c6054bc581562f1260bc0d51742281a605cc0b1e3e02ccaad4c0b81aa14e44ff8425135a278c4e4826b016628345058733131e3394501850f1d023ebc0558e1b049102ce4f18425135a0354505865123de1d1c7a389ff0a3a02ca5ffd19b17fd302628e8f32884b10941598bf2884b38b406a43cda80e4f5c1e5c5b9013103565058425174a03541e590fb141a47dc4ff82a1140e00cc50288eb0e96263c2878a0308f2161466643cb81aa2e940198a05084a278c6048c0b00da1b748f7865f266623ac1e68f4709c60f2a605d55b181303545d28033140a109478f8e8d056639b43a5850f140e280c2c29316980f280c39893cb04912fee7d784b681ab282c50489ad0c362e940198a05084a0354271850f0a32281c50189ff08f2161406c40d581aa278c7de8bf393fa2d16503833d8f8e1f3c5a240d5884a1d2c1338747135a28245058a0701aa01b48f78a1113fe1c543e389fd1e3e2f3c4c7801f19ca0cf450183751d01035650589ad0e66282430d8ba5141a19a43e187cf142227f416e8c29131e2724802871d01a92fbe27680d89797007c5e24425884a2e965d28a12977f32c44149550977b35dc4e44ba5940e1edc3d68b44884b2e945058bbd14222efc5e5851f0a26280c3988a072666284450087c3141a197459e842497972f3c7de95c717863d425dfca0728a62ef65d2800d00da28345039175140e01b45068a092806272416e82bf10e22bdc80289ad0566395a5d2c00d140a28045048a0b13fe2e945068bbd177e15545034bbf940211dc33e8934977b27fc27c8a06974b27fc5008a09174a2ef42718501131e01b450887470e96197c13382af135a2724a208d94977b00345028a0100da28442ae89ff08ee2ef45054ba5801a2814500806d1422157450489ff08ee282c5d2898f0a022ef63418934974b01b4508855d1cc6281c501858512552d165a28a1097430ad47b482b514163c7c500800d140a1d2473189390c26280c4ff87310b0a32bc6a04b8f817228125c4c51d0e992e1e23b900886170c2c5c34b838b7e27fc79f837709ce228c5b98ca296f7248c5094b778f9e2e744fe4b6d971608fa5b4ca070b0a15fc501415984060c6c5f48b651812056491d4b6586360a641ab420b8c86082c8a14b5fa3e600cc99f4185853e14540c24b5b93fa01b49934b4580da283259bc5bb283d2cbe286916c96531c0437f83831ab52c66061810f821e020a58bc2991c652c4e04c907696231d843d045fb8bf62c36240870a9603459c24e4af994ee11745474aeda27e2bae3e789b8846708cc4ec45a38066168a573c521263505c638e8d5480f300cc03c4089811205c2570c0011dfd035613b80d495b71c7cade40d98e6203624c3c001130d2b660369400958f00049514aa980722aa243bc71b10ed19c63198670803701b400d47a782c61e9a051c00101452b065c5951a957f00cc6fa48fb91f64a3a55cc71b1741162e39a858a9557121474f47298e522a7208ac11524f92a8e6a38af8909b083442642e9841e0ba2244c489158125ee0198b64928708346e946c588fe3eca10ac7370d89044689b811e80a70444029410f821e014a08ac11500a5024e049805281230244029411b8236014a03ac07500a5) (ReplayFast.packedGroup 6 0x1dc43ba87510f5a3b5459e9157193602b443588750ed20c544248b7f234e14d4034810b0fba3bba373c733174601a2308cec90ede1b9c3b78b8f1d921dbc308840f0c8a19ec3728ba1845a1fce3b486b9088a3e82308cba11d921dbca44874f0fe5112622784490a8d096e9ea825b0b7618425e9c6490336183a5e5c48709c122363b7888c977b3edc5d2c6030c1d2e863e0908492c742143e387508dcf1ad45c746cb8dce3a1c365492388f229ec8dd87310869231602e844317811d5e39b876f081e3b24ac9876f081e034c3ab8bcd118a0ad462f82af143e258c8ab48c58eae1dbc20789230c0200040069213118a0052491ca7b01a63b243b787331dde317c87d8ba08eaf29ec069876f081e1d5c62f873312451d5e3b7840f0eae3b242f98ba4924722a441b8a7b01a63b2415a82b718be0abc50f8c510bde455c3548f99045a4e9c7a9475794f61d5c28b851d0a3e4a7c1a48aed001a28043988922974b1dbc2078ba18c0200344628a7b0e96138c28b851f1e2e0d245008c5101b12e3e76a87ad0ea12e0e11a80ac8b3b0a9c902809b21060d6205dc48709ba136405f80bb0b392dde214846a96d33edc37447518d0629ba178c75105e22d16207888d8d06391a3f9c7a91da90d263418a5485e31fcc3a8834905e2099c98384952b7234547318a01111a034494a8aed001a484c2ae8d15001a248e79a860700025514463837710fe248a446cd151f7a083444681f08fe71d4444c8267260e455c142840f1a2a1d441788349260e22648ab8285081e099c3008aed2b72280473191cd18a2003490986070aba1a0c52a84e70fe52bb63418a4494031a0c51947f38fe621ac4388c1315ee2c74491cf1729ad1fce24c837714aa3c5c06c8a7a8ea30d241788267260e2a044e1875113be4dd4142840f092a56e451d86010c6629347b38b1d11462bdc5b98e63149a29749ec84e719461fcc686872d00662a5a3a8c9c306920bc413393070ea23bbc13c840f2b72034468a8c51000229346a1929514010c5e18b831900091d463a882f106924c1c1338a81124637d23a8c26705e20d24106831b17d222b412e89430ea2518c68383eb0f4928065448a811ece2f9c71488a8924756e468a892286930bc4133930706922a044e18a27051609c413e840f1dde277c68a95b712472a2451d8f23001a29346a18a5d125e1196686892a86930bc4133930711321a0c50f8757051609c413e840f1dde455c68a95b714f628cc791800d148a23143a58d4309c6295478b8731196e405c43c42f1869222643c18289210a0d2444c8783051e103c983828312463bbc1338d1522ae19ec50083170632001468a8fbd041a0bc21a4c9231dde099c983867b138626941418289051e277c513840f041a34544208aed1f4a0c64178c2f10322349c63192d100a20d2423284ad095e4b9c21942f1841a0bc41008e7b1a392bb64918eef13862694147840f0506277c9838289144e099c68a8a01841a0b0c95d49239246270c13b89a49247226413b87838d0626723a8d30714221d3e35a89248d4f1ad431e90611a06067a2c0d42302be0022223c48109690cf6691825c865b37343c140d58f66281a056c0ad01aa192c19e89e316a22fca0aac2a119c103565d2822d141a281c996833d13c608b450681551402000406a80ad0ec248c42239173065a435c5018b83141218fcabb8b46888f08b450681551402000406a80ad17ba2f6c35f8a03089e2e0c7968a0887ef0a743a8433d97e6055450080ad067a192c4ff863f14120ddc1168a0d000203541fb8581142202e4223458182aa2804056864b13fe18fc5048377045a283400080d50f56284c0198447940a3cfc23b8c9687ef0cf4056864b13fe0554500850109ce263c7318a02867b2fcc59e815514020cf44c783f714064f2c1218c4f01aa272413694671ad90fde5f9833d131e090c0aa8a01015a3e0c4ff8b3d1392111c4d6845b07ee2822223c22d141a02b45bb8a0687ef04bc05685b702aa3a42186c74f088e0acc013422d845a2f54056422d82aa0c3428992cd01aa147c4c78a07140202b43228b4513fa2cf44e48c9b10ea2dfc5a8822c861b0c340568645067b2df45f9430d80da2844056864502aa28045038523168a27f459e89c90f5a284c01986b5140a11dc18683f70b6e451c9bd8e10861b19145cd422daaa2278a0aacbf30b02263c11689c9015a05540368a0d22ca2e744ff8deb135a007c141830d0b02263c11689c9015a05545ce89ad050602e4502863f16a23d1c50389e3189e280c9e58c8082ab28440aa9348857f18fc28c838f07fa10041d8846c82ab02b40aa85b70c7e16044c7822d1f822f5468a8f4713c6313c1338a032796281c124883d10fe39cc5028033057d05562c0898f015a28243538a0d0c8a47bc746874916a23d1c4ff8155135a099c4f18c4f06791a9e0568b9d141208b44e48581131e02b44d682830c5a45944ff801f22dd160678f8bf2845b02b4353822d0fae1604068422d845a0aa45f9422d931e1a9c4f180ad1a2a2504506822d0e96143c9e59559015a25044ff87f9135a007c35389e304ee1d2c2878a03140e345450692ed006628147398881101e1f0c06e80db142205b404282f502920902353c92325de02b414b89411e46263c4918d15041a08ec9bb86a709c645fc4ff8a0d140e))) (q (q (ReplayFast.packedGroup 6 0x1d842d14ce194461aac510454b997a1aa419887610a96168e19380ac85ff1d8405c82fe8a97192c31f864d199e32f4354833116220c1c3b080ef1c1602e4309849501ce152c00585a319b322ec5338a7314b2276c66ac9f52b8239ca005ca37145e28cc516800b13ce273423c8cd88a971d8405c848d19c2152a2d1c3310d5232f43b080ef1c16039c325863f0c9a333c05c8cd50b461234670c0d1280625ba2d1ccd50c2632f419886a90ec203bc7058ccf0c7e039c05280b9092a336c6708a630b4627b44e9867d12de1cd40b88f1f1f29338624a8613197a02e41988ccf0c9a18fc0528cdb19aa338493289ab13e221dc3e789e91e3e2792670c613197a0cc4667863f014a125405c8cdb19c22454671c7cf143d33863098cbd0662333c326863f014a125405c8cdb19aa1cd423c867d19c205c44d44ce18cfa1cd423c887702e2273c78f955299b7298453789ef13aa11e433e8cd98e6a05c266accbd06621aa4588876101de382c2c18ccf0c9a18fc07380a50172152c5c7853d14c2266c4f7889b08f213d46ae4b8f8d522c4418380b9171e298c4ce89f1238a57ca5c7c6a916220c1c05c8495171e26a44db898913561fae38e84790fd52e3e3548b11060e12543ea80ad124a168c5c7871d0f9e26446e189e499a3274c4c589c71ce6361c55d486d95e63c3c668454b80ba1d84246804f10da25bc77487890f0e152c1548cd0814b029448a8a1899a3075412c4ccf8d520cc465e8c9116211b4635595568663333c5488b670c7e0b1433e864b147a19344e28cbd017229b43098f9f10ee293c19886d1134d0cc628e8fbd06611b4654889c501a6007c3e78a29053a0a344f09005050622943ef86d103610a36106828d19020c6473d4ccf95222d9c31f82c50cfa192c51e864d138a32f405c8a6d0c2612547cf8877149e1c444688c7102e2332e82b8cbf891a02b2388ca3d08ba271423d850f0e22278480287cf114628a45a18e63134e2bd400f85071f991c462878bcf0e2132ee78f89a514ee270c540889f10f640144ef8bcf0a1e297465d8e7313f132f63549357193a4c1265dc2a906362fa43d281671583453c5604cb38ed24c7a657c6a9193932869ab8c9d924a02b21f5cfbd053a0c6c28987a10f4a1c0c95d825f00ba0faa64cc7c30a81325e54486ab151d324619280ac89bf137c8ae412f8c7e04ba646c63f1e4d32163278c88967f00e43128b3e99030bd40a4823898df1d940564c6b8a1e18fc32b8e80975b313c0c68bad096e08ec1c48b8a989f08f4627824098531c343878713144e287c61489ca98cb16142c48d5888db0e3c32b851908020ff4221846c98bf1dac9bf823498bb026425a45c79a12171a62cc1431e1e31742f38c591975317662e8c5e98c71aa45614c5f944a4fa45134c5d8e0a313c11e8c5d219627f262ecf0f008610b45d687450bd1316617389fc989f1c1c9e68b8a9853313c17dcaf305f630a2627c481189e2e7c05082fd0972177c1c48b6c989f253c4fe4c298aea2bcc5cf818d185208fc3838b8b0712179a614caf3031a15d45cf84b1185131263b285a698530f2c2f3406f80861a640374c23973e1e3260bc76927e9301e5c78be713b90c9e3cf87a1064e07c25f9c7c913b52f9e4e587cd13a92e8e5c789dd0f82272a5c7c9cb07de01b44ef87c713a92bfe57f8ea2968b272c3dc89da872b4604a8a8395096d2bb6a5b84da940302bc8078d6692c7002468449238f8a299a48ac8530159243e0f493e691334e9405648118ed202b2401c9a50fd709b471247dd8b6e18fc35a8ba71e5a06d49b58c608fab54cc4c58277138d1e0e390805d00b242ac6c4877586c23cf23b9c3490aba3e123abc6870eae2d447de8e8d0a1e1dd43b992e115051dce3ab868716a23a347de850f0ee61dd6322829d05860c6c89c87750e064aea3bad14b122a114c1f547738d0e2d4432291ef1f7a143c3b98a8b147a297c5e8861307423af23b9c613281a1eb453846878eae0d244f88687131a1dcc5ce8d1522ca26ac13389e7003e18cc6f98cb48ee71dcc74689aa8ee727cc4f791ef13ce1dcc43c95e7006627b48dd822d13d51dce4f98715179256623b8c6bb0bb317643d147579e46180415a86879a422792341c7ad13dd1846155890e8b6342fc082422d845a16be63387691c72200a29dc50f05460a5c74043498166258a178c50f179d092e386853a83e3167c85640b38ede02cc5a2412788ee3292059c1f10c223b243b787510f5a3b5474680b3053a2d4418d8fbd058602b410987d481671d443b78ec9024e1eb476a91ef140200cc90987730c2202cc3b4817306921a0c49141f19e3e049e30881270d061d5a093c783024e455c76487dd0cbe226432e8a0115da1dc43ba86110ede1d443d68ed5179e148c0b9870303e2092c43a41f1824e455c5768ec90fba197450085010cbe1dbc308800d242611dc3ba8773093a02140f8424b901e19745e7852302e61c0400f85010cbe0bc4309886b10e2212442e824b0b0616bc2d883db01ba0e7405584e084970034909901b02162b341164173a8da38e47fe824a824f3b243ee865d1402197c44c801f15da14043b782f10c22003490984770ee21dd43b98687011649e41128b010ea225c443588750b6205cc424880f20361fac06d8811024d1f76576876f0c22003490984770eee) (ReplayFast.packedGroup 6 0x123c53c820916062a441988a830cfa184c32686631516379c51e8acf1269126e2478a7904122c0c5368a83152219f44e28877147a192c5458891138a2a0c53c8e9b11462dcc64d89a707bb0b749e143318c2629e424780011522125431f86590cae2a2c982800d138a28f458182091bce117427c833113c24be49e18e63053a269c00f82831936022c4388875160221744078b7f02da0f7406d8d650292456c1ba80ab0d3608742f34331997e4c12193c5010b6503ae79e8721014b01749b5408181d6152c06383310d5202940408a5f14a60c9c52e8e0b0ec21d1c3688f6d0b0603bc28c89eb132e039c51f805d186a067c5ce8d4b1e210c9e04080eb14a61f0c193447386520452162cb390542044463940818d520b140408f9f193a28721ccc84b06f5020619387c301010b1604087c5064d06ee1ce84ca82971da402e805901ce126a040c54b018e0cc4354814b010206ec5a886d126ad06ee063814b08e602020d4c7df0351052e01980b9152d020605280eb018e0cc40408b411f29020635483310a9603ac05286c901020b1470587610e8e2c4428c81690e92039c02e844f186a044c222819f173a06ec4b783fb0296417c1cc42c5810202940758327018e125463883d3058a271433e862d02e22242040c0a50a96031c19886a90b6e3cb41d883ad0fd60f4c448821b14263cf43b28d09071a1c2c04091d9059d23b67ee887916c6328a3f5ce0b123a2c42364c6a90a9603ac052849513f224bc39a86c91e5a0e7439d80011d2e237a39dc5190dbf120492546c9864e03ac49783310a96029424a916514ee293468686c913be2cf46b446c993f21cd410d8cc72a9e55a44d240a581d6152c19383310d52029436486df26ae00cc24a8e0b0ec22c4418381690e92039c133805d089e25bc3078f2d091a067c36a87110e760b5423c91108e771c443f5885919a21c74531873b1339216652a871d13a11fae38891110fd61cec16a47eb932226344c587351ec51ceeaa9873b110239cc814473b907e33cc814471194a627bc5308a6f13aa1fac4cd46df8d92152c19886a90da202949ab46d19c162c4419581690e920014129844f0c1d1b2605293c28d5b0a8c5c440a5866203ac05285a5abe21d22052c54b173a0cc42a58c0901d60c9c06386a9014a3cb41ce85a504ce0a746578a3d1f3e269c4e28a5f13f631c422e85070c72007c05782491a720f6a2d2c3310a9630248a380a5818e0cc40528caf167a2782211ca5f13f631c4a8142ff8e0e16ec04c8bb6814b0cc45a8821b18a603ac19380c7092a108c17f80b9014a31c446886c8814b03ac1938b8f0149108e7cf8a530066336a17fc327018e1f0c3548c9d152d03ae1988f470a9603ac2d282b51f060bfc15980c70d52327421145a586621d222afcd0918bd0bfe35483310a9603ac2db860b0e922cf47a3937a81d70cc43a493570abe099c2a58327018e0cc435480eb05fe0a5c156857b1452269c7cf8a3d0b4a31dc1628711084515ee3a387611c162c440778bdd099e2e9217fc3310a9602e4354857b0e8e1d847058b1104a2143c4858bdd123a0bfc2ea8cac8af71aa419880c70a96157c07580b904ce0c9c4f08a29134e3e7c2d286ad058903ae6da8bd90af603aa356c67d147a1cec2838f47149e2c0c2d9c08b1e55169603d8fcf1e5a271451e839d0a0e18e400f845d07b62d24608455f8662145c3a3454d982e02b22a5c3270d560c9c19887490a960ad4aab454b818e0c9c5b3854b0662325c35487490a82555c4cf803314ca099c58883071c1624945a8831d13e607c452b91c51dc5152e64c8327818e2a443548327194114fe59e9362898b222441e44378a1e0f2c25b85d7047d0c9e65f8b11060e00cc4ed832719223352193c761064e2832063c3310f1e1ab445d80c7086e2a3c05c855f0a9a27d42d2853f14b202bc2c68479098a220441f8f9f0f763df459e905719e62834183836e8a7f1ab421b8a8f0f1e3e7c2d9853f1236332a29fc5b30a7e0cc4354854b01d62f622a5c78f0d5a10dc54783310a7e02e42af85b31cc211dc35486df141a12343b28d0920ae121c2d6854a8b670cc47a345a586621aba2bdc02711d915363c784738662153221bc78f25610cc6198878f08e610dc2d28f7d1e3e15ec60288ba8af70cc435683310a7e11cc21b8cbd0b4a3df478f80b90abe192c2bd878f0c7e0b143268613092a031c4df801f1f3e161c28386d10a1e11ec7de8bcf15ea415c1ce871d02e21fec3398dcd110e14c442c85b307b51b461988cbd0b4a3df436880ad12670c3c1b746d186621e3c65e80b90b4a3df4506848d06de415c1838cd48b4b0cc43c7833b278511ce1988cbd0172157c23b8e6108f211cc29f864b0af61e3c31f82c50c9a184c35688bb137e296400f850f0da224cc82b455f8d5a299a21bc43706621e3c35680c6886f0cc473080010f1e14fc31f82c50c96193465e80b90c26125435689791176299c4df8a371b9a40f4280801f06ee216434285a52a8a10dc2af8ffe8da332fc65e454b803a56d2198c54b199e2a143688cbd122a0cc2670c7610172006c15692d9280600f459588eb10d9333e1988cbd0a96333c48a8ce0999f0cc43548cbd0ec203bc7058ce901ce152c6678b11060e02e419d9379091a388c3558cd59176299c5398cd514b133a665e86a90662)) (q (ReplayFast.packedGroup 6 0x1f0c5294abb8e622882551c35b040e42e402e805921cd2a461598e949453286c7e089ec930f1f0c4b6491b8c9243f2485c4871f1523461c08c1d096d2246689824890c705144e28285152912ae25884ab1759153e6a3876b15463d6c2a7484b82360b3a104c4810a1a499c7f584b71d52009c04c8045075608223f5c5b901211c9e3c6904901422e7a37dcbb30f19132e04984b6892f1d8c2b5878a88af4bac38c92b28873075c09f804487b7047c385404fa552031c59e864b001a013c1ed42dd841e02b2027c2a905ea0b7424d84390e06013c0fa443985ea320411c8e7b00b24892211d177046a4bfa1edc14520021eb43db8a8e818f031c98243d393862a3c11389f8818f16cc0568b83197e195c0a28e8306de0b9459a849516a205d434d8b9f060e154c09e80c70c0e3c04638879522b623c415a886f10f653e471887b70363230452141758cae2e32087d0f3021d051612b814502ea06c44f084970b6506c60368175028a29e40d88a2917863f04adc857f0a3227ec4d38a5f149e10e46638b831e0106c60369053152d05d60a281750a322f0c12b4175836227140ba89e1028a29e4527800d160616cc2118a97260a56e44d382831f1d06c61e981451f0605140d889c502ea27840a28a79134e0a0c12b806d23de2a5c5278f951f1d05d60a281750c962cf41ed4455841a54745c543db945229e43e38a13091a2a5a0bac17507a5082621483f882eb05140ba857f04ad05d60a28175036356e412b417585522a0c54589c50c3605144d3817513f609dc0d8851921a6095a0d8ca5f015e29e42788bd1151600047ca800d20da3c0426086fb1b9905d61548145041a05d45d493290a322f3a0bac2a906322b0410682a921b905164e284550fd605144f083d302ea31b40d89541028a27844e28a3d08aa1fac1e9817518da269c0d88a8b099629e4104824314be36b4548806d0eae2a5a104ca83147a297c000859b0e4e442443c41b18552345412b4175934e28f40ba8a8b1096132a0bac3e104ad05164e28a3d0fd6269c00f8a7908aa297c276821b050605140008a4f1f2a513404581b1145205d45808209017210e20d8cf95149e297c51e8a7922aa2a5c20d886b182646143934145938a1fac4d38283147a007c53c845514be13b412b806d152e1c640a28a8318da32d444d88a3114a2b4c40687df16fe06c40f690590eae02bc55d80dd043e0c1c69e414584ae01b44e287eb134e0a0c10d8a3d003e29e422a8a5f09da194422b83db0d3e41647e0874713f6218c67280af107a2a2c406887f0b6e037406d8e731e7a05b40428a6d09560514056445784ae01b440e8ad311210f6e12b8651138a1fac4d3821b147a29e422a8a5f09da2344458886107b62a2c64f8f59031e0744a7e43db84ae194400f8a5f0c4e0e8456184cb07b61aa47e0845714521ba40f688b291a3095c036883f1123218c7e0905890c727143f589a70506115452f89fb18e233b23f5c7eb04ae01b478f90588fd7115453c8a3d14be13b44e28f9504ae01b482c87eb230a2a2c00686271e0203623f5c06d152e297c51e8a79130e21ac6098fc90e4f2a2c0068dee8d871b0c8dd46c9813e2eb22a5c7270a95115622a84230a97398c82c44558846152c36487eb13f6269c4e28277015a08d422a46c98fd60f4c2a58a4f138a27843648b0322ee095c1548a3d189a34545418c6d25f621423f5c54b07a61fac2cd884b9f82095a3f5c3d30a9610e454b8a4f14f228f44d38507138a4ac47e08a8318da33e452789e10d922c0c6bd46c9801a4a1412b43d387a6095a2a5c54b181616ce1e993c28a9711ec287854b0b661b2425b8ea91d020f2c12b86512b5916ce28785b28d93152c1c883890a1e095c9f887468a9711ec287854b0d9247e426e86db82ce460416646c98a9629e436490970ae62a5c3e18a9120b21b462878bd505e23a02364c50f085a38dc5fe85b397aa095a2a5c54b072b11ec28791f909ba059c1ca454b84ae0e744e28c6d150627ec23d850f0a9627845ea8a8b1d8a0dae1b588a88a9701b417890588997335c4fd442380da095a190c2c906460c8400243dd808610c4af143d380da41621b2c36514e10cd6431943886630ab474a425786624c1453c8a4f1522020405c83351516108c12b89c507a6404c51e8a5f11a23c0430f84ca84af2a2c05c8a7915220204310825714be234478083dd147a132e1d084ed1a7d118632b838f172a03dc8dc4423949e0cd45458081152202e44d38461138a132c65f84232785132e0408a910172269c2308027138a29b453c8d4508f228f44488519092a086c2368a830e3a4be47de93c288c30f4c8098a3d14be23447808dc08847269c4f082831516293c52f8c551e8e11ec7de89fb2af622a4458836b107e2a0c6c0853918d602ac7d74335817229b453c8a4f1522020421186130c9a192c31f89c5147a2a0c22e867d066a3c7c4d3801f08c222fc36981ed09362784141916e89370aa417a835706be056c1a7818088c3293c78f89a7138a29e4548889f10f640144f082a9179e0a3462a8e7313f5108e9e180b916a230245ce8f470e8e269c4e28a5f11a23c0427195b3110220fc2114331891e0cc436d93c316a2126c59e874913c20ad4230449b960600045458b9b092a4be2198c33101724aaa198c331152229e43e18a970936) (q (ReplayFast.packedGroup 6 0x37e0238049005a00bc0338f450cca186c611895912ba037c178896d12c200344b4834910ed037e4b294590e623062033c0df12fa1634033895918da25e206fc06712b2037c3e5897881bf0b644a6806712b2037c650819281bf019c4ac80df03271f044c040df85b2069406f81930c7a1c1c79e85df0e062c8a0c9c2d9129a0124017802d008e06940c9406785b22534024802f005a011c0d2806712fa06fc4bc827d032719943d4898103262bba13ec1bf12f2019c4be827d0d1e31c213ec1bf12f218f416c806712fa037c3818707034a3d640c78043180a309c4c041bf995a019e16c894d0516037c38187090e0e106c4a2830d0b1a25e40408a010c7e019c4b2877f04fa3e1a033c63f00ca01840318067168e0a345a884e30da6254445f80af037d0c362c68613034a106c01382d901be1c0c38389790c7218b44ae8971061a11b40638c9516a23ea41ce894a88370ad48f5895d1a2a25e4040863905b22534145806500c2280413e81ae85b3037c1078954851b19ec33e867f12e2260431f8b568517037c145894d041a2544146827712890a3606f828b129a08344a8827112b206ac4be82671a2a25e424a8049005e00b402381a5127e2574068800112c218e48a38e630cca259433e83770e6a506a145c0df035625f41338049005e00b40238749228e34543328979010219f464c41ab850a09e44a6820d12a1037e06f897d09d206ac2bd81a503260a2c4c0802f008e012401681ab0cca037c4be8631186a25641468f87104623642848c96851b30d44ac892705ea099c1478c3d128a027c04d81f512da1d843d98984851700bc0238049005a06ac33280df12fa18c40328061182e32d206fc02f008e012401681ab0cca0184031828b051a18b4319897912ba25b420d880717aa3db48b284e3128a258406f808b05b1106e5b1806d130215fc7b6916512ca25144b0847508360b6648c894c851b01940338f87103e20845e488bf196a26040368979010219f4369428b809200bc0168047035619940d2806500ce099c14586130c8a192c4bc808112ba19f464c86d3129a22fc44f8821196a2c744c089610c022514459827712b20a344a8428b84ce1d220d5c06500c20b644ae828b12fa18344bc80810c7206ac13ec63f0b6e0194033882510422d0c45f86d30cf62d1c2f084e304f91836145897d0b1b01b463989808517243c4bc828b05b2257431d8f87104623643de89850b6e16343a1850512d91636000870d13021204861428b8c7a15ec2db828504f20a2c147894d12a225644a2818d115a42ec7db8c870d221b9216cc2d90c1a16342db8ee70d6a26143de897c995f40dc0c747bd8f6625b22c6c06d1e5a25b42c689808c1b19042db81a512f213a44be8f2d0c1a079c0cf8b5118ed0b660d2839d07660b644bc87bd192a32b6487897c992b25844bc89650c82018c03380c70f1e4ec44b685550b0a13942da889310f63f7439a895116a21f3c4ac47bd8f7a1cec4be4be189023f623dec2d909d3243c4bc42d9875a19042bd85b7034a13a44be806d07c225b44c0873b0b1a3cf42ef82d92136063a2c6c6b5192913a62db84e91a2231c2274c3ad0b6e15ec21083b312ca0e7432081a50002258460289810d1e178416c84e929ee55e402244e98d1e17841ba84e9007246349f18b5d12d226142c688ed0aa61e323d4c2850c621ed45f08f868af715ec4be87bd0f5226023dec7bd129a15ec4be8ca1921e25e4577c713050a0124017802d008e3f5433286311f0e207c5e485c50cf625543b2878712da0b943e6895894030124023802f005a19947c38be12009243e3e4896c8af731cc4c0806d12f215ec33d867d12e216dc7fa457b98e62604036808112f21ef44a68c9912da31cc4c0806d12f202e44b487cf0f6e25644c28ffb0ec228044b290d70af607c45ee8487063e243c57784e0940311e42c28a0099330124017802d008e019403386130c7e1b4c64c86649403018403187490e8e2d4413382b509c6254450089449933410c8024c73984631cc4ac4c958f5a2612639c98712f225b43d68c731309308e3e3896c8f7b1ef44be891912f2261c4c08c2318ef2564636c7cf12d9308e17a93f6923301b43228b3d130225b43e389588f7b31c43de808518da01840318c77186a256417a8239054e251406f8807101a2d8c46d8c9712e216dc48c8969184600044b0874308ee184c64a4c2381420bec6114c978e1e18c43a14c7784ce0a2c11c82f512b11ef661a89590f5243544c047a9986a25643d487bd130a25e4639c74f12a931c6602898098db30d44ac85098a1225b262ac959186b1f344b64c058f7e25b2284c4fb0a0a1424277896112ba30144a2427d86ea408a0d3c06500c2069c0d5827d050a0a0c319895912fa2514adc895c982f22943ef81aa98171edc0a24c05911625925fec96d09f2141c2768961128a4e5c4b24bd9870212da5e8c20d222d164e53c84fb149d07be15b809f20e244742c984b703de4e5212bc659079905160a282570b65202615982030cbe1b7440481ce976702bc13687e084af3a3412b4ba584de27ba5c7c6ff0f452e3632a90fc9713195410185e91d0e1bbc1c8838f08d52d9e14d831b188a452c3d287030d764c325a4ca690f7e2982581c09709712b3e53087c314cd2b0e1c894fc923b3b2c48e4ac194b2) (ReplayFast.packedGroup 6 0x1fb44c547fd815e363c70747ed8c4e1fb23faca7d00da2a023f8c7e11385109e40d83a11baa0e8421389888fdb0e8427a8fe48fc329746808a3a8fb711e40b8428b85164c722f7cd9d0bdd02f64e187ad137100b601680bc82a700b40a942db805a0b6a3d4c02d12111ac60168abc8ccf00b43fa460d805a1fc2018c02d006111a60578e3c883f28746328a1887f3051403689f50f6e27ba1d4c7ad02890e3634f8df685830b047a189ba86ff32d45408a4d1ece172213dc6eb170a081213ccd2b05a2058c9c2423993de27943e787c713ea01b44fc414994e233ac543410385d6413c0fa40f18e921d2c289866881c7288450f9465135d038623b80b0813700cca01409184f6024416f92508123026c15380f10482183415380f1048211a4081809b0a2a038426e80e301220dfc1fc841f075208e2078c4690206010c13d809b0a2a005c1538191071a09e41d585b906e6108420f83f901e223f498f950a81e303c40a44279971609e2234c487013507ce71c87a88207026c243827b0e6e026c6fa82a7020607c418e846902fe01140f9835688d307c418e82a706b1040e28a8d8b15562bb2070c24101c21372048c091296e040a20ac515076624c4a5b84dc84f709ec019880684f70bd404d85151116005c153827b0cce1054410870311fa42ec34a84690f1a10b43588c7f170a209c0b48dd68d6314540be80f101c20fe435883af0b51199e00b809b111609ec10a460d87560242302c0ab0fc1115617a8c8122b61f6c381800e84f70bd415384548137005c15387fd006609ec04d82f508ab1d8441081f50f0e05fc3ed415180660a9c16f820f159a0c540a88e7502fa002413cc0910475028e16f820f062a376204dc7fd013609e4051889e82a30b7c30240a396c609ec0198017054e0f1c39b8d0d251e207c3f6860d1c8e18c40a885670c8e11545988737153a199c3df80a282a300b43f68e470c62236457e803902a217c2306c0170fda1cdc9478d0d054e194c30685670c4a22cc44886669167343439b8a9d0f7e028c448d251010a0b7c858481f8e6e4a3c54e8001002e224440f489f813609ec00080170e6e235440f8a9d251e22463a186530c1a159c31287ed8fda270a412c7370e86329c4df8c9714f9207e0008737153a391c3a18c9723921fb63df89b884f7146c04f827b0fda48123fec7fd103e201e49382148ffb1cdc10a87fd100e20946fa80171a3e2082412c017103e1ecc41088238eca281a410cbed232607d240fc7371be9201e39b920a8ffb0a9c39b851b013e1ef491c47ed87162d6a333ca5d0cce293213cc2792a1d09ee3de8f8c84f3005c17a89ef0f921ecc4fa8c7913f5026e13d827913de1ff404d89ed0066201a04dc27b04f227bc934852b0fda3e3413d827913de0a9ca8787b3187a10544fd809b024a0112403c7b313f51ff600b82df27591fb600b820f27591f6e1af81d522b51ef65c58709013e2f6213dc01704f51ea662280048eff53f43c6820115e519961d9864f05322cec6db87da8c1b16dc22a842121ca42ea2cfc761014d02ee32783b30a2a02ea179c29b16ce0c6c0f88f390e06572a0e3c59f1fcd06ae0c582a5040619540e781c705e649eca2581ab2a4a00a407887fc85e70a9432a818b0406073c90282f30d222b442f485b924ea0e3404880288b1b16e46bc457b879612da284cfb903122bca265c5b909950786323919118ea1bfc0f08b9889d3487c6fa8b2b122200ba20dc20d033648fc14992291a462cdc11d430d99622fd216cc66121f90a3e533806d14d10a36ace84430dd90a2e7d88a5c84fb1614105c4f11ccd064e3b493a50f461e7c9b180df86521aec70140498fda00b6024897d005a260403689790326037c4c24193809225f4016898100da25e4636819312b100b6024897d005a2524611898712b23a344bc404989d231544aa8049062a00cc13e896d0f7e082c4c0906505ca1e1c21889130af109f63b4804884171f343d987bf12b226146a48980837f0bec25c839107123afc5b641af89023ed2033c20300cd06ae32d818b04721c1c6178b8a80cf0ac489340658d1e34da031c62f0e85018617a8761178e2e02024c7bd1309011e088820a806f084c8e8402f841a0bd4967402d806e25f43de803712fa31544c2806312f206bc4c08761006e25f4016826703560a14147894d128a237417a92090f0d00b60d7898100c625e44c28d4912c225b401b897d09f600040238049005a00bc0338f450c4a01940308b550e8506be01b8c0512f9069e1068b0a80c732b401bc037130201b44bc8c77034e018c4c241a7806e26040c9c85312a9037e3db896c80c725b401b898100da1edc4bc4037806e261c4bc4037984625640238049005a00bc0338f4500c6037c4a68193037e257431381a7204625d41ba8e630da225144b0800d011625a462b80370449069e0238049005a00bc0338f451846256406f894d032606fc4ae862710c21f7c0d789511f82069c33241af80ca018413581ae837f019c03080630cba56e42bf8b51128a54cc4b2929512a202bc448419389c62f0c0238049005a00bc0338f4509c63ef44a88733129a09ac032806112ba189c0d7881d16422b4c12480ab032625942438ab509b9064e276896c81bf308c4ac876f034a064c4ae802b17fa308c4ac8193189a037a0c9c65d1679)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a7438c8ba28b3b0ef438c861300022b7c271850f0a3a167437a86f1167a2d444d489d513a2262c4e387d5098e364a2cec00115be14641de871926c61c3c3e389d513720f842ce470f942a272c4d7862707c228822cec59d14611c36516862714ad02962db80010bc20e24798803b014a067a31acb13000116763138a70871b0f2c2eb907701590afe000895d096e3aa41e5838c81ef0afc76f80270c6a03dc25d43bd8c260564549874702b22a4c1de8a890b3a000428c850f0a3a28ec0148a7714ba47d44d286270c3e270c5478e8d0dc2277c87d89f920b200cc13e8a6a8dc30ed4a9c459d80024dd454086150c32186c9b88a3b1386146488f43bd82b22a4c00083bd26ea2a0456f8519147618cc31589c30dba4dc21dec1591526184c1de815915262d1c00085190a1e23ec7469059094b16dc68a86b50fba44b422186e0877b16742db86130002270c5a385190a1e28ec19b86391e7a2a3c1c484af094a0ef48c585b727f2047c7e08b190d3e2eea1dec0010a32143c1de805d033e3f043bc4693807e1a4c0e88ad08c6b16dc8d08bf08b3b184c00083e1151e10344e18639147610ce28c8964881b062c85e82ad1bf212bc627415980021cdc386870f08664c4454089491476056431d86350c46270c5478a890316327c7ac840d0d3d15a63788248879b28ec53b85050a562974497936717ae1ad41ce912c876b1954149c293079905ae69d92d082b31c34387843315021cdc9888001251e37d49f7816b041a0a440d38ef50d3e0ed404f83cb058605646fb863d03410ed6106800105223bd434f81a727ae2f442ce9205090212e464f84291b0606820b5c73708661cfc3868949147629dc282870f150215a4295840312f24fbc6fa928f14764c4400086f5090205ac52e892f076a167425c857d193e25d606c8a888b3b25f400043b594ba27e49f78df5251e28ec98880010dea010401f93c7138600ac1da838917164e3c85d85df134a1a9c3f68a88876b00fc0208001097212dc09e852721760a9c2ce8b8b1e4a03fa0b5c001090227e451d897500824f1c4e18981097212dc8dc8137027a269400f8985184a0ed426984cf29ea31140b58f4a930b4f1c4e18001090227e43788b8b178a020a4c0c04100020e245c5938f1dea177c2ee85d729fa251c0fd834d021e071c0024975800225d44bec391071248140228b8b164925d634f8001090212e48dc857d134a327c2148a890356360c4e1861d003e25d461284e121e64ff400249798e1a10cc4fc87371bea4a3c39f894914761c3c54093110806000404f80a10796269434f8c0d0d4e270c544801f013230944bac39d17fd1036050840c92e31734583496d9e1e12e2237c46f01312596000838f12ba12dc1e5916c92932524386870f08662a04000838f0e6e4c442b4852b12ca257425c84311bea4fbc2be8137159a28424b2d3110002028434f928e92931c343878433150200041c78737262215a4295894912ba253405083cb29fe01124aec481000125364a48001071e4c4425c84b70a1a146c9478df527de15f493f9205026e1bfc38385b90476020c1488edd20d2033a4a4c00126221bec7e2838f0086252437f87050b720f2c10484b9096e10a428d928f1bea4fbc013865307f63b646414949800249fc94748218e0e0f2c11f46fb8316196c7dc4433929200044a68432837f000417d8b9f05fa06fa219c4330e262752237c3ab184910ce389894912ca00042198b9f0aea05344e44433929225943898433249e1e1a219c7130df6100c4a4896513a200048f0843307222572219c713104200040208573205610cc3c284b909661bfc28885e1203201bc32a846f1db6110c2704965800225364a6800105f625924b4cc2b1f6e42240024965837e1e324b0c7b313c12576389882092b31d8400089559a6e1e1c4a8c57315c91bee4a480010f9a30a437d871317e61c4c000924f169d1bee25e873700020bec24082f5037e1e2c37d8703071e0e247c6852718b9253675f83910d321bea0dfcb9f0002120405081be929325244a6494f943e1f34537494d8e1e29bc3e48a7c92971c3c3e48a6e92931c3c00082bd0f322a0c38789458f6629ba3b3c8830a6a042c97a4723890212e22b4c5690e461d9c000856b19f520868ec89c88fdf0004a1783910df7000424082fb09720f2c37d47678ad21c4c4e9872300021c3c53182fb129e2812391c7230ad106fe0df85df09711c8e00087670e4652c415e476780021c3c3b3871313a6299c53182fb0f621a648d9943e8ecf525480a45698e1a29ac2a7c73707c5103683b8a108237046c2a741bfa3ba02840df417789022c7a09fc6910bd104663b58119027e083c168816925ea4caa09fc7ef023211f43b585690ad602e40bb8c8f0a9e10343b3813f23b21a5c3c5456980664164189c3130fde046423e876b0ad24ed40bb45698ed60c4c08c856926451fbe684811900b611f43f781691c6904fe23e876b237a05dc25c90af081a476409f91db06091cae395882104bd24fe18d87a4821f1c0c380810e924f29d452d92a50b0a00cc53449199e0a2704a8389f69227236457e8ec2921f23a4530490991f221e245fc4791ba122ce3d68a6a913f14e406348918f6e2982445c9d108f2274a413c57315e62b9434d878690430c1c2f7481f966a02b2403c9d1139a) (ReplayFast.packedGroup 6 0x1b220b2c74b197e059212bd2710e1508be4cd89910f9e22ea0b2c2a901ee19149ab40f782ca1d1c0b2822f01ee24dc4a480010a3a143c28c84e305520a5c156825720b200cc57349498e92059249bc0f702ca16dc4ae931f015924c6000870b171608ac5564433886600023f7ca770e3227523eeca6b0e32274a0dac05d00b242aa07bc22f26ea16dc0b2800101ee1f743f78481125a17940da91468fdf08bc9ba80010b6e3cf4240892c8fbb02b40b2474d8e32272207bc16501ee02b231ac9c30e3226a207bc22f26ea05942db840301ee18d47468ba720b118d647d937481ef16dc000874d0c6a0cdc1c7851901ee24f231ac5b7000211ec287863527e91d362db8e1100021cec7db83370c6a0ccc08a44df951e1c644ed422f82ca000411784df0e9a187c31687dd1e8e21643a482670fdd217e4ed871d0fe921364dd871d1351212e000862d1e8e21643a482670c3e1fbe03685ab09891f7600085ff02c91e2e4e9871d14c51d3665f81648423084452c469980ba46d226fc95d045e059400086991a96137a34cc165045e2d4403683ef0e3a2d443b787f519c618b6537871d13a9187e4f8871d138d131637884c50e3a274c6af898a898b2674aed84c48ba7000423d847d0de2264450d8d5f14311316531935113e108be0008481000208bc0b2892d015908be2db80010bc2311c2f2869915e6120425c84390f1105960008481000205949888159282616dc2628c4715e617845cf840309723aa4117809d1ab618d429344c5800212040ac8165282600044968a0e845f00042f08c4703932e7c5798b0282cb0004316861f0e0e16ec04c87790ba6056430f80010b760264383862d029a014c0b281870ae6467c4bf41878002026475f874d047d0596000862d0c3e16ec04c841b1d7e467c8f640cf8b761c1c14a90bf240e0bfa029c159000216ec04c8707029a1bd437989f700a6249c50782eb20fe07249ae82670322244472182cf10961e2c183810b0aa629a429a84c5045d014e0ac80010b760264383870500a6020c0678165022a283a029c159000216ec04c8a0f05d6014c0e4885f0576061c5798045233e1e2a2e9c61f000216ec04c87050c5a05643ee84b9096a14342e9897e8fbb00042dd80990e0e46b45794779829a435461e82a50e9b46b40c8473f82b236f2316d2c50b6e187e0ac8dbd161a00021a8c00105272d3c3db8a8c837f00047d18af2829b000417d81bf0fdd02963dd8a248023004414980a5173e00042ba81590c5a053450742938c5a0044052861302b200041a882930dfe2dac3c2857315e6075c0e98fb929f90a4e3168159014a184c00885e105262c8a1a8c613151a187c2f08b230ec20d4230fc61300021bfc2db87850f0e2a1c579861f03ae3ee451c462d800202940088c490159167e2d380ac88c311842364011814a184c0ac80010022504c036859f1682314a2cfc59f0ede1fd43168a330c3e29ec5ce95648c5b39b4000459f8002184c036871d13b618ac5a089cc802302940ac8001197e004454a8799151a2a84653859f0239177e04f82ab0a360094a4e91b7020900460ac80a5197e00441faca25077b0564a454011814a32fc0ac8011194e2a340008293169d01c65a9878d15e6080412c4011800232fc00882a5002e0bd465f800100e22a845a78b8118621c0c0ad8e7a80e30bd403880a70f1a1c0c2b9805680230bd453f85f714722d3c31986190e0627045438057002215cc3c642938eca283a09fc13f0c5a31f209fc9bf0c362a12052c613077a029496293751a964dd4962813f04af1c541548a1f0f8e29ba09fc61300021d3428c8c511a2a314a052c3bd0c26000412b9315014a0a4c1de8257262a02943098159080600044e0813f147218e43138a8d150e12040008c9f0b6e439402280a1041a1cfc1c483f5163225a47db912d22d61b921fac0010712327c2db90e5008a028410685df07ea4f3c25a8527163225a239fc001193e16dc87280450142083415f85e109723c3c426852712d22c6431ac3b9184904fe12b83bd262a184c000813f01420f2c5f884d38d3e461a09fc25700020ef498a8613071e2574052820d097204fc0c691bd081b253498a8f0f17a24faa09fc001071e257425c8fb91e1e08fa087c09f0556062c62740a5800202940ac8257077a4c5450790a927d5031604f859c814b056412b89f7077a4c543098001134604fc4e0840d147218e43138a8d150e327c2db90e5008a02840528c61189e0e246d882ba814b4c540008c9f0b6e439402280a1090203141c485df1716029425a85b70a4e30ac2d6803b08d6043c7868fb719cd029600080c507122e2c2ef8481193e16dc8728045014212ac09b82bb0106029461590f3007611ac7868fb703f61ba2062c0010902327c2db90e5008a028415f84b9026e149c06289310076134c041440d84ee056430980010dea1bc44b2850d09c6296c4938d92827f0ef412b93150c2600040c5813f071e1bec2f28707079605dc7d1919f237a4f3c2be413f877a095c98a818b000204fc6fc83910712095c1de8159262a18d4507413f82b2095c51c83bd262a062c3098001150e187c546813f08191c3e0ac8001151a04fc98a840d881a167683b8a0e881b000405083cb15a104fe1c8813e84af00042ce89670e1e1034156890d04ae24da387c3bd0b3a)) (q (ReplayFast.packedGroup 6 0x28945a78a8d021e1edc54a410f82b200f44ac8dbd037d02960ac80c5258a29fc4fb8a75000209c43dd8a950f322a3405281a9116102960ac805300221bc41b4409f82b2014c06292c5138227dc53a801100021bc404f89a3021e2a543cc8a8d014a28940a688b106d105363ef893a814b000406292c50f32056404f89a314ea0294534805300221bc401e895910da0da411588af128e21fc7398a5a821f056400087bb05262892062c159043a27dc0878053150e000424080c514720e3c7f582bb097103160ac821d13ee03140c589c100a62a1c0878001090205340d689a2829b00440ac80010dea527488e8a3909c6144452d892701b103160ac800104620e440628001046205641c78a3906ea29d410e89f7029a014c54380110dea1bc44d18eb9049e296c05783a119ca3f844e0845d151a195412b424f82b20534549824f230e095e0ac8a930d9a1c3a127c00104620e245c585cf128d08c60ac814d1526043c000895d097202841e584d30bcd08764ae814d021e08741188001049e12e2118c00107224b449f7421d8002120410e80010902043c12b84b8843b175c6bc420988f635e2087c14d014a08c40878209000208349e7857d0862179c1e5927505224fba104c10f046205640298001031612041048257096e0b7414a8d790b7242fc10e42dd94ea062c0c6820d0a4e35e42dc85d127aa020c86e81370522011451284290f9e0f745464257800212041274209800212040878209049f0f2c6bc420980020564240810f029a2a4c052840c821f08c40a68159014a29a40298a8700021bc44fb810f1472093c4e08257031a08242408a7514b60aec25b851b1872268a15dc15914b6004420180010dea027c04c89a309ee3094057839d20d9095e0ac824f1382004420180010de2095c04f80a10796268c2f382770d3e0da4458883f049202bc2378a5a84af100c00082570bce1794787823f0e122e2c71384b684af1c14383823f1e1e2532127c0010cb61bec0c585e51e1e2082087c15913ee08c40a680a514d2014c5438001078e093c25e82571382043c0c58527057615f4218895d0af6179a15dc00102864774754425d80864d6212bc3a122d222bc43f91bb14e9093e0ac89f714b6093c12b80530462056400092671346270454381ad803e09dc00881ad103a2c8433b884484af05646548a0e849f05349f7423182b200041c884b10b3a000425383891716175c3854165a57e2a52052cabf02b2000405294b1282502960ac882d141d014e052815900a603de00093112826169c50740a580a603dc31f862d00a603dc31f80a50c8a17ac0b291cd0f9e217a0b2cf4902471c744e540cf8e3a338a052c05301ee18fc9ba864d0c96000478f8123019e3ef4052885908f60c2457a40a5814a18b2067c12301ee18fc02980010c5a4734322885f0c9a1d1406785fb04ba0c6c605412381ee18fc322805326ea00040c38b911e3e18b4326864b0e0e1c240918745019e497c60e886d09721e241c28ae482473ef409195a702c9061e000878712a21e120b2c70900022b5403a84b6814b02944264123a6ea473442f88531815033e3168001109a143c42c80a5a6ea02e40008f1f0faa131430f405381ee014c052863f0e8a193416e80ce8237126c46e81d515e5033e00082ff161902960ac8dbd0002033c23d80530a1a03dc05285ad0e164b142318779000211ec38584630b5a046ca1686490239046e000847b0e1616ec2d692c527aa48a4337879909d1033e0008481014a014c2018001019e12bc231870b1716356c29340cf814a014c07b80cf0c9e149a067c0cf029a014c07b800123e247b433783f109721cfc0df40cfa58a029402980f70c82149a052c0010902014c000851d014a056496285b7019e289408d809f09720e245c5870a82374b142db81590002128c1de94571966283a067c159000242a450740a581ee056402980010a3a146c05294a50f1102960a68001013e05642b98af31d7e033c3378799169e0fd454a405381ee056400081650462053408d809f12ba447453a857315e63afc02987bd019e19bc3cc8b4f014a2a52067c2ab24d9014e11880010236257488e85731d7e03dc0b2814d019e3e34385824f00a5033e00080cf041a2c3208dc16501ee0564000811b14b611ec0c384dd024608346db870a824703dc0b281590236296c000847b030e08c40a6812315e9061e2fc82568247000411880f7029a05940ac811b14b637845a6864f02ce46046458bb70ef20aea08dc165097a13dc091823102ca05640c382eb0bba046c534878905d6083c25e86f50de21bcc2a98a75124e440446488788bbb08c40c384bd02b205944d180010dea1bcc4fb85dd0aa615ac5798a6914ea249c739876710f11776118930f030f05640b28a0e824705640b289a30462053407b8001015602bc4fb820d0bf648a413285dd030e058409192f11fd1061e000848100021c2c2dd80990105048e0b08121024601040c345dd841a08c40a682eb269a0c8c08d80010f1215cc2ba8009030d046e000847d0ad64d0c41a85bb023508c6000848102b2059407b92c50c8228e432189c1126e268c00f8e1f00021bc46ba823113ee296c13b80af21b600045d684b5096e0aec21683890bba36c249bc15902ca03dc9628001013e257488e84b7085a17742ce46c98902) (ReplayFast.packedGroup 6 0x1b4000805f2a7a03440d69374821300042878109048b197c3a3410980da09c402f80010a1e014c29082bf02120e745ea825700a60044378824f0be222c441f824527a61da40a28301112d0426000850f0e0213741ca86db1bfd017e000850f00be01f4000850f1f7a033c9ab40f7934a1c644c540cf98de014a04fc031109d017e0298c6f0002143c185405380220004029809f019e042402f82ff01ee4dd412b8297071a2e4c51d89a514ee141c12786f510ca0e1495c80d8870b28ec4d28a770a0e00cc1c2438d819e03dc02f8257013e014c17f810900221c541c68a32873f2f3c9ab438d8e2a0e349708144871b26749ba8297049e000437a803314de2e4c28388651e2e036212bc9f10e2a27e207bc05f019e027c07b89f90e32271c12b8c4d0471095e000805f01ee014c08482ff0052027c06789f90e32271ca9c89ab13ce27cc4c689f504ae0da63d5814484af00cc4f689ef1a8a27ac3e7850f179e279207bc0cf013e0da414e80f704ad08ce3f786f5028a08cc38c89a5151228ec52e93692572427a07bc09f02120da402982ff000203dc1508297053a1d141c685b284671bd4119438d819e1fbc27182ff0212014c00886f500660e3438c89cd13a227644c584c7213e1b3c35495cb05250e3606784e305fe014c008838486d3027c9508368846727342638232870b1bd45448a3b14ba24bc06c43698002014c04f810905fe03dc24080cf08060da42dc8c25071235e41e18f3d08a2113c328879f08ad0da6084800100a6027c17f80f709020f6c1b48ff112ed0da604f80cf00a61d243288457192246ba07bc4810a1e03dc9e883510b720e246bc8e8086a3047c9ea90dc85ff027c0008539013e000402f80cf05fe27e428c830b90824dd217fc09f00be033c38a82ff13e24dd4833800085ff14e400042f1871e0ff4200844322663c648b6405f819e027c00082ff26ea14e406782f105fe137c08480530dea0c2c38c89d91316273402f89d107422c1c43e8afd25b5017e17f809f019e4dd402f86350cb23d1c000430b8002027c18582ff0a1e033c9ba805f0c6a0bc454893388617033c51d8053151204244d282f10dea29748fa897085ff0bc406782ff26ad0c26216900707290bfe178805f019e027c00082a906120bfc486830b019e29dc08489a51476141c029824f013e004400086f5172621948fa8fe486171c5499e4309813e0aa400082f100be090c08480cf00a624f40149539138626e43e189be85e3017c067809f05e23a3431a8c4d05fd0bc602f8109019e027c029801100021bd417883090ca20c2c1cf87ef06a22694544874714ba41642718519006647d451d892f161e36e469f43518e3243c2185c3090ca2000421980290dc2270c4d787c713710c269ba86dd05fd0c0638a8d6285e3017c067809f0002143c1789375223e0bfe4e1871513750bc604f82bf800206b6287807c80bf090c08480cf013e014c00081a500be06b415d87150e320bc450f85211396194450e84330ba63e042878b95057e24c42eb8707079610dc62c8e3685e3000437a91ef04e20b74626824f133a21943f68a3285bb1bd440389d884e300048f78270857700044d28a27151247bc51d8ce514ba09c617886d11e8e4dd41c8838927e106b608480cf013e014c00880010de202049ab81ad134a2a2413b8845116220fc12480ab015e29742878f47179e4dd429c8faf18d506b69ab80010e3206b43e187ab028a29c44cd89d504ee2f3c08d850f060e46ba0d6d35700024dc426f88bb150a14e45e78a370a1e3394560405f819e0cec9ab810904863ab4067809f00a6004400081ad057647bc12782431d5a0cec0d286f50de2017c458883f049202b42d78865068602bc38a899c80bf093c12181a504e2000437a86f1108a17c4354839d0f3e1e840b4805f06861c54867405f88f6143c1ca85af09ba010c18091811916017a15dc24f028a221418541ad80a6027c06781090486069419d8271000219440d6847b0a1e2e5415f893107220e320d6c09f00a6033c0848243034a0cec1388651086606b42dc85b3067606940568c6705261aec2398e0285271e7c9af844515f506b604f8053019e042412181a5067609c40d68001041e2c32138c0010dea4dd415c8c070ca224f45ca87190685093e53d871515110426067809f00021474084824f056a095e03e9356846308c40a2424f8002180404f42318de22d1438c8bb08457053404985b9122d053628e82af0d9104269ba81090001048e0918a1e82372bfcabd40cf8236027c0a6806d0ede32fc42f862d019e0fba08dc09f122a046a0c3d1d30f09046e04f814500da05343b780010456061c08d885f0f6e18b208dcf1f023508ae215809e837f06fc10ec50f08f63a047a390e11f5e3bac64541bfa02601b42368461004d03de07b83890a7506b6056809e829b027c2cf800081ef233c29d40c5800225645cf857518b5027e0ac809f01ed029632d8575173e142204fc1590002031496280a502b2027c9ed8a94813f000406292c523da027c0ac814d144a0a9446e81a98f0221b20a6c6cd0676047204fc0010902056406292c5013e1c1c0a681a9152a324c50741a982b229d41a892c4829b03149628001021f487c3cc811c813f35e404f40a5951a1e645a7948c813f05644e080c5258a000453a809f014a))) (q (q (ReplayFast.packedGroup 6 0x76c686800283b7076c475899883b7000c53081db0dba299c448814514ce154c56782d5007a29aa0edc23303b60a8487d8b9314ce22440a28c91159e2b6453541db80361e2c4e98a631cda28bc1198a650c32298406980030aa627b439981db14ce03f45288bb31052215c703837504820214391424184da088a119ca61173a286c8c4806d057d03f684b83011c6d000e53082410c9a29940018a411cda28bc00d8a6303b6299c31588eb133203f44e982ad14360acc5c98a5107421edc567814514d62b64119830713da48048cc42ad83b64622120c1db14ce1d2415981df85aa29820edc06d1d1a243c53540fd855a1fe43a486dd14ce29843db8145159e29ac67082d48007006c531800313322984ab48a2f01fa274c8bf86dd1a8629940ed8a6681fb006c5318003133255a4517837714c213e40ef8a6b056e1c6c10d8241028a0b7450d8acf0cbe17cc4048203205a03f4930835d06be21bc18a82d32506239c999877b0cf653f216eca6103be0afe3e38a6a8483298445981df80062664ab48a2f0e6e0a3c530801b14c61b548458a6503b72ba452840038006274c0ed8cbf14d5076e00189d303b61b7453341db8d9a2b3a001c00309fa2982001c08b0036298c39b8003145e3de44388af703be286c0ed8a6b19820a3a0edc1db0cbe248a0efc01b14c6022c0018a2f1ef221c457b8e8d1982299a001c6631736286c0ef886b10ea2b4c4078b7f1b6a294400190f913d9000e13f808b000633cc19f806883bf35b46da8a5083b721d45bf81db1d1a286c16b806921f627b20edc76f17364d5a07cc659055a062c19881df005203e44af927504822e2caef85e503b60e1c35141df8316196415681cb039e077c06b89071a4e535215dc78f015a21cc63387710f3d08763c788728037006c036821d14d5006e5338a6100360b52145c3251a56114c91794de843b2984474801b851609c4530833b003627b451482330aed006e74e828b04e2298410e89d3167a313400d857685170a2c13888990c7e2cf45a385b71d3a247415d87971e5a1dd498942bb8c7e2d4459e85b71d3a3ea486b8720843b09c43c7887305760edc532873304361f745358243051628bc74e82bf1e3e109c10e8a50857f0a2c1388a610f86299c328874702e64e3215dc271049f1cdc127428b84e2298474e89b70e6e14e47bb81750cae000452086071332294459e8b5113a627b4145828f0ec212547d582270b0629945ed87a319060c7c6c4428b948229846868cc70b062262138c73714d2051453090330f6e0a3c5354257853a451a127c91514d108ce3b0806d063631047de8b11235e07c426881e7072507be02e805901cd03163b087870f1203147fd8a750466249c52d81ef049e2e7c34d8575027a292c12b89f704e21e741e88aa3014e0ac44ee8fab134509c690780e7089e49ba12bc31b07a20a64551424f8ec203140f78ffb04661e243c384310d4207547b0938503021e820f7cbdb03dd08ce5ee91a503df54043d140c58ec21e243c380c503030c5450740c587a22a3454386ab0ec200cc5348a75018a27741538291054a268c4fb89c10c422114457887f1ce6296c3d087a31fde07c40f193fe818b29d41e8803314d21d7c2a984310ec22a340c08a7f018a2e7c34d8575027a292c1ad847703de0a6496e41ef950e27dc998822703dd06065468a870d5619ec2df861517221a840ea83c128de27dc1198181056227048238e9a84673fbc7b087a484631d84019932305921e9c4b141ef95b6270415889a282cb4bcc10a93dc82b30524aab806d150904260a082fd047503de3b080c4809b16dc1c7804c819f16dc68880ce80a7220c43c401182b200440298a0e819f1a3c64f863d15ca1dfa029c01102b2014c3b2876902c900460298c6f0002014c00880cf01ee197428c839f26e903de0088b410001033e28c87010dfe195c8b6401180a60c2c0298c6f002203dc084878f00bf4d1c982401181ee04244bb805f00221bd406781ef0ca2219415f824f0b122fbc17f41ef8f1e033c982410980a631bc07b93750f1e04247e0930482131e3c2d940f7819e0424029800101ee1474381870103de034207bc0f7070904260298c6f021227bc11880cf0f5a27e2118c0cf021106b63b28a02821303dc3c781090e2a1eb498285b3189a29ba084c78f260a29dc2d986dd0f762cf44e18645057503de3c7805f0dea1bc49ba8109035a03dc5a3914709c6099c3f787ad14ba4ae46c941ada6ea042431f805f000230241aa4109a6ea1e3c00081090ca206b460485b2835b017c00882328213017c0298109015a00049ba896709be1dac3d5828a82131e3c02f80010c6a08c478f82dd0e321f84544405f8002143c02f825704e2042406786350faa06b47408faf015602b41c2805300221da40a2856910762bf49ce8cdf0e3227620d6c1ad26e90e164fc8719138d0c2e4088144860341f47d74109800204245c942ff94761c5451942bf94ee1c5453741098212014c15482bf0ec24d5a15fc2a902124f0a138c00104e20ab45c9427182120004809850f26ea2a449ab42578002143c02987030e02095c809896703de4dd212bc05f00a60004068825718de4dd212bce630002017c068810900a631bc02986f1035a08c412b87690e9906b60d6800084af2ec43b48a10835b143c5a341098212) (ReplayFast.packedGroup 6 0x4a8496c89f904fa277a0c9c6591e8d062e32c84a511f5060e3b4832905a105e62dc84851965057e348958482af0114902814111f9054e3b5820f05be4c7c1e592bc8227084453940df826a160206bc18b0c9a2d8406b8c6107e603e206ec7690f46037c3cf40bd9e0202463b486b8810f1dbc2c18091010e044c82c408781221dbc0ab8f01260a05143d6815302be20c43b7809102ae3c0498281450f5a054c0af808722ca2e0a043c09102a6021c5a88804810f02440ab81450f5a28c47808b830ede02440ab8145017a054c59e92df04d61eb452985910b1e1e4c19d8c090e8e266c271801f015e33cc41b883d179a203404380dd02f2199c40c415f94a629c40068c0923de3a345a8899b146202f4672880482a702440ab81450f5a294c2c8858f0f224ab43b793051e02184c322865d0cbe1944538800d146202f46648f1f074222bc4cd8b4309ea054a0abc0910b06044e0c980ac820f49040838ef6821f0a7487c8eb6820f1bfc18e831f000a191461b91bf1a2a044c1a68bde81231dbc2c1892727de02446fa40e5840619241468608813b0c7c46640918ede4e94928408f857a504a010c4e30e6e2a9c54e84f7035a13bc010808f14de0e3c0488b5b013a2e7c0728fb5099615cc2f3843916ba0592072cb5b09522eba048c73700424a3a047c1ad09de008453980e5034a02442df87371bbe1c4c29e80390e6e226c087816480432a9c0d684ef0e6e02446ef80e5011e138c54e847f0702008425b80852686298481c8479050a4322010c0e50e6e02446ef81ad09de138c5538a9d09ee041c09683c7153e4edc53780d30041041e39b8a9d011e11fc553838109c63aa407287370122377c0d684ef09ee034c55383c7153e1a7c5a98a6f00424eda047c0e50e6e02446ef81ad09de13dc0698aa7078e2a7c54e84e3020e023c0ab93b702be1a7c0108a6e82bf055c2188f0f007e027409b8a071a121a941c784b70e020b3a0abc57516a504b61c7927f01271c14265408f820e039439b80911bbe06b427784f701a62a9c1e38a9f153a138c049808f276e0084537838f187649fa010c7b5114a2dfc010408f850a1c4c01c87370ad6298423c9039011e12dc3808b4f196220a456582d30209023e389803906ea0e3c53786310619008631882850e26088c565812d011e1ffc3f4860d00421a3470a40938e6e13dc0498a9c820f1cdc27b8a9d0126039439b80911bbe0a140d684ef153a2a9c27184bb071e29bc1ba87130c6217244528b7f113600e456582d3020a041c6fa810fa07200cc658847914c1041e7fc8b4e820b4fbc6e78b6a81cb138c39b8a9d035a13bc4dc80e509ee041455381070716011404e8446820f1cdc54e81ad09de26e407284e3084904160d684ef137204149db90390086138c5538737153a03940d78a6f09ee00940488ddf0e2600e42a78a6108f22234083810f02ae29cc7ed86291955055e012815f00324f92087c1af111a010c53780250e6e29c408781ff27d237d41588d171886075c05a8356821f29c430b90390e2600e46558fda820f26e401c86130cc2193c5398a710a823632082c73701ca0414a4382f721a20592082cdcf023a1a5c3c240e58e6e06b427784f7153a039415881050086041c6e7811d16d6476450341078e6e4fba082c73709ee0394158810e81cb1cdc27b8aa7004a2a7427180e5020a2bcc022838b0852486c2004105820e138c5538737153a13dc0488ddf035a13bc0fe8157020a0f8c530825d08f240e417b81bb030627ba0ddc2f703fa2d9410a418394e21c4c01c826f0dfa20fc8608356820b29cc0fe8043004a00e432786df190a3f6c53789ef06ea12c4137810501560924678883682af041c39b84f7154e0094271866102ae057c00c4157835a13bc0838aa70e6e13dc330959b14de009410e81d703b2019c0fe84e3153a02446ef8713007229c430b8157276e060c1ba8381096217240e88105113627bc5d28604830729c45378ff3073a17c44548bc90ea217120abcb5d1a061b2a083c4e3154e1cdc54e84f701ca00940d684ef03c206ec083818302b6055c98c821d03ae0b1c50341bb8e6e13dc553802509c62a740728a9b0962078404281ad09de28740dd821d263108ce23c90391b99087633081ff039d06ee05587370122377c14081ad09de13dc54e8aa703b2075c3e093b7224a125c5308479007220a460987cb14e619845ae8ff31e0206ea0f0c737021f2a7457993ee81cb027409e8e76812306b4277873709ee2a7455384e3012226e401282ab002e07842ef40918e6e2a7427b8aa7034a03940d684ef0e6e13dc5538091143a2a743e0810f276d07862ed861082bf0ec423383fe82af055c0af8106835b1cdc54e8f9b2a2248ac0d68b4e81cb138c81f86c90f7a03920e8c29f0b6107360e581d10399077e32386b503c22bea0edc00314ce077c13881db049e29aa0fac787172207d20edc003159d006e05180ac800729840368a6b11d2076c00d8a6300da29ac1388003196a226c59080ad05761d3c492828b14ca1aa442289ec83b70874138400394c2000c00d87370c2638141478a6b03b6274c59e88e883b7006c0018e0514ce26dc5318633145e186c53295931332345413391ef1f06181c39b828f1a1a29046698a608007298400181db0e6e0b54147400383b6000c2a9881e83b7)) (q (ReplayFast.packedGroup 6 0x4be78f812f0bfe00d407c8a9702a6034432e947082a7289c4e189f9151203e454b872f006a2a044ef8bb10fb219743388a3a825f3c7c2ff86452671043e19b8f3d071206d40cf4035806a06ea035c1b50e4100d6035803501f2043c544812f25663f0474689f913861d2415a87e0821f3a744e1825713f218fc07c815304e22a5c0358a5d0e5a00d453b8b3d230a30243ea810e82a710240e98a890b6e04bc6048035005211f40a982b32612284462f876b06263424496848882a7074c544840908fa07840a980ac83c316dc0978f3d14220e242af41d3881204bc604806b006a03e49598fc11d1a07b2097c0f90ca24aca035c03501ae19440d7806b0b6e0f840dd8fc117aa04bc2878e9080d706bc4e180d70ca200d451d80f9152e2a24313806b0a2e55d41a38f3313be0a8c9718a2680d700d451d81af13862a2431380d70ca226940dd8b3d1e8e277c0358a4c835f035c07c8e8d20b1035e07c9304806b05d401a4047899645b201ac1af006a0f844ef81d3149a011c4fc8a5d01f229dc95c81bb2b7226945089321198d00d607c81d3008e27e40d78a5d018e55bc4d280af01ae29dc01a887916c6284465482351a1a53ba06bc0f9152e2974396889701ae2e0c27541d38e7606ba023c0f9035e416414e8fc1008e250406341af8cae06bc5a881ba835f03e454b81af12724ee20d7c9f914ba03e44d281bb14ee4ae40e98519001a29340d78cc713be313498241d397862a4444f41bb81f241620d7c55317c234320aad3d721b9041e30a852c81f3041c0aa89c31a96277c07c8e6d149a29dc0198d0d03b6409cab489a5193621d440784fd01161d246da90f904ce0acca654155820e03e40aa89f90e8e2d442899357015a1da414580dc82ab069407c815515123db407c8f8314ba00cc49791651d2e2934686810714ee076c4d28e73198e21ec4ef8893167a4d5c3f395dd03bd055601981db020e03e453b87330e8e1d24289851f04ce2974087cd5f1349041e30980f90cae1974983864b15122a0433189c3151e043c4fc957b11522f2424a8106821f03e4325865d0cc6195c0aa829d01e20fac18d810f0e0646ba0aac0f90cba4d5a083c8b5035e3b4a07cc81114ee28ec0dd8a5d09da00cc0ed8479125e05540e9810701f21b7454081e115124d9c8fa86190e9243ec4408d3f056e20fc3548dc727d907860aa81070dba277c07c93750066076c0dd8a5d08f22e64183849521f61b5440189f8820f074c0dd815503c207f40838b991a2a53d41a68e8883fb06ec544874916a20ad40f6c7f113f107864e181d314ee28ec0dd8a5d09da00cc0ed8479125e05540eb8a8926ce189c43c887d15fa07841a195cb18c60a4a0f0c1bb14ba1cc43a38a3b1386189c8fa803303b611e428e80010dee37320ebc6b51dee07bc14941d394ee28ec0dd8a5d09da00cc0ed8479125e0554309864512e906ee0aa81ad835a1aec35e800503e220443d18329015906b640885a28317191435a8d1517aa05b40c586ff0f3e38e42d084cf1779062e615860b079256740dc935e82db1ad45ea8b990f4a133c61b4155947629dc01981db035a26940aa8507150205b42f5935703164c1c0c98d0d149a11dc49a419397263d1c1598668831706b40aa8a8102da2a3c51d862b14ee2694283803303b624bc1cd8a5c82db00cc1db816d1512064c51d81ad02aa4d5c5478af901022a044d28b9d1386007c53b803303b6155c2ad862b031643dc45b885b19761afc36081bb000a29740a384590091062e0c5887d0cfa29dc01981db0ab6154c31589a50a0e00442978ddd11462f245a188bd1eba1b4c1ba81ed212e00b452e81470b1627e418d829d1756342a0c5caf7200a062a0b6ca8f147606b40aa8a81092a0204983816d15ee22e487b8011150218ac2e2416d9512064c53b8a3b035a26942838af90066076c43e889526722e7464e86bf0d8253d40dd892f14ba16d4739816d13f20a7468581d1a0160d620ddc6c11e8e07c42fe91f883272a3c51d81ad02aa2a0453b89a50a0e00cc0008d0d032629320d6ca8f147629dc0199421144e3c7c15a80011a1a293427c81bb1512451c0d641bb8066076ca108a271e3e293423b8a3b14ee13e42f58e63125e17349b341af802217120d6ca8103273fb4433887082ab4ce40aa818b8036277a0aaca771476269428380f91386007c547863915f200cc0ed821b02aa2a246a28a5d03163d1c5c98c6b053a0dd44fc8f5d180655ea0c5c49513860a0c53b803303b600046868a4d08ee491c04583d310ea2c0418d829d101e05b406d835d06b202ac0e9921704c5055607c89c3050629dc01981db02aa14dc526415581f2270c51d8a8f0c722be40aa89df0c7e16dc53b803303b6062c52e84ed1e7a0dd40c989a5003e0a0c7ae885710c2304c3ef8e73182227e45a88a26832718fc2db818b01f2055419b8f3d071206d4356819e831718fc2db850f08f62b2426b83b90a9905561f08a8f0c7e2cf499b40f99d3a06b40aa89df07c203e20aac6590316562c4d28e9d144e06b40aa89f904e600cc0ed8193149a14dc53b41ad83163a74544822d2671062e01981db0326293423b8a3b14ee13e46868e9d144e24bc0c5936710f22d8c3e78a8f0dba51e4a7741939d3a19640c981ad094a4ce20d6c03303b6064c52e8a770cb21fdc4d28a8923ea) (q (ReplayFast.packedGroup 6 0x294c001865d2b261d244cd806904ce2874044829712422752044c99b14a629c439887fd13dd01a69228b3d16a203e2018c0030cba1abc24780691c2e491404380030cba40e4018808914f22f547b680fb07ca077c16286dd01f103ee35a8f6d1a2a30dc7e9912d0f420c1c12981e50e22573c0cf4089a6de00c6247806903b649140438a5300061974adc8b3d160a08944358c13006101a62478b8280631974adc899b1ace2d444f740038062000c15a80691ed2000c018806901a606ba034c06914a6123c79a87170ede2b1404481170d3a228c5b98ca312f63432044c06914a602240a2872d14de1d442478ac5248a3cd451890390e2e062c07d89b90c6640ea0c5c48f248a40e438b8e172a890226537806914a600c400182b5146200cc0ed87731a2a29c2034c0031cc600c2001c06914e6000c4ea80310f56006c53c40698062000c4ea82a9091e223c6268d151d1a29bc5628c51001a076c70b84771af5000e247806901122e0c0014089806201a44cd808b091e223c23b8225011221d47e08b7f2aa227ba034c99b0116123c44780312072062c0d7803303b6385c112886b10ea21245bf80ad006e0c549d289ef0b06255c0344037924a0a74a3f8037176a114c6c241af86d229ca0c5c48f08ee06ba044c029133628c440484188063123c3b78a1d00622754044899b111e2c1482c827f05ae1c5c247803303b6385c23b8df0811304cc5398a310e2e358401981db08ee062c52981bb0ca20224a3c880114e226e44f783a10a8506ee247803113aa04cc5398d61031600cc70b8a1d05ae28c453781bb14e2191440086d50ea626e20c5c18b045a29c2044c13314e61dbc044905903161b8a044c13314e6123c6b0818b0a4601f2018c03101120f8494d8a72835f2e0c0ed40898062123c538929b14e619446b0807d184208b42914031943a123c0d7800d14e2076c70b929b146229bc0dd8a7308ee18642478ac50e2e1b744dc8d431336223c563801f051224d443880890d1a217401888688377294c043892a835f123c0d7929b14e634540c58bd5055e148a0d7ca1d028a4a143dc8a7282671f1450e40d3927228c415a80d3091e00cc7318749228e3cd43038a53010e19445388cb70fca22ea097c65702ea2d4459e808701f306c44f740ed8e663fda06bc88f132626544ce84bf1336017e2aa8ff680ab26344f38ccd13e5014623b8326806b06ec07c80d7025e014494289df006a108c5268001152e56e44d28f83011629749ec872d00aa270c141901e80ab3a3406b405181f200d406b865d152e01444ef8b3d277501460978a4d001a03e4686827108ee4e0c01a80d708462a5c02895b92775014653b8a4d15b6269201ac12f149a03e40ff827108ee06bc01a8a3b1502284410980ed00aa2a2402f89a507da140414b875500a20b9c0c8405f825e293401a80f903fe09c45408a3b01da270c319805515122a5c9b48bf914ba06bc0998a1080ab03b40978a4d01f207fc1388477035e00d402f83ed03da015452e41ed947604bc52684e7006a2a0407689c30c6603e40ff827108ee343444e40ed835e28441098035054207b410a848b240e03b439c4215835e0a845088213006a03e40ff8271147604bc2118a4d15022a5c54493690c322fe452e8487042a145c0608f410b061caa10aca3b006a2a04544861901f22a5c9b4938303da277c0978a4d03fe09c423b8f6700022694280808b1b42127a0f6c035025e293407c8f67147600045408a9700be4e0c54493690c324424828405f81f2017c0d7c1af042a03e428b812f27b200d45408a3b03da270c3198a9713f21cbc211821c842b00d45408a3b025e29344fc81ed1386269422d89df01f2085400692852609085653b8035150228ec0978a4d13f207b44e189a508b6277c31981af09c63d9c07c82711a1a2ae44388af710ba3d7457c92851f1107b601a80f903da00a482c8809260907b60d78a3b025e293401a8a8101f2145c52e92b903da2a24006846483db06bc28b812f09c600d45268f67025e4f6407c8a9713f21cbc07c812f0846293400088311a1a55120d7c1af03da08543e989c2842b03e454b89f90e5e00d40978a3b08462a043198215043b00045408d5306fd0856097934b149907fe0978b8283db27e40978a4d01f200341388477006a2a5c3978a3b08460004658889b1f1106be4fc89a5035e289c0f6812f149a03e4006827108ee09cc54b872f0846000458d41ed93f226940d780f903da277c94292a883db27e44d28a3b025e293401a8a8108b6270c07d8035147604bc52689f9134a022c07c8501152e1cbc7b38423000207b20d7c1e1035d07b65c3827083c30acc3a541af947600d4540812f149a2f3c4e1845b13bd04be09791ef01ad04be01a8a3b035e04bc0f680d703c203f40dd81fd8a1e1b441848746835f07b44fc81e1151204bc4d28a5d035e33944e141ed81f22a5c24a81ed09c63ef49dd41ed83c22a2407c938301ae04bc82c90fb1f7a2d448f7829d0a1e184c8fa82c3257241ac07c8a9714ba07845449383099202ac8a6830726d217ba0f0c035150206bc4e181e10c66459451d41e181f22a5c0f089f901ae19145a893ba83c304bc4d2827701f22a5c39780d70c8a47bc7a38a3b26c229720e9c51918f506d61b58844825f23ac791812e82a7113c13081690c05) (ReplayFast.packedGroup 6 0xacc0e98054801b08e44f48147131a000c4f784fd001a30b44fc806d13da11dc4f982b31d3a1d244f8866313ce499449a414782623c7c11c413193d2000c4fc812f80da27bc4fa87b7047227ec096c85313c504ae35a906111fe067c0f79240822f146c09641058fc6452a081c18101f74fbc08e808d020a03e66cd8a0e81c72b7474c408da43e00cc6e7811d27de283c09880e3060e0c9407c808d23c903e60198a690ebe4a344fb8a4b08ee00045528e2081c7283c08e921f1cfe373c0988a9d124e00cc0bd93ef0f4230fc9c2814702c624a4acb89dd150e00cc534875f25ae296c52584770002289455280e31eca237c1a0888707463e4c358901b102634c2071cb99150e27dc5258001187e48d430e8d9714b5037647986b517322f4c2279256811b083c081407d87663f4a03bc33b00da3b1a024c2b11d1500b624381848037000c50b801b23de35840018a17005a143c07d8a19142a288450e87190066076c23c8909237500b650a801b144228740168d61006601f40ed80e31136304c8dd81ad143100b6122801b825e2872004c5b70c7e1e0a001c0ad000600b4018876f01464d5a001c02d00621b74001865d0afe2cf40568769041e0374004816904f1002663380dd0ed21974701938508ce2bea001c02d091e045c001807d0ca2229a001c031015a1da408b8031005a083c06e8279022e00c406e879d1f421114016820f010e1b7410d801b01f200cc0ed80030012010c024808520ee1a2c48886ea80930d24628848f1e6a1d6423b85630e2e1dbc24e8ae110d621c444388e716422bdc29a877b219e50443e3812b05b5002608b803101ba1e747d0844502d20c1c016820f01460d2404386dd003600cc0ed87590006158c38b848f0ede09ec8378077010a0124570870b11ce16f43bd800905a64d6a03bc191005a083c01880a3003603e401981db08ee000c11e82af0f8e117a024c0330e2e123c3b7808500ee2b8400488e716964d6a016c031005a0124046816d1391023600195e900930124016801b01f200c401981db08ee000c38b81d7011a398c74e817502e60d4c992924710d62dcc59090ed29f64a42046c02d0062000c046816d28d502360d78002809305cc018803303b6000c0dd808d1a661d6423b85630f86012451b408d811a00b40b9876f0a26571c9ab408d811a05cc07c80310066076c23b80030ac61f0c4fa801d137e4ecc4d041d782e6006c2f641bb8036000c67f80f900061ccc0c5c7c313e905ce08b802c82db1da4098cc671c7207c42ec41178062006c00187c7015a1da42d7817314410236016801b01f200c401981db0eb211dc0018563138e27644eb87330f86276c2bf89cd009313e47fb402d80061f0c046802d01f2006c94a80310066076c3ac84770006158c38b801d022e012452a8a19196256e44358ab91459012608b802d003a023407c801b252a021c018803303b61d6423b80030ac61c5c2728131009205b421a91ba82db1d6423b85630e2e4efc53d4049a52a012451a95b914410126272803303b611dc0b695b9143e01244f2416d8066076c23b8a3313ce1394024413193b2275cac9892b139902360168003011a04c400e865116fa2d62046c02d000602343e1801b003a19445be8cfc811b000c01680f900364a54018803303b602340018131003a564c3288b7d1a5d023638b86c2805b00c401981db0eb2021c23b802d01f202344e389d11c1e21e438b801b252a3732046c0310066076c016800301f2158c3ac847700364a5456d402d932e006c07c848f252e4a5404380310066076c3ac80030ac61c5c01981db08ee26344c58dcd0ff632c443c888710d6162c298808d005901267af8dcd196255141d1887910d60de42c5808d0091006e07c80030ac605b40c580870376006c0dd816d091e062c04380f900621dbc09894830e9e02b20ddc18b02da123c0dd8b3d179e192c29141bb837619149b141bb837605b4247818b00624d8c35a87470a462e840ef41bb8c9a06ec36e853e837705b40c5808701f2000c2b18b9d003506be3e3812e831700c41cb80ac82db3db40c58031091e04c400e86b50c8a05b45cc86d50b4a1e9437f8ecb03de4d7a0c5c03103160244056418b8daa3db4018879b031619143a38d150a2e0ad40eb418b82620072099c98303e104c63e1800281f72aec50c40f98006045c07c803101f604be3e18a22822f1f1c00140f9806202b43b4828b28fd034e3198130813f273404589928113204c35840318752000a00dc7c719dd000e3b78031260a00c400d876f0006034c9ab40038066076c23b848f1c2e006c0188a73000604bc09940698252027c1bd401b80d200c43b79001003603e2034c48f000601a4325800d03b611dc5378a7100621dbc800861314e61a2481c89d5011227bc399817080d300c45398a6f0d1240e4247876f00d20034538900103b6185423b808913de1ccc07c8b3d02e2275207cc03126c502260188a730f8a03ec50e4069806229cc001848f00d2076c70b84770112144c28f80f913de1f1450e92ad01f700dc05640f9810e00c429f88c0811300c453980890f8a0fdc50e4089891e01a470b808914a6076c23b803114e640e44f780f91c8a336c5e7813281f3021c00190bd2ad22302044cf83000501a624791228063000c2bf848f0062003470b81db010e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac03684950e6a08bc048c0af117d00ae2c180bc801704ac24a8037001a294c4cd8735015e1c4445f83070b061e8c7804009806e00340048003006a12343b281b910a6094404885830016008c36a878905a600ac4ea8cc514a500ae0018035091a01b411a812b006e155467783ef0f9e07b2005c1b90012000c01a80910b06094439487650296214c036848d046a04ac23b8001092a00dc006819f02e207d41779075037a00747b68c530056002c10a855503fe021410e810101fe1d141118735044a0e7401d860f08224e12112c55511da0ddc671421d8aaa160c23b80ab043a088e52a80d31369087639a88be842b336c52941ff88ee155424e887115ee330467141bda0ea0ae476e80a90e921d2c32581bc8373002400180350eca01b411a8037037207fc1b782e5012a07d42db863f0d3107fe0048003085600d20dcc009000600d40368b9d2785013e3dd81448013013c01a806d00124ea20b8c6e30572451a063c7690c8a1ad477b8c671f421fcc57d8d150dda113c0dc860e809f567c004c009009e031c0368e6f0069031e004804f016723840a2404f8ed20c5486b4009846a04ac0008495006e003451f87350012013cadc8f09252e393c45f404f806e00344158009009e273c51f8735046a181c4d984951492410452280c710a65752027c48d01464a140274009801212340519285006a05143d58a48801328ac01b800d147e1cd411a8607105626cc24a89cf00122914319904102e22924059806d006907ce50b8555143907b6089801d254d0796218896a826b143c1664037826a00dc14e877c826b00dc09a8749006602e49cf41db8ca24ac209ac037017200d401981e5048607fc82c41318b0204d46ed403783da0c943b481e5042607cc01b8b1128fe2bcc229813105da43a420581da806f07cc0f68325006e084c12e8ddb028608545d4858124a508560a1830483e707b43b4832503ca084c58681f3042a4f541b39096842b1204929942312b60d9c8a441f383da1da40f28213161a12041928ba904be0a8c8258e3709720d9ca6c87a1022a4e120f6c1f303d904fe01a806d027e1fd453d8621137507ce0f9829d042a3da4958421583e6079412181ff8eae4ac20fecd15256107ce9b7814483cb079401a800303e600dcacf41f383ca07be01a80031cdd079603689332752079410981ef064a34aca3f8131270907960f9825103c907ce0ed81e483df000c0f6c03503cb24cc2d941db8eca01b403c41d78b7a2c320e9c49514de29c4529861519b507260568a0e837f051454a41bb8a1a3f8a0aac5b70fd642fc14a8154836f0ebc002412b83b629a4530812b0f9a286a0d7c2030c923a220d6cffb03e10616187821319e905de3b08ffb202104ae0bb8a6b030a076c5348a6102ee29ac502812b03221ecc536419185ca1d9418a8c3f0f424e147328f610db239620c5c765169e0b9418a8b350ae615d4118418594c2076c53487b30f92299c53691b302e5060e3b0882703031d84924417b8ed205ca0bbc1db169105ce0b9946d03e105ce83481f2828f0b0c0f8413182c6060a095c12b14cd04be3b0831b05c2059c082412b94c2076c3e48a6881bf084c19080df05a104460f4816908a6001204ac311012903f6489874281e7080c152835681431da4acb93848133000c01a404d8c8216dc240916d0a32028404c804d0b8e0592026c641071e01340508c61075a03cc0db88ca813301341c78df90c8216dc5f88edf014246840bb8111013203f2088c1110839026632085b717e20e3c76f80a1234205dc240812b008252ec04b87630132356a095c6410b6e12048b6838f1dbe028428c80b7251d03f62db8b0c814319042db8bf1009a12048b68519071e1a3c63080a107ca03f435a8df481fb41840d986ec81430134320838f18c216dc5f8912d11961b5c73c4099a83a104a026c0990c8216dc5f8804d0d1e12048b68519165e04ac6fa40998c8216dc5f8804d0d3e12041c780fd01321ad47ef8f3d225a3eb400280a1075a2c6207ec20d1e79026632085b717e2013434f868f09020e3c07e870b1e7a02841ec84b90eda04dc174825306463edc830404d8c8216dc240916d0a36009c1c78edf17e203cc0e48099009903ce240838f0c8216dc5f880f31ab61104ad240998c820e3c2408edf0b6e2fc48d094bb097237946ad8098825b035450940fd8c8216dc19e838f1dbe190463085b717e2066c0c784811aea45b428d802701fa028404c8e93008903f64b688fc81d7080c1ab8b8121fa056c7db40d98ebe092a006c12f13f200344f781310f861a1c4fa405583fa03f2006c00d13f603ac34189f8801b04c402a8147001a009c06c89e70cae14641c791ef05e23dac7ed8429212d036607589ef006604c402a89f3001a26ac0a3898d025a19447a389eb123e2014313850701b104b694889f881d704c402a89f3028e003401389ab131a01b44fa89ef01d6279c1fc80330ec227b46a289eb01fa0bec0df40eb80da11b428c838f05f6109202ac9ef01d627d403689f900061eb44f489fb0d0e1ad402a40eb93de1edc4fd897313f204b411c405580da27e400189e90c8a00341f08bd50b6e1cec796850f01d500360068b9d047100364f7800d13f208e4746818a801b003480980550172247a02ac00d2026201411c800d202627ac03689f5028e) (ReplayFast.packedGroup 6 0x2400e803500363a340219304803b007428c851d0056002c004806d017204ac02a82b3166a21b474140559432107c5108a231322285423c8ccc803b00dc0068031043600ac004800b252a125402a803500da02e409581e11432107c5108a1d144611e43a582b7132213c40578ccd117e285400e812280ab00c4015800903c2006a018c02b001200dc005800d006201b401a800300aa286451089cb0b66285c36e803323de03444d7881b142a1fb44c84055801600c40368035010e000c0048037001a01540518bcf167a051473784e30c2619743d690a914a629c4472899b08d228c202ac0311d1a01b401a8003001200dc005800d25be27644e789a900663c7c8f7888b100d013e07a8e7a8087002c004804e8063002c004804300624c14027c769062a46ba018c043091a214c4ea8c0b13b500ae19d802b0062010e9ab848d07dd00c6015833b0b6600cc0958009006e002c006806d006a000c3e3959f19fa294c4ea91ef08f21b740688a3113721fb44cd402b867616cc019812b001200dc0059295001a00ac0368077006a000c3e387192b3e294c8f78479146223e41d085cb10f226e458388eb2b4100ae10d833b0b661da4019800b001200dc9ab91af060e33543e7802b2752169c0e9402b867616cc019800b006e1da400491af060e33543e78a5326ae0564006826902564a5438f823323bd00760528be0801700740368035000600ac00580090062291c4d98a450c36010a018c01d00da00d40b681450f5e002c7a380310c26287c021c01d00da00d40b6814500060024021940d148d010e00e806d006a1c540b681450f5e002c1a48009006238ec5104031803a15fc0058009006e398c02a401d8056002c0048037001a0204018804308f6143c9ab9363172612340ac813f05720fbc00e9565036a01aa021c0310056002c004803700864ea40018035091a0ae4078404380624d5c01893a9003a08d40958001006200ac0048495006e003423b836502b21f3c2384031801600c42878043006a000c69a4043846a1d9417281f48063002c0048031017212343b28e6305ca0dbc74181f506662e4423d8193008623440eb40318056002c0048037001a00d40018031149238ac52389b3148a028c3d489ce806300c4982404388f6002401b820f1a12322c26e83ab06c23a02018c47b0016002401b87691a9e3c7c0c985a10062342464581c509b900c63b48f1f062a028c23d925305923f4409a91da805700ac809803500623a340b68d60806300ac28781e10056404c9ab402b805620ac50b800b148a00245238001006e003452180310102292400386151972041a018c16d009d00ae001803500462cd40048159000600d40118b350eca123403682350016125401b800d1b6a422c3c482d307de1ccc095847700021b9c06b400b801600ac018882b00f60262018c00b006201b40b681ee806300ac0058235025600040048495006e02040188477000600d4429836f06ca051497d83070b0e37243ca40318056002c69a803510a602ca015c02b02ea010c005807300da05b401a8031218d01ce11a812b0002002424a8037001a02049928073091a37143998095149211dc6d140958e66301c000936508ee0d940d180918aaa2b6a039c03500064ea2015c00b00f600ac01a40438086145c0058e6300e60024036801d046a04ac24a8037001a0564048847726c90246000822680e701b400e81c300d72bac4d74043806a002c731802b8006567a005c47b0a1e002c2dc83890d8a3aa4015814d12ce3cf43288043189201aa021c4b700860794115406b8b5615f2015c50f001611ec1c484b71d5216e401b8c1d263e05e43b5802b23063b942d4402b80160e242dc847b0a1e3aa425b8c1d263e1dac24686c5066601ac58a8163005501ae98f876b1d52123425b8037087600ae2be81e50bce08dc163400b80163424287847b0056507c25a806b0aea050c01a935b03b63d1a035c47b0056507c035850f096e34247a390e10eca4e62035c02b08f6507c28784b7001207747a3402b8a1e11ec0048b1509ba113c29c83be8017143c23d800900e6508c0dd8bfa8013002c05e802b0cf60244004863f006e013464683891e8e16dc0354091812200ac33d8349118600d2048c02b0cf600240488349006a1d940c34091805619ec05e800b0b6e18fc7aa85e2805700ac004863f009a16dc05e800b006e3d1c087402b817a002424a8037001a02540368645006a4dd406381450e5e16cc3d68c0917aa04047a3802b1336294c27180910255040600481191f6e1914005803723de040437688c52b390406004811908fa1dac322800b006e07ec100819f048e46f4224882e818f1d3c0634095801200dc8b285ab020211ec28783970a964f0c982836f15ea0eec04a4101801600248b28c53017a125401b800d0e6e04ac08081bf0296214c01a80ff0f86085207fc0ff13b5052e09583ef01fe052c10a40ff94b2241407f414b8f9e55944d78a190e6a51d2080c00b0012459462980bd092a00dc3c793c3260a0dbc1838cd90f6e085207fc7db14f902f62468035017a028c15481fc817b123482c848d0179002e3268d4b173a002a05ec0c726ad002e00580bd018e416205ed357001702e4036800920261d943eb80370c9a169c3a3884b09c6002c01591ab00121f5c01b800d0172)) (q (ReplayFast.packedGroup 6 0x1bfc099923f040a1d8402a42058d6a44b431e90890bc24394002836126d6030c1ef8be91b75071622792408267003c18d81c481c7495c35f81330776096c5e5400f84c209cc13c831b24ae19ec195811d01ba038c007820484f7037c33e808884f309cc5cc867b04c22cac08e4007800e2922139c27317320152139c31b029909c61a48a1084d719fc06f426992022352131c76103de572c0f84261980e2754059826113b61efc4ef81911391098605987c913a903de0a580f7011d097e35d893e82a71c0c38080c11562054c7a0425d8c8e121c12040eb8c9203aa121c1ad048509067c5824082ab16e40aa419182f6064212cc52b0af1095e2958412824314ac090412b8a8e04aa129c571025509462b7812a849f1664095424d8b2a04aa125c483025509263b1812a848f0c5460d40eb854a03aa0d8d245036101e63b48078848b0d8c88a4243832a4e4a082c31b0209090605d8414847b2aa406d423982662aba06ec76101b908de32d83e68033193c00c42359df603320aacb8b02a908ce25384aa8427084c190412585ea0492118cf0f07a1085e0f38216845f193c59c40ef8ec203ba116c65b2b3508ae2aa8ab882230a7c08840cb8ed2032a112c6b520c1088e2b9902a843b16dc126421592a60402105c8430201080684381c883ff53b40e441fdaa1e03c20f9d251039107b62b38094839b544406641cba80a02220cbd36d037d065692e8100823f2b5c08340339f6e07b2016cf0703ba2f9c140802d00662882088c0c1090e0442019c14d034604740e280dc805b2f9c1408a1d0e2600e40ee802d142a14140a681a3023a0714ae58033025607bc0f8858314321d7c00540358a9204aa016cf07005a198408e402d805a2f9c14081dd0346047435d910313f900b678381dd006a065c5f38281050e26440168a191a0a07cc0a6403584ce07745f38281050e264408e811f029a00d40d1411f97ce0a04143899104ce3c1c01281cb039a0652088c19b240e098c383811f07720d1408884e083eb154409541f39e0e07741338281050e26440f98a2103362f8c0d141f38e2600e40d180330ec204ac3a0847901de1d7c29941ef8ec25364a7841ed8c92066c5e9926317ca0db4383837083cb045c1c7851b09023aa434f41e181824582001c0031f7d040e0018102811b000c04640fb800603ea07cc00301f107760018aa483b7000c48c408f8006023a0ebc0031d65074e0018926818b000c06241d1800642520ccc003033105260018148838b000c6e741c3800617da0dec0030a0506ee0018596823b000c08e41b98006103a0dac0031ec906b600193308347000c90f419f800615120c9c0032589061e001932e82f3000c99d4175800637d20b2c00302c905c6001941482b3000c9a0414d80064fba0a5c00326210516001928c827f000c96b413580063f1a098c0032591048e00192be8237000c972411980062282087c003230d041e00189c08203000c53a40fd80061492078c00313ed037e0018a8c81b7000c54940d7800628e2068c0030a4d03360018a5a818f000c54e40bd800614a205cc003149502ce00189dc815b000c4d14099800619b204ac003150d02260018a7e8103000c550407b80060084962806b007254442b3950f1c8e11e4196407789e60e8407e4073800600cc0958a5b08f2249c0358a931dfa14c2036c003141e0166036805900060c943b48b99251d016602c8213064a099403981a080b3016402e832504261da401980df234501ce0018da727dd01b619282130ed20b44019813080d70edc01992fc80ab000c94740438d7a001201bc51b05e100d6019868f0ec2045c69b8b5d22e2050c3838579019a4514559403185ea0bec393402ba9d22952011c1d106b9007e3b08954803b09643c6401b835a05da001c003015900363cf92d303e1002e1d08d28801300cc09540038e6e00dc006800900164a54018801d0036008c01a80030056010c02a8a3f14ae26d48f78f1f0e1a09ac5168997003e1eb40df89250d52112a02ac043003600ac0058023006a00c438c8003003a00dc0068009252a125402a89bd136647bc78f806d13610156021801b0056002c0118035010e000c00e8031001200dc24a800d04d601ac52391ef1e3e28d44cf84ed003e0154057812b1036156473988791102220c407883f0a6a14c406d8cf3029e34c4203808880d700c401b800d04d600ac01180350e32000c00d800900164a5424a806b046a181c0958dcd0b9620dc51595b9226101ae021801b005600c401180350e32007401b800d0012002c94a849523de3c7c035899300db0154213406b803600ac78f91ef006e0034018826b0086002c0118035010e1c6400e8009252a13c410584c111f2206c02ac0330751010e00d802b004600d4001801d006e0034005800914a629c452189b923de3c7c5188ce5133500ae01180350036010c95840238036007401b80310012002c94a849500da02e459a885306de02040958553028a3c041838cd50f2a23c447788ab11060cd423c85310022418a00dc01d006e0034018802b00160024510801b143a26bc01a826b00da288c08d830715b2302a00ec0370062086c015800900164a5400e8001046a181c0958023083e006c50e8a1703e6005401a8cef115201b4ab4938680470074011882b166a026200ec0310056) (q (ReplayFast.packedGroup 6 0x145474240e3816a0774071811504c209bc02a8b9f05f2031208ac0e302c9043628a8e7681eb1ec487f40e3816a076c0ee82030d1e1a440718123032d038e133826104de04ec18a81c88087080c87e8e87008502d607880b501c6076c0ee8267040603d44fd8357062a278a07ac0f101d31ecc4f740e393de077407189f90f7e03c205bc2f9016d038e17289e280cf019c330820303ce09d435b801880bb1984101805d08ce2da413a40458ec205fc0048025045a196c0c08237173e011405b842908020fec8e387050e0e16e407a80e91906048404140b5816a27ba068c2031f3a012634a8b5315ca012205ac16504c21f24a5440a984360a1408f40378cb601340128036812f16dc31e8968811b063c2f4406d84da02b2034c19f028a01063b08172801f003c13580db041201040df40538ec2310418d800d042e490a020c0fb0027031417281c88023040405c855508ee000404a81d3036a04fc06381b3110e32c4005901b10d60f1c034849c801f003c04a8209037e00243af808d0112040436680fb0676004400080b908ee1554009876f0ec237b40b98ae5027e06cc20b800b0fa20f1c1cc88f48027040410481bf0012004405c855508ee03ec046800f012a1d7c044867b0082194c0098203035643f474380b30d7a02d400288cd015a01b456d40138112036c00480b908ee00043af80130166083c09f8cb10eee0724414805902aa087a009c67b011200243af801302a20722009c6530202002405c855508ee000405681bd004e014c0598013019a074c09f81b301fa2ccc46f4013801211dc0b986ff0bc20dd400981ad2a89014e004855508ee2b6c107813e808308240df8009002202e423b800101f6023400780950ebe022433d80d700a619cc02081070c4e09540ac40418caa080c0d590fd0dde3a1ca7e86bd016a001479d8041171e059c0b188cd0e0a1c1c2dc80a90105014e06b80530129004607d808d041206fc0078095011219ec0c180970de200440a581ab020e034493f80d700a7083c0048101019a01cc02991ba81a3060c00481010dfe03440b980f1019a01cc443883910f6540c8dd810c812f03ec0468089041206fc0c1800f0cf6040c0718655040606ac87e8b89034e06e474386bd03121bfc3828707171e00140b3815d02c604546d78083012e0c0a071c209037e040c07d808d0112060c007809500121d7c33d8107022e0164061927f01c604fc005c1d30015038e0b981c7042607c42d087971b0607ec071846b00824a0c098400b81ae033408d800a81871bfc38385b902e60414ae581a10185045e04a80090ebe040433d80f1035a083c06684790b96231c06b887f022e39cc056421382e61c0c622825f000a068439e41a7a4fe19541018ac30bc1004e0718013034d083e0bd81c880db01b40d641b3827e031caa2400f811a02242db8209037e19ec00782130c7a3d6411286b50bc244b40d98443041d06ce34986e90366063a061c0c304c9084e10481bf04d6036c3b0808d011216dc33d82130c862d5a109c00f041206fc13580db011a02242db80fb030203140e2cae5085a01ba007c08d011208240df867b0436003c0e2821d0d4d083e1ef8f3a838b08240df826b038a036a104c78f0cf607240ba8e8301f50556078810704ce09dc0ed80ad05be083c768823b0fd61082086c0d7022e02b2068c7070e0a1bfc0aa80d1021906e62dc83890bc106760cf8179053634b45b7819c82d716dc3218e7c81f3094c07c415980da03c2050c1ef0142440a068c291076a3bd4119816b0852327c24081591af212041da8027052216e41e58ff1175a1b9406883fb08a20f120accd750b1a0d42086c2911dea05ac1c884b909660f2c93f820901a103e61288044811b09cc07c81bf011a000c0c385bf021a06e20a7ce59040650d4365410d839219ec2df8159021a09e407d41299cb233d2086c7650eb604042c384770aaa418c3fd830701f6221c72c82e5214e406a046c5bf037209cc07c827b04fa09fc04684870481023613f81010aaa11dc0df8587039216fc0ac848f0eb6043443588491962406c0cf810b11ee0232086c55508ee06fc2c381c90b7e05643ad86850456127424c80d706ea053c0cf87fb110e406c094860d102a04320a7c3b30c8e1d9448580ad011602cc175841b004e35fc109410d88ee1d6c3fd888711e214c480d8673021a053c3ca427f8202155423b81bf0b0e16fc0ac875b02f21fec44386750a6109f62df82730372123c33d82790119093e172891b24221e3435b8b768483123c08081bd09f2035c3238240849b093c126800481d70bd4017934f04f203ac3c681411e5e096213cc2490f0e1e141288ae481a7044408380d31216035a139c5bf04f606e405c827181f608e65a781478eca0722098c317087904860b1812081f316fc13d81b90ec204c405c80f916d504c62df81b904f6051c09880cd040b05b40e441478ec2040c3d041318b7e056413d86b50262051c2df827b0d6a04c408080090aaa13940ac84790ebe08142e09544840b1ad404a8131115233720e2c7610cf61e1c17581c8828f1284004413388ee2402071c2f3127e0a440a3400f84c2083400787010266038c11c4133801e1da43b08133040a09c402a86bf038a44b2102c00f0ec21da4102827084b718dc4df863b146d0816130867b001e) (ReplayFast.packedGroup 6 0x96a015c19501dd00960b28007005a05dc2c181830f1e006c7ca80210b6e03dc13080090072000c012802b14b2240443c88d509862c9c1ce8613007500ae016816500360094001802104c200ac59387c9032900ae0b28009005a03dc003818300361e3c0d04025805a05940bb8583000e060c00d85b70302154c1308643123a007c11882b1004a1f244fa8a591342331c5244025836227ba00fc76116ad001e016816501f6001c03c876106361e847f78c41004a03dc130938500a6007c50680a9037a00aa00fc02d0ec20c6c3d08fef18824e1402984530d8e078c00f847b172204c45728f0f044610bc0e88c1d00d903ee0168165000e31043b0831b0f42114c7fd800502c6091c506816504c20094054802d01ee006c010802a800f059413080250152002400380fb14fa26fc53980ff023a292207fc4fb01c100ae41288d517921f2429e400782ca098401280a9005a03dc004801b004200ac33d832f003e001c3e48a7d01c226fa015c0a9004220940eb802b0ebe03fa015c8d5179200ac23c8268804b05940128127805a31043b0831b0f42114c0408fef0d8e4e140f081f724ee2b8c5b24081805a0a64620801b033604ba012c165001203ec0018261004a02043af802d01ee00e45398127149213ec23b905c824f03ec0b28025023b00b40c58a0c804b059413080fb13ea000c01680f7001200e400d817714e600841088a5908f21d7c6e688df117e23541ce80af164e268430981c3004a012c46b40fb823a03ec3e4808102ca00b407b8009007227bc5218a71207211dc6e688a9099904763e48165005a03ec0c58a0681f7000c0b28261005a006c00480f70f92008401c8a6f14a640e4314816081df266c4ea812714850306887802c817f030407780bf186606da077c515090e2ac2065c185005902c601682a708a90286658889b1052124c890407d88ee3932018c0310059019623c80b0805b03ec03e81a30356098400480cb000200e4016811d1bda0b4c0328a1708ee1d7c37e8b7f1595019608e80650f9a03ba032c07d034637b4032814303560024065826304b2028455940ef93de0474077807d034637b416981ab04c200e400480cb000211dc3af90e281df032c52140dd807200243c78f95002901f607d81a3019601f406e81b5018d03760658001034600240d5802d01ba052446a8133034d03760b381a70196068c03e81ab005a09840048001023a098c35a80dd22061d7c09482c103121d0a03ec1a3019601f406380ef023901f60d180090ebe068c00480cb035601f40d38477000200b426a81498292059a03ec1a3019601f406381a709f60544077c16d040101f60d180090ebe068c00481b9034e11dc0d5802d00721d840658001023a2e6435a816d02aa38e4077860300fa0b0455b41a78196069a0dcc1a300121d7c06581a30f1e3e540d5802d00721d84000811d17320c1c710872513c906ae0d580fa836b098c08e41b38ebe30020d0c8d50ebe00e40d041ab83461d8408e817329d905269168148834f1a045214173a3ca0bac0b9883316a506260c488d483433e546e64197849247941d280f8831300e4248417fa07212420b9c76505d61e1a0b4d4af044103863af80e082a7250c14a815280c713fc0314167929e03ea094c761173204a4117925708ce077a065c1a3023a032c0ff416188f241720acc9ff140646ec50541558ec223cc35a81290c922f740f88de303f256720a8cb09143904a63b08b9911e625bc578411f819a051446f411b94de18bc518410f931e39cc50140e38b0a161c52f40b58c5e28f203ace7109b501b603a890280bb02b403685370165000e0ed81dd021e038c03680f500061aa405a811b03a6047c0048197028a076c0ee810f0406038c036800f0eb6017404a86491f6e04a447788b50cf2100c01ac17d04061bbca7e8bb9085205a40b0803482531e5418388cc80bb047c00481970eb602d40ee80030d52035c08d81d30202051406680e300b9000e05a80d70236074c080811f0012065c0a280cd021e038c0ed81dd0eb6246c04a800300bb0e842fa88f10f5a1e5406d805d060e04a208fc0b503ba076c087811f01b6080c1338b9700b9048e12781c8823f02d40598719023605143ac81dd03b601b4071810f023e065c3d68100823f080c04e80430cc2192408f411b83ba043c05a820f016a046c0e441218696423419c878d16ee2e1208dc0b5021e07740ed820304ce046c5cb80da8237065c3b78122817f05f405f4115828214540128e130229043e0b2810f01c607748e3805c821f02d408780da80bb02d40e440198032016c02e40f580ce0b62076c7b313a902d605a826f13aa09844b040e380da02d40ed81dd01ea0124071826f04c244d44f040e383ba076c03680f504ce038c0768121017103b6071806d01ea055408081dd03b6012406d80090ab2054413382030236035c05a806b0396023c27c847701da55140818095028a071c423415583ba076c03680f5009205d20a8c0e304ce076c03680f503ba080c08d81210375012610180488243080c08d8121009205d2090c08f00123524081806b02760d5c941817b0e9e051408fc00b0129046e012866122b207640e7406d816a3bb403680b281eb0594071869d01ea004c0ee41178d3e05fc171835881eb02d4137826101ea278205fc0bf022b)))) (q (q (ReplayFast.packedGroup 6 0x22410181a50532014404a81190c9207ac58b80a700660c648d8835680a300b414c8017019a11d4009875b001e080c3598d9901ae074c330856515ca0f54618404f84e2004a01ac02d169e1c0c10182f51f1a015c34a801c8063003401682f5018900a600080b300061d6c06680ad0172022c23a86fd16fe31a200bc031002e00b410180690082061c3248665005100c60b28017005a049c00d81ac802f00b400982030082005c018868f0caa3e7401e8051006a01b201ec68f1d0e53f479d84290dfe42da01ac013002e00c432a868f090e00b47ce82031d0e2e3406785b71f6e05ac79d80b70079005e020802d04060bd415280f317022e5c1a7815b178e2d4c38188fd1cf6013c00b8153024100c60098041005a00c45a78765142600d4016801300622d3c3b280d4806b00b40098239006300c40478013008200b401a804900a2018c53c81bf150628f452783d700fe01d45ba8b5f04f211dc02f4075837e000c885874280c700b4a55802d002600d4024805100c600c403a8b7501a901d603f83d7011e000c3a188d50f66000c537817f13a9018e0188035005a004c024806300a302fc07a40358062004c02081bd00a201b433d8035037e278454189a715160a1c30b922d087e235201ac013008200c4028806d0d2e00b410186610aca2b9401a824901f21e22036c02d040619842b28ae505b21b2c3c6821903d2407201ac0351cbe1d7423b87b313aa266c58282872191016e30b89f3177e267a01ac013008200d2028c031011e004c0208051037e27845418a3d149e166c4d38a8b00fe142c60f8287011623542a9805a80a302f40de8031002600b4028806300ea01b4a55407584960924016829901960b0c12684db09b22dc409581f504a63a92036c03100fe023c001874311b22bf403689c713b24dcc422406d806201fc04780030e8623545e6806d13e255444ce406d806201fc04780030e8623545e4802d204209e2031c08f0112035c0dd800f012a186460785c280a300c4016805100c6032c06a4051811202cc06b80b9001e02b404a861900a1018ea55807f011e06f400187431986235202dcbc9179a40840b44041808200b2018c02d0026006c018802d169e1d9409681468063004c324802d040600c405d83b30aca121c572803d1f6e1bb42b68467000900f66258f61033100d605981bf01720404056875d004900c601694ab007a00b400982030c9200a4001801b011e00c402480d1049e246c7e58b5f0d523edc01a88cd060e016c4f08a83147a2fdc4fd405b96be282423b8dcd20c6235403181c0806300b410186490052006c01d803113c22a0c51e89fb0ebe2fda01dc03b005900c64a280ed0eba000c074847717ee00c201ec02d002602cc01e8049024500f6016801b037e004c3ad8101017202b4012803b849209e434b8b5301f2316a018c09f219100a614c811100523222009c00d005a004c0b2402b801a009e06581c8804b11dc048400d804a00b40b28007024a0bd401e80090f1e00340008259007e050409e915b269e02c413381bd004e3e54015805b000200ea015c00702ca00b401e8b2d024a00240068259013600ac0a082f5269e00fc0128ffb02ee081c7b0880a804f001c012802d02ca00f40928009001a096409e80b102824d3c17a803f22b62cb43b0809b090e00ac385802717160d841c180bd00ea13742d08c8a80571c1c2ea93ce804f00b40b2876100360094003812500121c2c5c582290bca02641d58373048a113412b400d804a00b40b28007006200341338291004e00ac0c58a0d129600840eb874311b22bf43e48242805700b40068291165a00f457981d903aa0bd47fd81771ec2202c3838463047d009e003802d02ca00341488b2d007a2bcc0ec81d509021e0409282f50ec2006c013879f28a201d42708fef095a322c9c7402783e2168418e93fe804b00b40b28007024a00f400482a5001a09640168165000e00f459682f5027100360168b2d035200f2003c02d02ca00243c7826101ee001c0c18025004e02a400680211f2a00ac02dc9bf167e2a12025c02d0ec20c6c0828fef0f4100ae0b28261005a03dc0038025004e02a40068021005623540c180dc801b05941308027015200940168007030603dc004800d137e29cc5428a4909f6011623b8b3e801b00b40b2876104c2009c0548025000e06040c180f7008a0c6c6208053001a07c42d081bd0ac2078c015837d06b501160168165004e0094003818301ee002401dc7c913de26e45389039148611dc1134027804a059401680070302154c0c180f704c200243c78039024e009c0108f95007627d45398a591492044c66389a100961d7c46f9545073a0fa495a403b82ca001c016812703061e3c0138f950042000c01280f704c20024134802a804f05940168007024e000c01281810aa6060c07b8261001200e401d802714e62a14524875f08ee231c56d8dcd16e6268446a849d05622c9c042866b008a043201dc02d0302060c27181bd07ae0ac402281151ced009e0b2812700060094130802700572c9c3e4820a804f00b40b28007030603dc004826908ee3952012c165005a001c0c08553030603dc130876100121e3c01c8ffb003605dc0108f950b06009418d8127020a016c0ae80230536009c07e802b046a1f244d08a490116329460a86131532) (ReplayFast.packedGroup 6 0x345f6868f0b6e18f40c6878d02be055a006c001005a01a40038291041a0074019801e800f000400e800d02f200b40348039000e067401280b90032022200ec001030e010409f4019805a000403480070072040437c800d02f2034c2aa803a801b000401680690ec241ea003c001007202b40008039005a001c11c80b8800f000401c80b3000a041c14181010a6e00ea000c00700260594003800125260722003c001000a003494989ad000a0064000800d007600b4949800700820bd46f68b2d16a6464c77889e30042281c504810f1ae2325a003c00d00024a4c50980010f6600349498a068003001c000801380560722000c007000209c40b24001800e00640788005020e00b400080b90026031c00e80090082006c015847701be02545af8226803b05940138007003a0722013c013018e001c05c80b3000a041c04480270012010423b93fb01bd009e00381bf0112040405c801309f2035c06381bd01660014083801901e205940b7825d0129004e00380b90052002423b8027005a0604000801901e20014083875f006a037c062822715ca02542168012806b00243af802d0302001c00c800500821a3c6f686a715ca0bdc04a842d011a194c005402b805a0b940c880c48053001c0e4802702ca0076347801c804f001c05c8027001211dc0048007011202cc0028107005a1d7c820802901bd009e00381bf02ca001c00c8089001e040401d80f1017202cc002810702de02543ad80010aaa11dc02e858710ee231c06b8b7310fe222424e85310a6a101c12e80cd023e162c1d38d31102e2152003c007005600b4347801d004e060c0964027800e00ac347801d04020004003802b0d1e007400c803b0006001401380410d4e01f44d68b3f1415009e013800700561a3c00e8a12804f1ecc0038027005700ac0168007169e1d9401a8d49007900d6016800710462d3a015c0070076023c003801900060014016803f004201f4015876103222d7c01a8ffb02ee2e6435a831f01ce113c5e08613156d00d68e58ab6805700d4015403f8056001c02080358032000c00287b31506271407f8a4e8057023c00c8003000a29bc4dc903913aa290c23b86310142038200cc02d005600641068291006a1d940e4802b005a00641068291006a1d943b0812c806b00cc016819711ba2cac084843104b100ce01682f51f1a3bd4038401f805a00bc002891101d5006601580190d1e00740e4802b00321a3c00e89c9005600640198027004200b401d80050e2602a400f8183019e1ecc52f89c5151611e459f401f80560064013868f003a00d431e85b7003e00f201ac027005a00ec0028035063606046f680c3038900ce019802b04c60064347801d007b1ecc509403581521c4c3d989c5149e2a2c2c98044806700ac00c80278d1e007450340258d1e00b400280971faa18f42db8b790632032459187010e06063c65788ad007e3ba40cc401d9d0600b200cc0cb005600641318a1301aa009a00cc0cb0032009c010808f005a00ac0028b5f003a1d8418d8d4904c22e6403e80a92396417200ec005003a2d7c01087b31506297c4f0886300ca271200ecb5f004229bc4dc8a5313aa0a140324019807600aa00bc02d030200340628ae5085a001402580138b6e01ba002c017000a05140bc8081027d001600c802d0026001434786551f3a080c7438b8d04f200f40198565009e2b9412b8ded0f0e1e3403687010e06029412c92cb1f6e2ca409b8c4b010500660168013000a1a3c32a8f9d04063a1c14c831700a20d5c37f8c8715c9001600c802d0026005c00e8033000a033452f8a5314aa27ac4e88009032235245af8a3f004a2fdc4cb8049145900ce016806100c50016009801d00be11e40168017011e000c0198021006a1d840c8826116be001402b8177173206bc578405780fe4172002c013003a017c016803503222d7c1308d49002e00cc0108003011e11e410186610aca310c572804f00b6015c7fd81771ec2001202bcdcd11aa015a02dca6f148a27c45f5899c80af1d0c916805b148d013e0168049809203d201ac0170066008400e8003011e004c00c805f08f200b45418a7901c61d7c4638dcd10fe2354ad98743009203d405a40338026006401681bf005306440e4401d803200b40098203002e0a640148a5f0032005c009802d04060a6401481bf1506015c5458617003a29e40718171026a013c23c8b5f00660bd468e803501e60d3c527831716a621447438661147900ce009804f16be11e402b8a8b037e00b410189e11b9a22fc46f88d501560e843a18c33147a0a1c33089a700921b2a014c02d0ec207bc18d8e6902090076009804f16f6006600c87b3005a00a40098765169e20ac00b805f00fa1d7401980130f1e018c4ea8003011e006400b8021005a373486488d5160a1d0c02482b1003a046a031c02d04060bd41528b8101e60d3c5cb815b16a60074090405f8076004a00ec02d040619842b280f515ca007202bc02d0532080c3248b1700a300b40288ae50d2a44143c24051879e00b2027c02d05320b941878c30806700b4009829904062e5c014c0d5003302240278033002e014404a8013005a07243b281730052012400c824e80a3005c06680b9002600b4007878f0bd61acc6cc80d70cc207243b2814f02e601240144033809e02e40008013005a)) (q (ReplayFast.packedGroup 5 0x340058049007a018c0038019001200c40808559019a11e400780f10b7e025400a8005007621e4329888711ce39cc00081b31a3202b4202810b05a6014c00882cb071e146c023400780c600f400682610012002c0248021002601f400e8025005a00cc01485550b0a331c017801f00561d3c003401f804a16140198b3f006a00fc011805b060e195410182b101ea019c7358056803b003400e874f00a50076006800900c6004c01e801d00a201f401080490f7e2cfc4dc401d80160034004801d00a620ac2ae87bf00aa021c0d8401d8086014a009c06300420034004800b0092007c012802908f2161400e802b009a004c02e8027004621fc31d88db0e850076006803d0012018c01284790016012400a8035106e016c0f2801c803f018c010800d0012002c024801f0e9e013400980610e861efc4dc863b1461007e024800b001a0024031803d006e012c00f8043009d007e0288049003e1efc52989ef00ee28c2021c3150caa080c158809d022e010a01bc063006e0124006800900c600f4027c0210f7e013c02a8087133602bc02f403780160e3c329851b006e024c79e4063801a05b4029403d807a0032030c0d91405012e010804b0e861efc10a404b91a6304c0ac8a06807b0164029401f8c4a188c4d8400b803e003400580410037005c1028019027d002e020800f0206040401880090ab2012c10280cd08f200f400d888911c606cc68c810b05a60b1c0294005800a002a008c00500210006000807280b3000402c405f800a22fa02ec0010799016e00091f480af000409d4055800207f2029c00103e5014600081ec809f00040e6404b8002064a024c0010295011600092828083000402a403f800a365a01ec005118d00ee00287fa806b001446f4033800227e2018c00101b500be00089a4805b0004526402b80022a22014c00114ed009e0008a3a804b000452e40238002270a00fc00100aa00040068261003e07cc000814d001205ec02c807a803f00040068055029a1d3c0f9401d800208f200dc001000a064c65840198e9e072200bc0010299004e32486b501ca080c37f959d0dda11143cf400d800205d2003c001142100160358001800200e400380050062067c10680c1039100160008039000a004c0c34005803200140038001005a006c00b8144800b000401c800d015a00140038001005a061c0d68053027d00160008039001a02b40038005005a00643b0801b1ff6051414d831b020a05f4011400d800200e40598089000a041c141800d0033001c0b2400d800a000401c8107000e037c378802d018a0b4c6e59004800f00040168069003a001c17a802f0522) (q (ReplayFast.packedGroup 1 0x724006800100060c6c02c826104ce0a1c054820316ca011402b800513361efc017400584060bcc5b3809d15ba039a000c00d000200e400d4001802e) (ReplayFast.packedGroup 0 0x17001a014c0518041002e0004001800d00b2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2431402 : (runProg 6 (evenMask 217) (s2431402,get4 s2431402 0) p2431402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h64 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2431402 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1204,(R Z4079 u29 29),Z1204,Z1204⟩,Z1851,Z2630⟩,⟨⟨(R u65 Z412 65),Z3724,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1388,Z4151,Z1388,Z1388⟩,(R u121 Z2100 121),(R u53 Z2756 53)⟩,⟨⟨Z575,Z3908,Z575,Z575⟩,Z1531,Z2238,(R u121 Z2940 121)⟩,⟨⟨(R Z787 u112 112),Z4011,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1721,(R Z2381 u112 112),Z3194⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3510,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1292 u25 25),Z4096,(R Z1292 u25 25),(R Z1292 u25 25)⟩,(R u70 Z1938 70),Z2654⟩,⟨⟨Z466,Z3780,Z466,Z466⟩,Z1410,Z2143,(R Z2802 u117 117)⟩,⟨⟨(R Z630 u69 69),Z3942,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1571,(R Z2270 u112 112),Z2972⟩,⟨⟨(R Z947 u81 81),Z4028,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1754,Z2427,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3598,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1321 u122 122),Z4114,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2676⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,Z1457,Z2185,Z2850⟩,⟨⟨(R u70 Z677 70),Z3976,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u64 Z1591 64),Z2315,(R u64 Z3070 64)⟩,⟨⟨Z990,Z4045,Z990,Z990⟩,Z1796,Z2553,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3660,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1372 u123 123),(R Z4132 u112 112),(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2035,Z2692⟩,⟨⟨Z554,Z3868,Z554,Z554⟩,Z1509,(R Z2222 u123 123),Z2901⟩,⟨⟨(R u71 Z726 71),Z3993,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1670 65),Z2340,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z1144 71),Z4062,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1827,(R Z2588 u122 122),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3434,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1213,(R Z4083 u29 29),Z1213,Z1213⟩,Z1879,(R Z2641 u123 123)⟩,⟨⟨Z434,Z3739,Z434,Z434⟩,⟨Z1392,Z4156,Z1392,Z1392⟩,(R u121 Z2107 121),Z2764⟩,⟨⟨Z579,Z3916,Z579,Z579⟩,Z1540,Z2242,(R u121 Z2944 121)⟩,⟨⟨Z884,Z4015,Z884,Z884⟩,Z1727,Z2388,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨Z189,Z3563,Z189,Z189⟩,⟨Z1297,Z4101,Z1297,Z1297⟩,(R u70 Z1946 70),Z2658⟩,⟨⟨Z473,Z3786,Z473,Z473⟩,Z1414,Z2150,Z2806⟩,⟨⟨(R u6 Z638 6),Z3950,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1576,(R Z2275 u112 112),(R u57 Z3003 57)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4032,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,Z1773,(R Z2432 u112 112),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3620,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1346 u19 19) u25 25),Z4119,(R (R Z1346 u19 19) u25 25),(R (R Z1346 u19 19) u25 25)⟩,(R u71 Z1997 71),Z2680⟩,⟨⟨Z519,Z3839,Z519,Z519⟩,(R Z1476 u85 85),Z2195,(R Z2856 u117 117)⟩,⟨⟨(R u7 Z691 7),Z3981,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1615,Z2324,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z1000,(R Z4049 u29 29),Z1000,Z1000⟩,Z1800,(R (R Z2565 u18 18) u49 49),(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3696,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1376,Z4137,Z1376,Z1376⟩,Z2049,Z2696⟩,⟨⟨Z560,Z3877,Z560,Z560⟩,Z1513,Z2226,Z2908⟩,⟨⟨(R u71 Z732 71),Z3997,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1679 65),Z2360,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z1156 71),Z4066,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,(R Z2593 u122 122),Z3355⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3441,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u121 Z1252 121),(R Z4088 u29 29),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R Z1901 u69 69) u117 117),(R Z2646 u123 123)⟩,⟨⟨Z450,Z3759,Z450,Z450⟩,⟨Z1402,Z4164,Z1402,Z1402⟩,Z2126,Z2791⟩,⟨⟨Z612,(R Z3924 u112 112),Z612,Z612⟩,Z1562,Z2253,(R u57 Z2949 57)⟩,⟨⟨(R Z894 u81 81),Z4019,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1736,Z2401,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3569,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,⟨Z1303,(R Z4105 u112 112),Z1303,Z1303⟩,(R u70 Z1951 70),Z2662⟩,⟨⟨Z493,Z3792,Z493,Z493⟩,Z1418,Z2161,Z2812⟩,⟨⟨(R u70 Z661 70),Z3958,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1582,Z2297,(R u57 Z3013 57)⟩,⟨⟨(R Z977 u18 18),Z4036,(R Z977 u18 18),(R Z977 u18 18)⟩,Z1778,(R u64 Z2445 64),(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3644,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1351,Z4123,Z1351,Z1351⟩,(R u71 Z2003 71),Z2684⟩,⟨⟨Z526,Z3854,Z526,Z526⟩,(R Z1480 u85 85),Z2203,(R u64 Z2868 64)⟩,⟨⟨(R u7 Z703 7),Z3985,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1621,Z2328,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u70 Z1095 70),Z4053,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1814,Z2571,(R u64 Z3286 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3712,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1380,(R Z4141 u112 112),Z1380,Z1380⟩,(R Z2063 u112 112),(R u53 Z2702 53)⟩,⟨⟨Z564,Z3883,Z564,Z564⟩,Z1518,Z2230,(R u57 Z2914 57)⟩,⟨⟨Z751,Z4001,Z751,Z751⟩,(R u65 Z1685 65),Z2365,(R u64 Z3160 64)⟩,⟨⟨Z1190,Z4070,Z1190,Z1190⟩,Z1839,(R (R Z2618 u19 19) u49 49),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3469,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1263 u81 81),Z4092,(R Z1263 u81 81),(R Z1263 u81 81)⟩,(R u6 Z1909 6),Z2650⟩,⟨⟨Z457,Z3763,Z457,Z457⟩,Z1406,Z2138,Z2796⟩,⟨⟨Z622,Z3934,Z622,Z622⟩,Z1566,Z2263,(R u57 Z2953 57)⟩,⟨⟨Z931,Z4023,Z931,Z931⟩,Z1744,Z2421,Z3252⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3575,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1317 u122 122),Z4110,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1971 7),Z2666⟩,⟨⟨Z503,Z3806,Z503,Z503⟩,Z1422,(R Z2168 u122 122),Z2839⟩,⟨⟨(R u70 Z670 70),Z3966,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1586,Z2304,(R u64 Z3057 64)⟩,⟨⟨Z982,(R Z4040 u112 112),Z982,Z982⟩,Z1786,(R u121 Z2522 121),(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3653,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1360,Z4128,Z1360,Z1360⟩,Z2016,Z2688⟩,⟨⟨Z550,Z3862,Z550,Z550⟩,Z1500,(R Z2217 u123 123),Z2889⟩,⟨⟨(R u71 Z717 71),Z3989,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1636 u128 128),Z2332,(R u57 Z3111 57)⟩,⟨⟨(R u70 Z1102 70),Z4057,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1823,Z2579,Z3333⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3718,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1384,(R Z4146 u112 112),Z1384,Z1384⟩,(R u57 Z2076 57),(R u53 (R Z2721 u49 49) 53)⟩,⟨⟨Z568,Z3901,Z568,Z568⟩,Z1523,Z2234,(R u57 Z2921 57)⟩,⟨⟨Z763,Z4007,Z763,Z763⟩,Z1710,(R Z2377 u112 112),Z3178⟩,⟨⟨Z1196,Z4075,Z1196,Z1196⟩,Z1847,Z2623,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1207,(R Z4080 u29 29),Z1207,Z1207⟩,Z1852,Z2632⟩,⟨⟨Z417,Z3733,Z417,Z417⟩,⟨Z1389,Z4152,Z1389,Z1389⟩,(R u121 Z2102 121),(R u53 Z2758 53)⟩,⟨⟨Z576,Z3910,Z576,Z576⟩,Z1532,Z2239,(R u121 Z2941 121)⟩,⟨⟨(R Z789 u112 112),Z4012,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1722,Z2382,Z3204⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3512,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1293 u18 18) u25 25),Z4098,(R (R Z1293 u18 18) u25 25),(R (R Z1293 u18 18) u25 25)⟩,(R u70 Z1940 70),Z2655⟩,⟨⟨Z468,Z3782,Z468,Z468⟩,Z1411,Z2144,(R Z2803 u117 117)⟩,⟨⟨(R Z632 u69 69),Z3944,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1572,(R Z2271 u112 112),(R u57 Z3000 57)⟩,⟨⟨(R Z950 u81 81),Z4029,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1763,(R Z2429 u112 112),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3602,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1322,(R Z4115 u112 112),Z1322,Z1322⟩,(R u71 Z1991 71),Z2677⟩,⟨⟨Z512,Z3833,Z512,Z512⟩,Z1460,Z2191,(R Z2853 u117 117)⟩,⟨⟨(R u70 Z679 70),Z3978,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1595,Z2317,Z3076⟩,⟨⟨Z994,Z4046,Z994,Z994⟩,Z1797,(R Z2562 u49 49),(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3689,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1373 u123 123),Z4133,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2038,Z2693⟩,⟨⟨Z555,Z3873,Z555,Z555⟩,Z1510,Z2223,Z2904⟩,⟨⟨(R u71 Z727 71),Z3994,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u65 Z1673 65),Z2341,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z1146 71),(R Z4063 u29 29),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,(R Z2589 u122 122),Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3436,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1214,(R Z4084 u29 29),Z1214,Z1214⟩,Z1880,(R Z2642 u123 123)⟩,⟨⟨Z437,Z3749,Z437,Z437⟩,⟨Z1393,Z4157,Z1393,Z1393⟩,(R u121 Z2109 121),Z2765⟩,⟨⟨Z580,Z3918,Z580,Z580⟩,Z1541,Z2243,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z886,Z4016,Z886,Z886⟩,Z1730,Z2389,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z190,Z3564,Z190,Z190⟩,⟨Z1298,Z4102,Z1298,Z1298⟩,(R u70 Z1947 70),Z2659⟩,⟨⟨Z474,Z3787,Z474,Z474⟩,Z1415,Z2154,(R u53 Z2807 53)⟩,⟨⟨(R u6 Z641 6),(R Z3952 u29 29),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1578,Z2276,(R u57 Z3010 57)⟩,⟨⟨(R (R Z974 u18 18) u19 19),Z4033,(R (R Z974 u18 18) u19 19),(R (R Z974 u18 18) u19 19)⟩,Z1774,(R Z2433 u112 112),(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3633,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,⟨(R Z1347 u19 19),Z4120,(R Z1347 u19 19),(R Z1347 u19 19)⟩,(R u71 Z1999 71),Z2681⟩,⟨⟨Z521,Z3840,Z521,Z521⟩,Z1477,Z2196,(R Z2858 u117 117)⟩,⟨⟨(R u7 Z695 7),Z3982,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1616,Z2325,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z1001,Z4050,Z1001,Z1001⟩,Z1801,(R (R Z2566 u18 18) u49 49),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3707,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1377,Z4138,Z1377,Z1377⟩,(R Z2059 u112 112),Z2697⟩,⟨⟨Z561,Z3880,Z561,Z561⟩,Z1514,Z2227,(R Z2909 u128 128)⟩,⟨⟨Z735,Z3998,Z735,Z735⟩,(R u65 Z1681 65),Z2361,(R u121 Z3150 121)⟩,⟨⟨(R Z1158 u85 85),Z4067,(R Z1158 u85 85),(R Z1158 u85 85)⟩,Z1833,Z2594,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3443,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u121 Z1255 121),(R Z4089 u29 29),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R Z1902 u69 69) u117 117),Z2647⟩,⟨⟨Z451,Z3760,Z451,Z451⟩,⟨Z1403,Z4165,Z1403,Z1403⟩,Z2132,Z2792⟩,⟨⟨Z616,Z3926,Z616,Z616⟩,Z1563,Z2257,(R u57 Z2950 57)⟩,⟨⟨(R Z895 u81 81),Z4020,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1741,Z2406,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3570,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1306,Z4106,Z1306,Z1306⟩,Z1952,Z2663⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3801,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1419,(R Z2164 u122 122),(R u53 Z2817 53)⟩,⟨⟨(R u70 Z664 70),Z3960,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1583,Z2298,(R u57 Z3014 57)⟩,⟨⟨Z978,Z4037,Z978,Z978⟩,Z1780,(R u64 Z2449 64),(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3645,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1353,(R Z4124 u112 112),Z1353,Z1353⟩,(R u71 Z2004 71),Z2685⟩,⟨⟨Z527,Z3858,Z527,Z527⟩,Z1481,Z2205,Z2882⟩,⟨⟨(R u7 Z704 7),Z3986,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1624,Z2329,Z3105⟩,⟨⟨(R u70 Z1097 70),Z4054,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1815,Z2573,Z3320⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3713,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1381,(R Z4143 u112 112),Z1381,Z1381⟩,Z2064,(R u53 Z2703 53)⟩,⟨⟨Z565,Z3885,Z565,Z565⟩,Z1519,Z2231,(R u57 Z2915 57)⟩,⟨⟨Z752,Z4002,Z752,Z752⟩,Z1687,Z2372,(R u64 Z3169 64)⟩,⟨⟨Z1191,Z4071,Z1191,Z1191⟩,Z1840,(R Z2619 u19 19),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1269,Z4093,Z1269,Z1269⟩,(R u6 Z1912 6),Z2651⟩,⟨⟨Z459,Z3775,Z459,Z459⟩,Z1407,Z2139,Z2797⟩,⟨⟨Z625,Z3936,Z625,Z625⟩,Z1567,Z2264,(R u57 Z2954 57)⟩,⟨⟨Z933,(R Z4024 u112 112),Z933,Z933⟩,Z1745,Z2422,Z3253⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3577,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1318 u122 122),Z4111,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1976 7),Z2667⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,Z1426,(R Z2169 u122 122),Z2840⟩,⟨⟨(R u70 Z673 70),Z3968,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1587,Z2305,(R u64 Z3058 64)⟩,⟨⟨Z985,Z4041,Z985,Z985⟩,Z1789,(R u121 Z2528 121),(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3654,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1365,Z4129,Z1365,Z1365⟩,Z2017,Z2689⟩,⟨⟨Z551,Z3863,Z551,Z551⟩,(R (R Z1502 u22 22) u29 29),(R Z2219 u123 123),Z2892⟩,⟨⟨(R u71 Z720 71),Z3990,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1637 u128 128),Z2333,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u70 Z1103 70),Z4059,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1824,Z2580,Z3335⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3719,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1385,Z4147,Z1385,Z1385⟩,(R u121 Z2093 121),Z2753⟩,⟨⟨Z569,Z3902,Z569,Z569⟩,Z1525,Z2235,(R u57 Z2924 57)⟩,⟨⟨Z768,Z4008,Z768,Z768⟩,(R (R Z1716 u2 2) u33 33),(R Z2378 u112 112),Z3183⟩,⟨⟨Z1198,Z4076,Z1198,Z1198⟩,Z1848,Z2624,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1210,(R Z4081 u29 29),Z1210,Z1210⟩,(R u53 Z1860 53),Z2636⟩,⟨⟨Z421,Z3735,Z421,Z421⟩,⟨Z1390,Z4154,Z1390,Z1390⟩,(R u121 Z2104 121),(R u53 Z2759 53)⟩,⟨⟨Z577,(R Z3912 u29 29),Z577,Z577⟩,Z1533,Z2240,(R u121 Z2942 121)⟩,⟨⟨(R Z790 u112 112),Z4013,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1724,Z2383,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z187,Z3514,Z187,Z187⟩,⟨(R (R Z1294 u18 18) u25 25),Z4099,(R (R Z1294 u18 18) u25 25),(R (R Z1294 u18 18) u25 25)⟩,(R u70 Z1941 70),Z2656⟩,⟨⟨Z469,Z3783,Z469,Z469⟩,Z1412,Z2145,(R Z2804 u117 117)⟩,⟨⟨Z633,Z3946,Z633,Z633⟩,Z1573,(R Z2272 u112 112),(R u57 Z3001 57)⟩,⟨⟨Z951,Z4030,Z951,Z951⟩,(R (R Z1768 u3 3) u33 33),(R Z2430 u112 112),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3610,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1344 u19 19) u25 25),Z4116,(R (R Z1344 u19 19) u25 25),(R (R Z1344 u19 19) u25 25)⟩,(R u71 Z1993 71),Z2678⟩,⟨⟨Z513,Z3835,Z513,Z513⟩,Z1466,Z2193,(R Z2854 u117 117)⟩,⟨⟨Z682,Z3979,Z682,Z682⟩,(R u64 Z1607 64),Z2318,Z3098⟩,⟨⟨Z998,Z4047,Z998,Z998⟩,Z1798,(R (R Z2563 u18 18) u49 49),(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3690,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1374 u123 123),Z4134,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2040,Z2694⟩,⟨⟨Z556,Z3875,Z556,Z556⟩,Z1511,Z2224,(R Z2906 u128 128)⟩,⟨⟨(R u71 Z729 71),Z3995,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1675 65),Z2342,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z1153 71),Z4064,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1830,(R Z2591 u122 122),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u121 Z1246 121),(R Z4086 u29 29),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1883,(R Z2644 u123 123)⟩,⟨⟨Z440,Z3750,Z440,Z440⟩,⟨Z1394,Z4162,Z1394,Z1394⟩,Z2112,Z2770⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z3920,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,(R (R Z1558 u23 23) u29 29),Z2251,(R u57 Z2947 57)⟩,⟨⟨Z889,Z4017,Z889,Z889⟩,Z1731,Z2394,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3566,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1300,Z4103,Z1300,Z1300⟩,(R u70 Z1949 70),Z2660⟩,⟨⟨Z480,Z3789,Z480,Z480⟩,Z1416,Z2156,(R u53 Z2808 53)⟩,⟨⟨(R u6 Z650 6),Z3954,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1579,Z2277,(R u57 Z3011 57)⟩,⟨⟨(R (R Z975 u18 18) u19 19),(R Z4034 u29 29),(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,Z1775,Z2434,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3637,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1349,Z4121,Z1349,Z1349⟩,(R u71 Z2000 71),Z2682⟩,⟨⟨Z522,Z3841,Z522,Z522⟩,(R Z1478 u85 85),Z2200,Z2859⟩,⟨⟨(R u7 Z697 7),Z3983,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1618,Z2326,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z1002,Z4051,Z1002,Z1002⟩,Z1803,Z2568,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3708,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1378,Z4139,Z1378,Z1378⟩,(R Z2061 u112 112),Z2698⟩,⟨⟨Z562,Z3881,Z562,Z562⟩,Z1516,Z2228,(R Z2910 u128 128)⟩,⟨⟨Z739,(R Z3999 u112 112),Z739,Z739⟩,(R u65 Z1682 65),Z2362,(R Z3155 u117 117)⟩,⟨⟨Z1163,Z4068,Z1163,Z1163⟩,Z1836,(R Z2615 u49 49),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1258 121),Z4090,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R (R Z1903 u69 69) u117 117),Z2648⟩,⟨⟨Z453,Z3761,Z453,Z453⟩,⟨Z1404,Z4166,Z1404,Z1404⟩,Z2135,Z2793⟩,⟨⟨Z618,Z3928,Z618,Z618⟩,Z1564,Z2258,(R u57 Z2951 57)⟩,⟨⟨(R Z896 u81 81),Z4021,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1742,Z2419,Z3237⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3572,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1307,Z4107,Z1307,Z1307⟩,(R u7 Z1962 7),Z2664⟩,⟨⟨(R (R Z496 u3 3) u9 9),Z3803,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,Z1420,(R Z2166 u122 122),Z2837⟩,⟨⟨(R u70 Z667 70),Z3962,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1584,Z2299,(R u57 Z3015 57)⟩,⟨⟨Z979,Z4038,Z979,Z979⟩,Z1783,Z2457,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3651,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1354,Z4125,Z1354,Z1354⟩,Z2005,Z2686⟩,⟨⟨Z529,Z3859,Z529,Z529⟩,Z1493,Z2211,Z2886⟩,⟨⟨(R u7 Z706 7),(R Z3987 u29 29),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1634,Z2330,(R u57 Z3106 57)⟩,⟨⟨(R u70 Z1099 70),(R Z4055 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1818,Z2574,Z3328⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3715,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1382,(R Z4144 u112 112),Z1382,Z1382⟩,(R u57 Z2067 57),(R u53 (R u21 Z2710 21) 53)⟩,⟨⟨Z566,Z3888,Z566,Z566⟩,Z1520,Z2232,(R u57 Z2917 57)⟩,⟨⟨Z758,Z4003,Z758,Z758⟩,Z1693,Z2374,(R u64 Z3172 64)⟩,⟨⟨Z1193,Z4073,Z1193,Z1193⟩,Z1841,(R (R Z2620 u19 19) u49 49),Z3382⟩⟩⟩,⟨⟨⟨⟨Z141,Z3508,Z141,Z141⟩,⟨(R (R Z1290 u18 18) u25 25),(R Z4094 u112 112),(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,(R u6 Z1918 6),Z2652⟩,⟨⟨Z460,Z3776,Z460,Z460⟩,Z1408,Z2140,(R Z2800 u117 117)⟩,⟨⟨(R Z627 u69 69),Z3938,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1569,Z2265,(R u57 Z2955 57)⟩,⟨⟨Z942,Z4025,Z942,Z942⟩,Z1746,Z2424,Z3257⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3578,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1319 u122 122),Z4112,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1977 7),Z2674⟩,⟨⟨Z506,Z3827,Z506,Z506⟩,Z1427,Z2170,Z2841⟩,⟨⟨(R u70 Z674 70),Z3972,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1589,Z2306,(R u64 Z3059 64)⟩,⟨⟨Z986,Z4042,Z986,Z986⟩,Z1794,(R (R Z2537 u81 81) u117 117),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3656,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1370 u123 123),Z4130,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2028,Z2690⟩,⟨⟨Z552,Z3864,Z552,Z552⟩,(R (R Z1505 u22 22) u29 29),(R Z2220 u123 123),Z2897⟩,⟨⟨(R u71 Z721 71),Z3991,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1638 u128 128),Z2335,(R u57 Z3117 57)⟩,⟨⟨(R Z1105 u85 85),Z4060,(R Z1105 u85 85),(R Z1105 u85 85)⟩,Z1825,Z2583,Z3337⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3721,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1386,Z4149,Z1386,Z1386⟩,(R u121 Z2096 121),(R u53 Z2754 53)⟩,⟨⟨Z571,Z3904,Z571,Z571⟩,Z1526,Z2236,(R u57 (R (R Z2929 u25 25) u49 49) 57)⟩,⟨⟨Z771,Z4009,Z771,Z771⟩,(R (R Z1718 u2 2) u33 33),(R Z2379 u112 112),Z3192⟩,⟨⟨Z1200,(R Z4077 u29 29),Z1200,Z1200⟩,Z1849,Z2626,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1212,(R (R Z4082 u29 29) u112 112),Z1212,Z1212⟩,(R u53 Z1866 53),Z2639⟩,⟨⟨Z433,Z3737,Z433,Z433⟩,⟨Z1391,Z4155,Z1391,Z1391⟩,(R u121 Z2106 121),(R u53 Z2761 53)⟩,⟨⟨Z578,Z3914,Z578,Z578⟩,Z1534,Z2241,(R u121 Z2943 121)⟩,⟨⟨Z882,Z4014,Z882,Z882⟩,Z1725,Z2385,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨Z188,Z3515,Z188,Z188⟩,⟨Z1296,Z4100,Z1296,Z1296⟩,(R u70 Z1944 70),Z2657⟩,⟨⟨Z472,Z3784,Z472,Z472⟩,Z1413,Z2148,Z2805⟩,⟨⟨(R u6 Z635 6),Z3948,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1575,(R Z2274 u112 112),(R u57 Z3002 57)⟩,⟨⟨(R (R Z972 u18 18) u19 19),Z4031,(R (R Z972 u18 18) u19 19),(R (R Z972 u18 18) u19 19)⟩,(R (R Z1769 u3 3) u33 33),(R Z2431 u112 112),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3613,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1345 u25 25),Z4117,(R Z1345 u25 25),(R Z1345 u25 25)⟩,(R u71 Z1994 71),Z2679⟩,⟨⟨Z516,Z3837,Z516,Z516⟩,(R Z1475 u85 85),Z2194,(R Z2855 u117 117)⟩,⟨⟨Z686,Z3980,Z686,Z686⟩,Z1614,Z2323,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z999,Z4048,Z999,Z999⟩,Z1799,(R (R Z2564 u18 18) u49 49),(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3691,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1375,Z4136,Z1375,Z1375⟩,Z2043,Z2695⟩,⟨⟨Z557,Z3876,Z557,Z557⟩,Z1512,Z2225,(R Z2907 u128 128)⟩,⟨⟨(R u71 Z730 71),Z3996,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1676 65),Z2353,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z1155 71),Z4065,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1831,(R Z2592 u122 122),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u121 Z1249 121),(R Z4087 u29 29),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,(R Z2645 u123 123)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3758,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,⟨Z1395,Z4163,Z1395,Z1395⟩,Z2117,Z2790⟩,⟨⟨Z607,Z3922,Z607,Z607⟩,Z1561,Z2252,(R u57 Z2948 57)⟩,⟨⟨(R Z892 u81 81),(R Z4018 u29 29),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1733,Z2399,Z3211⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3568,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1301,Z4104,Z1301,Z1301⟩,(R u70 Z1950 70),Z2661⟩,⟨⟨Z484,Z3791,Z484,Z484⟩,Z1417,Z2158,Z2811⟩,⟨⟨(R u6 Z651 6),Z3956,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1581,Z2281,(R u57 Z3012 57)⟩,⟨⟨(R Z976 u19 19),Z4035,(R Z976 u19 19),(R Z976 u19 19)⟩,Z1777,(R u64 Z2443 64),(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3641,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1350,Z4122,Z1350,Z1350⟩,(R u71 Z2002 71),Z2683⟩,⟨⟨Z525,Z3847,Z525,Z525⟩,(R Z1479 u85 85),Z2201,(R u64 Z2861 64)⟩,⟨⟨(R u7 Z700 7),Z3984,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1619,Z2327,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z1003,Z4052,Z1003,Z1003⟩,Z1812,Z2570,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3710,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1379,(R Z4140 u112 112),Z1379,Z1379⟩,(R Z2062 u112 112),Z2699⟩,⟨⟨Z563,Z3882,Z563,Z563⟩,Z1517,Z2229,(R Z2911 u128 128)⟩,⟨⟨Z749,(R Z4000 u112 112),Z749,Z749⟩,(R u65 Z1684 65),Z2363,Z3158⟩,⟨⟨Z1181,(R Z4069 u112 112),Z1181,Z1181⟩,Z1837,(R (R Z2616 u19 19) u49 49),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3449,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1261 121),Z4091,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1905,Z2649⟩,⟨⟨Z454,Z3762,Z454,Z454⟩,⟨Z1405,Z4167,Z1405,Z1405⟩,Z2137,Z2794⟩,⟨⟨Z619,Z3932,Z619,Z619⟩,Z1565,Z2259,(R u57 Z2952 57)⟩,⟨⟨Z929,Z4022,Z929,Z929⟩,Z1743,Z2420,Z3251⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3574,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1312,Z4109,Z1312,Z1312⟩,(R u7 Z1965 7),Z2665⟩,⟨⟨Z501,Z3805,Z501,Z501⟩,Z1421,(R Z2167 u122 122),Z2838⟩,⟨⟨(R u70 Z668 70),(R Z3964 u112 112),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1585,Z2303,Z3052⟩,⟨⟨Z980,Z4039,Z980,Z980⟩,Z1784,(R u121 Z2516 121),(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3652,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1356,Z4126,Z1356,Z1356⟩,Z2011,Z2687⟩,⟨⟨Z544,Z3861,Z544,Z544⟩,Z1494,Z2214,Z2888⟩,⟨⟨(R u71 Z714 71),(R Z3988 u29 29),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1635 u128 128),Z2331,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u70 Z1100 70),Z4056,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1820,Z2577,Z3331⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3716,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1383,(R Z4145 u112 112),Z1383,Z1383⟩,(R u57 Z2070 57),(R u53 (R u21 Z2716 21) 53)⟩,⟨⟨Z567,Z3898,Z567,Z567⟩,Z1522,Z2233,(R u57 Z2919 57)⟩,⟨⟨Z760,Z4004,Z760,Z760⟩,Z1707,(R Z2376 u112 112),(R u64 Z3173 64)⟩,⟨⟨Z1194,Z4074,Z1194,Z1194⟩,Z1846,Z2621,Z3384⟩⟩⟩,⟨⟨⟨⟨Z161,Z3509,Z161,Z161⟩,⟨(R (R Z1291 u18 18) u25 25),Z4095,(R (R Z1291 u18 18) u25 25),(R (R Z1291 u18 18) u25 25)⟩,(R u70 Z1935 70),Z2653⟩,⟨⟨Z463,Z3778,Z463,Z463⟩,Z1409,Z2141,(R Z2801 u117 117)⟩,⟨⟨(R Z628 u69 69),Z3941,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1570,Z2269,(R u57 Z2956 57)⟩,⟨⟨(R Z945 u81 81),Z4026,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1751,Z2425,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3579,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1320 u122 122),Z4113,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1978 7),Z2675⟩,⟨⟨Z507,Z3828,Z507,Z507⟩,Z1455,Z2181,Z2849⟩,⟨⟨(R u70 Z676 70),Z3974,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1590,Z2311,(R u64 Z3065 64)⟩,⟨⟨Z988,Z4044,Z988,Z988⟩,Z1795,Z2541,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3658,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1371 u123 123),Z4131,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2034,Z2691⟩,⟨⟨Z553,Z3866,Z553,Z553⟩,Z1508,(R Z2221 u123 123),Z2898⟩,⟨⟨(R u71 Z723 71),Z3992,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1639 u128 128),Z2336,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u71 Z1142 71),Z4061,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1826,Z2586,Z3339⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3722,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1387,Z4150,Z1387,Z1387⟩,(R u121 Z2098 121),(R u53 Z2755 53)⟩,⟨⟨Z574,Z3906,Z574,Z574⟩,Z1528,Z2237,(R u121 Z2939 121)⟩,⟨⟨Z777,Z4010,Z777,Z777⟩,Z1720,Z2380,Z3193⟩,⟨⟨Z1202,(R Z4078 u29 29),Z1202,Z1202⟩,Z1850,Z2627,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2431402 ok2431402)
