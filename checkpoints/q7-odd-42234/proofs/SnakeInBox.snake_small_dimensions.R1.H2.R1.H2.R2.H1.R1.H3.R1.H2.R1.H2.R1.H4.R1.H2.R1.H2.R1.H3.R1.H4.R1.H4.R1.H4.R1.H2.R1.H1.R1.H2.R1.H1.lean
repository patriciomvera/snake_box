import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2438093 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132506789159081) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 3244337) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472891) (lf 117660227125306) (lf 139101174472891) (lf 139101174472891)) (lf 14698569875)) (node (node (lf 139273) (lf 61030076833871) (lf 139273) (lf 139273)) (node (lf 128104984289417) (lf 3441003) (lf 128104984289417) (lf 128104984289417)) (node (lf 96718788228420168508112928) (lf 128658296356966) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1008925627905638552)) (node (node (lf 1253401) (lf 17114783975) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 1187847) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 69825364451359)) (node (node (lf 14832607389) (lf 141304224686305) (lf 14832607389) (lf 14832607389)) (node (lf 105015642742935) (lf 16107044881) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 8634112179769926238370))) (node (node (node (lf 565253) (lf 130307900334251) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 3440961) (lf 56628003282983) (lf 56628003282983)) (node (lf 9298023808194401632412) (lf 128655746220096) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 990909030104334484)) (node (node (lf 10403111059) (lf 131407411994831) (lf 10403111059) (lf 10403111059)) (node (lf 129204227498147) (lf 3219847) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 121510733373595)) (node (node (lf 119309428007063) (lf 141304224522429) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849705) (lf 1736711) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485861384) (lf 140202699612367)) (node (node (lf 14966579355) (lf 3482023) (lf 14966579355) (lf 14966579355)) (node (lf 4362543145) (lf 131951596797976) (lf 4362543145) (lf 4362543145)) (lf 7449731147) (lf 1892455))) (node (node (node (lf 79791760533807327459983364) (lf 139104396091627) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 3440975) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216705567) (lf 15034122336) (lf 69823216705567) (lf 69823216705567)) (lf 122609976631447)) (node (node (lf 99516339658901) (lf 111225898279995991999184944) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703013) (lf 10201636888) (lf 3288703013) (lf 3288703013)) (lf 15235375299) (lf 139103322218715)) (node (node (lf 50031738740763) (lf 141304358953183) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388643) (lf 2064391) (lf 12282388643) (lf 12282388643)) (lf 8560262138234951729288) (lf 106390194929471084095537184)) (node (node (lf 123705863954589) (lf 3260687) (lf 123705863954589) (lf 123705863954589)) (node (lf 864792845495894168) (lf 16912810024) (lf 864792845495894168) (lf 864792845495894168)) (lf 53331750412361) (lf 128108608413863))) (node (node (node (lf 918828892453732484) (lf 9298240007368016167084) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 3318163) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551866527) (lf 15302606938) (lf 140200551866527) (lf 140200551866527)) (lf 5973401625)) (node (node (lf 84022336846697872777953286) (lf 141303419314385) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288719399) (lf 14362386518) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 9298167940976811344028)) (node (node (lf 981886983952621714) (lf 8658083953) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846776247694688404) (lf 13422362641) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314800843) (lf 141302345441441)) (node (node (lf 1306066984232058915) (lf 3522847) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 105015911276715) (lf 102266795671606) (lf 105015911276715) (lf 105015911276715)) (lf 132505178579145) (lf 7047274569)))) (node (node (node (node (lf 1597573) (lf 1080992019110232232) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 3473719) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021037) (lf 126456320278586) (lf 139100906021037) (lf 139100906021037)) (lf 119311307530389)) (node (node (lf 1187977) (lf 69826438291535) (lf 1187977) (lf 1187977)) (node (lf 8560081976655523119240) (lf 3342701) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691389105) (lf 131957099724906) (lf 106115691389105) (lf 106115691389105)) (lf 1794139)) (node (node (lf 31338296188937) (lf 16577781943) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737416622121) (lf 11274616839) (lf 35737416622121) (lf 35737416622121)) (lf 7896134315035445444742) (lf 123710025195735)) (node (node (lf 2214846487) (lf 1157564759124345056) (lf 2214846487) (lf 2214846487)) (node (lf 9076653869361651925142) (lf 17046683665) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906513101) (lf 130307497681093))) (node (node (node (lf 1613957) (lf 129207851638955) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 3547567) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356244535) (lf 14228717640) (lf 35738356244535) (lf 35738356244535)) (lf 52232775720983)) (node (node (lf 14161240211) (lf 140203773452495) (lf 14161240211) (lf 14161240211)) (node (lf 129205167055019) (lf 3408255) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 999920078253867210)) (node (node (lf 101715094446217) (lf 140754468700348) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607917) (lf 14630469639) (lf 132504104607917) (lf 132504104607917)) (lf 110514274869385) (lf 9371954918371161194702)) (node (node (lf 8191210140627843104918) (lf 3178761) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 100066832859176) (lf 101717107974313) (lf 101717107974313)) (lf 14027448523) (lf 1612349146718330918))) (node (node (node (lf 7379382255801213173892) (lf 130307900350669) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 3342673) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405487) (lf 16107864176) (lf 106115691405487) (lf 106115691405487)) (lf 9076798002144061571270)) (node (node (lf 6641530511650192507012) (lf 132507192107241) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686315) (lf 1474693) (lf 11879686315) (lf 11879686315)) (lf 117111478853827) (lf 121510733455517)) (node (node (lf 120407194837147) (lf 141304358756543) (lf 120407194837147) (lf 120407194837147)) (node (lf 6863008549520194945170) (lf 10200743953) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979623499) (lf 123710025212113)) (node (node (lf 106113677893785) (lf 3424531) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064422427) (lf 12886376512) (lf 33539064422427) (lf 33539064422427)) (lf 62127843418185) (lf 131407143297191))) (node (node (node (lf 9961593105864873607174) (lf 9298240007367613317292) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222823) (lf 3440993) (lf 101716705222823) (lf 101716705222823)) (node (lf 9371810785588751548590) (lf 139652607492186) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 5973286937)) (node (node (lf 100615985504407) (lf 9445818464107210014896) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468967) (lf 1867781) (lf 7449468967) (lf 7449468967)) (lf 47834058006599) (lf 53332690034775)) (node (node (lf 4093911069) (lf 70927023743041) (lf 4093911069) (lf 4093911069)) (node (lf 1396149973103861798) (lf 14362001425) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1053962173398221003) (lf 9445746397716005126304)) (node (node (lf 15235063971) (lf 3178789) (lf 15235063971) (lf 15235063971)) (node (lf 855787295844221082) (lf 117659958689846) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855378520966094717072) (lf 7584161833)))) (node (node (node (node (lf 1335443) (lf 59930564976683) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 3440955) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472885) (lf 139650460008506) (lf 139101174472885) (lf 139101174472885)) (lf 121510599237829)) (node (node (lf 1204243) (lf 132507192090831) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 3441009) (lf 1400875) (lf 1400875)) (node (lf 141300197744817) (lf 139654083887216) (lf 141300197744817) (lf 141300197744817)) (lf 1558297154291458122)) (node (node (lf 84628054252200188107210760) (lf 1056857) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62126769446953) (lf 12214255623) (lf 62126769446953) (lf 62126769446953)) (lf 8486466157489704943750) (lf 123710025162959)) (node (node (lf 4228112407) (lf 1157563658807279808) (lf 4228112407) (lf 4228112407)) (node (lf 1515577) (lf 100065759117336) (lf 1515577) (lf 1515577)) (lf 8707854109071898132676) (lf 130307766132901))) (node (node (node (lf 581639) (lf 1062978719843958954) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 3408201) (lf 96218610196643) (lf 96218610196643)) (node (lf 35738356211743) (lf 15302459464) (lf 35738356211743) (lf 35738356211743)) (lf 1540279456911376406)) (node (node (lf 1243008891726479364) (lf 8855513644349823500462) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1053944579064430763) (lf 3539327) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 990912328639266970)) (node (node (lf 7969714099905612644488) (lf 70927023595583) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497320592) (lf 1867783) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013061) (lf 9371954918370892693662)) (node (node (lf 53330676293663) (lf 3195149) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107875993) (lf 14228455464) (lf 101717107875993) (lf 101717107875993)) (lf 13893198023) (lf 131407277777123))) (node (node (node (lf 630801) (lf 139104396091621) (lf 630801) (lf 630801)) (node (lf 31338833174537) (lf 3473751) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691372703) (lf 123159664394326) (lf 106115691372703) (lf 106115691372703)) (lf 9076798002144061472918)) (node (node (lf 30238247673875) (lf 132507192074449) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686309) (lf 12483338298) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 139103322218709)) (node (node (lf 102815008776339) (lf 140203773386943) (lf 102815008776339) (lf 102815008776339)) (node (lf 99517816152213) (lf 1474577) (lf 99517816152213) (lf 99517816152213)) (lf 113813212455107) (lf 141302345490649)) (node (node (lf 7084274890716363292816) (lf 3277079) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11584834534455803985946) (lf 14631207002) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 101553901283135817486237712) (lf 8781695141208057757862))) (node (node (node (lf 1302663) (lf 62129856929871) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 3359079) (lf 128105521160359) (lf 128105521160359)) (node (lf 9371806279240076607646) (lf 131956428636256) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 123709622509769)) (node (node (lf 118208171532435) (lf 9445818463007429755056) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702695) (lf 15704342533) (lf 11879702695) (lf 11879702695)) (lf 56630687883331) (lf 69825498701911)) (node (node (lf 10537361557) (lf 8657838145) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091751) (lf 15033171985) (lf 105015777091751) (lf 105015777091751)) (lf 5436448843) (lf 15772459235)) (node (node (lf 12013887651) (lf 3375401) (lf 12013887651) (lf 12013887651)) (node (lf 1548349) (lf 126456051843126) (lf 1548349) (lf 1548349)) (lf 14430150867) (lf 128108608659657)))) (node (node (node (node (lf 1089541) (lf 1630362445917274154) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 3309885) (lf 1368103) (lf 1368103)) (node (lf 139100905971869) (lf 119859653066816) (lf 139100905971869) (lf 139100905971869)) (lf 990910679573217476)) (node (node (lf 10134659219) (lf 132507192058031) (lf 10134659219) (lf 10134659219)) (node (lf 96218878664867) (lf 3539313) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728417) (lf 122610379350219)) (node (node (lf 101715094462613) (lf 729145) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 12885426183) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877828) (lf 140202833862815)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (node (lf 31339772715033) (lf 117657945423896) (lf 31339772715033) (lf 31339772715033)) (lf 6376005711) (lf 1062977070778040484))) (node (node (node (lf 1630343) (lf 62129722712109) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 3539273) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576148527) (lf 16913072200) (lf 34638576148527) (lf 34638576148527)) (lf 135804653084887)) (node (node (lf 117108257235091) (lf 1974385) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703019) (lf 139269) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 53332555816989)) (node (node (lf 7969822190145161560200) (lf 1720445434923302974) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550840499) (lf 15704342535) (lf 12550840499) (lf 12550840499)) (lf 128107668971721) (lf 53332555800657)) (node (node (lf 87045020344130017658339344) (lf 3326221) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288604825) (lf 15302197288) (lf 106115288604825) (lf 106115288604825)) (lf 16040714439) (lf 131407277777095))) (node (node (node (lf 1679505) (lf 139104396091565) (lf 1679505) (lf 1679505)) (node (lf 89464347790445215167578120) (lf 3391835) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 105015911309487) (lf 131955757547606) (lf 105015911309487) (lf 105015911309487)) (lf 6510288983)) (node (node (lf 47832447000599) (lf 141303419347177) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218149) (lf 13422862408) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 139103053717709)) (node (node (lf 837756402579759250) (lf 1153061708313116862) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 12482723857) (lf 103915996881045) (lf 103915996881045)) (lf 129206375243971) (lf 141302345474265)) (node (node (lf 8265006124671490523280) (lf 3473689) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 105016045559963) (lf 15704948842) (lf 105016045559963) (lf 105016045559963)) (lf 123709085573321) (lf 1908841))) (node (node (node (lf 1695903) (lf 62129856897071) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 3506535) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738222010417) (lf 15705342058) (lf 35738222010417) (lf 35738222010417)) (lf 123709622493337)) (node (node (lf 7895918115861830975622) (lf 1859795) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226795) (lf 2064389) (lf 12819226795) (lf 12819226795)) (lf 127007083520195) (lf 52232909938767)) (node (node (lf 12684894365) (lf 141304359002305) (lf 12684894365) (lf 12684894365)) (node (lf 135802102669479) (lf 15435874321) (lf 135802102669479) (lf 135802102669479)) (lf 7315529805) (lf 15504007363)) (node (node (lf 24741763391523) (lf 3522857) (lf 24741763391523) (lf 24741763391523)) (node (lf 1423172670715166748) (lf 139650191573046) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 14698602707) (lf 128108608430249))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1080992019110461640) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 3359031) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665325) (lf 119859250413626) (lf 103916399665325) (lf 103916399665325)) (lf 8043744303020015894674)) (node (node (lf 270353) (lf 61030076833839) (lf 270353) (lf 270353)) (node (lf 128105521160329) (lf 3457387) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115691421881) (lf 131956831289446) (lf 106115691421881) (lf 106115691421881)) (lf 977398781112287384)) (node (node (lf 31338296188951) (lf 17114783959) (lf 31338296188951) (lf 31338296188951)) (node (lf 8781505959783715651750) (lf 1187975) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 69825364418639)) (node (node (lf 8117414157133615939732) (lf 141304224686273) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 135802505322663) (lf 16107315312) (lf 135802505322663) (lf 135802505322663)) (lf 15906480331) (lf 130307766132963))) (node (node (node (lf 1122437) (lf 130307900137643) (lf 1122437) (lf 1122437)) (node (lf 56628540153895) (lf 3473729) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298010295745849426076) (lf 131954281152576) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 990910679573102740)) (node (node (lf 12013723795) (lf 131407411994799) (lf 12013723795) (lf 12013723795)) (node (lf 129205167038635) (lf 3416479) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 122610245066955)) (node (node (lf 88520954912905) (lf 139104127525053) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 1736839) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614661) (lf 140202699612319)) (node (node (lf 12819095703) (lf 3514795) (lf 12819095703) (lf 12819095703)) (node (lf 4362543129) (lf 16912678936) (lf 4362543129) (lf 4362543129)) (lf 6375989319) (lf 61029942616135))) (node (node (node (lf 79791760605864921497911300) (lf 132507057873101) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 3490127) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216672815) (lf 1867988) (lf 69823216672815) (lf 69823216672815)) (lf 118211661586583)) (node (node (lf 117108525703317) (lf 111225898279995991998988336) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094042157) (lf 11274616837) (lf 4094042157) (lf 4094042157)) (lf 8338874188302428700867) (lf 123709890977949)) (node (node (lf 50031738707987) (lf 141304358953151) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388627) (lf 2064519) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769480) (lf 106390194929471083827036192)) (node (node (lf 106113677910169) (lf 3326223) (lf 106113677910169) (lf 106113677910169)) (node (lf 864792845361676440) (lf 139649252048936) (lf 864792845361676440) (lf 864792845361676440)) (lf 62127843434569) (lf 131407143526567))) (node (node (node (lf 253969) (lf 8855504637150434525356) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 3342687) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551833775) (lf 126458467762266) (lf 140200551833775) (lf 140200551833775)) (lf 6510288969)) (node (node (lf 87421443301523) (lf 141303419314353) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228259887) (lf 14630821978) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 9298167940976811278492)) (node (node (lf 1286173) (lf 8658083937) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 13422960712) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314768067) (lf 9445746397716005191888)) (node (node (lf 11208532131) (lf 3178785) (lf 11208532131) (lf 11208532131)) (node (lf 105015911276699) (lf 105565330604086) (lf 105015911276699) (lf 105015911276699)) (lf 132506252353741) (lf 7047274537)))) (node (node (node (node (lf 1204359) (lf 1080992018976014504) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 3506487) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021021) (lf 128655343566906) (lf 139100906021021) (lf 139100906021021)) (lf 121510330785989)) (node (node (lf 1319057) (lf 69826438291503) (lf 1319057) (lf 1319057)) (node (lf 8560118005452542083208) (lf 3285391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691389089) (lf 16913350762) (lf 106115691389089) (lf 106115691389089)) (lf 52233044189259)) (node (node (lf 84626873552489231146975240) (lf 16577650871) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 62125695688745) (lf 11275395112) (lf 62125695688745) (lf 62125695688745)) (lf 8486430125394151096454) (lf 123710025195727)) (node (node (lf 4228128799) (lf 1157564759124345024) (lf 4228128799) (lf 4228128799)) (node (lf 9076626847213796245654) (lf 17046839422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832738501) (lf 130307497681061))) (node (node (node (lf 73735) (lf 1071986469458690250) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 3391811) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244527) (lf 117661166649416) (lf 35738356244527) (lf 35738356244527)) (lf 48934106488855)) (node (node (lf 7748434236364146507923) (lf 140203773452463) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129205167022243) (lf 3441023) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 8191345281055680184474)) (node (node (lf 119307280490633) (lf 139104060407996) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607913) (lf 14630838362) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035271) (lf 8265145767599913156766)) (node (node (lf 1318945) (lf 3211529) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 102265856147496) (lf 101717107974297) (lf 101717107974297)) (lf 14027448519) (lf 1612345848116068390))) (node (node (node (lf 7379454313395251101828) (lf 130307900350637) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707362447494) (lf 3359063) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 106115691405471) (lf 2064596) (lf 106115691405471) (lf 106115691405471)) (lf 8191327264458147414166)) (node (node (lf 7822122132367603810436) (lf 141303419363565) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11611234469) (lf 12214255621) (lf 11611234469) (lf 11611234469)) (lf 125907571876035) (lf 139103053766861)) (node (node (lf 102814874558611) (lf 140204310388959) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973740197) (lf 10201735192) (lf 101716973740197) (lf 101716973740197)) (lf 58829979639883) (lf 141302345490653)) (node (node (lf 123705863938201) (lf 3195157) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638576050203) (lf 13423247432) (lf 34638576050203) (lf 34638576050203)) (lf 62128917192781) (lf 135805189808295))) (node (node (node (lf 1302673) (lf 1957999) (lf 1302673) (lf 1302673)) (node (lf 97318121824393) (lf 3473761) (lf 97318121824393) (lf 97318121824393)) (node (lf 9371810785588751548574) (lf 15302656096) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123709622509781)) (node (node (lf 118208171548823) (lf 8892402629997261095088) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449600047) (lf 1867909) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 53332690034767)) (node (node (lf 6241394717) (lf 70927023611969) (lf 6241394717) (lf 6241394717)) (node (lf 1396149973103861782) (lf 14362484822) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1053962173263995074) (lf 9445746397715736690848)) (node (node (lf 11476983971) (lf 3227941) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844155546) (lf 119858981978166) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906966672) (lf 62129453998121)))) (node (node (node (node (lf 1597587) (lf 61030076604459) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 3473723) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472877) (lf 109964048269376) (lf 139101174472877) (lf 139101174472877)) (lf 121510599237781)) (node (node (lf 1812111379) (lf 132507192090799) (lf 1812111379) (lf 1812111379)) (node (lf 58827831877675) (lf 3457393) (lf 58827831877675) (lf 58827831877675)) (node (lf 141300197744801) (lf 17047715966) (lf 141300197744801) (lf 141300197744801)) (lf 1558297154291458074)) (node (node (lf 84628054252200188107194376) (lf 1056825) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 91880723694654925561987088) (lf 12214919222) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1646665) (lf 140202833862871)) (node (node (lf 86441664369572614550798358) (lf 3162371) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953558569) (lf 105563317338136) (lf 35737953558569) (lf 35737953558569)) (lf 1695823) (lf 128108474179749))) (node (node (node (lf 1122439) (lf 1071985919098699946) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 3424585) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956087) (lf 126457259802696) (lf 69823350956087) (lf 69823350956087)) (lf 12617996333166656798742)) (node (node (lf 1243008891927830532) (lf 9372026984762365821102) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1053944578930204834) (lf 57349) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 999919527894007962)) (node (node (lf 7969822190145161576596) (lf 69826438225983) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827497287824) (lf 1867911) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035269) (lf 9371950412022486253726)) (node (node (lf 53328528777241) (lf 3244301) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288703145) (lf 117659019165736) (lf 106115288703145) (lf 106115288703145)) (lf 14966972619) (lf 128108608643271))) (node (node (node (lf 9887797121271134814212) (lf 132507057823949) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727112241161) (lf 3490135) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200686117047) (lf 15302574166) (lf 140200686117047) (lf 140200686117047)) (lf 9076798001593970114710)) (node (node (lf 47830433718291) (lf 132507192074417) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685025453) (lf 12885426181) (lf 12685025453) (lf 12685025453)) (lf 117111747322053) (lf 123709890928797)) (node (node (lf 120407194820755) (lf 1153061708850118878) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447589) (lf 1474705) (lf 103916265447589) (lf 103916265447589)) (lf 120410416455883) (lf 123710025179297)) (node (node (lf 8264866511433774596240) (lf 3375385) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1414163272302936090) (lf 15033860192) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 101553901350691461298487312) (lf 9076843046387410583718))) (node (node (node (lf 1433735) (lf 62129856929839) (lf 1433735) (lf 1433735)) (node (lf 128104447402121) (lf 3408231) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 16913268832) (lf 1581121) (lf 1581121)) (lf 123709622509721)) (node (node (lf 118209782145171) (lf 2023651) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819243183) (lf 15704563818) (lf 12819243183) (lf 12819243183)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 12684861595) (lf 70926084087873) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091735) (lf 15033573472) (lf 105015777091735) (lf 105015777091735)) (lf 6241755211) (lf 15369789635)) (node (node (lf 15235113123) (lf 3408169) (lf 15235113123) (lf 15235113123)) (node (lf 35738222026797) (lf 128655075131446) (lf 35738222026797) (lf 35738222026797)) (lf 14698586323) (lf 128108608659625)))) (node (node (node (node (lf 73733) (lf 1630363545428901930) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 3350935) (lf 30239321546787) (lf 30239321546787)) (node (lf 7084401006900703232156) (lf 123158187999296) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8117540287063797563540)) (node (node (lf 10403094675) (lf 140203907735759) (lf 10403094675) (lf 10403094675)) (node (lf 102816082665643) (lf 3252619) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695665) (lf 122610379350171)) (node (node (lf 119307280507029) (lf 70375724220472) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751783085) (lf 12886007872) (lf 106114751783085) (lf 106114751783085)) (lf 99135164195684672269221896) (lf 122610245099727)) (node (node (lf 14966595743) (lf 3227907) (lf 14966595743) (lf 14966595743)) (node (lf 3825655849) (lf 119856968712216) (lf 3825655849) (lf 3825655849)) (lf 7449747535) (lf 1044961022799544484))) (node (node (node (lf 1122313) (lf 1639370194860736556) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 3162443) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576148511) (lf 139651399532616) (lf 34638576148511) (lf 34638576148511)) (lf 122610110881943)) (node (node (lf 99516339626131) (lf 62129856913489) (lf 99516339626131) (lf 99516339626131)) (node (lf 3020251173) (lf 1187845) (lf 3020251173) (lf 3020251173)) (lf 14161600707) (lf 1567303803656044572)) (node (node (lf 1269787) (lf 14093889002892771967038) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 15704580202) (lf 12148170915) (lf 12148170915)) (lf 8560262142083443769540) (lf 53332555735073)) (node (node (lf 87046200935750735069642768) (lf 3162383) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 864792845495992488) (lf 126455112319016) (lf 864792845495992488) (lf 864792845495992488)) (lf 16040845519) (lf 131407277777063))) (node (node (node (lf 1417373) (lf 139104127590605) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 3440987) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 105015911309471) (lf 16913186902) (lf 105015911309471) (lf 105015911309471)) (lf 53332287348761)) (node (node (lf 47830836371475) (lf 141303419347153) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906349229) (lf 1736709) (lf 15906349229) (lf 15906349229)) (lf 7822338331541218279556) (lf 139103053717661)) (node (node (lf 981871590655615122) (lf 9445881518900173848766) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571364) (lf 12483436602) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314784459) (lf 123709890896033)) (node (node (lf 1335331) (lf 3490073) (lf 1335331) (lf 1335331)) (node (lf 103916399648939) (lf 16107602032) (lf 103916399648939) (lf 103916399648939)) (lf 132505178595529) (lf 7584161895))) (node (node (node (lf 1695919) (lf 69826572574799) (lf 1695919) (lf 1695919)) (node (lf 101716168319113) (lf 3539303) (lf 101716168319113) (lf 101716168319113)) (node (lf 96718788228421268288241712) (lf 16107995248) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 119311307448473)) (node (node (lf 7896026202252887867526) (lf 1859763) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040452267) (lf 2064517) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 69825364451415)) (node (node (lf 14832378013) (lf 141304358904033) (lf 14832378013) (lf 14832378013)) (node (lf 135802102669463) (lf 15436226662) (lf 135802102669463) (lf 135802102669463)) (lf 7315628109) (lf 15504007331)) (node (node (lf 1315075282931302404) (lf 3440943) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 106115557187765) (lf 105565599039546) (lf 106115557187765) (lf 106115557187765)) (lf 14430134467) (lf 132506789388489))))) (node (node (node (node (node (lf 1204357) (lf 1080992019110461608) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 3408183) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665309) (lf 123157785346106) (lf 103916399665309) (lf 103916399665309)) (lf 121510599237843)) (node (node (lf 401425) (lf 69826438324303) (lf 401425) (lf 401425)) (node (lf 6789194545579406164104) (lf 3178861) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691421873) (lf 16913317990) (lf 106115691421873) (lf 106115691421873)) (lf 1008925627905540248)) (node (node (lf 31337759301641) (lf 17114783927) (lf 31337759301641) (lf 31337759301641)) (node (lf 1450033) (lf 10200743943) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 69825364418591)) (node (node (lf 1302559) (lf 141304224555201) (lf 1302559) (lf 1302559)) (node (lf 7010591510958326464662) (lf 2064401) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14027432133) (lf 128108474425541))) (node (node (node (lf 1220741) (lf 131407411962027) (lf 1220741) (lf 1220741)) (node (lf 30239724199971) (lf 3506497) (lf 30239724199971) (lf 30239724199971)) (node (lf 9298023808193998979228) (lf 16913006656) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1761367)) (node (node (lf 14161207443) (lf 140203773485263) (lf 14161207443) (lf 14161207443)) (node (lf 102816082649251) (lf 3359103) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 122610245001371)) (node (node (lf 101715631349909) (lf 140754468831452) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 14362001415) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125765) (lf 140202699579599)) (node (node (lf 14966579351) (lf 3547567) (lf 14966579351) (lf 14966579351)) (node (lf 3825541145) (lf 139648178307096) (lf 3825541145) (lf 3825541145)) (lf 7449862223) (lf 61029942616103))) (node (node (node (lf 110512261243017) (lf 132507057873069) (lf 110512261243017) (lf 110512261243017)) (node (lf 6715398561535624495238) (lf 3178833) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216672799) (lf 15436775526) (lf 69823216672799) (lf 69823216672799)) (lf 135804653068487)) (node (node (lf 117110136316053) (lf 111225898279995991730552880) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315267629) (lf 11275378728) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 121510733455565)) (node (node (lf 87421711769747) (lf 141304358887647) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824099) (lf 17046683655) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443753096) (lf 106390194929469984315408416)) (node (node (lf 123705863954585) (lf 3358995) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 12215287862) (lf 1531963) (lf 1531963)) (lf 62128917192783) (lf 135805726941383))) (node (node (node (lf 385041) (lf 9298240007368015970476) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 3375457) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551833759) (lf 131956025983066) (lf 140200551833759) (lf 140200551833759)) (lf 53332287234073)) (node (node (lf 100615582834835) (lf 132506789224625) (lf 100615582834835) (lf 100615582834835)) (node (lf 3154468903) (lf 15033171973) (lf 3154468903) (lf 3154468903)) (lf 47833655337027) (lf 9298167940976408625308)) (node (node (lf 2214830107) (lf 8658083905) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 1736721) (lf 1499191) (lf 1499191)) (lf 981897982156300482) (lf 8302034753247350751392)) (node (node (lf 11476967587) (lf 3277089) (lf 11476967587) (lf 11476967587)) (node (lf 105015911211163) (lf 109963377180726) (lf 105015911211163) (lf 105015911211163)) (lf 132506252353737) (lf 57731273269289)))) (node (node (node (node (lf 1335431) (lf 1925227) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 3522871) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138605) (lf 131953878499386) (lf 106115557138605) (lf 106115557138605)) (lf 121510330785941)) (node (node (lf 1450129) (lf 132507192090855) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123400) (lf 3375473) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744825) (lf 139653681234026) (lf 141300197744825) (lf 141300197744825)) (lf 51133398212635)) (node (node (lf 84628054252200188107210772) (lf 1144050110474928310) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446959) (lf 1474567) (lf 62126769446959) (lf 62126769446959)) (lf 8486466154191170060422) (lf 140202833862875)) (node (node (lf 2080595991) (lf 1157564759124213952) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651826838) (lf 92369177608216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906480325) (lf 125909316706469))) (node (node (node (lf 188423) (lf 1071986469458690218) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 3424579) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244511) (lf 119860189937736) (lf 35738356244511) (lf 35738356244511)) (lf 1540282755513507910)) (node (node (lf 1220629) (lf 9372026984762366017742) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 3473791) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 999920078253867162)) (node (node (lf 119309428007061) (lf 1153060608667254972) (lf 119309428007061) (lf 119309428007061)) (node (lf 7084346957107568115856) (lf 15033171975) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455614601) (lf 9371954918371161194654)) (node (node (lf 35736342749209) (lf 3227913) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719529) (lf 105564391079976) (lf 106115288719529) (lf 106115288719529)) (lf 14966989007) (lf 13208364209916567142438))) (node (node (node (lf 237585) (lf 139104127639757) (lf 237585) (lf 237585)) (node (lf 8486322024707295297670) (lf 3408215) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200686117051) (lf 17047388286) (lf 140200686117051) (lf 140200686117051)) (lf 9076798002144061571222)) (node (node (lf 7822230220957683957892) (lf 132507192107217) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992683) (lf 12214902838) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 139103053766813)) (node (node (lf 120407060603027) (lf 140204310388927) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996995749) (lf 11274616849) (lf 103915996995749) (lf 103915996995749)) (lf 58829979607107) (lf 123710025212065)) (node (node (lf 123708011454621) (lf 3227925) (lf 123708011454621) (lf 123708011454621)) (node (lf 1414164371881812010) (lf 1736884) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62128917192777) (lf 9076870068535266394310))) (node (node (node (lf 1433745) (lf 62129856929895) (lf 1433745) (lf 1433745)) (node (lf 128104984289447) (lf 3490145) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371810785588751483038) (lf 126458870415456) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 119311441764553)) (node (node (lf 118209782161559) (lf 9445818464107209818288) (lf 118209782161559) (lf 118209782161559)) (node (lf 91277957943850287122169894) (lf 15435874309) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630687899719) (lf 69825498701915)) (node (node (lf 6241624093) (lf 8657969249) (lf 6241624093) (lf 6241624093)) (node (lf 1396146674501730326) (lf 14630469649) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1053962173398212802) (lf 9445746396616225063072)) (node (node (lf 12013854883) (lf 3162407) (lf 12013854883) (lf 12013854883)) (node (lf 846779546229620890) (lf 123157516910646) (lf 846779546229620890) (lf 846779546229620890)) (lf 8855446076609906933904) (lf 7047028777)))) (node (node (node (node (lf 1597603) (lf 1630363545496281162) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 3522875) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472861) (lf 14228652096) (lf 139101174472861) (lf 139101174472861)) (lf 119311307415701)) (node (node (lf 1812127763) (lf 140203907735783) (lf 1812127763) (lf 1812127763)) (node (lf 58827831894059) (lf 3482023) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728441) (lf 1558297154224209946)) (node (node (lf 88520954929301) (lf 860249) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494582086001678942224) (lf 12482723847) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 48933703852103) (lf 123710025162911)) (node (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558553) (lf 109961363914776) (lf 35737953558553) (lf 35737953558553)) (lf 5436465227) (lf 130307497435301))) (node (node (node (lf 1237127) (lf 1941613) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 3457353) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823350956079) (lf 128656283091016) (lf 69823350956079) (lf 69823350956079)) (lf 1540282755446259734)) (node (node (lf 86321931657363) (lf 9372026984762097385646) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053944579064422562) (lf 1105925) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14161584323) (lf 1810525)) (node (node (lf 7969822186296669536392) (lf 1720445434923434078) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827363070096) (lf 15435874311) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107668906181) (lf 1843297)) (node (node (lf 53330676293661) (lf 3260685) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288703129) (lf 119858042454056) (lf 106115288703129) (lf 106115288703129)) (lf 16040714443) (lf 128108608643239))) (node (node (node (lf 1286289) (lf 132507057823917) (lf 1286289) (lf 1286289)) (node (lf 89462576903014139050622984) (lf 3539287) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140200686117039) (lf 126458199326806) (lf 140200686117039) (lf 140200686117039)) (lf 1777753)) (node (node (lf 30238650343447) (lf 141303419363537) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906250925) (lf 12885991488) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 139103322218701)) (node (node (lf 120409073901723) (lf 1153061708850118846) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447573) (lf 12214255633) (lf 103916265447573) (lf 103916265447573)) (lf 129206509478091) (lf 141302345490641)) (node (node (lf 8265006124671624773776) (lf 3408153) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1414164371814563866) (lf 1867956) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 114912858317001) (lf 9076870068535266164902))) (node (node (node (lf 1695879) (lf 69826572574823) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 3424615) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356228129) (lf 139653010145376) (lf 35738356228129) (lf 35738356228129)) (lf 119311441666201)) (node (node (lf 118209782210711) (lf 2023635) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040468655) (lf 16107044869) (lf 16040468655) (lf 16040468655)) (lf 113812943986883) (lf 69825498701903)) (node (node (lf 14832345243) (lf 141304359002353) (lf 14832345243) (lf 14832345243)) (node (lf 135802505339063) (lf 1867793) (lf 135802505339063) (lf 135802505339063)) (lf 5436448837) (lf 15369789603)) (node (node (lf 8338730055520019054755) (lf 3424553) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738222026781) (lf 131953610063926) (lf 35738222026781) (lf 35738222026781)) (lf 14295916739) (lf 132506789404873)))) (node (node (node (node (lf 172037) (lf 131407546245323) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 3375425) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298023808194401697964) (lf 15302393920) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 990910679573217428)) (node (node (lf 12013707411) (lf 140203907735727) (lf 12013707411) (lf 12013707411)) (node (lf 129204361732267) (lf 3449251) (lf 129204361732267) (lf 129204361732267)) (lf 141300197630113) (lf 121510733439179)) (node (node (lf 101715631349911) (lf 141304224653533) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849709) (lf 13422362631) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527523827993837576) (lf 140202699612375)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 3825655833) (lf 123155503644696) (lf 3825655833) (lf 3825655833)) (lf 5302214727) (lf 1062975421309026468))) (node (node (node (lf 40134926082057) (lf 1639371844329504812) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 3195211) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705591) (lf 14363033686) (lf 69823216705591) (lf 69823216705591)) (lf 119311441649815)) (node (node (lf 117108525670547) (lf 62129454063665) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009387) (lf 1187973) (lf 4094009387) (lf 4094009387)) (lf 15235342531) (lf 123709890978005)) (node (node (lf 32437673631771) (lf 1720444884026638398) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170899) (lf 16107044871) (lf 12148170899) (lf 12148170899)) (lf 7969930299079227113608) (lf 53332287299617)) (node (node (lf 87046201075363972919820304) (lf 3211535) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 864792845495992472) (lf 128654135607336) (lf 864792845495992472) (lf 864792845495992472)) (lf 8781650092566125297862) (lf 135805324288199))) (node (node (node (lf 1679517) (lf 139104127590573) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 3490139) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551866551) (lf 139652339056726) (lf 140200551866551) (lf 140200551866551)) (lf 5973401673)) (node (node (lf 47832446984211) (lf 141303419347121) (lf 47832446984211) (lf 47832446984211)) (node (lf 8707709976289488486564) (lf 1736837) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412634141899923931268) (lf 9298167940976811344076)) (node (node (lf 981886983952629915) (lf 1148553160883421374) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571348) (lf 12885426193) (lf 846777897163571348) (lf 846777897163571348)) (lf 120410416439491) (lf 141302345441489)) (node (node (lf 2885984291) (lf 3522841) (lf 2885984291) (lf 2885984291)) (node (lf 103916399648923) (lf 2064564) (lf 103916399648923) (lf 103916399648923)) (lf 132506252353743) (lf 62129454243913))) (node (node (node (lf 927837191354318982) (lf 69826572574767) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447385737) (lf 3359083) (lf 128104447385737) (lf 128104447385737)) (node (lf 96718788228421268288241696) (lf 2064612) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 123709622395033)) (node (node (lf 7896026205551489900678) (lf 1728691) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226791) (lf 17046683653) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 52232909938719)) (node (node (lf 12684861589) (lf 141304358904001) (lf 12684861589) (lf 12684861589)) (node (lf 105015642841255) (lf 15704342545) (lf 105015642841255) (lf 105015642841255)) (lf 14027432139) (lf 15772442819)) (node (node (lf 95119098552483) (lf 3178801) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187757) (lf 109963645616186) (lf 106115557187757) (lf 106115557187757)) (lf 14430134419) (lf 132506789388457))))) (node (node (node (node (node (lf 1335429) (lf 1049465172316979368) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 3424567) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021045) (lf 15302344762) (lf 139100906021045) (lf 139100906021045)) (lf 119311307530437)) (node (node (lf 663569) (lf 69826438324271) (lf 663569) (lf 663569)) (node (lf 8560118009301034123428) (lf 3244397) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197744829) (lf 139653412798566) (lf 141300197744829) (lf 141300197744829)) (lf 1008925627771322520)) (node (node (lf 48929945346057) (lf 16577781975) (lf 48929945346057) (lf 48929945346057)) (node (lf 62125695688749) (lf 10201653272) (lf 62125695688749) (lf 62125695688749)) (lf 127008023109831) (lf 105784551419033653416149022)) (node (node (lf 2214846491) (lf 141303419248833) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925158) (lf 2064529) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832771277) (lf 128108474425509))) (node (node (node (lf 1351813) (lf 131407411765419) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 3522881) (lf 56628003266595) (lf 56628003266595)) (node (lf 1564735) (lf 139650862661696) (lf 1564735) (lf 1564735)) (lf 52232775721031)) (node (node (lf 12013756563) (lf 140203773485231) (lf 12013756563) (lf 12013756563)) (node (lf 129204361715875) (lf 3383707) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 120410684874907)) (node (node (lf 119307817394325) (lf 140754468831420) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030833321) (lf 14362402902) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147973) (lf 140202699579551)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719541) (lf 12080971816) (lf 106115288719541) (lf 106115288719541)) (lf 100949364644900102929465414) (lf 1612349146718330950))) (node (node (node (lf 6198790635083801870468) (lf 139104127639781) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 3211601) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691405495) (lf 15705210986) (lf 106115691405495) (lf 106115691405495)) (lf 122609976533143)) (node (node (lf 117110136348821) (lf 111225898279994892218925104) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315365933) (lf 1474565) (lf 7315365933) (lf 7315365933)) (lf 112713432342723) (lf 139103053766869)) (node (node (lf 102815008792731) (lf 141304358887615) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824083) (lf 17046757502) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 123710025212121)) (node (node (lf 123708011454623) (lf 3391763) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638710399003) (lf 12483723322) (lf 34638710399003) (lf 34638710399003)) (lf 53331750395977) (lf 135805726941351))) (node (node (node (lf 647185) (lf 9298226494919463764140) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 3408225) (lf 128104447402149) (lf 128104447402149)) (node (lf 7084410014100092207262) (lf 16913219674) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6510288921)) (node (node (lf 118207768879251) (lf 9445818464107210014928) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243495) (lf 15033475168) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 1826911)) (node (node (lf 2214830101) (lf 70927023743073) (lf 2214830101) (lf 2214830101)) (node (lf 31339772698647) (lf 1736849) (lf 31339772698647) (lf 31339772698647)) (lf 1053955576194228418) (lf 9445746397716005191840)) (node (node (lf 12013838499) (lf 3391779) (lf 12013838499) (lf 12013838499)) (node (lf 855787295844221098) (lf 14228570166) (lf 855787295844221098) (lf 855787295844221098)) (lf 8265082710607389065360) (lf 7584161865)))) (node (node (node (node (lf 1597575) (lf 61030211084363) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 3391803) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138589) (lf 16912957498) (lf 106115557138589) (lf 106115557138589)) (lf 117112149942421)) (node (node (lf 1712273) (lf 140203907735787) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034107016) (lf 3408241) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691323553) (lf 16913399920) (lf 106115691323553) (lf 106115691323553)) (lf 52232909840411)) (node (node (lf 84628054252196339615170568) (lf 1056873) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62126769446957) (lf 1474695) (lf 62126769446957) (lf 62126769446957)) (lf 8486466157489772093574) (lf 123710025195679)) (node (node (lf 4228112411) (lf 1157564758318907584) (lf 4228112411) (lf 4228112411)) (node (lf 9076653868811560468630) (lf 12080840728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906611405) (lf 130307766132933))) (node (node (node (lf 319495) (lf 1071986469458493610) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 3375433) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956091) (lf 123158724870216) (lf 69823350956091) (lf 69823350956091)) (lf 1540282755513507862)) (node (node (lf 15944596496403) (lf 9372026984762366017710) (lf 15944596496403) (lf 15944596496403)) (node (lf 1053937981860438178) (lf 3506559) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1450199766641705027) (lf 999920078253801626)) (node (node (lf 6789122479188201341064) (lf 2089087) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855234388183685070992) (lf 15033491552) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906183) (lf 9371954918371161129118)) (node (node (lf 53328528793625) (lf 3178765) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719513) (lf 109962437656616) (lf 106115288719513) (lf 106115288719513)) (lf 16040730831) (lf 1612349146650951718))) (node (node (node (lf 368657) (lf 139104127639725) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 3424599) (lf 1384489) (lf 1384489)) (node (lf 106115691372719) (lf 119861129461846) (lf 106115691372719) (lf 106115691372719)) (lf 9076770979996205891734)) (node (node (lf 1237015) (lf 141303419363561) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 12482723845) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 123709890928845)) (node (node (lf 120409073885339) (lf 140204310257855) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996995733) (lf 11275477032) (lf 103915996995733) (lf 103915996995733)) (lf 12175328513094859710530) (lf 123710025179345)) (node (node (lf 123708011454617) (lf 3162391) (lf 123708011454617) (lf 123708011454617)) (node (lf 1414164371881811994) (lf 14362771542) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 101553310987325458780586000) (lf 9076870068535266394278))) (node (node (node (lf 1695889) (lf 69826572574827) (lf 1695889) (lf 1695889)) (node (lf 101716168335497) (lf 3514795) (lf 101716168335497) (lf 101716168335497)) (node (lf 9371810785588483047582) (lf 128657893703776) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 119311441764505)) (node (node (lf 100615985488019) (lf 9445818464106941382832) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702699) (lf 15436128358) (lf 11879702699) (lf 11879702699)) (lf 56630151012419) (lf 53332690034719)) (node (node (lf 10805813403) (lf 8657969217) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835849238) (lf 14630920282) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1679437) (lf 15504023779)) (node (node (lf 15235080355) (lf 3227943) (lf 15235080355) (lf 15235080355)) (node (lf 855786745484361882) (lf 15302311990) (lf 855786745484361882) (lf 855786745484361882)) (lf 8855446076609772716176) (lf 132506789404901)))) (node (node (node (node (lf 873787397950718084) (lf 1630363545496281130) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855876) (lf 3277117) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971885) (lf 117660629778496) (lf 139100905971885) (lf 139100905971885)) (lf 121510330671253)) (node (node (lf 1234000593027235859) (lf 132507192058063) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 58827831861283) (lf 3506545) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728433) (lf 122610379350227)) (node (node (lf 84122774184073) (lf 860217) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494649641645491191824) (lf 12483354682) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 57729796874311) (lf 140202833862863)) (node (node (lf 10805829783) (lf 3195139) (lf 10805829783) (lf 10805829783)) (node (lf 4362543159) (lf 14228324376) (lf 4362543159) (lf 4362543159)) (lf 5436465223) (lf 1062977070778040516))) (node (node (node (lf 1368199) (lf 62129722712141) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 3490121) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956063) (lf 131954818023496) (lf 69823350956063) (lf 69823350956063)) (lf 122610110881991)) (node (node (lf 99516071190675) (lf 9372022478413690945710) (lf 99516071190675) (lf 99516071190675)) (node (lf 1417261) (lf 1106053) (lf 1417261) (lf 1417261)) (lf 15235326147) (lf 53332555817037)) (node (node (lf 7969822190145161576584) (lf 1720445434923434046) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12282405043) (lf 15436144742) (lf 12282405043) (lf 12282405043)) (lf 128106595131529) (lf 53332690018385)) (node (node (lf 53330676293657) (lf 3293453) (lf 53330676293657) (lf 53330676293657)) (node (lf 101716973658265) (lf 123156577386536) (lf 101716973658265) (lf 101716973658265)) (lf 14966972615) (lf 135805726957799))) (node (node (node (lf 1417361) (lf 139104396091597) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582308) (lf 3359067) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200686117023) (lf 128657222615126) (lf 140200686117023) (lf 140200686117023)) (lf 53332287348809)) (node (node (lf 47830836387863) (lf 132507191877809) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992677) (lf 13422362629) (lf 12684992677) (lf 12684992677)) (lf 125908377215173) (lf 139103322218653)) (node (node (lf 120409073868947) (lf 1153061708849987774) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973625493) (lf 12215001142) (lf 101716973625493) (lf 101716973625493)) (lf 120410282221763) (lf 123710025113761)) (node (node (lf 8265006124671624741008) (lf 3424537) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105016045559979) (lf 15436513382) (lf 105016045559979) (lf 105016045559979)) (lf 123709085573325) (lf 9076870067985174806694))) (node (node (node (lf 1433759) (lf 62129856897103) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 3457383) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356162593) (lf 15436906598) (lf 35738356162593) (lf 35738356162593)) (lf 123709622493385)) (node (node (lf 6715326495144419672198) (lf 2023603) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745452199) (lf 16107217008) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 69825498701855)) (node (node (lf 10805813397) (lf 141304359002337) (lf 10805813397) (lf 10805813397)) (node (lf 101717107859607) (lf 1867921) (lf 101717107859607) (lf 101717107859607)) (lf 6241787981) (lf 15772475619)) (node (node (lf 1351717) (lf 3457321) (lf 1351717) (lf 1351717)) (node (lf 1423171021246398492) (lf 16912924726) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 14295916691) (lf 132506789404841)))) (node (node (node (node (lf 303109) (lf 131407546245291) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 3408193) (lf 30239724216359) (lf 30239724216359)) (node (lf 9298023808194401697948) (lf 126456722931776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 972894631594852500)) (node (node (lf 14161191059) (lf 140203773485287) (lf 14161191059) (lf 14161191059)) (node (lf 102815948431523) (lf 3187075) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 121510733439131)) (node (node (lf 119307280507017) (lf 141304224653501) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751783081) (lf 13422878792) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485877768) (lf 122610245099679)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (node (lf 35737953443865) (lf 15302066200) (lf 35737953443865) (lf 35737953443865)) (lf 6375989323) (lf 1062977070777794724))) (node (node (node (lf 79790579942186610048679940) (lf 132507057873125) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 3342667) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705583) (lf 14631469146) (lf 69823216705583) (lf 69823216705583)) (lf 135804250415255)) (node (node (lf 117110136283283) (lf 111225898279995991999184976) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315234859) (lf 10200743941) (lf 7315234859) (lf 7315234859)) (lf 14161633475) (lf 123709890977997)) (node (node (lf 50031738724379) (lf 141304358953199) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550856883) (lf 16107233392) (lf 12550856883) (lf 12550856883)) (lf 8560226109437932765320) (lf 106390194929471084095537232)) (node (node (lf 106113677910173) (lf 3244303) (lf 106113677910173) (lf 106113677910173)) (node (lf 833265998702641304) (lf 131952670539816) (lf 833265998702641304) (lf 833265998702641304)) (lf 1712209) (lf 135805324288167))) (node (node (node (lf 1679533) (lf 9298240007368016167116) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 3342685) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200551866543) (lf 123159932829786) (lf 140200551866543) (lf 140200551866543)) (lf 48934106505241)) (node (node (lf 47832447049751) (lf 132507057660081) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719403) (lf 14362001413) (lf 3288719403) (lf 3288719403)) (lf 8412670170696942895236) (lf 8265136760400524181660)) (node (node (lf 981886983818403986) (lf 2105473) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 828761849185206420) (lf 12886089792) (lf 828761849185206420) (lf 828761849185206420)) (lf 129206509461699) (lf 123709622460577)) (node (node (lf 2886000675) (lf 3440927) (lf 2886000675) (lf 2886000675)) (node (lf 103916399583387) (lf 17047126142) (lf 103916399583387) (lf 103916399583387)) (lf 123709085556937) (lf 62129454243881))) (node (node (node (lf 1187857) (lf 69826438324327) (lf 1187857) (lf 1187857)) (node (lf 128105521225897) (lf 3391851) (lf 128105521225897) (lf 128105521225897)) (node (lf 96718788228421268019740704) (lf 17047519358) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1008925627905638600)) (node (node (lf 7896026205551422750854) (lf 135255098540210) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040452263) (lf 17046741118) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 69825364451407)) (node (node (lf 14832345237) (lf 141304358772929) (lf 14832345237) (lf 14832345237)) (node (lf 105015642841239) (lf 15704662122) (lf 105015642841239) (lf 105015642841239)) (lf 13758980293) (lf 15772442787)) (node (node (lf 99517145063587) (lf 3211569) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187741) (lf 14228602938) (lf 106115557187741) (lf 106115557187741)) (lf 14698569923) (lf 128108474212521))))))
set_option maxRecDepth 524288 in
private def p2438093 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2be44c18af51a7a241c5768e018fb6246a69ec39d12361f6c3f38d3c9a97352c5764dff86720fec1ad4dfd87660cac24f4ab992be0e7456f8dbd15f22ba455c81b715ca26046ad8af515ae35de3f3891a9573257c1ce8dbd12361e9455c8afc8f4b1f6400d801d0226274c4d38aa5086635dc49b82190f4a21ac57689070ede1f3a531ca63133b01a44ce89c29bf717343a14df994e22a9c5174df782ae1aca6e7c5f91b9d37d6258850a9be7222449a4dbd8cc236f26f8c15707dd37be429806093f326944fc49f5953a27d24adc3a507462b0c5638ad3066e0e444ad4ded88220d6a6f5c01f0036096c3ec87e30fda1fa45768ad715ea2ba43b78af915b621446f4c4d70f2d379e42988f09bcb215c6e64d33920a114c6be495b9a66256a659c7e119662b5a4adc35b041a2ba212ac7d9120a2aec55a801f00361f8c3f687e915da2b5c57a8ae9112a1dbc3e787cd0432090c27e825500fa0c1423288ef12b616fc2f286e715ca25c43a14dbb9b76246a6d5c4471b55378e11d87ce9bc30cfc22e83e89bbf1bc449c4ddd8e4a376e45489529bb313fc3e64dd79aa229926eac2fd00f9374e4b186f50e86166e2cd89349ba3005c05f80aa9b9f1c243264d5b9ab62ba26e6c85900c1372e66b89f093b729bc4ed4d77803a006c0898d7713a53726555899f140e0da2659c7d90fc62ba46598ac29b8f135c3cd4dc590fe1eba6e1c6cf1b83134c30c4dbf94062a9c50e4dbd95be1954333866915b62b9456b85f115f21b4430c84d715d1169649c85a5126d36ee4b88d9d15c9365655d801908fa0fc4493892915d2365456d4db988660da255cc95f12ea2bd448d8da10fb21f9c5618ad715722b1a6dbc33f08020fa26dac6f115762ad400c896312722aac4cf8a4f0c5a2ba456d8ac715f2138c2088337074e0d741ad80bf018e083c103801700c21dcc2fa84d11b6715442614db1882224a26d7c32b094d36b620383e89b570cfc1c44da989b218846d3c3590f3936962ee88ec9b4713640304da18fd2246a6cfc9a113ed367655d801915d22b6c5638af90da225dc6b6c929124a105c20c8d6c9b371c6c2b086b29b33133430c4d979252249c6cac6d90db6364e42e80609af7240c6bd4d91912a25526c7c5050ca5363636c89249b1717c43274d89889a33426c3c33711fd36164b18d838dda24e26c0c5f1036e259457289390cd635fe373864c9afb0cdc1d383889af717c433587130c9935e655d8ab500322ba456d8ac715f20cdc1d48d63041a08cc1ad835f082e106405f8061002e136442d87730f3935de4d38a0306d134f65768d3d15ad35d638f86529ae7259457e4d71841a0d6a6b7c32b095135b642d80609ad317cc6b44d6b8ac61aca6b4c6bd0d59359e42888f09acb104c0304d63866e0ea41c54d6189a218626afc86d1075357617d807c9ab719c456d8af91ab317c46abc4d70da218626aac3b3041a0a1a6a9c961123535465538aa49a9f257c48d4cb98e3a194a55ccab500322ba456d8af9041a17c433684d719721e6a559c96d123508be27587a680032ae40008ab300d208bc4df89ef953627ba6a6c9791249352e56b8d4989fe34e26a3c4d70a8928de4d18a369a8b211c4934d4390a224926a0ca4f153a2aaa69fc4ff0fa534f627f8d3915b534ee1d38d349a7317c4336864e9a6f22544774d35882212a2699c41115f134c64bc8d2f8822249a696caa714e134ae2c580609a53136430a8361081e349e20680609a1f16046874d258f361e642c6885500c1348e3cd87990b1a136a68dc5b91a35348645585b900f9347e15588329a3b22344194a7d954e29f268dc30100f934663bd80169a2f160c16780609a2b1ea4689c2571a2329c455389f09a1f160c49243dd91fa0f743564d0d85360faa685c77511fd342644d897512a5341e06f80dd045134161b487a91a072824680ca9514ed33fe48184610e4e257267ec18107d133ee1f481a70d5933e60ab86ac99ef112c1f44cf581b20daa679c22306d133c6493893f11fd33be1f488f712a933b6480877711fd33ae479882a99d31b2c0304ce788163352672c82d10660b6c2c1806099c719d432749bd937a26c60298999933226c2670c2390605337e43687a89327264c0014cdd8efa158c4184cdb8efa1dfc00b4cd98006014c4c98a9f135d335e5538a0299ab213c426806099a7158439086a899a30ce41fd83e8999f23ec47b8cba999b10f449b4ccb89fe1922664c4f5198f15742614229845208ac662c00300d2265c55089bc998726f40344cc1896e12cc4154cbf846a1f4a65ec0ed0c9d32ee11d87d2997323ec3b98775002e02fc1b089210c3932de103833d06a2005c268861e996b031430f4c9d9972308c5f18cb5193a0e6c1ce8391175a2e4c60e8cb7182932e665c8bf519060e5c48d87d919361f843cb8c3709ae32a265cccb507220e5c1d083a3178a2ea45c88bef17ce32de10680c506bd32d648d87d919361f6c3f38797188a135c6194cb389ae32c6106879a995f2f5c3ed8bda994f327c6508ca7041a32b65f18cab87422ea2654cc450fb63122653cca107360e5c1068bac994b195464b861909ae328e6518c510cc630aa651c6590cba30ba650c39106b6327e5e28c9d872e2f2264dcc770fb631ea64ccc530cb231aa64bcc3d0cb2310264ac025013605c40ac806b00c1) (ReplayFast.packedGroup 6 0x2dcc047808d12ea3b1474788f10fb23b045af8b770ff61ff45b18b4f1d9b198c6c54ecb81da3602764c6631b162d7a747c05500b21c4c38e8e8f0dc53b1e1dd80c507813b163898b731d8225c45af4ec39d3223fa760c0590e3a015438986e312ea023c0468ec11d1e23b2760c71d00aa016438986e312ea02340458951094a3afe2088b529d7b023c04688ef123a23aa75dc1b70e813ae611187a89d6f173439f4eb592d210cc6e489f69d672aac503ca9d140d3ac65558eaf953a29d2756c84710553aae04580891d5303b41d781369d4f21d44378b7b16fe3a963bb882a9d4710442524d35811a022c1c883971a6a2d7a750c0ed026d34ee046808b1a75268e72e89a3152d3a7e02b8abd03ce084274eca5314de282a74dc12d024202aa74cc01100261e0274bc4bd096e14fa68ccb03157a1de468c4e95811602241c883a31d2704dc5a54e9191e23a3e4288b769d0f1f64047808d0116104425484a5076625445a788ef1d0d38de046808b07220e7471b4e8d86220972745c4e30a793a26045808900d62c0c07c80ff075604e2743c7e917053a1603580550152056a741c0d90c5d3a060378059105e20b434c84c10ac939fe047808d111e21044764e7d8622230273dc86b0f4d39e643789349cef18040ac4ab592d62ad273ac6c70d5138ee046808907220e7471d4e7384821f5a738c2410fa539b602c80551cd939be36089289cdb184c36f4e6b8ace1aca6c1c42f1b0539a64ba89269973240c65c4e6792ea2492732c78111fd289e558847d134b26945134e6390fe1e9a730c6f11269397e2e688be9cbb25cc2e688c69cb70234044823b0509396643f87a89caf0e9448d4e5590d61ea2729c08b011201ac58180c506be04bc19e833701fd394635a84c50c41393e7258b5e9c9b0cec19e80169c9725c448d4e4994062a9c4e949979542265a4dec9bd00d1391e1c8891a9c8b03643184e439bf21462720c87f086624da71fc1b1086211fa69bc08f011a25d469b4e3d8ff21f324d7c9af00a538ee146823b16ad26561d28b4e932726544c94e3989da18b271bce3316ad38d62548b5e9c67114c2534d9b8bf2366a718c293052e1a4c348813f028615342a48cd894772a7c51d441f896615fc270441d883e016c20e4e2f8be61ab2716c9831c56359442b8d8c9c5724a449386db1bc9379e2f18de69c53028c07b4d65882a3592713c5890b0a1e5a712c23f0fa5388e44c823f0f9d38861d683869c3b387470fc6d510b6249270ecd93124a249c36b8d649c37343c2b24e1992a6255c22b8d1a95cb141c5724e178b16136a70ac0150a0a1f343e988990489384e2c584e09c2331ec61887eb1771383e44c88ee9c0b37ac42d885d1c0938365c189671715382e5778aeb1c131dbc3cd4e079bd6216442b8e0599d20184701c415125137ae4928927082633a26e9c5f90d661aa432980a10d9a0562674c6cd19d137362da85a911dd36f644d85db11dd36ee22989569b6b0ee40e781369b5f10441ae4d9d89fa1f326cbc6e7127136563f68d8b8742246a6c0c66f1b1535e638887629ae705ec2c78dcc9adf0cac2504d6d89961e6a3adc75b0c4532ce192828e95fb08c41454af584660e2a51aca9514692b9644b87cc95af195448d4acb8fda246a561c43d1bbd2ae616b8060956b1bc44fbc4331271269e3788ddf133f3504316495b953a293a010cd1104b500665538a4a8003008406c8acb12b62b1c6de802101b200044cf8ad3159623dc55d8019074e2ba456d8af908220d741ad89a1818e083c030885b0db224aa4cfcac71596242457688f315b632cc56b47a38b7e1da221ac8f304ab08343fe87988003008406c8acb1b7a033c0008ad304aa2bf42298d7d158d09565698abb156a00645748adb158e2be419b8d7d074e1044213844f08a20e2c1ae835b00fa031c05f81e3041e36d400b806115ca133c42d86d90aa2175c2c840018042036456580d71b7a033c00e801b1af22ba456d8ac715f22b0c0008afd1b3a2b944b881b70226275c4ec899f134229a44fb891b0fd209544ba8af480032aec00c800115ca1b446b6898115721fa457a400192ca007400d81b70de2044c4e989d713b2269c4cf89a114962a9453489f70c5a377c49a8dd3123610d46f587a30001357642c8d5b882e249a28dc419082e146a6a5c7db15bf13b43d3459b8ee223fa010cadf019e2aec55a8019158e0084565890b066e166c5698d7d074e113c228838b00fa35e45748adb15f217c4208835d06b6031c05f820f040e005c03082470ef214042678db29a7b08343fe8771107e1e622cdc02115962b7c4858dbd019e0e8c6bc8adb1586166c56bc91b1b7635ca55cc3a31a9d166e3f187ed1a9516662cc859a80432b1c6de80cf1576006455c802115a62ba456d8af90822365a567c3b31b5d1e961d98d6e8a37215c030402195be2aec01088f512062bf45748adb15f21e940d581b715ca356c33586d10ece1db430c89250e22136442885e880430e7456f8abb156a007400d8af900422bf46ce8ae512e206dc08989d7133e28846ca8427085225544ab8acf0b761c9c19c84071aba0f9a010cadb0be22ba4010801b08661e940d581b71b022b945528d5b0cd61b444d38ad70c9e1db4517851a8f4b25941ce87a51235146e27185bf0a352ae61ce8adf1b7a033c4af8ab915a6)) (q (ReplayFast.packedGroup 6 0x1bae32a8b630d0a38d44818e7f123516665a5861116e6195435a86ed12c616643368b6316a620945368a6f155e1baa412c08d01163a3c3a08b83036e2d7c4c1841109521e941c88acb169d1bae4b186ed16a61ad449a893910d6109c3758a67154629643488547104a2e0c73c8b7f16ee292e3b88eac904b3af43ec891b074a2ddc3fe8b4e8dd702340458e8f0e822e0c0db8b5f13063a8a2cccb7312c61bb45a5865516d61a1431f8a9d14d22aac2cc463f811e0224527862d09c614fc3ec891b074a2ddc3ff8b4e8b331bb44b18741036e2d7c39f8ddf084e24d4046808b14ee2d4c5ab8411073a129448d898311762e0a23ac65500d62c0c35a80cf0dd62e2c37684751696209431f8cda88eb1bb432a8b0100fe1ad4080866f0cf62dac5b189630c5e29345258a5315462a9c5378a5914ca2abc3498e8f0e821cfc6ef8935170605940c3859910d60bac75e80690fb2270448d8a8b08ea27940dc48258dd62e2c37680cf0caa01ac58186b51696209466dcb6b01fa18bc5258a53154e29bc5328aaf14ef023404589631bbe1d0421381b716a62d7c20883a7093d20965c586110c0a195435a866d16c62094490891d15762d7c53b8b529577258c046808b13062e0c3f38e8f14da29bc557891b12720e44213849e94ef3b0472587d90fda2ddc3cf820d169d20960358b030d6a20945a98d871c5223fa412cb8b12c6023c046806d157a2c0c037882501e6346466d8b7b16fe22dc43f8935154a2a9c5328e8f16ee2e0c501c85111d920965c58963019e01ac5818b5701ee3b5c00880a1104a280c5ad843d12723acc1b54a0391f63bd2412c8fb00da01ac02b846f08e210041f6892710420aba375c6050caa374435a882516b638cc336866f0c7e2d8c73f8a030dd61bbc55d89571a6e23fc53b8b7b0ede2dda69bc06b16060dfc7144abb9c6a353a53bce3512ae254c213886b14ee3b847274a77819e2c0403f806b16062aec5ab80f701220dac5048a9514ee1ea43d384e70451280e71a8b4b019e022c0358b031c962d7c770897916ae38a44ab895311fe109c4358d3706d62dec5048a03152a2a9c53b8a650f523a3c1118b8316a62d3c20887a49a6f1ec469b4e7f9dae3b045ab8ee116bd34de71a8d37170625b448d8e3b874a38ec5a74e358fb21f843f38b7b1a6e2e0a719cb6b0dd238d44828ee116be2dac06786550c5e292c5538a651c663bdc4ab837f11fe3be473f8b4a9df3195433d80e516c634644b8891b0fc22dea77bc65512be25d439f8741170606dc2e68b4b0cf62d8a770c9791b7539fe0db89710e8138ce1c88e3316be3b841c883a116a62d3c729820d16ed38d65b586e9019e1954580808d011601fc0358b0315762d5c07e867b024218bc5b18a4d1496294c5518aa714de283c52c8a6514163a3c5c189751cfe2dfc7188ef7079a0dac1f883971c693bde046808b084e10a4779c4a716bd20963028dd100d62c0c779882512ae23dc482890301fe028477acdad16a53bce0678655084e113422e8b5f16ae3bcc5b586e90c5e294c1cb8a6f14160daa779c45d00d62c0c337863f01ee38a400880a111fe2d4c0368057080e0fb4157877116ed3bc65378a6c9ddf17c46654eeb8026055c7354e858a7a2d8a412c82512ea2e1a412ceeb104a23cc47b893f07ce0fa47428b871ddb1b1c5b34ee986ba0d8410683c09d0b01bc036806b00b2015c02a815b0022004c1578565105624745c348259dd63744036806b00ae01544ae8eed07ce0fa4774815b1d0a004441288fe9dd31a7c0ab8ee911fd3bb619c8b529dd724845c34ee980de01b45818abd1a32336c4584ee792061932412c825055d3b960db8e831d2b3b4c3a04e89872e0e8c74a8b57169603940628e889dc7252c4154ee187462d2a769c01914c937465c38dd116ce01bc03586c70da21caa6e8cdd11da62e1a76fc8bf1dbb2a9476dcaa715193b6619c83e89daf022c0448391073a2d4c5a5866f1dab031409c4ed396ce01bc03586c70da21cba719c08d011625e47194ec590da1e9a747c96d0b9a198c39f4e8787e220d44934e7b89c639ea4d1c9a314d937467478b8300aa0164389871d0dc62d9c5b9808d011625b45bb8b531d8a2d5c6e88979082212a41da8e871a6a2d2c768c667123537465b3871d00aa016438986e31d8a3a3c48185f100de01b40358b03157a374448e8923108e15a476888fb06720cf419d8467002e255426888b10a0a130a768cb03157a23fc68587730f16005c740c0bf06c137465b3871d00aa016438986e31d8a240c2f8808d011201b45818abd1ba218ec74088ff1a161dbc3b9824d002e02fc073861f0f0a1e3414483c106bd3a062f88b03157a23ec19e833b1da232dc00b84b30f393746747805500b21c4c38e86e316ce240c2f8806d1606015c55e8dd10ee223fc19c833d06763b4400b82ad096612e474087970f3a34e444f8ecf841a20226e8c9030e3a17c4037806b00b201542b48ed11ba205742038ecf1292249a768c5f116062af447d833d0676005c268879d098618dc65b4dd196062af447f8d0b0ee63742767c06d00ae0ce41f38d0b055d3b1648185f100da01ac581805700aa2af419b88ff1a161dc43b982af002e02fc07980ab02ba117420383e69d83022c0448391072e0e8c5ab8b4b01da19bc09b4e8f80aa0164389871d0dc6) (ReplayFast.packedGroup 6 0x940be8de48a372bac28d8bd49e4b25744a9844d1321274603480e113822a2c4e84f2388ba0e3a790c311118d3a16047808909c613b47424e4d957a2c0c7264f1f867e23fa4ebca9d13ad3c7678b8aac9e3720a43594a33953a28ca777c66d1ddd3c6635e8b66941b28a45064f179a021e9a78ac013014239aa789c6c7170d3c46106879c9e1f20a41f74f0d841a0a12785c0a702b13c263b78d869e0f241c009850501ee194a782ceed170d3c0e55e8b031c9a23fa780c3b9093d3bb6776807e9dff02841f4407f80fe2dda77cc61702613bbe4838eee9de725d444a890112a53b2631687a71d7b34045284eb7869223fa753ce7f144534d632b8eb6957721ac7534a759d6224d203fc07f170d29b65b189c38cd2246a2ccc7d90fce351c5b144758f0e23fa03fc4751ba2023c045807f14da257c2cc8b831d7a270c3fd87fd13061f645b98b631d922d3a2ccc59915762d8c69a8b8b08ea2dbc02a80590d6a2dcc36f8d470fb21fc453a8b7a9a6b29b448e895f08ea3744047808b0112015455e8b0300b23be44bc8b730dbe2d7c26b8d470a7a1f643ff8b4f074234d45b58659123534d626b89030be213dc326861f0132005c3ba8d0b03ce1e7255dc7e714da257c23a8dd1011e022c02a805915763be44bc8b730dbe2d7c3318eff1d82246a55dc8b914da24845b786b51576145c5b94abb97161cd433186ed1576263a536c07f08ea2dbc6e8808f0116015402c86b50ed62dcc36f8a03170625b47798d4716c61f9c2e68a6d1e0234d45a78b7b17161dbc3768f031d5a1e62781c835108e2dfc4378edf1cf1351e04780891a8d280e047808d14053bce3ec8f0116f61fc43f98b63169e29b6047808b0ed62dcc331896d011a34d45c586ed1d1e29b45378aaf123624e41c883a1084e3bca780c08f01161dac5b9896d1a6a2e2c53ac87514e934d6047808b0ed62dcc4a98e6d120a2dac5ab86591a6a246a552c4e30c5929d64b6808f01121bb449a8aab154a2a745538a7514ca3a3c5b184d70a7a138c3d34ebf955a231473fca95152532de32b810989da173428c407f80fe3a7c5c1886b08ea2dbc6e8808f01160224036805500de016435a8cb7106a2474423876b116622c45b986df1202042473f8b630fe2151273fc96d1c6a198c2e688bf15262a54535891b1d1e39fc3748b6a821325b404580890d6a131426b861716c638d433185cd117e2a445498a9d152a28cc535852112361d14084839102722d2a74fc06d00de1dc43b788b0996f01fc5c1886b16de32dc5bd8e9f17162d9c4b086b50da22dcc3768935154a2a9c5328e8f16c61fc46f44e9f9d3e2d7c4bc8ebf124d3a7e23a805900aa022c0478dd11df21b7c5b98e9f00fe2e0c4b68cb716f6240478087970fe21ee45b18ecf1dfd3c0623a805900aa022c0478dd11df21b7c5b98e9f00fe2e0c4b68cb716f6240455e8b0309ae13443058b6311fe3bfc324864d0f72028c3cc81e7002d3bfe71a891b1d122d4a65bc07f08ea3744047808b00da015403780590f4222d465b86df1df325dc3b54cb780de01fc03687a1116a22c45c1847516de374458186b50da22dcc74f8cb716c63be46fa860b1df62dac37484ed1dfb3a3c769862c9df7240c3244ef98f2e1e744048ead841a2d4a65bc08f0112015c55e8b0309ae1e5c3ce853d0ffe3ab41088ef90976187c65b835919e13be655e8b0300de144400b89030be20cf447f4ead80de016400a81e50aca20c274fcabd160619643318b6b16c6240c2f884d711fe1e5c3ce8cb70ffe3a7a03fc86b08ea2dbc6e8808f0116015402c86b510a23ab4406888f111a1dc45c58b7b13862dcc36f807f0cc62d8c580c7fb1bd1270e4c0876a80ff1bb4580808d011201fc4b1893515562aa45528a9d15462a9c53a8a5914ca1cfc3a08ef912360e443d487a70d221a4c10c8597095a15c40c3854f147e286c4e1806904422d3c3fe828c9df31f643f087971def135c5b14ead90a221ac23a8b6f011e0234045808900aa016435a8ead0ede1fbc44a879711e22e2c4af898313022d7c5b986df0dda135c30b893516c62a943318aa714ca1d040db8b4b02720e4448d87ed169e0edc5a94ead88ea3744047808b00da01bc45b89750ed62dcc7568b529deb138c4818ecf8be21922756c851011e02344ba88f10ff62d8c33187fd169e1f64734841116be25c46c54ea38ede08343f9879a9d2310bc49b4e6d9206254a727cecf0f3938de43a84ed133e24d2719c0d9072a3a0c2198d679d3a0daa6a7c011002a180a23ac59908e934ee3f987969a6f0dac68383689a6b34d45a949bf937e01a268cc4ed0c61336e3f7879694ef0e8c1ce8b5f16ae34ec5a94599970e145e3688b6688eb19545b7808b0112015402c8b730dbe1b8c73684750b3204bc33d839116c6145c5c58e35123625c45a983b516bd145e3378b6b0cf62d8c32a89630a2e35dc5c1451792c61ad432a86e90a2e24d44358ebd0c7f1f6448d451795562a9454e8aa7149e2994316891b0a2e1cfa2cccb730b322e2c31f897112da2d7c5c18b5316ee1044412c8511cd11bae047808d0fb23a4231fc59917162d2c3088b730caa3744046808b0d6a20945c186eb0cda2dac374863f153a2d4c5348741036e2d7c4bc8e370822246c25487e907662d3a412c599171625d46e8808f011a1bac5bb87fb1acd))) (q (q (ReplayFast.packedGroup 6 0x2b6452b4a539592294a521cac1148529065778a40947b2bac51e4a2d958a28b2515cad1145528a65718a28954f24247ae4a1b888e36da03ecabd00f900ce55e8a1a8047008c0194aa385de3f42025c0230095011e01180468093008c02440418102010201fc081007d010e0408042808300ac020403f805600fa021c02b008501f655b807c801f003c03e400d801a01f2005c00b00f9005e59f801695432c9c00b4a9f9646005a54ecb1b002d2a6e589801695172d0c00b4a6f965e005a52ecb47002d296659d801694af2c7c00b4a53961e005a521cb07002d290659b8016947b2ccc00b4a2d9616005a515cb17002d28a6595801694372c0c00b407380e6005a038c071002d00e601c8016806f00dc00b40338066005a03ac075002d00d601a801680a7286c0294069951601a24cdca8b1335000e54d800293d72a6c4f549cd953627324d6ca9b135928565508a3c93972a844e549ed953e27b24e7ca9f139d271654e89c493732a744dc44af954612ba0f0caa303c1025e5518096941f2a8c52c49fb9546283a4dacaa71369279e5538a56832728a40c949e1945228524eeca2913b9169e53785a693bf29bc52e49c994de294a2d3ca430b4d271e52085a6895f28ac25749c5945a12ba176c9fb05d907864f381e0832727840c949c193be064a04bc9c7012d26e64e48096936b271404b4069938201a2029c9b900a526ce4d98052933726d402940039336000a7ebc7db17062bdc3ec87e3177e08343f08c3709ae1e6c47c8773167e1dd400b80bf0c4223ec1b081810f3e0b6c2c780609a3f1dfc68f4d29805234a270ac00f1c29341e0168d06845300bc1144d73811635ca7a9c0391ea53b0e0538ec29e2b180478a4f07801e3c1a775c6011dd5386601c8e189c0f260c7034fa78ee23e9a744cec11d11146e428851a9c8325947204fcf90da352a6c8c9011b2111ae3f8846a9ebb0d047ae4f6592123f3a7a1c9091ec93c261d78f429b5b0ce46d64e2592123c22375c9750dd5388e3bd8e229a431dec7124d1d8072348218bc085062d0c563bb8d1c8627021418a41b9810606e20dec083037906ee04181ba8163007405841fb810a0c4a00fc01f03f5038601680e0845b00bc11645cf810e173a020c01b008100fe00d803e8167007405945d3810e174a2e8c0870ba1010e00d80429fa302347e84f6987663da279fc08f1e7d37d601c8df49c2f00a470b4ee1920a3b82709c0291c2538a601a8e289a93241c6a445ed811e17b2288c0390a21142601c85088a1b00e4286450f8072143a285c0390a15137e01484de809700cc02545ef811e17ba2f3c08f0bcd17ae04785ea8bd3023c2f440c9804a0322065c0250195033601280cc865f0234197432d811a0cb2199c08d06650cd6046833483a3022c0e841d78116075a023c033008d076604581d8809300cc02441d38116074a68dc0391a3503de01a80f681f300d407c40fd806a03f207dc03501f5092e01b824a848b00dc12240ff806a03fa26dc02909b50cc60468330842f009c10b41d581160752124c0370491093601b824c848f00dc12344e18052138226ec02909b9085601382148427009c1094211804e08427b8c08b1ee13ca62bf8f28883f00a420f4fd583fe08241574fd38cc23a0a7e8c2c906613f3e19f8f649f9b06043728fcb80be10927e4c045026d3f1e2b086a89f8b15844184fc38ac220aa7e0c5bb0b5a23ba7dfc8e90b5e23c27dec5610eee22844154fbb8ac216f254ac4b10fa52a0e54a8a829f73011409c4fb789c61f4a7dac85118952b964838ae49bb3241c6ec4fb390461ac27d8c90711fd29fe5518a7e9f5f24044aa4fad8cce2e5a7d5c4cb09853ea626a879e9f4f2124415857f0f2d3e960d083e89ae7249c6b989289f47210c42280609f4320d44604f9f85460f9a4ddc9bb00d13e7616782ae9f371c5c4ac4f998b161e727cbc9030e26255a7cac5bf0e851bde37b893894c307941f349b780a629844db4f9391fa0fa27c8c305051d2a4e5498a9514d53dae7b583b31799265e4cb800293330c4c029899913fd3e3e15483e6949f2a74527862e9f1b01140974f8b83da07ac1f34f8991f61dc43ba82af07cd3e1e76e88c09f0b03645cb4f8385960f9a7c0ce79188d3dfe2ef87649efb21fc49a4f7b85560f9a7bcc8f50c953bfe1a38efe9eef13dc3244f758e3a25727b9c5f911fd3dc60ca816f03a53b6e45f8a719db629c27b7c55f09853db64c385e511dd3dae6218bcd1ed308346ff4f6789aa1e5a6f7c3ef07ce05cc672486190aa37ba42fc85f00be2182761c0a91d853d9611d83869ec710f41e74f61999a24dc7afc42f17c53d76120838e9eb7017402d88629acf1aa416d81731a1e0182235c76f09fa1f4a234c0d91ace3d5a1c6c46b00ee11a21c2c38d11ee0e126f1c9091bc53d6676f8ccc9ce31dec4848e709eaf036432f86309eab3c7449b4f538a1216ac2dc88ea9ea30bec1574f4f8db61b640304f4d8daa1b5c0304f4b892a121c1c34f4980ba017c20d4f47834e11b27a2c35f06b605f40654f4388a203a41c44d239a463d06014879a9e7f16242f34f3d87263cee21483689e7308043cc4dd5806e375279bc89d1e6b117c4aa4f33864222744774f31804a00a430f4f2f85a6106a796c1a30ca53cae35686af097e159a4ddca9f13753ca625985669e4f) (ReplayFast.packedGroup 6 0x3e663b88f990ee21e743cc88cf0ff6330426d513989ae44de2f8866d0c3144d63b78808a26719bc30e513191f21e72171c2e304b944be2f986c70c3943f62f986c7218906ee87e81ba9e3b15fc3584df3911213ac78e8df2a25b135c30f45c5810e1712895c019145d44a64159127923a1aa24f3c9e714c944962178938a24716ac2f551219fe61ac288fc5b10acd43fe87f86a8a23b20fc3cb511b8f3a2b8c41851198c02445e1a188fea22b11041e7511389c63b2e4858ecaa2231fbc3b788510f31442635c9108a21f195c2e68d3502d61d0a2e4c5c9106e22fa886c34122171dfc47f5109827e1a4a883c6930ae61a52882c03d0a39440e0d080aaa20343e435850ff83421ac20dcc1b921fb01a44f245778e8615dc3a050fb84861f5a87cc1710136032287bc3cf21eb27ec50f5049806200ac8248b1ca1e71fc46ec50f1908e24aa877c8470f3943b62fc9078a09f21f4827443f888210fc66150eb8cf64312874c7d90fc61fb45ea8bd721c22f2a873c57d0bcd43960db847ca1c72d4c005800f001a294a870c76f1bd1437e26b8e08a1bb17c430f50db82f604e286cc0ed12160e2286bc03d022143560068a2ca1a727ec1e750cd8cde4332868c32911e1433e2e08742a19b242c07683891b020e141a083430c3212c401b401d803a006c000810ea197156c2f350c989ae1e7a83dc90b20f5431e5b090c589ae186204ac0950c5d297e3638925125217cc52f8d66a1872f6c43a8bd6a1832f644378bdaa17f24a4493885d19d142f60db8b8ea177088c5e250b98fea376285bc7fb11d142d6638886f18dd42ce3b88798a14707ac1564d7f940a2aa41b58939019e35fa6f5d0a319aa37aa858cc2708522fe2857c90901da42aa856c90b0bf242a412086530e36426a855c67509fe193a854c2410a0e426a853c081010a097a83cc90b20f1429663d886f18f1428e3668e02a143230445f830b0b89427e3bf82a1105942760cd84a4a137003c0058036a13300f412e508b8ede20fc84550978ee2212c3ce5095807a1482849c76f21171fbc3cc4a5f882a3594687858d0d62422c31046bb80a6297c35d4d67925224946b386aca1233354493508f8b663ca2846d085079d422e04d8ff2a1130b5c108508790de3332842c9e11561420e51a89d8997b242c65e50818b9a21bc45f507f96f22cd44de507d8fda30c283dc5f10cde41e6076864ca0ef242c76750758442087466250738cde18622e3c6b70b8e1cfa838c79b0f2e0b64108506f90a2239a836ce270bcd41ae188847aa0d303b41c45065908e41947a78924a0cf088c72c506590ba1dc449382d7059a1e74416883109a216d470d50639de21cfa830ca1114b638c41e6505f83021b7a82ecd411269416e4d28ab0a0b313b47645057887a0daa82ac5b90a11414e7418bf4a0a317d426884c2a09f0c2c462504d888210fc4de504b91f60e2266cc14319b141262e6851ea08f021c0418742a08b40f436d86d919aa3594493504398d6314c3748c6096df2dbc007800b001a28a2820c31115c140fe5068368a07b2494494841519a940ee1a08246a073343c261858d0b16249281bc1b91336279281acbd10dd22f3a819cbc907422e9a818cba707362f12816d02d205e317c37d8c50a05f1bb43788c4ea05b31d462e86e918d13fc67af8ff0a0570a7441750298e4a1c9c00750278b5a16dc2a15025a00212f43275023855637ba2e2c5cb0b8a26f2810c5310a6a23aa80fc0c7081e0d7280ed01d17520e945c8501d873a0e6c5c6501b8336074a80cc86100c2405e26c879ca02b0bec17f81f4a02708fc3eb501185563e8c416500f9f4620aa806c4c90d09402e03d85b3201320cc57982aca00f1fd43e650058b6e16cc261500380e201d43955001807200d43274fff834a03f27fec5ad0bd93fee2db85109ff310bc21e8be29ebf24e47f78f5e9fef3fbc5fa8e7917e53fd643688149fe706840ac4ff197f627dc5f04f41804e3d0264ac0090ee22c5c64a4fef887a24e27f6c5bb116a3fae03b87309fd3009c012835e9fcf1dfc396c33b11fd1ca639680790e513f9603a80710e613f8e46788d910553f862fa877d11fd3f7e0d280f8985f3a741b64b9d985e198c3348b9c985f30bc3338b949fbb134c29e4fdb899214f27ecc7790f993f4619d88ff03d20d6a7aec35d06c60cec109404b8112012a64ac5f30ee213442b1862110562bcc358884919293c1e6358667173d387600882f7055a015c0054b3f967e31443308b9c9c2b00540f88565106536fe6db86e30c3136de30f817f0c31354e19e85f711fd2c5e6e886c5162d2d1e079838896870cbc16a82c910592cfe32c866717312cee537865915412cde25984cd163d2c4e008833d16252cce5e98659179d2cbe1a48035006e0e12595c05d02b12c9e013802506c52c8e01c80370fad2c7e4158af310d12c6e3ce8ae383ca2b8a58bc6990d922bcc0304b13817e2c3e1af835d05ae084a585c5f30ac6156c34c84dd0c312c1e214839308f52c0e3b885f309a22bee2b184c295e720ac167883295c70b2c1084ae188520e4c11183691b7e11ea549ca93118d2b664c28e1c95a31de470a4ac18fb6354a55bc5fb1e0d005e57b801695432b845504a9f95ba2a7a54ecad515392a6e5668a9a95172bec5454a6f95ce29ba52ecaff14b929665798a5894af)) (q (ReplayFast.packedGroup 6 0x10b40c950ef81ea0e3a86ec2ad10593fa6251849f11c62622705c6fb0c5d2bfe22e895495ef1bec49c4ae792ea255a56ec6e90c5d2b2627691be957b08ec7a18025050901f635480298b7620aa013c8a50e422572012c2f3066100264ae88cf12ad001e1d780ed1b5500160048007000a2a2c0048007000a0094014802715ba2bdc56488510f3a424c03e9207153901f64798add15ee257c55e897112ca2b9c57f91e91c16118c232807c95bb257c55e8add0012001c002896f12c225b454e8aff15ce2414770845323061c64389895505fe0e1c1c783af01f13cc60e8876a8f47044c28f81ab0f452bbe75e8630959b0bf41234a7194e22312012c009000e00145668a2d1fd22bbc01480250012001c002891b0caa457454f90dd1675382e4798abd15ba001c4aa895723c622740d28247071d2b564be8ad4959b00240038005159a294a56ac45312a92b3655e8add004a009c1d4835e9593214490b4ac58ee243ba55ecadd157a00940048007000a009c5648e0b15ee2bac1b08acd158a485c28d8a8a959b2bac798865522622bbc48d8009000e00145758aef1c162bdc9188f3124162b545668029004e257c4b8896515162b9c57f88510f3a424c73388f314821d1c4a9886b241128064f78a009c17482c56a896f1e6219548988e0b123548c60048007000a2b249058ad5159a10a45158a8b15ba009401391e5880e0d828c1c71723c944c69058ad5072e2b32798cac915ba00a40128009000e0014013836115162bac54f91831e62248c898515d8012001c002915ca45f0c44916c5cd118948ae22f83e6a4531fdc3e7503f844640fa913c30108dd4896154845f07dd1c0e38184e90c59488e4378936a4431ba47e9521f93b6289290ec10f1c920db290dc2450fad221644289ba95df00a401387d90fc62bba90cc2f7055d111622280d506d5485e01480270ffa1e7a90ac5f30c41285e37689390d26109c09d83e89337266c50b4d6f930635ba241c35f09060d82909ca0d06d9484647a8952a41f037c3174e0b8fb200a401387db1c152bbe7048aeea41b1c8c354520b801200140039207951600240038005240d45768ae8a8aa40f481c529520984463fa4682520795ba0094013920588220d827f4cadd07223fa456451fb9a060da28f6c3fb07cd3d0633780f6964f0e441424add8012001c00291ed002e2c9c4b68add15cd1bde17a832e8883110437b4add9e822b72593c009000e00145938a9b066e294a7a0d1fb11fa00a401286d10c412c9e5938f40a40725e470c4d358dd234d2900c47f02d211ea8ffc97712a547f633a864ca3a70f6c15651cd92f2249a593c36523f6002400380050722474c54e8ac9239a2c9a8fdc009000e001454551f991ee11344bf91f78e1a255a8fac6e9238d47ce4c28928a3e308dc22783849e8323f401480251e82195430f8adca3a700240038005072e474a8f7c2a9105947b60048007000a23ec014802715162bac428879c9e8323ec48d87d91e822baa8f5c1a703420faa8f4c7171a11479e0d1812ea3cb1c6403e51e3913a226c03e51e18f9a477e3e988990489466647b88fd0e2646628eec311160d476e2768ec4a3b304e409a819703a9475e420882aa3ab15048918544a3a72a6c19b8ac8a3a3067c35951cf8b661ac28e6c007000a10442008348a39707640e887530332255a8e4c19b03a9471e4b98d34a38b19ac8ab51c39096212403051c180ba016c43351bf8c6246f675e87aaa377088c06c84ed0fca00f47ab8a5114aa367c4ee8a0d04ba044423b836ea37313b432f803d1eae44ac28f51b7897616ac28851b5882e10640304d2b924e249420b84191a552ae649389250f32060455c51b38812102c7a780610b1a24928d8c14f0d6146be2f28542a35b12c428851ab87d20b341f751a9832a1d928d3ced907da0be47ce51a5841a1e628d1c3110fd22312218c36b05ce10c44dd51a1833607428cfc45d07cd4676106884b10920d6c1af817d00c1466e5b9800d001629ba8ccce190c91465e1da8dfea32b240c39288a912b9464e4bf8f96a323067407b42e786d60b9c1b644e589ca18c26d1c61d0c3e06046d14d27a03e349a8c7c0450a8146363c887930b21402647d9008a317134c89b5189801a003c01a5187911a1f3a8c2c4d7218a188c47a88fd0252045c1c45183804a00a43114d798bba35e28c0c4d919b545fe04380810a422d82501c06f00da22dc501517d8df6314a8bdc5e30ed945e619484a4a2ef02640645175865223b28b9c981125145c636886bd18cd45be0e78766a2db0b6c20d516b8a4e12c426e4a638be61af430e470794c61c1a8b4c4b90b6214228b3c6d7125145963b3876d0b5a17a28b1c9351cf221d46405155948a173a81ed03d0dae45528b0c7150e22426a8afc087010a23126c9c85b1b25456e0bb876ca2a345443b88847004e00a43ce5153a2b6454a8aec02500522b743688622a2b7022c0478dd10ed9456636891578be21872754c1cf0ce63aa28aad03d2122104c7a651538116023c3b551519a8a105456c514f87e2128a8a6cd65125143ce3b790f29ab319c46ac514b8be243128a4c677228f1af42f990c4999719c46655145873e06dc23f5143843a1ea28a0c4b3139715fc26e40b1939602c289fd0f90c41439621790e4a1c31fc4870513d935a26ca89dd12b0a31) (q (ReplayFast.packedGroup 6 0x1e6c0be858d256b0b6c03052b3868a0d1c54d52b191ee0fa41f78181059a01824efc9df155d4abe180847100f222ca956c65f20b14aae3ba879ca553180438f81530d594a9e30085ff15354a962c7818100c14a8e94f86d71e9a3794950c409124d4a7e49489250816379294eccd5083224a294dc8370a92205294cc6210f2a0d8294bc5e50cee1d8a94ac7f7252708e43e7529188ae255a947c97911564a3622a8954a5172d5c006800b001e2a6a944c983065623c2943c6bd23894a16612896519254a0e6128c0f1e762fda940c33d0eee23dc19d8b23066e0ce48048583096612e43e687d7048a3a8c93fc7f710d149f6062835ca4f717944c3876ca4f324243e787cd09f2090401c5277817e031c0ad51cf8be6473c7175275814a3f7a939cb4b001a003c0058a42a4e323f447a83870716068c07c51b78a8a46dc2a0526f82fa0322933cbcb17b62f3c3ee84ed1d9249764368bd8a4b72e9c5eb8bc517b62f245e38bd3062225cc570524d8a6a385a921c30f137934ae036806b00de17cc31686e916dd00160028d2aa36700148d94d27800a349a8dac005236945860029160a31300148c44d93800a364a8e1c005238542460029090a08b0014822519d800a467255cc0051571368e0028da29acf00146b350bf800a42fa866c005219937ae0028deaa1530014854509b800a426a856c0052159297e0028a5ea033001480c5065800a4192808c0052021408e002902280e700140394fe5800a3f92807c005201d2c5e0028b1680e300140384035800a00d2597c005165d01d60028074806f001401b5001800a400201cc00500712c8e0028b22a04b00148124d73800a35ca7a7c0051e9d218600288609e9b00147a64def800a37ba7d1c0051f453d160028f449c5700147154de5800a3792716c0051c5938160028e0495b3001456c4d65800a3592703c0051c0d33a60028ce89a2f001468b4d25800a3492030c00500c133960028ce499ab001466a4ce7800a339a8a6c18102ea0faa491c9231479400e2c684dc9247490c8a6800500ea4934423885b0ace00cc6c9892311ee23f403890010c3a05c40be86b11252400c4bb8732a29b248c926885b10a2005c8a69266a4870014491924d10b6214400b914d24ba23dc47e80350072194c550925b248545364af914ca4b7005c92e88fd218a195433b925b14dd490e52b865d248549b637d8934a47719ec0644923800a4934019891d12461b447158a6f2476005a92dc96d24854936926801724b61b44537923b92da497491d9242a4d319ec098525b925624944af924d002e496c933c65524ba490a931c57f0ac9474e16691d2a4c30b4c198525d800a23dc47d803700721f643ed9260a4b723f430e834f14a549660b98158a49b0014019807300ea28f45298005067223ec428924d1e9e1b1c36c86db082e083c2b28d251c56238c7f19253856a0b72926c00511fa24ac8da834f09b21882923c6d1248b2604492524392362a2c52989a1066e2a741cb8a9aa477001491d49a1800a00cc208925924860cdc1ad835d153e268451e5243800a4964929897914ba2614537895f249a005c2088071006a00e40398075153649145158471248624ac35a924724be498c52c88b310de33345558aaf12b63abc778925b14521cbc3768e8f14ae497447988f911f6194c1ae8aa11fa62a7c0628a42a4bb001454d8a5d006e00e492e835d24ce49a43e889070fb21fe459d8a2d24d70e6c48d5269800a23d401a8039121a192c3098a9ea4cf23fc3068a9ea4bb00145378037006a00e447e88f70ca61f5c5508b3b14822b7456087db24b949960bf86df0c2e184c29e5263800a24ac03a92631062160492d8564a4c71dc451e525f85960ab2923c005249a494c4af897915364914515841100e201cc2389243125649641ad836311f623dc923925f153d49863e98a40a4bf00140198f4f0c2e425c51e5247800a297400b8037007201cc011807500662964459886f0fae33345208aab0fb63abc3d48223153e28b47a783250509490e92c925312f229742089243248e0d6a92ec3671cb1491e002925924a625e452e924d082201cc019924305b20d7451e820d1b260cbc0bb849ea48b001492c841100660ce46ff835d248e24ac91f91a702e24912923c005067201c4019817f24b6056c1f682cb248d496e3638a9ea4b3494c4c28a6f12be493400b839107660ed45168a4324af1fa47685255818a2a7a929c005082200cc9299245124d494e002803300b6491c6d85251882205ec494524d8822260c9268859124d49364c18411249a24a2927c177094949360028033248d492e0bd81d2a48f3d3c54f4f0d87663c32921d247000a23dc47e88fb248648fc497807300ea106451e8a9f10a2031c00b88b30c3a188459186550f2a2904560924987220d8a923c00500664912921c0050066490c922cd931479490e36d8a9ea4831ddc48087d6a47f211c51e523d8b9a3d6291dc655167623f447b9000a473241c3eb5237891a36b281ec005207948d6378873ea46725dc49245a38c62168c317503d930a40f28a6c005006625bc545914d15393d961d684471ec948c61d6838495d703640864005800a2baa90bc777114647ba905c89f12a948264ba8954a40f067407c51e38df639e28c1c7f71bc54576374862ca263142c32941938282) (ReplayFast.packedGroup 6 0xcdc48580ed07560e2a72acb770dd64b643ce81f700aa2dcc3318b4b007a39541118b5712164cea72ad2d9011e023412d89f11a5a246c4af8e5511d94cee02a8b730cc64cec5af89711d814cee19b805516e6198c1d3838708a62e2c99cc96312354cde00880c8a5b34b645bb53358fb23b5e036806b00de438c02a8b7312da198c7608b5f12360e447828b7716ce17c476b861916ae19bc19b8b4b074a2d3c106930306b53b0648d887b9d822d9a37ac6f510f64b1a840c7eb21014cce4818f72a66313dc29e532f89a21882996c0c526570edc1af53298cc635da993cb770fe61bac03785f70be200cc992c509197d4c8e106932187660d6a98fc90111fd4c760f68244a637484c53d53198cb22b7298bc1e50425266e203892a87ef266c1fb53158cf61872989c2ab1059455e02a8b730caa19647828b6716d603148ab5311818a0d8265cc5f919714c3e1198386a61b10a41b5530b876e19ec0628fb8a61325e46d853078bfa17ec01953058746270a981c411170d4c064bc8928a5ff114c7104dcb86da372c12d52fd8026032297dc2c5058e1202867c6f5219d26ae4d58040a5f317e478f52f7870e4bd60f18212a5e718042ff8032a5e325ac37689f6a5df12e428552ed90822492975c6791da93c7e4858f1e966f134459b52e9916a20b202ac055170d490e3f48b4e86df0e5c1b7430d861a490a81dc38920760e126ddc9051b754b9e2ff88fe8e0b035c382862ea2a70eb47a14cf98c0233e272dc20706c138d606583608a2f21bc74840558a2e257c4bb898100a929de2198cf48b33158c3544517a2a6145c53b8b4b0cf22d9a28bcb770a2e2e2c2cc91530caa21445c1896125d132ee15688328a2f145c4948b770b3201ac036806f22a621445c18b670cf219dc5a58b6314ee38d465d8b5f0822438a65dc96f13852d6e3f98cba94db1f7495645998a2e249202ac08b0a2e023c02a86e70eca19544c28b5f17062d9c33c92eb169501564c28b5f1716145c5c1806d00d601bc5bb8599084e10cc2178b5716b6015473c8a6d16fd015628b806d00d601bc02a8a6da1e2101c8714055955a39fc19f8b8b170601b4035805700aa2dfc4378b53080e4b2c6d682af0022081c0ad835b0d820ea44958b4f106a1fa473e459997162ddc4c28b5f17061bac046808900da015c0378599169624e45558eaf14da0e441cb83a116ae2d3c5a9820d051e396c19b835b050a1f645bd88b5123e101c10c90a31cb220b45bf4a6d94da2dac39986550cfa246c3f38b6294db19cc5b38b53018a45622ccc98516be0e8c9768b6b25ce2d9c2cc8d5914d94bb64c28b5f0e661984975c3a325d3246c5b387e70cee2d8a973c67116c61f9c4e146eb8dd62dda972c35f01323d12971c4bd0a154b8605086aca5bf12f428852d5816e04ba77bc2c508f53a264bb892894070e3c13883888dd72e1c47c87730eea00cc5b38b53017e1bac3c28621132b1b1c03f46eb9d12265450186eb12353a265a98b670eea2e1c47c86551e0a3bdc30c499596ce1dd43b9803316a602fc3b788fb07224b541af8b4b041a265239dd1a306221cec24046eb8ede2dec3b88b87011e0234036806f0fb62e0c37588511d114b760ab83eca5ab0234045808900da0e4409780e516ae09341cd8397169e2d7c7868b529e2723ec47983ad07113a7e05c86849d27197482c4e89916e23aa742c4b709c138ee0ab86b09ba312dc26e4d47896e400a501cb8712be351c5c5896117062ddc3b787711405351e5bb895f1a8e2e0c4b78b5f170e23cc036806b00de3a7c4a98dd11b62438a6a3cb8712be2ddc4288eed12492aee7c582448e671ccc5bd8abb0cba2d9c5b18b770fe2351a55dc73316f64b5455d80cf1c761f645bb87f3169e246c04580891d2538ee55d80cf1d122d8c3998b7b25aa38ec7424ef789a200cc2fb80bf0c3a44bc03f4e8592362e1c3f387ed16ee2d4c5c18b4f0ede21448d24e3b811602247424abb96ce3c4c55d8ef71c7618ba3eac8f30fa938ee7448b6325aa023c046895b155638ec3f38b77170624d443588eb25b321445c34e3b8e662dec96a808b0112246c1c88e3b16a63b545a54abb8e662dec96a806f00b22ddc3f78b8325b22d9c78986191dee17cc2fa862f0aca256c55589351cf22aec5bf92db908e2e1a96ccb6716ee1e4c3998b7b0fe62d3c3ec92d50c4a246c1c883a516a6394c5a54f139e2601fa8a3c90911fd3a267448b769d270e441d28e929e33109c49c4ef7811e022c37386f10eca2dca744c73316f61fc46a38b669d0b0e4409b8e3b16951cce4978625011e022c035806f1d0a196432e8b6716e62d8c5bb91470e6601fc3b24e859e32189496c92d5011a022c48d8b7707222d9c5c38b531d122d7c20884a913062e0c43a8ec909da3bdc7424f19811e022c036806b00de1b9c37d86f116de2dcc78c8764a5b31e84047808900de1f643f091ad16c54b5e062861ca35b150c8d68544a5ab257c4b1915316e54b4e22392d102e23342968c3a706b94b3e19588e8a4ff1fcc93f52cd882a3352965c40725930ce41f3520b9202482a963c9611269272e66089caa58b2f84608906718154b0e1c58acd07114b060bf8e17257f004c06550f588522c1c87a83cca57b0aac41852b586be0d6c0be92b4a5770ce41ad92b98806101403052b786761dd41af835b0f32))))) (q (q (q (ReplayFast.packedGroup 6 0x37762f890cc9bab16ec8054d9d91f24092568c90715a1351e4818ddc971721fc49b4b8791324a525c1c90721552dfe3bd9012968f242c5a34b778efe4af25b9c89f24812dae1d691f096cf19ac8ac4b63867e467a5afc77320a12d5e17b90a296a716c49774b4f8f12351a5a5c1f123a52ace0f2925e953b02848c8487b8a8216ac2a2473380660034005800f14811bae019800d0016003c54e408f9b3a01ba046c0a1240d01be019800b001e0034591406d80663752035c00d213500ce037806b00da00cc871408b921623fa03fc90b1ee50166200892880af13143cf405589ae1882019c08f011a2d3c01983a116bd00ce047808d169e0e945a5839116ee2acc01982071ca62d9a019c057011e02345a7839b16ae0cdc1c8807f16c62ddc0368033099601543f8824700b22e2c2298089920a0e1a02cc07f16c602345a78ab316d6023c1d28b4b0e6619ec5b3405596ee1bac02a879680af023c0468b4f074a2d2c1cd8b570722022c04480e525a901565a9808d169e21ec5bb805516e6015c02c92d925b61e545c18865170e39525a9c08f011a2d3c1cd8b57066e0e445bb86eb00ae01641ad879908224b6496d8864811b023c1c8807f16c62ddc0468089041a1ffc1474ab3811e01fc5b1839b074a2d5c5a586751d55023e43d8b7700fe2d8c02a8b73011e1f643fd8ab2932b0e9c2298386811f01fc5b18b77011e2e2c5a9805516e6258c43d8b871235023e7068b7f16be2ddc03f8b6300aa1bac047808d0116022402b80591c9a15143cb92d925b621949848411132a25e434083b5095139365bb807f16a62d8a706cb671e0a01fc5b1913916ed34ae21e8368970f2ddc37587970f364b64106924317052dfe5b38b7f00aa2dcc4b8887b16ee01fc5b186eb09ae1e5c3cd92d9041a2e0c6d08b4e96ff01545b9897110f618fa5a9c4d716cd21ee02a8b730cce455c5a541058022081c7a2407f820a2ddc03f92d90dd601b4035806f0fb21fb47608b4e820b01545b9810516be25c4331807f25b22ddc375891b07422d4c12a8b4e80ff2d9c03f887b020a01545c3899516f7263c4924519868a23fa03fc87b1c1a2dfc7568b7b00aa2dcc5c185cd00fe13145bb86630fce2d9c2688edf16d613b428c8a2f003234ac7268ed69dbf2d9c2f88ede9daf21ec7068b7f1d5a2e0c02a8b730cc604145af89730dd63b5a76fc87b1c1a2dfc7568b8300aa2dcc331810516be25cc03f8b770dd613447268ed791fe241464e4e4d80de01b40358e4d21c53ab603f85130dd601b402b806f00b2227c660882b105a136c2b285f31dbe33b2706cb8310f61f9c02a8b730cc62ddc0828b5f0dd601b4035806f1c1a2dec7568b4f0fe63b068d290e29d5b01545b989731b1538363f3805516e6198c0828b5f12e6173403f84c51c1a390e3f38e429c1b3b045b5487b80aa2dcc0828b5f170625cc96d8b7f0cc61f9c43d8b671d8201fc3f3805516e6198c2e684c516d62d4c7068b7b1c873f3c2768e429c1b2ddc03f84d10fce01545b986630a261bac4808ead1e064c9c5a7487b97061f9c96d8b7f106a01545b985cd020a2d7c7068b6b10f63b5a76fc1f100660d1c1564105820a2e1a6b8c9030be223fa082c10516a63bb4984410596ee2d4c03f805700b204143ca92d925b62e0c43287e708222d9c76b84d1072239341ad4105971601545b9896316ee2d4c331807f170e2d9c208899509a224b4726898317061f9c082891b169e0e446b84ed780aa2dcc33192d915672acc5c1407fa3b62dac03f8b770dd61e5c96c8b830fce3b5a706cb8300aa2dcc5c58e0d1dbd476e02a8b730dd62ddc03f879725b22e0c2e692db16fe20d48ed8b7b0c4a144c4b687e716ce4c1c5c58edf90de3b7c981530780ae01643758b770f2e4b6496d8865132a1e6c036806b00de2404983862111fe0d4487153078dd601bc2fb85f50a1200cc0f187d2a3b701fc5bb805516e61bac3cb883525b24b6c5c18b7f0b9a1f7443691db1d5e2a444b688be9cab25b4082407f9caa1f645bb807f0fe61fbc9838b82897f12fc2b25307969e01b4035806f21c601545b98b6b0cae3ab2981c6f11cf13ab602a8b7312da2e1c082c91b07220e841d2839b16ce2d7c5a58b5708220cdc93e407f9caa2dac3ec851316ee1bac5bd807f1706202475681051a5a476c5bf879d25b74b6c5bb410580aa2dcc4b685cd16d613b432b808d011228bc48d851f07222d9c1428b530432394c8df810516953ab603f851310123ab45bb52f3920a0cfc22e838680ff39545b5805516e6195c3ec8b770ffa4b645a7807f16ae0e6c9838b8b25e6246c4b88b8716be104473452f380da01ac03790e280ff01b4035806f21c61f6472a8b6b16f6144c02a8b730cae13b45bb87fd25b24c0c9838b8b0dd61e7410392f300fe399c5c352f3920a1bac9798d86a60f01545b9865726714c0e5a78b6b16ee0154375806d07220e841d28b5316be2d2c19b879d040e091c983890517161ccc33f930324f94c1e02a8b73070e0e2c2138453019e2e2c4b186f10c6635046ef4e5596ee1bac99a8b830ffa1fbc5a792d91caa0e441d2839b16a62d2c5ab8337121603b499d879d03c64b0a72ad33517064b645bb87ef16f61ff45a787d90dd601b45a9879d040e091c72a8b770dd64b643ce8207260e3c1499e862116cd4cf60628b66a677) (ReplayFast.packedGroup 6 0xdaa0ace2b2806504e49389250db246d2a08c1f506b6503e16682b0a81b24242319346a817104447b835b124e36c416c858f10c545164b99144a81308043cd4a7590fe29d472c514586224512a03c1ff06b5501649489252807215c8da50558f9e41543e95401840e1e729f5c5f127d6316a9ffc0470a790a9e153800ca7fb1b4491953fb91fa080c9fcc41706c14fde0f582b127eb01ec80a93f38fae1f3c3f88508a7e322ac4aa53ef9946246a9f6c241046620229f5c5f10bee17d45508c53179e081c80bd3eb082e106480b53eb91fa0d849f1860d27d3364c49553e791c21d9a9f2c3ed033e056a9f1c8fd018e0d829f0c3ff07fa0182047c7f1011d182e47c879d09b2182c9efc92b27bb102c9edc40900c14f6649489250816364a6e3c7ff1b8d4f5e2a489bca02f23e40308d93202d4f562048f4ea7a725d494f52a386b63b1c1b04ef793024a8a163c2c71ded4f461c9821b1b714f3e33d90c517a94f3655489fb1ec54f2e0ad8061033e10249e4c29f07cd4f1e4aa895705f616ec00553c587220d7c81853c39122224c005531581724c52966cbb90fc631da019c03325994a9601992a4a56300cc95852b580664ad295dc03325754a8e01992a2a53f00cc94f52b780664ada901c033240540f6019903c800b00cc00251b3806646ca693c0331a4d46d601991b4a2c300cc8b05189806646226c9c0331b25470e01991c2a12300cc8485045806641128a8c03322a146660199198a33b00cc8ce4ab980662ae26d1c0331b45359e0198d66a17f00cc85f4deb806637aa854c033215142b601990ac94bf00cc52f501980664062832c03320c940460199010a04700cc811500f8066403a006c0330019002e019800a801f00cc0075029806640a27a7c0331e9d218601988609e9b00cc7a64def806637ba7d1c0331f45146e019851a9e4f00cc7934e2b806638aa6f2c0331bc938b60198e2c9c0b00cc7024ad980662b6270cc0331c3135960198d649c0f00cc7034ce9806633a2694c0331a5134760198d1c9a2f00cc68b4d2580663492023c033008d012601980489a3700cc68d406180660182672c03319c933560198cd499cf00cc67353c18fea225c9dfc4fd0fa14ef6019806b0016003c00680390fa13a861d88ea0a777210441753b980661b243628060a76f1ba471c53b58be219bc30f53b391fa17d42fb835f03fe00d29d8c3a3275f198448d4d198cba34629cbc3ab018a4e5a9d6c5f1067e240c6bd87130cd603cc07a895d0c9216e4872937905f60fbc0b9815aa0d30ec483453ab92f63e5a9d4c2d906c14e9e4aa8ed7071d4e960198f4f10c94e8e2c6858f0c414e86019820d234a1e6c2c692b4a73f32442198c22a73b10cc1b54f5590ea1f747aa539b91e623d49ad53998ece1dac2c385e8a57300cc95c5397806649f41af8d27272b0b5c0c08420a7270b6c16c8362a72303041da8f5ca71f00cc66a882ca71b1924329867501ed4e2e01985ff00c233a42ab86a8a1ab00cc00790d4a71300cc8da88511ecd3bb6019890907161f4c77687cea70f1f9c9c2c3a312354e0e2da93818bf21acc65c86a926ff05d48ac537da6f619342f885fd01954dee04c80f6a6f3117c1f382fb12b93e960d38fa48b8313ac2e0851ea6ef23dc47d87d31fb24dd617f82448c6344ec318537380661b3c3698060a6e3195c71c536f8d8a1ac29b6c43312754dae418882b05f60ab29b4c033001a002c0078a2aa6c720ac9b1882ea6cf23cc4a6882a9a6f10a41cb8d36a6cb00cc447900f105e25549b1c77f26c30be4156535f80661b2c36691b521214a76019929d12494d7601988511ece2ae29adc03309ae43143cb879b1b6e163c16c8060a6b329e44e486570de238e29abc2230fca1eaa881c8fb11f2069488153558b6212e42b25353802a157c15753518066156c03086c302921ab269fc7f91a7d4d3e079838ea69b080480a534b8a124d2600980f8a68f22ac4ae5159833a45629a2c17703a14cfe0d3933ea6871fbc3e753418fe21f3a99fc19f0d594cf60a783eca67313ec324533590fe2f62993c39d1789375e6eb8ddea60f119423190e2a6072f2c32e8bcea5df1c5c96dc89b12a54b6640088f0a5ab0c7447652bd88ae11548715295834e1da292fc0f100e1439e2d490e6a4bb038c0385243885e2f22920c2371c41481e0d885c4a3e30a4440b51db846a0a2a8e9c2430f9d46ee16b83e6a34708fc0fa519f8b02159a8c8c1a308cd461635986a902ea05628c0c05b0dc945660508158a2af00cc4ab8eed12a54396019800b2311433617c8832a1572f6c92e8bd6a14716a42be85eaa137107c35986a902ea162c372507f846e0e1a83ac1d503ae05dc0228134a0a305f4212502588c63e62809c725201722944a94f99914e25527a2c30111613c16019800d001e002c5454f038a82150c2c284e09ddb068c68d4edf808a0a3a76bc2ff00d53b0607a864c80d700cc0354e4b8cbe3b0253bc39514ed36763338e4a968f259c98148af91e63672456c343168d1f56019817100c11f463ea87d08dc322b403d88ae8dbb1b7402e86e09d830e4c8dd4ead907e3e62755c02f20e9390e32e8e429d271f847494a6d90da29b272ac67b2309394e4b590e48373020c0dc4b37896e2cda70ac8fb1c292bb6576907e9c970e8c7254e4d90a64602706c96f2345)) (q (ReplayFast.packedGroup 6 0x23fcab5c7bf03e9559684d95650e1655a663e956792562494200898eaacb556463e55638de231aaab0c3d9125631f2aafc35b06c20edc065555d933631f284dc7212ab2426aaadcc3d172e196c6205559aab2154c9ef55598d5e555e1ec892aaaab005440184df12021dec2f988fea1370d1484d87750f2655548e785f309ae13641f283d9029e4c7c40481f500c209b416e5555a1361e4c3ba872108ba0d1403d95551bb6555c3ff824b03ea0f9435786ad0b6a4842aabc7930eea0d1400a84db101215fc35783e507b207d4138835b17b955563c987750e42113422e834500f6251c4c8894311fe17e4aa885350a661fc43ff84d50eca092c0fa83d7053e01840bb836117b955463c98775068a005426d857f0b0a1abc2de83e50a1a1f040fa509b8e42426c1ec86af239e107a84dc7212aa2376c40288030a66555429a876321362f52aaac721068a473c2f984d307ca053c35480610b6a07f44a982dd11e609b40fa5553991e25b4639509b83fe0d1420f909b0d5e23e41f2835b04e207d26edc9011bb555463908015128e554435485f309c2137c2c285270b79554622689910e4201e400a85530b52107c26e867714c61d949a280c517a9553e2058060aa9b1c3c0cc8764aa97161426d5549920e193aaa3c22906d155162c7882aaa8701842ad900ea67b4ae499e554185fa11baa9fc19d014203faa9ec05d00be108a2ccc5ff0b3154ee21c843b1985459e10683b306c52b664c2916715b154e647c876f0c9e19342db92e2aa6f088444187a8a9270034a49517b930e45ea8f2c33923c954d62f991cf1e521ac2a17d42f06c154ce36385f3217e24944238d9302e605f48e786b11e521882a98c95f12de309c7028c92aa5f224444990e4aa5b23b447382ef05921ff4196552b898e14fc2be84c2a84f0184a119426a3b707fc8ed55298b16508aa93c7fd2741549637486590c59548e33b94eaaa43227c4ae551f91fe0cec19e8038aa3b23ec1af54b38ede08d4a5955198ede5462a8dc76f01ee50fc00895198f9a1f5c3f98244aa2f40c448d55158ede1fcc1008d22aa271f9c1d09500aa230cf419d94c0aa1f2e4448d550da7d6542e33792d6aa1319bca8180c50c3a162c7a791b52a0f08241b155059df6193428380eb21c9540e06293b4a40f481c23f550192de52d2a7fc7d70fa21dbc40554fd8ede1fcc3e74cd9827e3362835c96f074241aaa7dc2fd048953ce39394f2a9f33bbc6a487270e4a4392a7bc11526f553d64ba9414a9e71c9403554f18e263bca047c76f011d53be07283c2a9db0d0c1a08922a9d71dbc3f8935aa9d3068419f83ef1f4a0b3415754e7992e246aa5dc7270e4a539c12194bb11f60d04a6087d6a977090c1c794bb0c8e2dfaa73c3430016090c9a754e5868201c27cbc0ed0ce619447cb8e6d08ca346aa71cd4d29c324a420a8d92a9bf03b41d78384a413227490453398cda4ce2a6ec0490509536e11b838ea9b3118c232800ea9af187c6db80c8a9ab03b483d83b129a740a411b8384a99b1d44a6654d18ff213e466754cf8762530aa66c74b0c31532e38b91fea993270c5c754c7863e0a12a5ed48d0e4e52f2a62c00f0a0250e29dfc8a9277d530e23280e9070948a644a9228a983141401c54bf81ea50faa5ed48d0e4a002aa5dd0ef071e4d3ca1f944d295200d2877c46521dd52e61d8804b026152de3f694b58cc6246aa4ad49129292d6e3b78b5aa9671fcc3e954b195ae193aa57c77b0fae225c44c800ca95b03d4228838ea90f141c228844f290d52ae7788742a95314143eb54a78eda1c442f454a5888e0fa2a51d01b094952866b2892ca93f32444b68c74a93b0bcc476549b874a519aa4cc17703a5525e492940322e552560d385bb0602524e005800f14b952462dd81a706020032a47c6691cad523607985fd0ca5522e1b9835ca91311440368337074e113c872838aa90f0034a385485914622848725483912e22648725481984e25bc648547f91de239c16a832ca8fb1c9c07a846500ee2a9c3e494390ca617f4038547ba59a246aa3cc89512fa2562a3bc56326d547c68f883e6a8eb0cdc1d48f42a8e706b44de54718a0a141c0058038a8df003c005800d154151b619b946b87523de23d9d3bd00de1ecc47c8652a8d325c43754f9b848601ac4548f9aa8cf1fb44e150a9848642a4329546587ea1712a31c40f03a551863f48bbaa8bf4d143b587690cd651760bf80caa313227444d9188a8b7011c2a15459851a0a2c1688330a8af22944ae5455866e0ea483f545380c2136430c545180ba05dc2f48764a89f2e7448d544d8ef61de401a544b85a20cbaa24cb3f1235511e2d58508a88b1a1430e54438cf24dcc30e5441840e0d7aa1fc8a911564392a1ec99112a550ee10792b50f3950e681485fb0ca550de27d8650a86b321c5e18bdf1d4631faa19c45d12b94d463879350a863224c19088eaa85f0cf419d8a5ca85b23f435886a903421cc2a15c2f1065d221e417882b03e60ab2442c887110950a643f8e92a84f03041ae4f79847624241c546519ef21942a12c8e311b20b72a11c40f081a0182a10c58d00c15076a0e86aca83f17cc717941d8d52053c2ad80609f3f10247cf541b8da23a22a0cc9771f2d505e1d4833725692e46a0b8b93072e2e42a0bc3a3073a2f8a8d0c76d23421d8a938d2710466) (ReplayFast.packedGroup 6 0x242c723838aabf30cdc1af5335a66a2f5aafbc70b1e0957d61d38b0eabe7113c38d8f04abe31c6c485800f00164002af7c90b0c9a3b3c87295ed81e6140401c55eb8a4e57a62588508abcf322c43f8c84abcb0edc1ae55e38a6616142f355e18016005aaefc00f001628f2aeed5d11e09576e1118cdeabb330541cb8be6abaf527caeac96112c631c2ae9c3371b5d574639086a92b9f17fc30080749657003c0058b2b09c157360b99158ab43026cad055bf8bfe180403955af9926323c4b38c72aadf193c398512180ba017c210438387064484ae1800d2ade5734ad795beab9b1dd43c995baab97080c16e55bfaade4484ab0d5612a6955be1c191212b86003417c83012b7e1dd43c9882d1e5254d4ab78173125601b400682f90eea07d4ae4c33b17b9571e4af85e711da554aae2c6370a11570e0d3819f1c5d56fead795beab830c4460e55bfa24201dcadf8535002217cc30e95a12a6956fe03b9121002a004426e805d02b254d2adecb9d2b0556be3bf95b2a2430e0c00a91212b5e1dd43c995b12b7600340aa81a70d5e3ca42ad82ab09b620b43f887fb116956ee1a282fd2b730a940fa55b188be118400655afa24231f4ad6c99b17a955365dc8c7718f22fbc5c58eb120cd448600a80112a9a23e43c284e1083e017489086a8aa9b0e0cad685330a4e14d43ec95af0f261fc43ff84d50ff656c479495b3001a55340d395b3001a067c0d186510d5a325c47a88fd2b7222d441681eb2b760e34acb95532a2e508c723835aab77325c0d184510716263c1c889252aa6246aab9c939126e559443a9572ab7323f4ad9800d0d56115c12581f5104e48444c8892b2b6f46d4adac3f124b556ce18082f9105956c6ab795b1034e003403682f903ea23f435881731256312aad8c6af0292003403682f903ea23f435455af870656b42998527002a138420f95ab00ba55bc008800d02b20c0435795af0d6223d42fc8b7f0e6231f449589251302261440281ff1e9156be00881590d5e003417983011292253c4768b7f17aa07fc40255ad802a137c26d87750f2601742bf956faade56ae0d3819f0d5d55be008800d00da056417c86b111fa07d2355c46508c600321c1c3830d5655bc29a80790be600448e795a10c3956a61a09595018e080c03055a182e20562ab7c079070601ecab78471068211b435595a10f261364aca959717b9569e5eb8bcf17a62f7c5ed8bcb26b2567aad2d5871925568e1a09146ab4301e41c186ab002a004426e805d02b2473aacecc93191629d4642556f8d5617cc1c1807b00f200443908cd30d52473c2a985b10b6a056402d817102e605bc158892b2ade566629a861caadf17cc00a84c509ba1dd43c9861d2ade5664acd88092b3a23dc1a0895308ce25fc6478c3918b6322c6398c851c871734721559f97ae2f3c5ec8fcf1795567647f81f5120a250c138826d0952119aacdc9010fae07b447f55998eea1ff43f7957f11ee0d044a9897d08cd55fe47f81f5120a092aab7ccb91ae219bc1a08e288d570e0c03d8079002a1f64ab786ab0aa616c42d984db0a6a1ffcabf959908d956462fc890b0c9155fe84d957f2466312aac7c35b06c20eac9a2557f992e312c4958925236a3534abf543d920a114ca1e509b8bf23bea355c3832ade01e403d909b08e211b43c987752b1e1aac2dd882b2b221354acccc4b2b2f35944955595a846564e1d3835aab230d0400a84db27da5642355d59300f601e400a80110d561abc0ac805d00b605cc0b784db0a6a14cc3ff8765065e24ac4c48c93095231141c88c9715823122355c015002217e448586ab02b2017426d85350a4e1922ac9c3410f261dd403d80151f7a1fc412084db2b2307d402f82b0ab1f01e41c1807b213611c41a0846d2ade1e4c3ba80150022109c3ec87fb0fde381c26d805d00be056435786e70e361c2c2dd8c972a86324c1589587127207d4555821912b6311453a8c351c72315a84dd56f0f261dd41c1807b00f2005400887d90e42426c354815911fa17e402e805b02e205cc0b7892b09b60d8429a85270a661fc43ff87fb0eca16f4aa988a5056207d412584532b1b325cabe556f870601ec03c841f00220054270805d02b2426c2368c4b2aa324ac2438924a1371c84357438380f60d1484d9551239e17cc1f2956f0eea1e4c3fe87ef03ea23fc1c1824aab1731e46298c77186213b47315589891a1224476558792c631caac2c3b524f9560e80e891aaadf55bcaa85581966655f2abdcc7910fe31daaacc97b0ec5554684d80150fb2310c3fd87fd0fde136c2bf8b772aa25564373871b0e16325cabd899b1c0e2494abfc95f2afb40cc48d557b99263114ab8cc3918b650a46455559a136310caa880150ff6136c2bf805d0f260d1400895590d5e0f64abc8bdcaaa31fec390889b2ae25542abcc07b00f20d6c1b080cb232e0eac23755419872550464755779926316c3788c72aac7558c629557398da1bc462a5565992231643788c70aa83324c62d8c8b18e632149ac8fcea137426c1a280792aca1dd43c99573239e17cc26b84d907ca0f640a788ff03ea01843df93ed2a820b741928808aae7426cab9870b2ace312aabac3fb08022f72ab9d559189555c63c98775068a01ec00a85f91e3e23fc35486ad120e154c1f284db03ea1ffc125556faac2473aab6c77b0406))) (q (q (ReplayFast.packedGroup 6 0x312c67486c12cc25994b318c972b6e599e47e8c9caccb25e470255b7ac76119c17c82f32b6e0b72b30c6c10d9a162c232845308c624140ea965b11fa1804b319661019a032c8da83ab06b55986b039660acc731246208973182959866248c4117622e5c60a92578746495ab2fcc2512de323ab2ec3ab2bf1596eb1f9659ac8a23fab2bd5fd0d6559562dd800e9f8b0a84006877f1f8957d619b95f4aca7068c0cf8071068602aa8c8d09f12a623cc47b93672b661a842339191015601c2b28d42306b9593e236898d293b0c04a4e564d98e625ac612564bac8e56443288f290346592603d8470ac8f19448ac86b2ac8b0d041a18074ac8731cc32c8c5aac8325f444d9174ac7f58ec794800b2c7b272c359563b80f2067c79486b2ac730d041a18a8aabef0e0c62195dd8d8e31f278ec96112ca308a55fd1b51d6d272e0ba819f02b10e0e1c18abf13963c743c287932b6657dcaee84d12b8658e4b1880752c1558e6b0485f32b6633e4a0f8e2f00ea0a8c1ec83e3105a0b742cd88d30f6e22d2b04c5f32c1225444a7882d07c223fab04c5f3283e38bc15183e3105a25342cd55f7a1e2102420583d700c215fc41855dd957e3c743c295b313960e0caee81a72c6257dc2658a9eabef57740d389cb157e3c743c295b307065864afb55dd93962afc1c1859919f22a7a7e3d2b906c13c764e58fc70be65774495840908160f6478e8060abbb3f1cae189cb2c125774b188abf070658e42648a3cac73570c8a095f7abee16ecb19c00f2c1557767e385f313962afc1c1830105f256ccaee95f711f6055c2ad914107da14d495c861d017a0184b16c40917b958264e58abf0706166467c8a3c9f8f272c55f8383083e56ac71d8fc72bba57dc2dd9608abef20ac41788f907ca1ac2aeec301198201ca7e3c6a90d5e23e41f2883093972afc1c189cb0f0a56ccafb84d12b8613647e395dd139657dc26883832b862afc3c295b31f8e3754b05c00b15153f1ead98e2f1f8e05640b9892b151557de55f89cb0f0a56cc1c195f7034e37540078b2b09aa3c14aeec9252b2e5772b04c00f153d57de55f89cb0f0a56cc1c185992ac22a7c7e3c6011f8e002aab0c19f00e218043564b2bac32558426d49cb957e0e0c59595c3139631f449589252aa2121caeec94908d955462f986a90d5a4504ad0959893970e0c55f8b2b0602554466089cb00e614d42f9861d017e2f52742cbef073a2e7a595c41f2b56554459595cf0d5237542dd8e8500be4d8a595c41f1656003c35884e111f2558602f936aaaa30c048159362957f0e0cab08abf2aa224ac1ec8409081654d403084d5099e58b2aa8c3832ac22afcaa884d12a6a055c54555799d622e2aaa8c3832ac21e4c55f96332c121f64aa8960b088e58e4aee95f72c6257f454f85ff001e133c358870b07ca0f640a783e3192e55e403082dd064a545ab1cc5f92c6a1c6cb1bc00f00162a7ab1accf92bfa1aa2b05d5512c12582c237563380f60be417995bf1e5238ec358807307b2053c267960eac17582c5ee5631801616cc71d560b8f0a0cfc3c995fb2c5a135495d83752c1623fab16d6191c762a7aafdc33f0bfe133c47f8375257538ee3008e3aabbb33e4afe86a90bfe2a2aaa8d60908be445c22f960919f257f4aee4abf957e5544ab08c4b09b21344afd8abf2c121e4c1c1962d08e201cc5ee962fa8463a0619e8e80ac5b558462584d9157e1e4cb15cbdd1a4f0cdc1d38d2706b558a66458bf7190a419c5e0562789062f72b12c11f05094b1660492c5175557deafb95a4ac4722cc03756218c022a7ab0fcc290cba30f2b0ec65d1851586e6498961191d43068608bdeac3315fc25984daabdb1934af69590abf72afcb0495610f26312c2f984d709b254d4ad095fb11ee585eb008bdcabf75824ad08abf08aa114cab087930f0a0e0cafd88ff0e42254438680a700de578c1a4942306c6459cb0ad589101158466388c6d18de2fb4aed8bb6ac03508c1b051178e423c1255fd6092ac21e141c184272c020e34236807b2b7e3ca455f86e7222e249449586b112be0fc40b9813b2b4205641a1807f0e621d448978c4d12722aa44fd83cf17fd445eb04960108da01ec79483832b7e0bcc17c838d2ac21e4c3c28c4b09a213640399613222e0dd435895f9029a5842b09c0bf017a584620e960f85ba0182b06c0bb015558161c687092676581419b92e5071558161c687d907220dccb0285350a4e193ab02d285289d2afeb04960108da01ec79483832b7e1aa200ec01d157d5806ab087850706580426885f32a6a58144a4894f2a6623fc0538a8aac0b581448295faac0358044a795610f0a2544b0487210e3a1c34af18f29129224941c1960b11fe1ac405395a11fe605ccb069307069158363c28c970f261f646c3846705e623b41b195531c8d582e2ff86011515582603c8f292b55581e0988373027158061c196012c0a17fc30095bf00e2119ab02c6ad0d52067c794960380f6119ab00d5610f261e141c18465120a57ec47e85ff0c0200dc01180352bfa0e2c35795a102b201740b9816f09b60d8429a87ff2bff04c41e155fb91fe1ab435480a72bf9558662195612bf557f679484b300e957ee62195c30be61f6463e892b2a6a2494ad0817312be121c897815922b2195429a80a722821aa44a4875108da0e3403d82fd0e62) (ReplayFast.packedGroup 6 0xb2c10183ed02ae28f2b44c71d2136346c736568798e625c461256858d8e2f72b27cfc717b93eee39088a51f75426e38e909a9f8f0ce47e34a438706120c7098e170f261fec521964f2c915a0e14f8a8aad0356cc151882d1062158445a5649ac922f32b3fc3e50d65599e0d190e4ac93162c19c964b25761b94002848d131d57c66748409217d290e1c18e131c2e1fec3ff87f10f261e1424185372c9e290a7e2c29f153d290e22e844d1c26290c64b96632ccd290e22f844d0666312c674840905ba42fc1f0894311fd14de38e8a4289070e0cafb87850a6e56cc7e28482a3232f7c5ed8bd717963d545e74fc5802a571c6ea81a7001d120e8c885372bee1e14ad987930706162c24185f30d3a385c41588310fe21fec45a95cf2c820a8403086c32c91120e1c1924d232214dcafb87852b6659fc35e93b90906069c58b84711f8a16ecaf88730acff0e0c8c885372bee1e14ad98e170fe21fecb40964f2cfd5a0634c882b2c4f16ec45a524d8c224932241d1910a6e57dc3c295b30f260e0cb3f86170d8e589c1c6847117ba58f447b8482ac4f589c5ee567f8f261e142c58e17249a149c3f887fb2c9211c40d18651179a2434b1e5649ac922f32b3cc95f2b4a3814a4f5649866e5654b25898f2c91464629b95f70f0a0e0c8c8869912a220aa8c8c38323221af4b27c6c118954af61ad8363067a032a8c8c3830a6e571c95e86c723222f72af9c78512023ef43f98ced113e57ac98e87d6a3230e0c29b95c7257a4ee436386172bee135c2f987852b66162cb0a95f32c9e2024b2d8467132258f44a69190ac9f57dc3c285372c2a56cc3c9888f105620b42b082cd2bc60d841b188f72b1258f423355f3ac2a24043f9889f1fce547c90d55c78bfe571a95ed5f30a6e57dc3c287930706162c3ec8e170ffe1fecb2796790d3a20ac4529307257a59fab3cd5b30b1659e4b3f84572cca1b940ba86b30ac2438ab3fd6632cfb325ca8b5679920a23fc1a08343153d593eb27967911fa1a74b25882b10621b940308947059a3512b3cc8ff1fce0cf454f564f91ee250cb259649a6be1b92b1ec8ff1fce0cf40385615920a361aaf9c5372bee1e14ad983830bf2240c47f95c7148618449dc864d0346028c7e28034ab8f004c2b1963c9487385c9268527213514deae395f71486134400a8537034e0e0c3c9858b2be6312c67486c10e6201ec23682b51c0a359424882dcabe757dc52184d10a6e069c1c187930b161c6c00782f905e657cc67482dd2c0b46d45e6549f9e3a527aaf9cbdd070657dc52184d10b1614dc38486e5030205fc0d3871b001e0c04af1806d2be6571c26586970f26592c1b188f72c0a0eccb0a55f3ab8e57dc52184d109620e0c29b87930f0a162caf98bcd034e1a5c712838d2c8211c4a11873105f20bcc16e96078d860182af9c1a7120e1c6c036800f06021f5aae3d5f7148613442658015002614dc0d383830d2e1e4c3c2858b0e3a1c344a48951129e1c8447f94d9001e0d2417980050dca05fc0c0836307221f6464b95c71235290e52183832cf21b1cafb86bd0a6e069c3c9858b2be61cc403d96412c5611b2af9ca432c0e0e0cb3c86bd0d8e185cafb84d70a6e1e4c2c5871b2bc659240d3964f17ba57ccb178483067601cc238560794860e0cb3c86c72bee1af429b81a70d2e581c3988bdd1c4a5902b03d5f70fde290c1c196790d8e14dc0d386970f0a241c38d806d2c460c043eb951f17b9290e1c1967927721b1c30886170d9257dc26b86bd0a6e069c34b87930f0a162c38e8951129e1c8447f95eb00da578c3eb894f12a225240d38a43101258fc5ee965b1aa60cec03984669487069c3ec87fd22ea527402591c908ce0034005919b0dd6581c6ce8a42acf314dc0d383832bee1e4c2c58e170fe21ffc3fd9679189633a43608bcd236a00144c79595092211c417c82dcacf723dc19d833d200159e638689490e42312cb3290bf000a0fc4983925aacef01ccb1b56759852312461e8c4d188a3d562768f54ace70d841ad83ab019514de29b85ff09660e0c009963cace357dcb37c4d11895595e241942301960ed41ad564b82fe06041b05649901258fcb36838cac8301e4b24563f97ba56de1d495f88a6f56dc1c185370d8e185cafb85f30f261e142c58bdd2c7e0e34b17848313960cecb2b563f8d8e185c5ee85f32c4f57e41ba8d86ab6f0e0c29b86110d9257dc26b85f30f0a58ecb2596272c7e56dc84d963f07061b1c30b95f709ae1af42f987850b162024b20966dacb62f72acfd59f17b559ae6458c3918b632147e78c8eacb7508c8b356419946554cb1d964111ee3272b1fc5f32c760e0c9dc86c70d7a57dc3c98785120223fcb2084552c7e376c248848705ba07c415a56419322119c1808952ac4f0e0cafb87850a6e17ccb25963b0d8e185c35e87932c82578c2d788e100f6254c23388f72c4d59069dc86c70d9217ccb2d84552c8258fab2dc5f32c76119c03d830105f20bcc79488ed05ba1acc4a1841d1aa60562b25c463120a596aadbc5f30a1a2d4c6b88f0b0d6514deafb87930f0a0e0c2c587d91c2e493429b85270fe21ffc3fd95b7189633a436086cd2c9659ac7028d650922123416e8bcd06b60be419d82b4acd7325c4c79663000a55f2b25c5f92c95565619b9594acd307d40395661866e0d82adbc58b2136)) (q (ReplayFast.packedGroup 6 0x5bc25255c187a2312c26b87fd009617cca9a95a10c3a1e4c3c283832b821c7439086852bc65c5447b89051282252ca9f88ed2e3605ccb8c958517b95c6e80c831d2c915c660b9816f06c25c5e1dd812eae2b1ff402595a111fe3c2c053817302de5c54a9f812f2e2e0eec19d8a8aae2f25f425288d312a95c566c38bdcab83135c3fe804b0fde17cca9a95a10c3a19543c987850fb21aa4b488f29279e23dc482890300f625f4a9f824b0d0a57040ea8e47025d27864f08a7a95a70f3c1e98429087210ec14b8ad316323312953d041254d5c4e47e90152b7d493e0be924eae2302ecb00570fade65922b86c05b029a5b9e03982aca08f411c5b84ee39dc61aa2b62d61916565c1400656778e4259daae0cf2900f6016c0a682b103ea57f29e7cf2916261c844ac53cdadce2f9a8d4d5c1177113861d496c487a35b241e8441f80de2dfc59143d198fa59c41e884e100f243fc794855b228224ac6b285350a66249420f898f0e1e46a4356441f98fa59c427090ff083e450429a912f00f23ca42ad892b236a1c8c35693cf21f1138663e9671279a1384621892b124a55443a88a632dae156c8da8bd489c34f3463e967107a20e0c3ec84e11006201429a8c431256134c89789252aa2565c8da95a102fa257c4c7841b239e1c744a08945059a5b849c788fb2dd6280c52993152e172cfca8756eb813200d2b73c429182913869e68c7d2ce20f441c18fbd09c25bac40595510a6a149cb7396e90e614f3663e96712d5e4f3462196c1ad7a1d44492555587822c3a9e6cc7d2ce25abc1e893cd100614d4b6053cd98fa59c4b5786e707a20e0caaa8c4312562e64a9a892507e205cc29a813b12be263c785880b0822454c5ef8bef180e4f347fb555598fa59c4b5783d107061c8438e89011e521ac4b6b8c43125644bc4928d4d02e614d434289451e16592426e880b2aaa23fc11c805f1e920acc1db830304f25472b84c3b306bd5c1e0ac82a70b761abab6cd7050ab65b84416829d2db15c1641582fb10615c0e6038ccd17dd5c06b80887517ea3fbc606570198123fbc5f856fd853a5bf403956ff914e40aab7ec23103e95bee45396e100e55be60fe81f4adef01dc45a96d0adeb01dc45a56f3914e5bc614e882caddf5924b76c15300e153961a194e4add71fe47de877709c2450426e96ab10564dbc02e88a303425922b74d6e92a432404a9056e98eee3ef49058723128a2dcc480882d05ee01bab73c7771f7a241cb4e8d490e3e4394a42882d0fae0a745ab44e18eee3ef470984e1083e017c41890ff054e4daab6ac6af0eca06540ac56d3915608e43eb569192ba2c4c35455fb84120d6aab6c7091d9d4f0e4c58769032a07427afc33b2ada080c4434b99abf654d4b51861c962716d47944887859a0d821e8c383162631f4b388e672da6221cb48880100ba15fc26f96ab0d625b5c87f892b1c5a1b9c09d8ff301423c2c97683f11e924f0c5cc895f105e0a4463f8c071ff23d7c84283d0ada723e42f992ed083e3f8a443cb132daa1fd42938535070631f4b388e670fb24bb4703892b12be233c4c0888709a644bc8da96d72da605f420d8561213e0b349c788f311f65b8c3988fe500ee069405c8247071e2cfca8b556f97f610cc5f04887ace2138420f805d00be1aa435890ff1056221c7f980a111e601ecab756e5838e49eab71c64f01324002b70c77f054e20b2b6fc77f054220c2b68c14902a65b4403056dd833a054c1c781eb00e153be1c7838729de00d2b6dceb11d2139866138c171cc2306ab6cc061055a02f403956d78d525a8c35856d5a282201c4468ea4ada71ab4aa887d501365b4684f8070ad9f56841b056cd98b6321471c8c38ad9710a45fb4b1396265b262f98c42ad8f23f447a838f070e0eac93a56c587120e1c01a823d21c95b0e21e8be6962731f4b3896af162614d4b3896c1ad7a310ab5fd05b1ca55af6a9a912f2d470684ad04b1398fa59c4b5796a307061f648a084dd09be1ac402e892b1c5a3fcc8ac89251e92026c053895f225e19545cc8b130fee3b0c31c890c9627391c5894b999732201c1d495b704ce0e125ccc90911fe1ed41c74b95973219745ca56bba2b21ac2b5cc90b0c9d5ade607843d17ed5ad66078c39190a2fdc62d8ba3087a2b7c1ce8d0319e95ace29a85330ec55ac66078c8519162fdc43f8cccad5f1aa4afd841e9b9f19ac6e756ad980e10bc60e56aba28213742c586a8ad53303c2178c24ad4f21fc74856a5981610bc61056a398fa399cb38c6c71c25595619188ecac93002c0ac55fb8d525544afbc0791e5132264ba8c7c990310a460e4a43948621d44378c809487320c43f8c8889071c2c2de438389060e0c2c58a430bfe12cc25896552c7657dc3c984cb09a259c467486c1081242fcb50800f2bf617bcb24969b128e16f2afdca43090617fcb2a963b2bee1e4c1c1967119d21024b5084d1096e381c734846f2bf62f32b38d67114855a8617c82f305b9595625b84b30bfe20c4ad98cc107ca1acc0d39654ad3f1edc47f569d920e1922b4dc45f0e42003ab4cc33f228d5a5e1518830ad2b16f40075693913616f2b48c7fd10021372b47ceef1a921c6c872563b834e58eab46c90711fe0d1c1a29000ac9f01cc2374a438706290c36386170906162cb4687932c9d5a361c195dd14855a2e19c92b91f8e) (q (ReplayFast.packedGroup 6 0x1e141c196dd0be638945ee56dd92123ef4b0c8b2b2d8a20c41a08aa72dba069435740298ac200a2b93cc050de23002b92d669165e0f443c988092e1e2f72b91d7050d4a060cb8fc061053a0c6416e53c3931638bc3b4816f2785049630e876d268a049405c8115070a4fb401b570f866e0ea41ad558f866e563a597c3d1165e5c3c625571d85a6108ab87c4d92e0f508c5ee4fed8e1219ac7f6558dac32136c595882b10625c1402e80112e0e01e445a52a782e63c2a597c281165e586c1e887930f0a1f64890841d254e1fc43f98fbd09b617ccae688ff2b1a241c3db8ca3105a0b3403080c72dfb391c1af55cd91ee0cec19e963d29b956362f988ff0f6e20b41668061018e0d7ca9ed44307814a9e20e9121165e0a041e887930f0a59a440484db0be64a9c47b833b067a58f403a94dca54f4a9c2f9841d2242586c47f890d1c4254f405f932b173a3272a9ed259239e5632953c5f3083a4484ada96e7254e0cec19e94dd80e63c12953c5f311fe563448680bf250d3fb62fc86ad2b9a1942710c5f900f25bdc38f86ac965f0f443c28383254e2cbc4848bdd28460cdc1d3857f070e1eec4154b2fa54e0a041e887930f0a0e0cb7e8b4b10120eb4710953d09b617ccb878b2f11fe242ca6e856110563fb435454dda9ba5632b87c07900ee5bdc45a8e2f105a06941668b5707095bf6953828107a21e4c3c283832cd22024710953d09b617ccada96e729ba5634597c8f706822cbaa6ec3ad001608dc5b5831f01ca5372b73d5b50e1e5bdc3564e21a846103419b95b70afe5b5c418936b11ea07ac710566996960f42adac5610e161aa2ac6d3f7054e0b34b7353f7905a3b5cb3488b4a54f0f44890841d254e1fc471285f309b54a9e20e833722420a041e887930f0a2d2c26d88090be656dcb6b817d017e158421082cd2dfa4ba25a5c4d718950a061e8878507060a04b3289251256399c919895f254e2d2c9fb958d2dd205cc78588ff12062504354857f236a24040b98f0b0f0a56d46518c9cab6b1ffcada56e98d5a1ac43908f28ab1b241447f8341068657f492c86b096974a9c1e8828112560fc4492895f2466399cb32878507061f64669971d0e461c744a089452bd623fcb70882b105a5ba42bf8b4b236a01cc1a1958d2e1d44ee2e684ed22764dc2b8ed2a719a60f44140892b07e224944af92331cce59943c283830fb21ab4a9086a902e615fc8ac8061236a5bcc1669649271e24fc47f94e52b1a142c65c970f99465bee64f891aac4b01241de8284ab1b1ffc92d52a787a20a04492895f2466399c49596650f0a0e0c47a88fd0be617e43008c972c4a4a9c92c96fb0e422514af5841f2b1a136c4048f4909c23272b7dc95d16261aba953c5f311ea0fc41e896650f261e141c180272d8a1fc43ff84d5236a4a9c41586a312b94a9e30088fd11ea5c4c76b800d26d21ccc37590d5002e53bc953562587a20a0491985f90be6325c47e88f5124a257c73396650f0a0e0c39193f72a425894b0c88310d5e5b7464e56258bf217cc495892512be56363ec87ff09aa46d4ac642c5918a0b1445f4281850248362f98c4a9d3730f43308b9685030e0c140872307a23a6c9fb952100ee01e43c98785241a1ab42bf819502a65b4403888272c4a23dc4828903127e07d4abf827104da1ffc25385e90ed2328caa98c9cac4b0a041c183d11d364fdc3c295c9ac7a2f729fbc72300ee01e43c987851e521aa447a88fd0be617e4300895d00e222c43f887bb09b607d402f93f69d371c8c03c8383001223d490686ad0afe3ca444796d085030f443c28383189617cc26c82810e1a38bcad08a630caa3a6c66996fb2b83002c0a68ee3ade6018274dc70d0d523874b4893cf11ee2404482895f12fe327270ec70d12f64f3c551c88f12b10a061e88c4b09ae13642f987930f0a0e0cae08cd32b925c3c47b890112063b8c4048aa30502002c45396f32db20c7c41680610c3a38740a68e9a85030e0c1e887850f26312c26b95c12b925c3c47b8905120617cc771890110122a8c66980ff050238bc4a596e115150a06ad081590c3a05cc0b782810d092a8e2f98cd313225bec00588a72de65b64416895916ae187455186a51d371a1474d962501555beeb7d8f04ae1f572462585f32b82334c1e884d709b21e141c188ff2e1e2644b8e871d128a57acb70882d2dd22024597971f2e430cf45ee571f806e01cc0118349055a0c947864b2f9b0e0d0c1d68b2eae3b17cc6698e2f12ba5484ad080a71dae229c404800d21ca596c9188348ae1f25544538f04ab93312c2f995c119a6578c1e887930f0a223cb70882d2b925c3c717894111da54b4194832305595c3e447882d2dc25c34b879018ab9357041e88785111e312c2f98cd32dc2135c3fe83830fb223fc7ba89551946257cae48a8b2e370cf4a8b55c991fe361c1a18a52ab830f4462584d70be61e4c1c195352b421874ae095c911ee240448188092e331a149958bdcab9356843c288ff2d223c2c053871d0e42016c0b9816f0d0a57acae497192a7e5c6c4048281877204bc140849eae371fcc20f86f7128a1292b8ccd8706820ebc59755c98e4226444aa97191162572403957198e425c564558f04ab83312ca9a85f307a21e141c195c112be5a1c9e786a90e42578cb8a894b11da0c8c782571591fe255478588d302e6) (ReplayFast.packedGroup 6 0x2e9c5e2831123ba43d450e82911aa220b44358f60a9db2424a7688feabb310bc8354b2b9f7a586426d8b2b2dba5b1402e858500221c3cb6a86552b1b576448d528787a20a04092892b18561e1494387fd2b1a13642f98925125635944c7807d0a163fb48da895f23232f7c5e38bc9085e4642943c925125630ac4af87930f0a1f644048e07119e3f8c416857f2c320b348da901902fa44bc32a957c9857135c26a960491a73a445e4412585020f443ec88d32c1604943fd87ef0ffa30ac62585f32bf24a1cad28c932c5758a475896b0abf3324cafc8c9317ba4fd46428c8b10fe5ad2615cbdd0fb20a0446983d1024a1fec3fe8c2b0f26582c625928709b25654ad286252a1a2e74b12c91b184a0e845e04c6d98da3014b538c1a98570a041e881250fde1fec4698c4b1856324cafccc73190a316c61c8c8b2b7b1bc4a144c2b8fb217cc3c984d918562f72ad1c38702320e3a615d595250a4fd46128c5b27622e8a5cacb950cd2198461553f58cf24b5a7f4c9391fd25a927fbc06b21ca0e127f4c87f2c490496b0588d305020f441c1812516963fdc6258bdd250e26249fa84d90bf2508cad18fe92dee54d2ad1d61b0fb24a1c312950d2b794a1e94395a12a694fd6b0d87d913164fd45ee54458c4a54345c8944ea7eb1894a868b91288a513a7fbcb4b2c364fd47fb5321a8464c827fbcb4b0fb2586c62d8c390cba4fda597cff7165e302a9fac7f319263d566478c8518b630e4b5b8f54a15b197448d4125ac16234c14083d10f0a0e0c0928b4b215a202448585f927ea03cc01a834111fd511694387090cd650b69a28766a7eb58e450150ad8bf21e141c190ad01e6568c01a50ad92165c0485696232c8a0e3a092d60b11a60f443c98125189654d4ad0963e824b0f443c98c4b09b258ac1e883830f0a1e4c14088d32c1659a462585f310120494afc93f52b4601d4b7580e528894fd64848f290e62588ca1686af04864fd4b09c0a1006957e62f989092e025964b11412585020f441c187850f26234cb059669189613642f988091212586c3ec9613024a1c2cad180752dd6028430e86af0caa2c4c2d887d706ee57e4abe41259316312c2f988091212586c3ec96230bd2090c09286550cf203e41a18e47070d584e1e883830f0a1e4c14088d32c1659a462584d90be62024484961b0fb22a9cb8083332c460ad4b2280750712584c1c88ad70c395c3651b8a96ae032a9c484824300e60d0c1c756e7a5462f72858d0b1182135d62fc8d74ac4b30242178c1eac17234c03c8f29189617cc87f4e21834a3882ae6cca327ed57262198bfaa7ef246c5e0839b17ed4f0e0ce86529c4306743574b43ae0224d2597ce791819234e1e887930f0a2cbc62585f309b201f44698b432c4a57325a1c8d307a21e1462585f300fa0a0459787932c16578cb8648d39c420f443c28c4b0be601f426c8281165e1fbc3c983831686578c9fb88d32da25722469c5f321fe234c46793c31c5e066cb8384a4a7875c1c9e153f78ffa1fbc03b824b168617cc87f898d1cc2234c41393f72b9338bc38f890d2b914fde0a993c300e2107419d81f49c430f443c28c4b0be601f426c8281165e1e4c71096e72bc64fdcb86d625131a3982b73d3f72c155b663ab84a4ac1717cc03e9625105a5b84b738e2f2e1a1874b6c960aae1b1d443a78e60adcf5c3480c829d2c9158964498f049c430f443c28c4b0be601f426c8281165e1e4ca7288ff12162d0caf18e2127ef56545ee4e2196861fbc3fd87d9131a3884730d52d105938869428ca30be643fc43588271cc238bc3738c931c422aac4ad96cc9cc34a140a9807103ea08646498e2115563abc3d48c849c4339847488c0e96871c3c71796d1032a233c4688768965f0f443c98785165e5c9471087f3189613645a196e70fe63ef49fb85f317ba23dcb179624adcf3ef49fb85f311fe1edcae6d6e12b9a2f72b07c18300c15736b178a8a96870f443c2879305022cbcb928e210fe63ef41c18c4b09b24fdc2f9960f1312573403b96d116864274717560f8be61c3c71796d12b9b1edcae453f78be62f74ae692a2a7875b440a488272c1d38861409725165e0f443c9878507061f64b3488092b1a17cc26c807d278638849fb89891fd25c7c47f97212dcd5c8e0b78f0aae3f17cc48696f71c5e18e430e817700c2406c19283b909415bdead091331ee13fa67f4827f09494fde2f9807d278638849fb8e2f0e12243447f97390be61c2448696e797ba58967f38a8aa7ef5684b364e218be601f403b96e71c425bdc45a8989121a38bc41688ff033607c4156832509494f0eb9993c30be6142cb8f873127ee23dcae69625013a028c00597231b02075ab12c5f306923c140f881ed2dc20bd416e962500c219bcb98c0c30c394fde2f988ff27ee18e4005861d2e0a02f4b6c8061104e0bd416e571f8a165ccc9e185f31c5e568430e97310cde2a7432988f727ee002c0a6971ea7ef4fdca6e5731921a23fcae69730a78717ccada85e927861c2448688ff2b9a5cdcb9cc09d001618743a99722ae6f17cc1a48f0503e207b4b7082f505ba589403097358186510a9e1c98b278619e43b157338be65b9c710890d2c7a5cc6651961b2df501f62b0807cae5f0a74b96c31b05b95ca61cd8ac0a7ef0a9c9fb5725ae525c92b95c035006e48c2b94d66907a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384c3c28793042e3f144958409081640645e64217824a58143c29639068a23fc3c982171c262d2c5ee956712561024b16870b0e121c3cae6890cac5b1aa4356857f029e01828cbcbf3086630825a5c1252c0a1e14b1c834511fe1e4c10b8e1307065ba40aa962d0d521c844a09197001a24941188b4b101158b6b74814f068a15fc030829f2c5a0f9ab1cd605024a384cb1a908f09bf38ec5294217824a0e0c10b8fbd242e137c1a282ab001a57ce0aa83ee89bf085c3bb9605024a384c1c184df2be61ddc47b87b712563e7c415840b0afe0182af9ca532ad70d1c47f5569ac0a0494b34941c89bf31f4b028217024a485c3bb969909be1fbc7de8e131f8a43c4ab38409283a1c3c87144df8706240444f8f752be5085eb0281251c2658e4ab487f50fee137c8a084dd2a6a38ec02f821714a60d143bd9677125623fc1ef956aacef58e463e5569ac7258140928e1307065a9ca9a815502ae5ac451e96b50ff25aacb3b95689f0f39e44378f86ad3f16dc2dd87d6acef08d43bd83450e160034b3b82a504f25a7c18156b5868a54d40a7880b09a6018414f83e7081231f2b58c9012d221c7439095eb14a61dec00688ab083d5a9eb1c8c42ad070d14b3bc77b232e59b611f800cac73049470996392a6a13640a7806117ba59a6204892aacb30a7c0fa56398fe20494b0287850fde1e4c70996191c761ac487f86a92c7258fc47f87bf17ba24ac1ef81f5153d58fe47b83452c2158e698f83452ced588e0848df92cd558862f99620a3ef257c8fb9552ac2301cc03a80712c454e7e647886f1925307e9cf8bf497e3307c2198bf0ac1717cc5e656058be6384c5e653c980c20ff49e44fc59c262f727c1c2ab07dd384e09283830672384c7e2858b0c2e4ee495c8f831f8d55365f78c1d08665532aaec33907f656127e2ce13024a3f1430a955d0f2656e626c8fc69f8b0e0c0928e13133617cc30e8c7d017e031c19c84d925720184b4183e69c27049419c83832b72162c70992b90f260f9c76c836102ae3f143ea44e18bf2138435455f986c204b41ad55cd801a08f48cb55b9824a266c6255197ab72003271ac33907f6465c71a55598e1a5562adec88f2a8549365bb807520b720acb8288b49c43388407c4feb80f63faa6ebc243070d209eb7592c28a6f17ccb6b95351e520f4603c95a084a31a644ae8b13114e209c19982dc824b1f641e887850f26049492682510d8e1b0470b85270fe21ffc3fd85372cf21b1c5e686c10d9a33a4363858b000a105c4c795951bae17e4b3d93f706b60e441da80cb0132194438d871f0d32002cb828fad92361b9c6268b2f15563abc7d696109baf565464b8c4d188a31245d8972917cd14de1e8812504a21b1c70b87fb0ffe1b043ec96650a6e325cb318dd68503105c1404f5f935221e44dd4dd7acca1b1c60a84839b162ec2128c48307a209443f781250fe2385c35e86170be61fcc926858b0f261e143ec8dd717ba554c9fb95952b99375e5ee86bd0be61fc43f786b51bae241cb3d88fe9baf554c6498c5b191e31cc61c8c252d521bc46eb91c689070e0c092825107a21fc470b87ef0d7a120c9dc86170b161e4c5ee85f32c5e3d7c5454483920226444ab89550e461c8445583bf801600342414251824a0f441df82512b4a586c35e87fb1c2d09461df8125249a162c1e88793098a1f6482d87fb0ffa385c30b86bd0be609445ee93f71d9b2f046398c391d9a30929fbd67b2c0109466518c93190a316c5e08c73187213b437896cd14a228d4680851d0f56094448d528791fa59ea82dc3bf024a162c1e887931696385c40486170d7a59b45ee8c932b6e32146478c2518e630e45fb8663072e2b02595c8751d210efe092858b07a21e4c1c18b2b18961b2430b93b920b6554cb4387fd2c165c1c1df4f3d84463cf282dc383024a49341e88b2b1896135c9438ca30be61e143ec905b0ffa4fda1dfc32912fa129425082dd2b7a57e4b0281c3077d582e4be917512b216b4af15605913a223c44d800d056957e61d7901b1b7556f6b0083b511ee406c00453f797ba58549fb505b8706049492683d11656312c26b92870c2e162c3c287d920b62022943c90321363dd42dc850aa0b759b465185f317ba58546128bf718570e5c48d4109990a316c6478c73021230e2595c1250d7a312a241c0711e090a0648283371b0e1804b39412587a20a0409289251256120c3f795f907a2120c3f9828116560494492892b12be1e143ec8985185617cc26c95352d8253b48da86a91e5201e4ad0912f1fdb1954a8b4c2b8fe61fbc1f88bff189a311c60a8c49176210bc437906b20b63a42241c28116560f44092892512560fc44af848318561364a9a91b51aca04ec5ef8bc717924cd4217908d1d2130ae615895f0fb23fb43fe8e0724e330a45d88c411d9a30528c8cc17183e56f46094fed931e10445e644e18c7223fa241c28116560f440928925125630ac4af83831302261440484830be61364b6091b50d523ca42d88fed2321120e37087932c32136c2c28f49250e143424184e117fe4f34b3a44e1866e56dc1d496d711ea18042708a0301d249c2943c5f90e121aa2595d28707a21fcc3f78281024a24944958c2b0f0a0e0c3ec8b2b2bf3263cacb841109b22f32595c92b07e224944af8985165617cc26c91b517be53b45ed8bc71792) (ReplayFast.packedGroup 6 0x54644598cdd05925cfa26dc2172e721b1c6218383042e5ce4674869f08121b1c36086cd019a384c2c587d90f0a1e4c3f787f10fe659e485f969909b6263c00984b11c6a59f47f6969c93c3241c6ba40cd9e1a03346214251913a2562066c251024a132c25884b30bfe004c3c28f0d1c26085c1c187d92e721b34359813b02b201e403b80cd2702599455f8c0b12ba21ac4588cdd05222f34b0a8bff188a30f461493cd15be27841ea4c0b819a241447b8251024a085c7098f0d2e721b0425984b12702599455f8c970f0a598c64e4abf92ea578a066c251024a004c10b97390d9a12cc2ff8e130d66056403b80790d8233a426580150f261e14786858b18165d2478682172e721b0412881250996304433f858b0f0a1e4c00a84b319d2004c36685ff1c261acc0ac807900ee302c0ca915907061ff40258247019a2afc7568cdd059a249a55fc7930f0a0ad455f8d8717992afe2c59741157e509400240cd91ee24341c29179019a57fa8bcd1b52ce5304610b858b0f26094409284b309965ce436685ff1c261acc8ac86c109623c34329964711ee1a1c62a8bcc9817381c6b2880920b60c949294c099ff242c25f0cc0b182230245fd8e4117c13f16025971698ab46d4afc4bb3a2f20182299cbb318aa3ae45f44251adba5d143c98785042e0e0cb9c8ce92cca102493887ff0a663e7cb4b88f704a114ce1c182172e7233a434f8e131f8a1a84299469f91fa1a7c8d54533adba49c426597392e8a3c3470983830d66055c29988f7068a257403a8cf180e622c2299c5330a4e085c67484090f0a384c2c5838319e20f9c2de829b2e7549c6b9c821719d25b7436097450f0a3c34709858b0706586426d85ef0bfe12c435981552ea61024678927107cd5d4e19c8bccae9f31042e68c28adbb5d143c987851e1a384c10b858b07065ce467486cd0d82102485f898f2dba5d4c293853309960f6c370974f2e77132c775973aaea7586426d85ef2d2e17fc25886e10d6616f40aa800eaea301c4ba6574f8b7a1a743508fc4ae775d340aa973b00e15d360068a9eae8b1e4c7868e13042e162c3fd961909b617fc25886b302ea05540309739081242fc47088cf24e25092b9ccf0d18955cb65d8822317cd5b2e74d891aad4f3f1c19c82cb2d4d5a56b658c0eaad3223c66043dbad2e0a8c35085612e7646ac1ed83ea986b30d43318c6ea5ab30946428c8b1c822fda938c29b2d29499e01c80350ca13c3610b86c71e1a31f27e2c6b32e7646ac1a395fc9e1b085c36384d11f89304e9f083ea97fb499c5eb4be597fa2ebc6198be51e7a304a709d2d50e3a0e0c10b974519d2384cb9c92710d821b34ab4858b188612dc25880130f26132c786974d179a00148da972d131d5d3617d82f724713c363c98809179a3c344c780049e1b0c646b282dd05ee459c1d98f0d0196048c24f574b8e421c8c9f8800eacc7257c10b86c11c0a598ab7bcbd312e259c64b68c22a5ab55a46219271042e5d143608ce92ad259c470984b709620e0c262879309964b543908723001e5d2c48088ab27e21f5c49082f72ded5d2e6248c471852310461e8e4318894b5610b97450d8255a493892d52e93263caf1c00517994b56b389271042e5d143608feb2e6e0e0c2c58e13002a12c4ab484cb25aa0ad43c98ce90d2e359470282dd064a126c4048bcd06b6389447b9518a5ab1b04674869b256210248d58d0d217e0cfcb9b898f2a323dac4045271842e5d1436092d524e2381cb8f5271aad2310cba28e070ffa384c26582170d8255a43ec92709a1b102468652d5842e5d143608ce91c261c8439189752bc6003c44e92d4ae8f0cdcb395745aad2312aba1c13107815d064868eb6ae7b242c6c357338cc630e2b38ce13096e005410b86990b160e0c66e80292e0a5cccb9c800f0e46066cab4967126d6016c16682c90dca5cf46218c970fb23514b3c898f2e7f391c24f573d9fc6249ab38c2a319d2312aab4ce13042e1b1c2688c7c9c27085c34d86970b160e0c0928e1325622f74b388ce90d8e55a4b9d8347153d5cee1a2829f07dd5ce638d871f001d5cde2dd88b2ae671c2c387800eae530ce447f56dda7c25b74030570786461292b26d64d19255b3ea1196b106c20d6c0a483b501955ac692c96cea7cf4f9c3b24217842e12cc2ff80132e0e5ac435890ff24b224aab92c17720355c86614866318814fc648093f09903320460350fb921243ea7f4cfe91269520678e9480ae3f5c7c4b2896318355c7e63a8971184d4f6e49584cd27b55c1e10b96b113365c1c2668bccae0f085c25985ff0d62053cb5893db12555c0640596d392025b4ab7bc2f105b95a9e95c83e6983f24e4b538e79183d5b7614d972cadab1fbc63e56c5983a27dc5f74cad995a5b061cb839b17595ad62d685bb11d95ac610b966f18f95a9e61089f717e559de2ff90ff00fa5c14007560598a630c463f958b26b231aaab4c78511fd4ba65ef8bd714ea2f627f2d0011fc9137eb0d870d2aa5085e9748383024a085cab496772c0a384c26f567796ee1a947c144dfacee137c787c8fb0d4a3c3a7bdc3451ef54ba6709892b17b90f6e1a383db00e64ba2b3bd6a70afe59dab53c6b107be20c2b3bd3dd17b93e0e1a28f82aad3085c709956917b959561188302ac73290c49a4b4b913a25f4b2a4217842e384c5ea4217824a)) (q (ReplayFast.packedGroup 6 0x595e1fd833900be016c167975725ba595c22584490be6092cb2c8a8b1992003abaec3392eba0ce420192a31895517e5ee833929de0f6c3c8878f0f061f64404945f2ebb21942c1858f189613862f9861911fe1384486520da41a1aa2a2fcf690672017c02d943b08060b3c7e38391076e4b741f383ed019605542f9846f11fe01ec48685e928be5d6e2f9869b0c721862a2fc98b2c36517ca275759948624dababc3fd2e0f0b3c1f356818a8e58c653f8814a9df0f6c3c8885329de2182a52c33f294953be5ee8fc7018e312a472d3b91c5d1a9e47980090e1a1fec38e8bdd11f623e4353800929de1a6c34c92b926de312a353d66318951a5e34b83db024a1e745ee82070d4e117c23088e51d5b58c467c48e5a3023c12353c1250f3a2f74103820f06721a5c3fd83db2d024ae41fd83531d5a23842c886a707de0abcadf88ff12821ab2353d2b90aa6081c0ab815507be1a9cb0a88e49d5b0f6cb8383ef055e3ab4adf857d0d615c1e0ab815507be460447289051e6e3fda472c7fd04923c1444e80730606155c472918cad030ce460883e702ae053c157918100c256fc03988ff0aae130c481850eabe322741918302a3034604ae852db8e424b6aa77c3e90d360022926cc3909da316a90cc89b11d91a8e44d89588d2f04943ce8bdd041e5c1a1edc1250d2e1a8c3b8879d2eaa3dac90c974907b633a4878840b00c2156c71d924c87b71dc416b968107b643c290cc7710ffa233c571882c9ed757c44924755881233a2351c6a30d2e53bc3aa956719d21b1c20490bf1ed6263a3aac7550d2e04943608925133623e490c97178eea1dcc52954ef8eaa1e1c3ba877311f61a8c34b880929de559c67486c7081242fc4c78bcd134237fc0ab848d235553be360914913362f3285dc45b08b200323aac697024a1e74baa86a3217608041058ce9124a559c495840b00c21d545298601243333e4a668bcc8eab17fcb8b85570eaa463285dc697024a1e74baa86a3101242ec1028ce92ace45245e650bb8f3a5d5410882d71256302e3638bcc8d471a8c3c388fb0d2e3bdc703971f0ff61f64605899b080e1b1c1ad97211c8d302e35187750ee623ec47986971dee381cb8f87fb0ffa04943ec97570dce5d6cbac892512562384205840900c216443528a532176486422d8c0aa4330fbc90c94eea1772f5c5d390bb25d15d6e38d8ca32af95d5e3ba87732e3e5d5cbad8cf914a55d6e36586c71dd63c32babc0752eb233e2351c7fd024a1a5c3ce975515c63bdc703971f0ff61f64bad8345040a078c67489251256238446788e3081601842c885532eba0f64bab81a70d461cc468586390c322f32babce2f2ead5d761a283ef06060554006575b8ffa1a5c092879d2eaa381c77b971f0ff61f6410882d712565d663639757ae4255f296ec34725b95d564cd820f19d15d262ff9748aea74ae41f457498ac6130c41585b920b51a5e0928bdd0d2e1e1c3ba877311f2312c54580bf1f8e1b14310469797ba04943ce82072e8a1a5c092879d041a2024107961b0fb2312c8a493b90c4244dc0628ca52c8d5d162ff9620ae834ee4310573f89ee130ab9dc5ff2e2f1ab4354814f0aae0182b19cc8b1d8a323a372c15719f246ac1f486b32772581c0c085810dc9550e2f993b90c4248ec30c4cc9999201d28f7c3fd1f16596224cc76309321d923d1c7690a721d9a1c1cae30706084234bd7170f461dc48f787fd024a2f7419c879d041e081c1239633034e069438f8fa5080a4ae41a995430ab60e144688591121a1a5c47f56338ee247bcb399632ae730ed4a1357178f461dc40928bdd0f3a083c10383392e2e5ce4b9d85ff0c0201c2b9dc1550b365074359890d0ab6116c95857398ee247bcb398f04ae2f17e4a0e9707a772312ab6ec00d001e002ca37865d14ad4ace19f92b2a3df224c8f74f8fab663e3ab03c6bf2c0d46ee8dd8210acfb2d4c3295131801e439489856738ac2224441547a399261e8c3fd96732cf95b3e2249706acfb1b9cab88c84acf31af430c56738f461fec3fe81250fb21c24ad28bdd1896540c5ce95032c8f246c5e083a51745302e22c800a8f471e8c62585f30ff604946058bdd193a591cb31c6190c4203143425647a772083c3ce87732bff1dd45454c9d867217cc008815719f202fc64e86c52bc7083c7e34c0b8f4656943fd8c4b024a2f74a818b9d0fb217cc60587fd2b05302e97c87730eea302c6fbc90b291a37daa47d1ab27710c5e4dd89fd062d1e8e62585f3024a1af430c86210caa19e43358c93015a1fec3fe87d9284a257c6428c8b178230e462d8ba310fe13b41d2803d15be29e44ed8a370f4550963fd87fd0fb22f0461c9271a91e2e8a929c87f1d9146062ae8074a2f315740074fed80be4602786c7730eea2a7a756cf512a5937de47982170ca5327635985812572304676c83ed05f20aba605cb531bee00e21c1c2d707d5085e3b987750069049610b97390d8e310c0928e130706033448089572e7225e410b89210d8e33a4a90895d162622a400493470f261fc43f98e170666005426d9252957f055478244db8bfe003c0aa86b2824b085cb9c86c71886085cb9c86c70d82033426d812509621b342ff8e1309661acc8ac801302b2278464b819500ee01e400a8ce90b160e0c3ec87930fde59e45e68e25000a46d44c796cf11ee) (ReplayFast.packedGroup 6 0x1e0c6c9885b0f22217403f903f256a0e441d596ca93db0f6c299880911a6290c2708be3236a1b2c492898f22922ffc7488c1491a7126c2998a4307b6138406689ed11a62ef45548a7f179a17cc36386212dae151c5ec8815106a27b43ff853309c2234c702898507b6126c3ec8bcd0d8e03342f986192b4e24ac2438be50dce4ba410c863b24612ef670280cd2eb258e421386e717ca364c48e8bbc97cb38143ff80cd17ca24ac20a841327162fd413393ed0f3a5cac47c92e11e252fd691891590d5a23d447e8f4a97cb38143658ce91242082c192879d05ba1dd47899717056a01ec78a48d393da1ffc29984e1019a2f9455588d297cb3abc5e685f30d8e54ccacf86190cd6263a469c53314860f6c4698bc693db14cc27087d913da20225decbcd0be618840b88e2e93db2f3487e86550cf6246c498c931174d126e2998a4307b6138406687d913da126c3ff820d17ca20d46c9885b10ba1b3420c903f217e2ef4b2d8985076605c495a88fd0d5a1b9c5978c49155a39fcba788be977b290c5de8aab1d5e31146248bff18522f9c60a87a71eb20e5c28a8ac097cb08343ce88fb17ca0ecc6f64be5841a1e743ba877311f2290c5de8aab1552281c75789fb17c60fc48da86cb124a263c5f287a70f522fd4a2f861917222b5a5facbff18522f9c60a8b6515b62a7c7b184e709d60e5c9ce8091031a08a25f1c92b217e1b044c7449b93da14cc52183db09c203343ec88090936364c42e903f17fe2f9c5d88c4517c63ac475c4bf387225d0480e4be3948633345f3449b9486126c492892b07e210444c792c5177a45247fc8aab1562281c4d28ba92d820da4b968be497532fd45d4906b17c5126e3658ce90d821b1c8da820f217e1e744c788f911f61dcc3ba960106b626841c883b50936026c16e82b500f6159c7d686b293db14cc52183db09c203343ec89ed0ffe30d441a8d930d9a2fcc7028985178e2f6c5e28bd3247a2f2a61ac4e10a6627b43ff80cd0fb2302c4928bf3130a2f342f9861917b62f5c5e295a70caa19bc5608bfb873a2e3a5f9cc9f12362f3432a8be18be618625decf6117c127b64049031179a43f45ed8bd70caa2b021edc53309c203343ec83db108e1e0c6c9885b0f2221740a786cd081642fc4f6833923ca40fc95d8dad234e03041c8848d2b76263c5d5846f229e5b2a5d5c0790e1e3caa4f6c4e107b6364c20586cd029e14cc423883514862f344f685f317b22aa4b4086b093db5d644f69638950b2a0c55649ed8dce109c7c986ac8a671384066885107b63d5429987710f3a083c1038ce926d643c42ad91b48a673d542708d2710a20f6c70387fb0ffa03343ec8be50a663f944f6887f188e17cc363892b2cc618841aa8e3493db1f643fe87fb1c0e2eac1b28d2710a222e4066891b072238d4413820f19d2249449588e1236a15bc8c6854713da2ef41d08c2093db2fcc5558aa91d5e29fc3d4881510360afc14a8297107a2a144f6822d0742464460d4bf39fd23a4463686f1182d2eae5d58d8b17f514ce29992c497cb31142f986c7125618848da8359017e5b5c2ab879d0eea2902299c53310fe2fcc61a96c1123514ce7b08aab140e3abc5f28adf0f5214ccb9686c728893f967f28ca2a58b4b147588be09eab138470387fd019a1f648198bcd0be61b1c56b86189a4f2144360924489c31384649464b8bf21c24338864a8ba71acc0ba91c289c313842e9961b019a1f645ee8f55189617ccbb387ff041a56dc61c80bf018a2e8c4e183a3184a349c36296d70b06155caff879caecf174c6258bdd2c3603343ec8809229231ccb15d0ed196b19ec65a50ed9746199cb234fe58caa17e4485914f21da58aca9c87730eea03cc7f2519d841a1dc48ce879caecb039401a57638caa325c65a8b3e904f0cdc3ce835f11e61dcc3ba88269eab2f742e9961b09c203343ec8c4b190a303c6478bf710ea33345558eaf0f52088c5e087ff1eaa30e4a81976197465d7e1ce89c2aebb1e4442492b4ae8303041b14cb58be632d2b2bc6530a5e1932b15c70921d955c60ba86b2a1db195448585f92b2243b43268b53173a1aa435986c322b153be47293b9227d4be681f8c4c8ba703345ee85d3107e1dc43ce820f09c2081c9b5855b00c240fc625514f8bf25cf281fc5f3018e5d022bac99d149215d2498c3a5171d0b8e11082e28ba713845ee92f92b4a4a144988c928aeb147428f85750ba524c64af87fb0ffa03343ec8c85181e322c61c887f207e0e9c71a8c5b0cba2b7c5398a7913f6272462596cd0be61af437389310d5a188409d95a1079e067c0ca914ea07f2f04642962917ee5adc53d839b207d4be66498bdd09c21fec3fe87d9190a30e4b1592f91c6a316c32e9571189655dcb23945f8be61af49fa52f987220eac906c9c3174538d619b85f91216361c3b987750f0e209ca8e40cd8f1e0332270c3db0f22138442491c317ba053c19c92b92c960fb44118e3b0d6223f42ff85f307da0aac54f44e1a9de0f6c3c8878f0f061f645ee84e125f238d43ff920d0b1e312cb0d85f3229218840628b3f2c8d483619c886525723f1c95d805b059e0eac96e83e701960dd42f98d869c6b4be4b0d88091926505c2c1858f241a1b9cb1c8aab1d5e59aa270cbdd29de0f6c3c8878f0f06517c3ff975d0672595c432805d0b06163c71d84e11c69))) (q (q (ReplayFast.packedGroup 6 0x5e2e22f902300e540964829024a6cf17cc35695a10c41432e86587210bcd149e02e805f0a4d432e447895312b223cc9b3967321955e16bc28ce91ccd59de3be85632ced3c6e47c81571e364b72bc2c05b111e23cc9c782cd1cd140fe02d903ead5f23dc1ae55f188aa57c213ec3b704fa04d2b1bc8f701825792adec3b7027209f613e8362ab331c747365497a56a4d961b080c10781149eade852700c137b622b872312b12bee2ff8afa97171184ad896369403039c01a452791e6156c9b243db9bc20f020fdd78503f656646f6895f12c25204aea86c11b622f6a15cc05914bd07eeacc83db1bda201412788030fb2310c2f986c718f631dc43a8bd52ef65eac5cf85271e0e525c4c78c7908e6104449588351eb62e2c5558aa9155a3abc53f8e7f19be246c40b88c1073a0b7c0ef82b903f628041164b8b98f21b1c2f98f7d17161b9cb5795628a4f0f6c62185f31bda200cacc86c717aa5dec5cf97ab18ee31ec7c9978b130a54d460e85270746314c3308ac0ad5f109c35491371a2e4b2cb5757ab8d8e17cc4948925080e46d42c685832f535b5c90a54978d8e4a744c78411125633544279496af175e2c02d94971885289e5138b8aaf4f33543668ce799ce24a2bd2cb970cce3102bd1c5f90d5a595c0509258af43428c2f585af10555e7e5e98667171d5e7617b81eb04995e6e0ab8074af3319ec30c579785ae0b4c14257958186298abc9c5b511693ece0a78fb326794af61d984110d8e33a4366820925795e464c28e6eaf1f208c0fa578d8aa6155c288578b8d823354092892b0d824a748da891f0bbe3eb2ac8c42725954d7e2f5853c8c974d7c94e45278ce21c24a2f8f930a4e192cac88a9caf130824030578795e6507abc2c3db18fd5e0e6398667174554a633a95032a521324b3d5529aa065deca949584a98f08c4a635781855607d2595cc8f184a2cac607577f82ee05e41ae4f7791ee3ddcb3d4ded87b637b463f577d930624b425481c91bc95dee33d92d6aef324a446c892aacb30d14b2c5777868a0fb284ec1a721395dd617c83e89cef1aa473b86aea5d30a6c1f34ded9bda257c97495991e4f1b1c71592ed124a379479381732a6a4852ae5c859082624b2ac5d1590ca5466e007919aaad73e8c449902aa53f0ecc10482849d333a64ab54ded87b6572cacc8ded10021f6494f86e718ee55ec6188c791efa2aac757958b15be310c38486c71c5a31ac60e866312362f541d1950d173d4a7eae5959907b65dccabd929f180e310c2f98e2d1c5e3074b568d6702763a4446c8aa9125627ec1f883cea53f4a7c46c95acab975664420812507b65dcc49288e11f5a572abb9c6c718855dc604380830e894c3e1a0930eaedf2f1c8928bc8aedb021c0408b6909da147abb5d3e125c159e64229678aed341ec64f5767838a5682ba4c40304120ce41ad573f80ea159aa3bc0150efa51dab95c9870f495b2e1dc81cf09515b063be856315e55a0699e855b10614cf619c933d00c159e620183270546082416e55ffa36a24a2aecc15523562392811c77f068a408a372c3470dc9222644484f30f4d37b61ed8ded2bb2210463e55d987b6201c6f692e91086566436395cba5f22f52accc3db18f9507e9dc941eaa9f0a84ae555318efa158cb9f5497a77217cc81f80c72b31001e4858006a88b0ce495c92e09087210c2ad85e109a61b142c8543b8106021423f50d58016435298bd2e11f3e553a97cd1b512554ba61ed8c42a5c30fa41f3814f23214b167cf8fe495f71df457d5297a8460cdc22392d307ce464615180609ff300c401787aa9fcb33a4a0e4fad8ab616427c9c5f30cee59e27acc2cb262d37b66f683db100e31f46218e071eb21b1ca0a957b1772307463588d907420494495899b196a0fc46038b9f2d7e3a427acc6c11302525a7aac981125938d60ca816f03a137b61ed8bd497eb485433d90f897cb1af494b4be38cd618625c6c4f7007127b65cb86691851234ea44838889c3017ca1d449b87420e8c5c643db89c20f6c24d895f2a6238146488d272e3d126e1ed84e109360334469841113da459c1d9820d06b623ec3ce8d93018e31324f6c3db09c2126c4698be517f2381c3ec880917860e6c6268ad721f9126e1ed849b09c203345fa88d3041a27b45f1879d236a1dcc3ba86cb14ba313461ac0bf24292fd61ed84e1019a234c4f683db093620242708be3236a1b2c492898f229231324f6cd9310ba4be2469c3db17bd126e1ed849b09c114ce4698c3489371ff45e18c2707421f643fd8c3b1a4e52d463a43db89c20f6c4af8e052e3e349ca4043db819a138424d88470ee21e74299974907b627b4106820104164dac67490f10ab601840be8ce914a618043108bcc93db0334270849b108e1dc43ce853307b620244f68bf5082230d61078ce921e12fd6423877115c620c42ad8c0b2b2d27b64238be305ae33a4492898f22922f34469c2d7108e1dc410391b50ab64daa24dc49b07b6138406688d3066e2f944f683a9041a0d7cb878419236a364c365879d11e623e43b987752dae5bac2a98a031ac64cfc0364be5866e0e9c208835b0f222ef61078ce9125527b624d88d3066e138406687d913da2ac44d28bbd0a6620241ed84e117c60fc48da86cb124a263c8a48bb118922ffcaec8c1493db126c469833709c203343ec89ed177b) (ReplayFast.packedGroup 6 0x37aac00d6a108cd5ffe67489212ffb0824b87562b8be61b1c35695510b321aa40a4855b19aa5b4229ccc7d0a721a5cb1588092292312abfdc3ab01f15e5e30088fd0b6a573c35782072d6158ae63e962b0a72033434b97972fca5c6462557f18b7216d42618074afcb01e403b88b0af2f31f43ff962b0a72033434b81fb190a30e4bcb890512062fdcb358c5b14f213b44e48bdd18963d5ca2f8ba2af2f2574b3d8c4aae331af49b3567b8d7a5f6ab15c53918fa1a5c5938c4aa7ff25fc9484fc3914a3f0a9c1d60726a21aa2593c0cd229217bc40445d38b724e0a29ccc4b0a721a5c2e993ff116201dc593880918fa03340fd87d926ce58ac6398c5b0cb22f7465a9646ac57240cbf853ff8d2e2c9c404853918fa01e42da8c4b019a1f642f986b32b423eee30f8f418caa19ecb234b27989614e434b85d31f7622c417a82ff00ee3d1463e87ff019a1f649b393b904163d046518c8f190a31cc61c8c5b2cd617342768a79146e147c48d803b164d3d060fd80cd26ce1b149dc86c90be61ffc481895713224ffca9888ff1e161acc5a985672cfa426c0098f40aa631dcc971856727014ffe83d83ad0092074cbcb849e9f77312c29c85b903f616d49c0807918fa1ffc06685f326ce1acc36493b92b423c2c10597190c3d174e2e98c4a96071a049ff45d398fa2c0c3ff853903f6229c4528771019a1f642f98fbb0ba6316c6398f0517821964a9889052fc954c647f963d29ca545a2e9c5f30ba6212c84b82cb19b93eee2f989032a6219b4b2b8d710c3e36dcb3d90e501d6028c0644b0398fa033434b88090bde312a2e9c5630b32174ca3b45ef8be617bc9dc88e5242a1aa42ad87d48bdf082c84b453998fa03343ec8c730a721ffc625962b17b914e66258697191e31cc61c85cd0cc6202429c8c8b190a07ecb598bf718fa03343ec85f30bde316cb3584ed14f22f744e496631eae246c3628ba3072e0314b2d8c248bdf17cc43680cd0d2e07ec3ec89031cda3dd44c88491090e5ed4bed84550d924ee410582b5106a1e0c45f8d71151e3c2c53f86b30a8e3fd229ccc7d019a1a5c2f7880918961dc4bfc853926cd17be0fd869718fa03343ff85ef0bda3eec2878c4b0ee25fe47178b0326cd5fa647d878706b55706b7095c100e54cce1d9919c9f7707ec2fc8e6d2fd226422f7c77100f61584bfb883310560ab40f88849002a17bc7dd93330a1914e62f997f9218a38bc29c852f16055fe636493b92386425c165882c960705248e18b031f5a5b42bf4c9031eea5fa4bda84552cae44c2bfbc56115e55ace482943d12b90ad684b879d056a0b728e8c6bd1ad25acc3d1819523a15ede482895706025eda672cce5059a1082bfac199034604dabf9c3b303fe0d8ab28c3b32ca155162ad9544afe31b1436485f30cda39aeb2b909b22b213dc73557ef88aa115c78257ed864a127aaa8d55126cd5fa622a97b521c95ec64819338a3a317cc35e8d690cee432ead0861a9ed7227422a8958919313b4353cf3d1a064d5a34bd7b103f623247b590cb189607ec386871d0e461c847b587fb0ffa03342f991d10d4e5fa434b885510c24ee46db92152fd7030c34257e983f63dac4798f371e091a9e0fd8f6b019a23644a486a70d2d3dae4288f6aa1975ec446490cb189547ee23080710dcb180437250cb83f659cc8658f6b92ea3daa865c1fb2ce6432c06686970d4e47ec22f84611e0959ce42a8861029e23928fdc1fb21961dcc3ba8bdd193a01d2865c771111e20fc41682a3283d39863b8967291935ec40fd88c910a225d47938e671cd233a420b8bcc919307ec46497b10ff61ff43ec91fa8a4f1dc4447883f0a4e432c41696e11cc245d45a582aca3f71c3438e8ca30e461c845e08f05113a47ec56a97e5a4d62fda8e8c5f30e1a1c743b8888f107e20b458b91d0a3f7328cb1251d1acc62c6a464d7b10ff603340fd88c910a2349c4ba97852cca399c73497cd19d21b2c36682d305ae179c3ce88ed11e623e43b9889d00123b36be1856723a12326bd887fb019a07ec8fd800911e623d44818ecd12b2232446897e518955f9e35687692c9306540b79648afcb1e74bf197e117b95f8e35e8d69242a1da40ca95a0afc3083c9dc9662afbf160435957ddae5a0da45f357b9911e20fcbec51fb83f63b34bde84272f621fec3fe8c85178230e462d84ed2f722fdc111839b23f64d5a766c1fb12fa25ecbd887fb0ffa1f647665397866e4e5abedce2f242a067cad042b58eea0ad2becc7712b6620b4bebcab30f395f56093812d094d55c62b097d32ae2334abc3c5612f0d5e164ba888f10825e144a957d39f4659cabe8c9031ee95f3e22a920895ab241456a57cb9bda4d9abb6cb792eda2d82bdec71d2f965ef2a47c69b291d50ce4829432af6730746358c5317de5ecc5cf57c18d825f02bd8d7b118fa3c9c62157cd9a122414be257cb8bf2240cacc965725b6002444e9666af932274be3c00d2bbd5f1603c807b1136119c4ac57c3ac92003c73557c1af8223d46b357c192a6232473357bfa2f2159abdec5f90e3a240cacc92db00122274bda9130af73241496d97b8af77118c4aa57b9920a254c004889d2f6f119478257b58e3a068c0cf967d0d655ece0db8aeaaf6332240fd567d9206595cb3e57af8be607ecacc924f242a187429a8685100e0724bd6c3b9094d)) (q (ReplayFast.packedGroup 6 0x1e7444e88f311f21dcc7668ae6aa6317cc3638d669bef37dca87c7ff188550464b7897118e1502eb388c1a9bef0ad410b895f03f637dcb64880327f3381485f92a7236a5bda678c9031cda33c44ab52a790b61b2c4924df78ffa310a15acdf7056a1fec63e42b5989607ec10b8df7254e257cbde8807019a4fe4b438f6b17ba17ccb31903f0d8a4ee4430832905694fe69c588d12fc50ad6a11820f05694dfe2f986bd0d5245049bf97c52716227446897e6a71759ec4ac537f8d7a17cc7b597cb11a2226cbf352a79bee1ff463e4df7842e554c6fb8c4a9cd75f946f64df7842e257c0fd91d110060334b3d97192fca2562678c5d31e892c0e354937f0d651a7606c839906d917be674869d109e5b7a29cc5992dda1ab219aca7d1519085e34b81fb0a7217bcb64940b019a085c47c8b032fca33c45f98ce9066a5e5c103971311612fce42e82050f392c0e10b85f90be623f447a88f90a7207ec34b85ef2d92502cb3280cd2422257419a852f17e620246fb8d930f22216c48f97b506c21abc79580c1214616c45814df78c0217fc47e88f511f224ac3ce820706a65584adf80352586119a5f9c8f9242214bc47a895d0c0217fc47e966528220834b01879d10b6247cbda8f2a8a5f33a448e8475841e1e7219ad60b042f14e40fd86970bde5b24a0580cd0fb2085cbf29819066a202423a8d670d5a1aa44a3893f0b6a3b5c2978df7192e39ac49597b51b261e4419b8bf29cd75684953817322b20e3cc064df78d521ab4bd19815066e5ed2297c6970bde085cbf281fb0a725b24a0580cd30322f3223ac697066a20240fd85390bde5b24a0580cd042e5f94c0c96650fb233a436586cd10ba11d464b852f2a2e083c20b879d11f637da297c5390d9633a434b85ef042e5f940fd96c9281614bcb0a8337041e105c6fbc77306c209f4ad086b28a5f07ec29c86970bde5b24a0580cd042e5f94c0c9665066a202436586cd08ea325c3ec957c88eb5f943ec89030ba639acc0b86550a5e37dc8a7957c866b07ec29c86970bde5b24a0580cd042e5f94c0c96650fb21ffcb9083351ace1ab43548947127e56842da88b11dae0bd423a867f27165bec10693f9254e5c8cade950ea7f35c84b2b538ba8aa2f3223ac7ff03f61aa45a986ad2cfa426c8ac86870242047c0b982850f2224aa19ac1fb0d2e14e42f796c92816033410b97e5303233a4365885d04161e7447d877304fa1accad093f9179909f62da8566842f14e40fd86970bde5b24a059665019a085c23a8d670d5a1aa413e95313002604c47988f712865ed448f8173082e46d43ce83352716154c103824905660c0cb7757b59256364c3c897b4b03b485481f8d933037369c49558138d5a5b2465287d912ba4cfcad0980d254e3c2c495879117e72fcc48d580d8fb223fc3c393c512356006b648ca51ee95fa66c9892b0f3a0b5c20d553184fa14e423a86ad03f61a5c2f796c92816085c65286a90fb22414c06980f22f254c468588ff0f0624ac92c80a11c8e4b0aa98cf0b2c8a01742b3427d83f611d429c86ad0d2e17bcb64940b042e32946b39665019a1f64a9896fb041a09f44ae88f311ee1e746c9891f2f6b05c41b0427d8ffe03343ec81fb2cca3294b7d96630cfe0834a9f933f2b42595c953827d2a1d595e995950eaa636034c0c95a1179a3c5610695b688eb1a5c29c85ef03f65b24a059665019a33a442e8f1508ea54c420b820f0f3a23cc47d87730eea5fa44ae83610782600405b8070aa6307ec34b85390bde5b24a0580cd042e3c5423a86c7192e3dd63ec95169d6f00543b98eb688eb33a442e86cd0d965994482980d301e254cbe183331242602c15a964508e93c56674885d0d8e0334105879d11e6254c4ae89212d420ad413f97e91799085e0fd966512063dd4bda8f150d5a1aa4ad0967d302645640509603153a01740b98217302a159c49588ff16a600543c8909b069204841b14f1583f65ed44818f752cca1b2c36695311012595c8ac86b33026580c78a581392063dd4c0780f306fe45e46858034aa6339b4490891d0d9633a44818f752cca03343ff820b0f3a604cb5088fb0eea54c46fb82b52bda09fc136863d071560663639366ad9325dc36098052fca5b2447a86011cde255c92c98191e895b2636089771acd502eb64940ab03316d43574cf18c0217fcae78cf0a82323d4c079411006a00dc6b15411875223f447c81ff04665042bb9cf4512ad502e34b85ef28165f94bb99551188560564819814b02f174c78a5773aee614e2c0ad65722b2028402e938d09ee159aa05c697100620142f7853903f61f646218bd50d8e5544bbd940b301a3c1ca87540b92f20ecca058952b02733a44818e6d1eea5ed448e9800b0233d6c495560380f2580a78ac9032cae39ac33a8f1501ed603e482846312b95ed648197b51ee96036482846512b9602e03c80130aba05643594c0b87462e3a2f7c5390d2e17bc40288470ee203343ce85332c1614e434b85ef100a211c3b880cd0f3a14cc57188310ab6302cc04d0f10d5a0b5cb15c17300c117be29c962b019a211c3b885ef0f3a08345e6562b8a7258ac0fd47a38d821e8cc0288a5114e59243579807903a48cac02c6c112ee48446b3562b98862f542f986c72c56554432586ad0b32054c038893f1fcd2fd65fa8be0b00710a467a4deb92f2) (q (ReplayFast.packedGroup 6 0x1ac00790e525164acc7915865a3560abac31c5cd30c54db6378936cb0c70c3446244f189e21e9ac30c723254f11844ab50bfa17e4a9c9ee41b383661d0276dc86d0b9a3f3c3ee8eda8eab24943aa8926b0bf3c14b91c46130b94896b91834702ae4892c2ec1551f066172aefc45f2b621184aef585d80ee1c8c8fd985b8ac6136ab91c8a705525c8c3be8563106561661f2882e9717117c5c552e78ac222449738d1f00e94b9e3be92e6b0af0e4c6dc4bbd90a21e649c48bbcb0ab083495b8aeab0a7211c2999837019a1e72724cce90d592bae147828b05e209321cac1b7072a5f8c7248aeaa80725d46ae8ce92806399a88ec7712239614619d8072b09f2e7c5f7984d9d063a74bf150b7856a316a293c8a712fa0c8c41f90b70a4d612e0a68182b093211c8599847956620b2c22c8ef1e7f3cfc4744f9988aa3e62ba6c00b001e5d32c21c00b001e003452b584190da311ac1fc771107e56cac0ec013300b00541a457198b1217aa5ccc5f3173155ce4979572a79700449e5571180225c62413c785104d5af6297981cac7f0d1cb1f55ed8d8e5af2aedc90b2bd9495e4b69256a977118ca5d47b3920e1ecaa74c1a729d14d763fd935ca7131fec9c45391881e4e42aa3c33d2e2154263ef95daa80b0edca844c8d91723232739c9091ce5404e4819012a69f0d0c9a752d3880a4b4a832d53320c9387e4c08d5d1e9a501256cc98515b2387c6b240df86d6037c06e9546a143457c8504b9997321862140c05b0501149e73085269f673ecc03057e18be65f8260fc92f183d58263b89608934f195c4d3535f80464d7a9e5d3cb02bd546e480951aa74f24149d3571986865c625fac6c717e9209e3b78826862f021418b563f91f658fa608c339182147be1a291eea3ef47dcb0d56bdad7a2f82af6d5cf2bd957be2f895eea97722aca5d559b8ef6566aa80c7e72a0142a648590a8aa0b241ca8247b3a1ca1ecaa74c07729d151460bf9450a103259c840539180b64e428dcc7e52371469e19c91a6aff31dc4bfc55718e4255c2297c52f2e255f364ba97ccaf2b5fbcb2f4cc9ab9e3322b53c05f2d4d5c4602e97108a6f185c29b55cd86825732a3ec7c728f9545600a9514a97352e409955098be254229bbc01526ed4e0638e9380a75b11749d64f7791fa3ddabc5c6792f2955ae02d956aaa5317c4a945723914e5e2a9ffc71927fd4a7e192929e991b1e846464dd79212375aab6c66b2ad9571eae38598ad37069cb4d54bd920652f2a1cc9032871531648194c4a453240491453158bee4c52665c907199554e647995389ce71dec73953398be24ce29a0c76f268143be48190eeaa1b1894a864f978e263e5a97fc90525fd52b648594aca74b163c9d2534d8eea4d32834c90b20d14ede32b93b6a6df17cc9b7534792024d1a9a7c90b269d34fe4838d3ea5a70cdc9695251892649428ccc97f233140463bf901098130f1460455cb9306572a7b5c97d1ed52fce3ba8bf2a8231c34c024be18d8e2f82a05d4112815574e1d395d2ab8b16dcae2548d921652325adc90916b5510619d9440a6a701ec9a952c18c2e4b02947c901251d39363b78e4ca2a326148a85495832a5c8a93ac951292919063209274a4c712cc93152a585b64a92113c9b1135e330c11389929dbf0ee476f583d8106021424050b3908e42cac1dc6f303621d02113c879044e1ea2c1cc6f11ef9398641f8e60b02f1dc44238797302e1e62c1bc771108e14cc3cc5835b06a1aa4b0c879b0f3e23ec42d92b4b06b23e42ff8d22aab720d47b392f8a0a7247c7d491b49743556c62c8ba12aca414ac19cc3d182a2e5cbf18be6b06360bc4958173083560be2c18862b05b23c47df85e69f0b3e1461e582b8bf219343b8883f11fe1e6405181e724cd60a6c1487e50fba2efac14cc370fbe2ebac13d2b7041a0a3c145831f049960962c18796b0470834b8752b7840e4adac10ca091b3e095a54cc9f91531607e1038d22b02f5864c0ad70530272acc418580dac062572c01c8ff3003079c3cc4eb78d5a1acc2c085672f2e3adabf1c39530055f2e47888ef108a22dabe0c09b02e2032abdec58f0b0e23c2bd1c40f02fe5ababcbc0130c0209f4359571981e64b0ab89d0bf254e46d2b81c0c11b255bde16c93932dee0d6aa01d40312515bde04e80caadeb0bf412656ef991e21d464956c398f621d463f567d80f25bd2b3dc58f10d159c63ba872cacaf083ca8e93930f39582e038807500e65f0a9afc03900ea4d7aaf0d70318fd3236521886d1919209e3c38783104d56f600695e0820b0cec082557badd62c3aab0c2d105a60d8273bc05d00be156c35f93831ced484e06c9212a7f3078c01b49a789da269a766c5f91d9a19329bfc01301ed4746b618bfe9d9b19245a98b02964f4cd45ef48c9aaf631fa3d1cc4710fe313215acc0f18722f0461288c917ed085e0fd821712be0ad459397851d9a1b043d18803108e2492766d785282237aca054b27856a085c4af8ecd2aa6312c59391d110053b3615a821712be07ec447895312b2484447989052ae237dc62591d126fe0334b3d4df792be2564bf79686856b085c4af81fb056a54c46fb8ecd2d924fe44024ecd842e257c15a95311d9a1fec6214ecd83f6085c4af82b52f8254c46fb8807019a381485f8851254e399cbe686cd19d2179c16982d711da) (ReplayFast.packedGroup 6 0x65863548cf92e29634e03a81570d6616a42d887d1048a0c9c47582db31a5643e4808779321d6566644890132ba6562cafd91112020d94a19845d067e22a4aec8f22ae2b2404b8a595d8be61dbc28c8797317a23fc9d2973b32b70d1cc7a59599912644448085f318fa1b1c35686a919f20554be39715b1be1dec8c04f359e021a14a6b4f0183863c02644c9010e421c8caf998d92e2a22546448f34b2af179c47558d98e1a1c8c39089010ede62f43cd994f31c25f8410899371a3a5d2e11c94fcae2b5c54ba58c7d12f20162ba5c44d12021c8439195f327721b1434d948f182623ec1a3829b326e6362b8ad7152e962f82ca9c5f30d8e1882b8ac9010e421c8c38689912e2a3cd2ba5c70d0d0a654c36389010e421c8caf9870d0be6188405c99571e6a2544ba55957920225149de80730ef21f3c11c8c7b183a65566188c6b2a262ee2ca9c9010e421c8c38689911e6a22acbe359519606159c8cf805d22b1653e39087233235653604e8348b2971b143638dd110be0494c70536984721f421cad28b28de1bac8cd9273072a4da2ba5d74b147965261a3948e9e6b3cd49de594786723f1c20182cb07d965160db8b9eb28725740cf919f0d6612e47ec594191526032c9fd18522f26404b9f593da81a22a43dd94c32f8564ee046838ea9df17cca7759398682342ac9bc7210e46003ac9ac5f30e4222942b097870d661df4bcd59338016003c01158018ee205240a991c330020d22c98c013002a0d247f0592f8be65b5c30e4afb95f630d4039592da2822d3c419587998e661e462d592b98d62e7c5f78c07072a314ac94d8450be623b409285e70c4215f4b6b50b7a16e3212c93cb4f0249649693783eaadd317ccb749214b2471c846ed572592ae5c94251592188aa4fc2c8fd24f0191647627682230732036498d9356a527228c949591b8a126382c8cd8df09726382c4dc8a31065602e35986a902ea602a7e5c15508c21c8c03b807923f661942ff83390d5a3f2c7f6989ab22f0054006850911562dfaaf9c77b068a0034ad888ab2be56456455807309f23f62c89d77f03a9644622f9346b21f22a428187ccb21b01dc038834730c9388e711800cb21730942198bf6b21316dc2dd87ccb0cb61941f7590785ea0bc43e758e7b1ce3122c82c2a3108a20b2c81d0a518fd3f362918764963f2c8c2b18b1e9dd7055c7758cf89f973f34795805d1f95638e60e98e318d563fec7f86aeb20316d42d88e72b1ff0d143658ce927ba5f7e14f83ec9dd75f7c77558fdb1c201b468d87ceb1f70c044594a85902a2a1449b58f9987a310460a8ab517cd63de0ec81a8b1eb00dc01c87d2b1e71aa4356815531c212e401c4cc78a06331ac78c00f001a62c2c77c7790ef662c2c76c07b00f217fc8bc86a8b1d71f4c3e682ff116563a627c9376b1cf21bc62350b5a16a31d2c72c4331b9157ce3e7823f03d657cc9de58678d964f7467486cd19aa0a8cc3358e398a631fc5f7936d8de2267c9b658e18fa63b5c3e658db8ede1424c6d8d22b1bf16d42d887ccb1bb1f3c2dc87d2aa2b1dbca8a988d2b9e33e435686a9029e1584afe98beb04b60940a78d930f2e24ac26a93dcb1b74fe43e958258d5e3cac2bf9824b1b3142401b87d2b1af1acc0ab83e3319223fac6ac5ab0ed554bea978fa3105d634e16792dcae0f0ce495c970710c963463ef8e7cb19f04543b258cdaeea4b741a28072b1971dcc3ba8072b1931dcc3ba8074b18f61dcbd34df1868e37c2c62c5dd0e1623bc194848f2c0e1da210ac2d904294ac647a92b10d59630e67c82a505365cec03958c180920a3ac5fd8bd0f2e160c030541dac0e5072c5ec79b05b21e5a725cc5b190a30e45d18bc11c962fdac5dd85b02aa1b947c18070b0b701dc03c985ab173083c1b0585d80f233fc230985d2fc961fe191844f30fd62de17f883295e32bc459c8b7d137962d65748b3116ea26f2c59c58f10c962c601c80350ca562be03c807702aa01c426d82af0b02304ac56c46d1fed62ae19098a9846e0a32c53cc0f184a2f0479e8bf68a331dd428c5775aeea0fb2c52c8f111ce0bd419658a38d9a3792c4cc0f521c9442e1a2910ab11317e4324864d311213ecc4c58a18bf219243268b53310d627e3a188bd08fd62762a185410b0a17aac14cc1d17de3cf45dc55c986d6415cae4545980d651625ddd82919062eec3f58c32b1370abc1f55899953a467e359919f0d59625e2a084b71e0547c641a891f23e141fe19f845920fd55e6abc8e62b12b0e4c5d35893925616449ee519788de0f9a5f8c6cd19d2385c6c9820b0f3d24ee49d8bf112763df48cb58918b621acac47c55727b962363668ce91b26622e1058798b11317e4324864d0972621e54e86b2b10b17e43248b530d515e9e16d842495eb03b457a4755af4e1d52c41c92127ba156c71d5881806a00dc1c55867b0ce5a5ac3fc4a7094205e40e94dc99b9224da7eacfd51eb161f62b095cf0d6124ee521893aa3f71c8c8fd587b90a63d9ac3ccedb190961de02e98769db7323c61c8edb191561de02d8864b0eb1dc419c82072f0161ce02d820f1a4961c62f0853eb0df0ce495c92bb06ba083c0608060b0db212499e586b880e266c6c9885b10ba053c99e8dad234e0a9423781a700f23caabaac771108e5d54c34c79d024a1e62c33c6a107d548b63ee922c9e47))))) (q (q (q (ReplayFast.packedGroup 6 0x2404390872319122c5c3d896d3170e2c7c30d994e963f227c3bb8b1f0ac614245b9806d05ee482c46c882c963f1ddcc4d8fe305f2482a3d8c9010e421c8cc8b837d0eee227c58b8c8907c617cc66385090f62004c2b18b1f0d6201747f94cc792025c04c7047b18a1212c46638be086fb0f8c48085f31d3e1ec4992876f11fe0df473a86bd2e366524354437d920222544a9895d287a1f3c4be837d306139d6ca18901264a1dbc2f988ff0f623a7c1f1992732921aa435986c92772029c78598bd00f21344af494e51cea4c743e959498ede637c794879730ee62faca1d3250ede1ec474f83e3120217cc36396650d526524c6f8f28a64b3a7cc6c95dd264962463f38c30b06324044ae994130621de4c7e583192022574233994105fa14243e8543d920201e4ca1532587c63a7c3d88ca30be61aa48a09663199e31f273ace11264a01c2708c7790ef601c2667c5f30d52450435689011de654c44bc99533032257cc18809b00f2017c2b380150ef212e447f8349199e3844abe47b19d3e0f8c48085f30fb21ec43b787ef0fe623fccac8e750d921b1436386bd324e659490d88a92f86115ca1e833717b950f635e8ca30d8e554c36293b9287a5f84a11879d05aa246cb2383910386127aa1ec6bd0d8e554ca8b521bb24e24042f9895d287a486c98e97c31e166244a7f59659cea1af465187b10fde1b1caa98e9f324e1b1436487f300961f641f189010be62644c91895312ae5f0c0cf84650346066475b891b2c8e0e44062812e9ceb1ec4cac89010be61dbc47f87f30fb23a7c1f186a90d5a029cbed9367242a18644ab895d0caa257c3dd995b00e239d4b8d99638cf2591acafcc8f178239f46124e758d0a39d409694c2b2b700540f3827d0b061e72cacc78f024965262f986ad2cc64d9c0a497e8b27b17cc354807b00ee3ca49b347b1adaa1ec290dc90100f2067c232919f0d6600543bc84b924351ec6aee87b0b24f2404455934712a611544c847b19d3e1ec4c6cd71b18f9634e4809805afb62572b8dc9772a611ec663e85f31d3e1aa48a096630d5a0f8c480953117c2654c4bc95512fb61a1404d812d02e260c403c895d00be1ec4c9e8567300a23fa74fce9f2e361fbcb4d571b9d3e5b567938c7c8c37012c2f980130ef264647ec87cf2dae1ac425882430c360564a9f966307761a140b7812eada725f4c9051dd92be6484b434f2792ea3c9a74fce9f2d3657748ee569b92021c8439199170ede6364268994ea3bb57ac8ee8c7cabd71c8c39097c6a3bb1c341f195ed0d0a1c84af587790a123a7c4808723322e22ac039928f0fa202e4036823904865ba44aa804b2a7e05344af91c9025e0e44b4d4ea79d4e4772b4dce1127dd57ae74f87230e420f8c48085f3329e6384c8c84b12dae654c63e4e9f8e421c8c74f86c71e0a1b9c38687d91d3e1ad436384df18fa1dbc3f9869912021c8439199171156328c2f988ff2bd6142403990fb2e3557ae63e8b5f09c6328c77ecc8f18e6316c77e8c389d3f1c3448087210e46645c2f98e9f326e002caf58c89324e598c52955eb8e421c8c4a297c72a663c1274fc9010e421c8cc8b870d07c657ac3bc876f324e2e640398e9f242957ae45589010e421c8cc8b870d07c617ccb4d88ff2da61424af5841eada717cc2688e75242a43ec25c96d6ad370f8cb4d87210be6202c42f96d3024a142425c97a8ad3722ac48087210e46645c38683e30be657b447f8cc72da643ec4058e75124657ae04e80a72dd139d600984d12cc60d22663c5f32b8a12c425c96d732a50f8e48083e30eee227c9128c892f0e5484230806e99132404390872300dd0f8e1f18cc719123bccb6a4cc799120f8c48085f30e421c8cc8b8cc727721b1c34c8e751e0a117cca480729ceb22543bc969b326e364414d831d11b20c0c09287c10985331e1f193d32daa32221f1cc89120217ccaf59911198e1dbc28c87f311fe0d1c1f193b90d8a1b1c35e8f2511522a2c37bc5f311fe0ce428c84d1001e6184230815513220e0c60982cf0f390f8e48085f311fe0ce41a399112c6a1aa435692150c3246041ee8155029e0f8c064800f0ace01bc4ab8679025a049caab805f13221bdc24f4cc7abd632242f98cc7024a450473a885e998f3224af599110be6331c35e8d690d5233e40aa917931a5331e644880b2bd6644448085f3198e65643638f2511522afc8cf5959abd632242f986a90d5a33e4c69cc7d2aaf240479a931f0ef61ec4b9f895d0b06555a79ac3451245331eaf59911120217cc00980150ef2331c26d800f0aae618423081550d5a619447286c7067226449f083251e6957ae48085f30e421c8cc8b95eb0ede23fc1a398d3326e248c78258d3920257ac3b785f311fe5a6464487f30e1a328c22f93f112be634a18dc3fd0636127ac69c3391ee9623e6c9892b311e624aaf5c7211912202cc6995eb024a649c80196d3326d634e39187212f8e1c342f9845f27e2634cca5d66317a9634e9dc86c50d8e1a6c14d8c131321322648085f3191265648a0994b0e421c8cc698e232bd22254c7093bd1fb23744039815726dd65663b784d10a32656c47f594bb2225aac8a0990f09b5634e64489010e421c8c84795f32bd263843bc876f329638ec51e4c89920217cc644991132be656444a8ef312ba11849de990f32c24ee463e851931a5) (ReplayFast.packedGroup 6 0x1ec066837d07c626444a589032ee639b24a5c3e3100f17cc06686a900f63ca452b43e380f617b42f980cd0d523ca403b86ad06fa654c9b381710136117cc6192cb17aa623c6c998cb00e61e743cb8201101103361be87210e461c341f18f27019a1b249dc86c50bce252c4af96871e0a0ca4520845516964a9443082cf0942201c13895f092970f8c1be86970e1a1c8406686c50bce4ee43648f271296227418e88eb17fb218463e4b99818a0d8a4a5c723222d03361f18f270e461c8478283e31e4e1c344a5968712be0334390871d06fa2274520832308aa64a45cc995910c2493c90a4b998be6201cbd78b990d0a0ee425384a1024e0b6ca10862096e72414c9c4b1f94823c124a5c3e306fa1a5c0668f270e3a1c3465187230e4217cc4a58a5f0a6e54d426884d90bce2f746428c391e0a1f8458f88610f2a246c0b99248963f227447388eb12820c74030814d3196600c0394a5f8be6598c90a86192dae1a1406180b92e2e62fa4a5d6d507c503361f18f270e461c8478283e31e4e1c344a59687089a257c390871d06fa290479b8a5f11ee0494bab858d019a219a52fc44d0be60c8c90a86192faa1a12520c89d12fa0c8cc22494b87c60df434b8f270e1a1c8c390871d0be631f45ee894b0672598c78288ff211e38ecc65494b9296250447b88f307c61c3439085f320da239c4298861029e5ba4390814f02fa1ac4bba99370acd1ece1a2800d054a56c41f343e38e3a1c34651837d0dce0f8c35a86c7083b321462d8c3909da3bf21f1c3e30e3a1c341be85f30f66290452f84c50a6e033430e8685083a23cc47b8ca317ba2a845dd962295430edc9d0441d87c617cc3d98a5f0a6e54d426c84d106fa03345208aa1014e23fc3c696170be60df438e870d07c61ecc5208a5f019a1344a9a8aa10a6e187434284d90e461c844c8841c95433fcc54598770eea600a20ec0a7029a028400588ff00c21e343c48aa12d42118c20e4aa1801625549e393a705ea0b7420ec41d265642da52fc71d0e1a290452f4a6f89465c742534a418e3a1c341f187b32cca57b43428a6f2a6a136426884c52a6625041be85f3154259c497c8a41029a364a550c71d0e1a328c373837d17f929be2f99663242a5b5c06180b92fd2364c3b9877512563d24b9f47b387c61c8c390837d0f6629bc066908f09a21364a9a8e3b029e01845458345040a003415295b10eea47bc3cc83e72e0e5e9a537c7b30e3a1c3452fc5f314af598c5ee47b387c61c347fe871d06fa17cca998949128214643d984c5211e134471d8a4194b2005c5378aa114ae390c52047b38be6485430c8685018602e46c9988f31263cd403986a530c90f8eaee83e30e460df458f953518fa107c30d89410def249449497ab1eb645b230dcec324b260447f9441f92f2297a1f1d5dd0e3a1c341f189410c361eca1f1cc7d06fa107c1f186f7163e12dc3c082a525962f5258fc70d0e3a1ece2f9994a8def1c8c3909937001a1e0230dcc7d09b746cc494441f8e42577a1f1c5f311fe0ce45ea437d92020df438e83e32a42107cae384db0dee186c3f797b90c2260aa37bc37d07c6136c38e978518f9136e1be83e3083e1c7426d861b0d7a1ec230dd5210eee24042f98cd30d5a5f6c0cf995931f9136e1f1837d0e3a548420f95c7120217ccb558b1f0d7a373c6b4866b0346432a20fc89f0eee1c74c88978719fe1eca1f1c37d0e3a24042f9841f0ede0f8c44a87ef2fa22b94a1e98fc87c7107c3b7837d0e3a24042f98b73115222ac1f184db27721b1c30d9949317a2c0c308864c8c370df420f8b73115222ac1f189010e3a136c363861b2aa64ee42f987d932b21ee49c086530c921a84a5f86550c263adc723965689b71dbc2f988ff0d521ab4589995b014e4d9ca6093c287c724043b785f311fe186c38e8519068e0ce4a6098b10ca6134426d8557001e03accae94ef0fe60f8c36386f696e7240420f876f0be623fc1be861b0e3a5f44acc8b73198e1b2436286c72436649c4c887f329fa08d422b94710f99331ebe889010ede17cc47f871d0d521ab4c9e97db033e029c3d999592e292dce30d871d12022dcc79286c707c5325638e890100f6141cca0948d327d107eb6a841e9913054c8cf441fabba31f4480837d0e3a17cc3568c890d5245049b3819d0c9a19549548d750a0a00e4c77861b083e3dcc19d8cce99130df430d841f0e3a24042f98b7311523bacc7795dd12021ab4c7981552be52dce38e9911120217cc67f8f25277a1b1ccb0461b8e3a24042f98dcf1ad255b4050819d0a0e141468e803932a256c4be8441fabba0df438e89010be61aa4356914107c6107c3dc93c32aa1107e38e98d287c717cc38e86ad0d522404c888cf902aa45e4c589557001a22a4792437d8be60df41f186bd0e1a35a466985992a42067c284806d16e50f8e1be889f0eee240430d841f07c61b24bfc87b12fa657a464443e386fa0f8c20f95212b8e227c3bb89010be6334cbed8509191365643e6441f86fa17cc676889f0eee0f8c48087210e462c5cb4d8c950a12107ccac809d2429186e1be889f0eee0f8c48085f30c3654844a995c72d562c7cab8850916e61f3403682fd0fee23640cf8465105a23941508244963f5484bed87b1913e24044a995210eee4ee436397f7324e264422b806e8c370df444f877707c6)) (q (ReplayFast.packedGroup 6 0x15c4af82511ad217cc3549531091509462f980cd11ae1af4354805712be54c41be965f1b9e09442f185dd042e159c79484c1271623343cb8c7c91af033402b895f2a625a1caa9837d08ce085c46b86c927721b141948bfd3059235e1be80cd042e015c4af95312d0e36ecaa98f6b0be61aa453786ac88cf257ca9896872aa63dac226895912ae226c47b95d91e09015e066837d0be6015c35e86a916a6119c481956c88cf015c685897f0be6033435e86a91ad20df473586971ed6119c096cec311362c4cb2497e726ce178c46b814908ae0184252840d02593b0e4bf85f30d7a1aa49c58959318a3ca274fc67922dd119e4bf844d02aa053c70e84669cd7015c0668d0b12fe17cc35e86a92e3635a4245c37d1cd63a7cad08bdd26ce15fc9e78b131e52508c4a985a92d5e122c3b44eb78fb61f8461b4e9f92fe17cc35e86a91ad211340ab91f912b24f3c2da88b10c321884c6182f50cf20f9c1fd991e9ceb31dc6188c531c871f8456f4d0b86fa033402b971b1a16517c6428c39184a316c5d187e1276109466b481550be61af4354897b1b9e178c2ee856722f2117c1284dcf92f635a435e95590ed219e471a4d0b819a015c667d71b17b9297e10788550f3d049e2f986c70d521ab40a7831b286611749658b1321f2654a02bc0cd06fa17cc09393b90d8a1b1c02b8903199e297c76682170c22342c63e820f2ce262f43b9962f3161342e02b837d1206033452f8ecd0cde049c3638c8518722e8c61287e12609297e66780571206049c36386c527721b24066837d06724ae49bc8a5f089a33fcaae97d12d4e0f9cc2e88b10c260a7caed937c94bf015c66783391ae2049c36292b912061b1c9dc80cd06fa342c34b86e514be3744a8198a10c263f1c1ae82090781373696d84572261297e2f996730a32297cc58877309a262f2372c45d0dc9342e48185f313223c94c2e895708ba3d1468d96890b6a194c337988697770c9c104828e87b33a04b05405786fa049c9dc86c707b2033410b8ccf00ae328c3648c8518721f8463e886130e6083c47d879f0a6e5bf202bcca3190a323c6398c5b1db61f6c63e88352c46083c02b43d99946049c36386c5277203341be83d9089a0ff467f8ccf067255741f382cb26422eecb234cff889a1a5c4be832912b2255c44d88f70bce5d5c47843d9824e1b149dc86c907b2184430b8ccf06724ae4b5399471f8e0d74230845d2a7e08240ea804b2e85333eb42812694bf055c77597970d6616a447582c905a64b721ecc1270d8e03341be83d90d2e2f7463e96732fc21e7a372c365120a0cfca1991ab113a226c0aa8f2287b3049c9dc86c70d8a03341be85f313220f6422e8bdd06724ae463e8ca714be327447986e494bf328c31f98bc8dcb3c9447f8f45319231f21ecc0cd06fa17cc4ac89570dca23cc47b8bdd25720f9c14d829f2fe222c2093c0cd06fa17cc35486ad16a6049c1ec8a5f12066214329866f014206748728a9d23124604a1993673272450252fc37d07b21a5c09385f3019a1ab43548ccf14be25f46dd8a6faa7e29bc29b8f29279e373430e84890656123c342804b025d29be2f980cd0d5a598c096819f26cd04b64be8f270be61ab44ac889b2c924d9c90a8619029243e40968a6e94bf333c1be83d90d2e049c2f980cd0d5a1aa452f853722822c4c794857f00f216a430e868519fe342cb4896032c2a1e34b2e4d0b91e623dcc398aa100c20cb40a688eb0f2a5ac267fc3dd07b1333e1be83d90d2e17cc06686ad0d52053c6678a5e88cf25644ab846711e662fa667c5f3228258d4b16886118ab1dd4102879894bf0f642f9966307b9295e3f08c3088cf226cbe443dd9e4e2f721ecc12706fa17cc06686a916a61ab41ec8903310a194c33780a1033a439454e918122f216d4b2296b32866342c8a0981887b3049c2f980cd0d5a1aa41ec880707ba119c29b9141162615fcb59861d2a7e1a145ee94232cb656141da804b292a04ba233c37d019a17cc35486ad024e0f6440383dd042e31f49b397e5029262fc479980487bb113467c814f02aa45e45458345001a154c9e443d9824e17cc06686a907b226441ee8a5716264f3cb1d96b308cd295e1be80cd07ba085c1ec8a5f18f90f761be83d9024e17cc06686a90d5a33e40a7815522f22a2c00685b50aa63c9403088f314ae4504cac82050f3220d4c3c43d9824e17cc06686ad0d520df41ec821707ba297c262853716263ca4259857f225e01e462a895d08ce591447f8b4f25f22f4c5e58bcf17b22f6c7218bd698ab1a142bf8ca311e623dc48283e3029a57f4663820718a9331e64f894b995e246a1f1cd9300c224ac16b879887bb4504ca543d9819a54c409385f30d5a1aa467c814f02aa45e479a831b07ba250c1ec88ff12562d3c6c9994a87bb4b2c1f393dd0aa6438a18dc3df1a2e24aa093c37d0be603343548b530d5a01ec03b8f2907c611540938903310a194c33797d112ae2a7476b82fb26ce0cfc7a58b62824f03342f986a900f63ca403b93670be60334354807b1e52598c1f1880708aa3dac356837d1dd6053cc61894b3196485430c98bf21f220240968127063e0c6c24f973b07ba2a2c9a69654929703341f18c7d100f25e4a9843e386fa17cc06686a916a61ab41f1889d100e240cc4286530cde5f442318a9c900f0f8c793880687c7) (q (ReplayFast.packedGroup 6 0x2c79a98648e5b015c09695331292135c39682f70e3a17cc90a8723128a250428c8e6b2cca32946f8834701320e3c6634df18be604b438e8ca500ae431433d84d7242a43e43919533128a250428c8e6b2cca49bc6f08cc68e5b37c43964e6b8fe21dbc9a0808f047241c2730d2f91eb6218c785841e9a1b14a41444cff8672523a396c5f30c32485433d90f93249054e36397ab124a24a40a982db10c5186e482846328aa2554afa8990825b577439187212f8e015c5ea812d067a30d405f84d32a6a05340308c7d083f4be48da93a8825b31f45ea812d0e46015cbd595ed1282107c26495350a6a14940398d210c35107e2f9805717aa5eac4a0872d12925dec096841f0e3a3f7c90a96d719fe0cdc1c788ff047a130401b472d8fb2326cc8a88450e5933febbd970a999f12e47fd4bf589f2130a58fc41f1e9224aa520c0470a7d221e02e84d3077d04b63918721025a5f1a422c7790ef601ca1dfc5f30c3248ec90a412d98fa56b422f871d00ae17cc42f8f5b025a5dec19c9309259636b4bd58b3f011a0a9417b815712820e3c03988ff17221de41becc9b123504b622f87230e42015c09681530ace4f7471d87b300e5054e2f984d30b062fd4358412d80261324aa18bf51a1904ae6fb895311e655c2084c455114e256202bc12d00ae0df42f9810912be54c41df888f12b2254c4799571025637dc10b8e772716571c35e8d692d56570c0a943bf825a04244af953100ae17ccaa9965f0d7a35a466986a92f2a156c8fb89590bd223dc45387692ed659220a9c83f2b822112095d905283d042602b812d02121af42cc8d6906fa17cc09588871482085c0a986bd148217cc02b812d0d52156c2cc8cd31ad24d9c1df88a7163d0efe2f980570d7a334c09685992e360efa58fc7712b82470c3ca814d30a25ac2520c0570be604b4354855b283e5114425960882a74e0c0a9884b18aa01c2443c12d199e0422095c109025a6362084c12d00ae0df4084888f0d2e04ac67f8a41110e1dc441f8e61223a61cc7d38799105a55a447295c1156529062f980791b9e1b249dc86c51f46427c2f388eb05920b4c1688cdd1d0201c2443ccff021204ac02b888f025a2c7c36493b91f46290484f85f300f61584c058075105e402405f8ab3110d29060848057025a04ac58f86c91f464ee41be869714825f1a6e7c5990d521ab42ad81491f465b4267fc057025a0424bc28bdc9483015c447812d1482257447996f2963f17cc2cc96ab26cd29062f995c705e65aacbed86c90d8a3e8ccab4845b08e1e62095c37d0d2e015c0969785111e507c70e943300be2114c828cff0bce23ac47d82d305a20c9cb734109825a015c1be85f31db6085c095810912063b3458f8ec31fce01e46e78a4127721844318cc7d06cf083c84b410982560df40968edb042e015c2f98ca31cd631f43b8961517ee3ab461c8c8f18e617346428c5b09da3adc0848631145e34b43d58367123504ae76d812b17b93b6e0968057283e489470e8bfd30bd3b0e02b812d06fa085c2f989031fce290476691312026334c6cd802713221b243098f0b090e12341ae4a418be61b1c29c8a409d5b1314bf0879a9d3f1dc4c5e4e6b8be61b1cc1b85992d56598a70ec8a50ac2347cc9a4dcf8b321ab4285819d197137362f986ad21f24852095c37d025a085c02b85f30d8e54c435688070b321aa4520855b029214e40a9806119aa1dfc49596d118aa0fc416982d7127e450447f910d242a18640f680c902560a2492d4bfd8d8e213cb344b1f86fa04b402b9225042e229c03b95992fa211544c88a418be61b1cc0c85992d561364c0490b2825b015c3908723025a294c7828057163e04b452984df111e257c38687230e420df491284550a4e29041918f9911e62c5cc9497af1f452c7e02b812d14a61c341be87230e422ff434b8b1e97fb015c0968a530e3a1c3465186e706fa17cc63e8bdd190a1074b668fd70d6a2944b318a35098a0422529c979208904b63868057025a257cb4386c725da502a096c057025a0df434b8f270e3a17cc5298bfd18fa1dc441f91a5190a316cb0a82b49a17039446b4bfd8e461c84585d2251e0929be79189052515294e1ee812c949720bc16488ea84a328bc00c8e38825b1c743868ca30dce0df409682510d6a1072128c37d0e3a1c34651812d04a2321461c87e10dce17ccb3184c52d9a44ac084425197ba04b602b85f30d8e04b4a998925125233540b9817d0d624504ca9412d8d8e1c3438e8ca306fa1b9c02b85f3019a04b4b3184c504a2326c63b8c7b186231ac89d8c5291af0eac1c44251b2b260da096c057128a1b1c386871d025a156c128868517c244bc585877121e265640be83e284a3015c1be871d0e421c8c3868945128204b42ad8563194617cc5eb825122821dc442388ff2dc2248c1a18c9f09172f2c13ec7e112350946ca980b901863354030909f14a504b65258bd4819b25044a289490d8e1c8c2f992251d5a442cc9b892311fe4c5c787884d105e1ac41ef892a80af0df42f980cd00ae257ca98812d120656644ab830104a2554c6e6968684a31af43359884825b033402b895f06fa235c128848b0be61af43548d691ed609f410b812c84fb3dac35e8e9f0be61aa46b4844d23f205544ac8e1d22f2226c13e800d242a017c15791ed21f1122e06688d70d7a) (ReplayFast.packedGroup 6 0x1ab435480cd0f620ce40aa8333317e632439687750ee6632c96f993330e25cfa7a2c97d16263ca42ed8dbd11ce3c8e19488669e1f03344be80570be637b49b386c927721b141948dbd2f853bf664497c29d5b08ec9df4c9d993a1aca730c2af16c5384602b89030cda622252fc67b231d201e11c804505110f76066805707ba3c9c76147b18fea1a5a1eec3dd019a015c19987fb024e0cf461a80bf2772054c30d43dd80ae0f7429cc4d706650f7609387230e42033402b903f07ba64dc035800d007264cc29c86970a7e17840308a5f2bd5186e107879e8a7322543fa87d087bb049c81f80cd00ae0cccc65886116010cceb6a80cc84ff2414231823d06820e3a093c3dd019b09fc0938057019a135c26987b10c360ccc63e80110be61b1c29c8e10866703343d8861b00ae135c09384c909a631f402b85f30d8e201c97c91b52ef6335491f80c706760ccc70ec3611be30d74352c1ff0781186e3d88057019a134c26b81270be61c7439087231be2004419e80bf0016229c708861b1c3a4c547ff80ab0d4a0534030902b05b60b647404e1da7721a640a9902a9c2302fc02b86c714a64be48da931503ae612c66a4df18f62015c06684d30992135c0938c7d0be61b1c97c864b247e25047f34bfdb05231da3d8c0cd1d5a015a0a9d2a52751033609380cd02a61ec436393b917fa085c74f8c7c97fb1b1c09392251c3a617a443c905223118c670e972300150cce482910c82b301e42b0918482a7033409380570be6334c2cc86a90d5a156c0a9977b207e30d430c9137242a018432a80ad02b20ccc9b397db00e254843bf8fe70676080c1508905212e55fc9908eda8667049c0aa8bfd1e09056603b922502b1054e066833300ad033609380cd02a618c434c8c7d27721b243b897f92386425c45398128c63054c06681270be6221c81f92152dae156c318806096171ffca044887819a2f7226fc46329b50f669938b8e82a7033439187211616049a066c1270be61b1cca980cd2dae156c0a9903f19aa4be20a9ca5317aa1dc4bf4817d21e103360668754824f015c2f9812712be054c26f95530d7a19dc35487630bb23ca47c94153aa66054a093c12704ff1c3402b914931b104b62ec85b10eca048c29e412780ae09fc26b812d024e37c42698c7d0a6e17cc36386ad0d5257dc730427f9be2049c0968e111dfa40fc02b85f304fe085c1ec88f3317e62f49dc86a887b3085c81f85f32ce2221c9dc86c5041e62f43cf8773254a0f62443c5f30d5a221c9b3427f920209fc3f8876f2ce22fd46a998f49dfb31f4708c0571be232d4093812d0be61b1c3568807303244dcbb18e11110e23cc48296bd17220df2708c5f30d8e654c0568057226e5d8c61a9819100e32d44808e112d7a23fc19b8edbb2563072761c4d718f937c602b8df11d5b135c5ea4df1825a015cb42833299431fc43b798bc993b16c425c919e910f5f940cf895c877f0ee47e4434980ba155c0388158866717ccbcc8dcc824f04b41a48127193a0efc199805709ae0ce49dc86c5041e100c13a8e6b110e3f1c3d9800f0c264d7a199c12d024e0d2402b84d7207e0ccc1df8c9d067217cc35486ad242a0554650805f080639ac44397be99431f542c18ca1194b081c9554ca1ae762a2a199c6c71b26266a093c349025a015c65284c909a6049c42f83332772185cb45433380ae134c95c84c9067217cc35496352c5a33242b385b5053e080c79283e705ba4aec479844d1be20cca093c34900ae329426992b909920ce409685f30d8e201c4cd86a92ef658d4b1682d90ace16d42d8812719425ec4acd8e77967e0df2735c45f25d132966528c7c9be309a4b7c4cc9b18648aa652c12d0692329464d8057196a1b1c4039137024e2e44bb1891a994b0ce42f9890132224c7c3bd8779194a3c948fd88a92f8d32962f986c713361aa461a85832e7d221e03d805709ae17ccc648cc9317a081414f83450ffe55fa1a4c057025a2f5426b968506910efe02b84d712021fc4cae43498be61ab467c814f077d09d62308155235504b602b812d09ae1c8c390871d0be609d49dc86c70d36221cbb18cb5041e0d2447988fb194a02fc0058e8101564a947ff879f08c651543ec9646994b632c7824887ad0a09d21a4cdf1317909d602b812d09ae1c8c390871d0be6431490a8ca50cf609d481f8c350692221cb6b90a304fe333c6f8853f317e1dd4c6599329be31f643ff9646963f316c5d18fd317ed221e09685f30e3a329413a83490e46015c862867b09ae40fc0e98c350e420ce4443844d07f60f9c78298cb05de23fc4a084a4910f17cc096827506721cb438e8ca50692015c862867b18b632145d18c251fae4ec2396c76f263d0d2638e80570be6431433d84d7186a3f7c81f9215015a1c8c39096652a665af46c98949128223ec3ba87733196266c01b838f072909d613a8bdc84ff24043f8994884eb17cc096805709ae4854862867b21f21ac438e8ca50e461c84b329533129225144a0872d1be209fc2b38013002a1dcc47f834917ae2f6cc9b8275046e1f6cabe427f90b62c7a13ac5f309ae4854862867b21f21ac447d809d2fd2221c7ef805b0ace00541a482b3070a0c0c1e1827f04ea1e6a6f8c7f11c124d040f18e6a8e5b04b4a9989411292015c26b92150be6431433d90f90e461c8428c872d326e)))) (q (q (ReplayFast.packedGroup 6 0x5ca42ff95cf040e348c8f2835b32b20f04b81879c957f1f9c3f48bae94af1fcca8a469f92020f744ae88a914ae23e455f812b0fe2609434f8ce8976731ec58bc7e917712afe52b86010bfe23f447c890107ba257445489570a72015c09598db32b25d340aa990d07de0fa40f2891f0f39295e48083dd12ba22a44ab853900ae04ac28c876f2e9a0554c8686ad0d662afc259891d12421e7416583ea93a3624463d471d8026295a29cc0570a72312a34bc76f268514e61ee8697162e1c7429c821713a204aa58bc3dd0d2e14e44538057268e1ddc17c882d0f67211c62146979de61a5a29cc07b00ee0f7429c87b308c6603c76b934f00ae310c5e698cb229d1ece1ee807b0e3a14e457d87b319e225e402b861a95f7240c2fc80570caa5c8484d864d09ee65423d9c539120617e438e807700f60f7402b934711564a3c23182fd0f6665448cf8cb90c9a568427f86550d0e2c5c57d8c7a962f1dbca7e88ff2a3e52547e24afb982a2f9c61483971aed14e629c805718791c764a083dd00ae1c745e64abf99d25cea52bc4f72719292e692820b00c11bce379920e8a7314e44a0c057189521161cb8caa8d2f227434b8975108a48444a049d180ee01ec4538771108e3e9cb7096f328ee5704adf8e4893970cdc1c397fb071d1c7619c84070e39250617988e93146359a38eccc91cd633a229cc0570e3a14e460a471d8e3a015c3128c9708e623c4654861b120a118c5e69455090523c602b8530908b22744ba895890870fcc4d847b380261de43eb85ff0972461238ec62507ba4d1c17e88ab1202015c64b807b0e3a004c62187238ede4fca390c5090fad1c7602b928f182a4d1c2318be7072e240403b807b108a18fcc7e43dd8e461c841ee86a48dcb438c6b190d48d4b015cba64631805a274230dcca92b19166642390b332b21e72211c4a1094e4f84a1182db02f2108a1eec3dd0a73015c6219665189514c6a018bcc8a4f2414bdd43dd80ae0f7406694031895119e52b8c7687bb0f7402b8ca902561c740668057192e3054241891b18960e5cb898be712922504a2a43dd819a119c45589010e461c8402b8c490fce30a41ee8c4288cf033402b871d192e22ac48087230e421c7402b8c43182a0f74c8b95bf1c4a0ff66158be687bb1dbc9a087f1047e6384adf84f92a3d0cce3fc936884eb5d3c624412b80ae310a093ceb718661f9c64140cd979a015e02b80cd024e1c344bd8be4824f033479385f30666223c093895f04ea2afc0954275819a0ccc447812712be3c9cb438ded00ae210c91291dd1ed60c8c22a8f9907fa149c4798b172f5e0f72093c0cd0666223c02b87b10b321b249dc8fa3024e25f429841278b324ee40668333111e1b247d1909f2d8214e4233805710863c9c2f9812704ea186c03896d1067a02fc05581a312ba23cc672882d15663a0230dc057019a0ccc44787b10b324ee43648fa30c3614e44e54275824e015c0668333111e1ec42cc93b90d923e8c30d909f2d8214e423388431e4e5c8c3188275326600e430b86130a81186e2ed85611495166629c8467019a0ccc4478f270be6334c6e78f048a73015c066833310863c9c29c86c907ba1dc463e453988ce0334199888f301e3dac912807700ae210c2f985990d5a5684093977b26ce187430d814d02e601cc7f3833b2d5e1a941b04531865223a21fec0cd12fa015c421888f0be60c8c22a83fd11de1b2492792150a621872233c7230e4203347938f05066603342338333024e015c06687b11086223c793853907fa3b0c81f4539824e015c19980cd0f623c9c4a08ec30a71186e7d18061063a408229cc5f31fce489438e80570c4230d457d96d7322a333a233d3b90d3255aa1fecfa300c20c7447443dd9f463b8a1a4c8dd05de20b2199c0cd1e4e015c2f9833312be5a1c09383fd1ed6119c1a484c909a61ecca1186a90d661b249dc83290dca0f721a4c0cd1e4e0ccc1fe84672d0e257c6dd8f6b024e015c2f9903f196a23c470888951136085c1a493b90d8a5f0c22b895711e661cc63e4349842e32d481f85f326ce1aa435697db032a0d221fec127019a3c9c199968712be015c30d853911ee253c55f83231766134c1fe94230d925614a514bb3a07e32d480d84a5094e508c1aa86c524292afe3918721019a272e7938f048dcb033402b86e51b791ece02b84d309ae03347938f290dca3d1230dc7230e420334793861a87fb0ccc84783fd0a6e015c26984d7019a3c9cb43895f0be61874298853511ce3c8c47743fd8e461c8402b84d309920334793968727c20ff471d87b329b923c61998467019a3c9cb438f6b12be37dc78786e5b246085a1fec69b0e461c8436293b9019a3c9cb43895f089a0ff46098cef05f63c1230dc89d1e0914e63918721019a3c9cb43895f12aa115478243dd9dfa59244e584a486930d24a118bb2869317842c1978d11e214fc19580468667015c29c833284eb033402b833925721b947e3994704ea0d74104820302ae07541e08023006a49a2199c34927721b240938057019a1ec419988610c350d2602b85390be6049c02b83dd0d5a1aa406687b11e4e30d481f8fc9113a226c55f8c7d317e1dd43b983492e7d2afe0668f27157d3f2609385f300ae40fc1ee86a9019a1ec47938fc92fb6257447998bf18f93f260938057226e40fc61a85f307ba) (ReplayFast.packedGroup 6 0x603a0ddc7f32349061e0c3816503752eae482845d12ad2966007800b001a29625c9cbad074a2e4a4a0c75512822eac5b98baf004e1c3402b8c95193a5b248f4974c993b015c85f8c42992b2eac01386c1175e1c34c918c95001639bc92c86af1a1e3caa5d5c0270e1a2dcc4ab86c1033e56ac6878baa992b648c5b98baf30c242fcbe34bf1804e1c34a088b730602255a5d7c0270e1a1d545f88baf00ae325464e889d2822312a64ec0270e1a5b246474c95975e009c386875517e2015c45c96c918952fc648088ab12a52ebe3aa80270e1a015c22f895718962dce47a80270e1a1b046b348f18ede547a3aac057004e25dc6254027804e250238ec1c32f5904ae44e8526804f009cb32812a804f009c478940a8d0f138c3ec87d08c3751a48cd45d38972142229cd47d21dd0f760aa919e842f2154475402780ae009c62540f18ede1fbc3e6402781e2009c2fc83dd02561a1c30d85d31cda085c2b087712251085e1ee802701e204ac343861b0bf22dcc03c89030a72085c6e994bd0aa61574b9f421787ba009c078812b0d0e186cb32871d042e17e45b995db1206015c27d85b10a0218f43aa86a92c8a2fc496183ab17991c7603c89030bf2141c64a85531ba5186e48185f928660cfc2da861a8d0f04acb3280f1004e0f7434385d32c065f42343c12b2cca03c4013890307ba342403c85f90a7214645d78c9d1972192432a86870e3a19d49c696eb153a33e467486cb328e331a343c02707ba17e448180f10256327465c85390a322ebc02b868701ce6324b948bcc993b240c2fc85b90b62635cbe84baf9206141c45495188d0f240c02b868731411d5648180570d0e3b32078c0f112811a7e11a922881e31a7c1ee8539004e17e44818aa30eaa2ebc10b80f12b8e068c99f8cb90c9a33a428585251d3e04aa366c1b7060a11fa078c3dd0a72009c34f8755175e085c2fc89031546015cbe889571bd6327409587712166614cc0b87971ee632ac26584d503ce5394c0498b130021b3407898f6995703ac8fe4c9d903a449a5d7c3dd0a72009c34f87550bf2240c55180572a421ddcae3963d17992e2e9718afb9bea1e5a34fc3dd004e14e42fc890315462bec34f894095f717e40d1819f193a32e234fc3dd0a72009c2fc890315465f4457388b10d3e52fca3e8cb9154e4d3ca60469f8a72009cbe883dd12062b9c458895712f21a7c57d85f91546015c5f38c1518920e5c5c59951197213fc6bb8c289717015c48185f90a0a4e046ba86491626155c075819d1e561a1c6748ca118852a8e00598f08eab240c2fc8fe5109e0a8c20492dd19ba2a8c7bd98b08d3f009c48185f90a720f7402b8eeb15465f444ab87550d3e22c44be98f102aa3f2c00a919e8d3f009c1ee85390bf23bac55197d100ae2ebc34f8155233e1ab400a8fed315d2a8e48184612b62003cc58475587ba14e401397d112062b9c458869f02aa015c6d68bcc8d3f439468e8cb8804f015c0138c4a82b3158447988f52fee20cc0ac8011055903364be8aa280df07ac1224027819a009c0958771108e3f0a013c0cd07ba009c02b85390d3e1d544829521113e1ddc232806e8d3f033401380570d3e227c3aac12b0ee2614c5e6469f87ba033434f8deb0a72009cbc28057192e30545f383970eaa32a448d47558eee04ac42397d932b2612234fc0cd07ba009c02b85392a42257410b88f33092310a013c0cd07ba009c34f88f311ea25343aa85612cfe20ca34fc69f019a0f743aa88a50ac23c9468f95cf2ae21acc47d815725cd1d5601384610d3e1d52013c0cd004e23cc47a88f7171622947e18cd3254a55149704b8b8d3e0f7406698bb0eab14e478240278d3e0f7406698bb00ae14e4013974c8d3f033429c83dd00ae1a7c4528b8b2e9a616c0aa8f830eaa01c467c98831e36619a34fc53907ba015c34f8cab2e9a23cc47a856122521d52655c3dd0a72015c34f895d12a65d342b08d1f2b9e5744359891d30b132066478c358fb61ea25d7c90112ba255c44a8990819b015c0668c4a961f241423294d9001662024e5c77b161d14c605b8f0c819b015c06696651885033629880cd07ba14e402b890518922b9c68484652e99235e9009206910f46d4c1140cd80ae325c0668531110e235c1ee8217182a2f3462197131c020e441d08bb12ffe0834c1a820d20a65c3a46bc0571889221e02b85390a62241422e80cd11720f74a1997e5110e2f3230dc8ff0c361aca443c407259636b40a7815713965d1c0f586a585960aba30dc157319114c630d80570a62312230dc0cd00ae325c45c861a861f0c3c41c88c08d3f0554230895d11ea4ac436586ac819b14e41ee8901019a25e44ab8ddb08ae1a92140c33711ad033609580cd175e1dbc443869f0a72015c71285ff0502573cba84281866e1dbc02b8241040e07d414082b0982724045ad823b17ca533c68e4be5847653f246bc0e911ad2ebe1ee8ef300ae3124095876f0d3e0f74480994100ae325c29c974d182a2f9c1cb8bcd12361f643f48bb11d4662348d28f290d5e05246c94a958ede1fcc54a8ea294df32045f7469f87ba240402b85390d3e0d94a19845d067e22a44ab8a6f02aa37841f7986527ba247c0f2877b31fe15fc3ce8c4294af624448d469f87ba240429c80570d3e118409590bf0ede251c037808f14ae2f3402b8339080e)) (q (ReplayFast.packedGroup 6 0xc6c5558c4d148633345ff431b988a3abca848bb082b331f40ac8c7a82d7045c328415981be05ac0ac8bee82d717cc36386a92a6238bc18d82b92146151c013865517c244bc79491410afe132429b962d013616c4acb8f3505b220d4bab8427091a4aec87c8bdf02d631bc32c8c571dde19440fd81170a8505ae4378a8482b331e40ac80df2a621b1c71785f30d520c6c15c816b1936624477795631cf22aac4ad86f682d717cc36382b902d6136cab186871dde2b0463b44db857217cc36386a922822f84ab18c310cde5d7c5cf416b90de17cc3448e79155a2abc73f8ef11236457c5748c6b0d0e05ac618431b804e263c18d8c7b22822f8433c8b910caa295a18dc6c7004e19dc7c9912f1e5215fc264853702e2026c03c807b27ba3cd418d919681bf009c06f961b12be5204702870d2bad037e35d8c490d76037c26d8c8f0f162f6a35dc4db01be1b9c35d8709100e2b646254807804e0ae46498c8b1cf22aac4ad88068d771aec62586bb09b6037c5e68a5d0fb21fa46548bb107662fc252ec6bb004e037c26d8c4d0dce311c73c8aaf1de22ab473f98e716ca2b6c6208bcd0d1205ac6148bfb1236325c38f871b14ba5d340fd8c4514ea0864b96831f1aa92fee5f38391073a0e6c5cb8bb1008a1ffcc2a8bf18ede10447518f6922ce62349d0908f11fa5b5a52ec76f0fe2009c5f84755831606241b546bb89b61b9c01386bb1926322c5fb8c731cf22ab45578e7f1de22f743aa87db0fd21f9c6428bc11872135c7514755804e324c4378af9170a1a240b58c3909ae32d45d1866712751aee2f984db01be1b9c3aa878b17b22f1435d8e790fce24546578aab1796256ca75866d0cf62f3c7418b8e8d771e2c5e286e70d121aec5219639155a2abc73f8ef118662f2c87e86550cf62fec48d478b8d8e17cc2088a5d125623cc3b9878b2ce23a044d04c33a2be2f64563816b17a51aee2f986e7004e1a243b78a5d17b22b1c5a88bc517a6430473c8aad155e39fc778816b18662f2c48d865529d505ae33185cd1d1e22fc3a1816b0d7530ce1ce8bcb171e19eca754a5d8d8e17cc20896bd12561364268908f2a6a1e546c9962f134243fc0a7833b2d612226a758bca8eab1b1c26d80df004e2f7c208875512561dcc3ba878b1d0229723aac6c70be6009c20896bd1256134484795351b261e54a17814f2dad1aee41b88390d75136e63e875509b6310c63d86c70be6326c373802702b231e45f78e791556256c4448bd52a1a3c1c5cf893b873a246a444cc7717de1bdcb02475581be1c3636089851b622f5215cc9850d820ae226dcc4318f61b1c2f986e7004e136c3ec989118fe31e45f78e791556256c37b871f120e13fc336968f226e348489784c92dc51bde64c8c5317aa3a0c325468797de0e745ea864baef62e7a26dcbef01be056426d86c70c960e745ea950d173d192e26d86c717aa5434315cf071235136e5f786c70be6009c26d839d17aa640c6358b9f08225574bbd892b180e30c441a923c89b7326448d4159804e31fa06fc1590c961b9c01380df1922323c49d8aab1d5e009c62486f7131e54ca06fc159004e192c0fd80df1926322c5fb8c25190a4b5421983970fb62aacabc8ac1140e138c32a8c4b273a17cc067862b18b61c243278c7327365cca06fc0df0fb61f9c61984db2292311226dc027131e54cc62240df8dce136c3848687148624ec5558aad140e3abc73f915f0dee2b6c60a8be7188a30f4219839709e2222406f46f78d821c242f995330e1a45243a894cd0f12567c4cd95ec8d0f009c6438c5d189a323474991491875136e013898f2a6632520acc64b18fa310c01381590e1224343608c9b0be61bdc74c868709b61d445ea92d7183a314c9d88b9e8d0f17cc5f09953299a19e4bd5926f1cdd05660ac8c428c97192c3b78687191e1c3462446878dce009c3aa8c9317ee309460f8aab140e256c34387091896201e5ee945f163d1a1e1cb8027192610cc645886f18e6312c9ce8dc9019e08643438d49265230e2343cc73072e324c7f58c5b2c865cdc9b6868712351d563258755100e1f64013876f0e1a1b9c3f487e7193a1c24385870f122a313460a8be7187a38cc5cb974d176230a411c8045179a08341db828a993b009c3b7870d131e3256b898bcc97e31c6c48384ff31d525063b787f3076e4e8447b98e0900f1dbc38686e7004e2f34b89898f0e961c24385870f12822cbc5558aad140e39fc6238c1517ce30f4ba68bff072e60cc48d865d18521fc4aad87f110de3e1c73e8305176208344034941804e31323aac64b0ede1c3401390bf131e1d2cc358bcc8e1b009c2f995330d8e263c3a894cd2bda1364a9a9959029e0f8a325cc430c9631f437bc0272bda1bdc3a8898e8def1b1c37b464b98f6192c63e86bd0be61c34bd584db12522f84ca993dd0cf2343c880470d8e1e1c2c38486bd0be6009ca668751211e54d45318e3b17de1c34c488c53183a30c41cb90ac8e1b1324269963f27ba1f5449582cf05b20f9cb41964e8c9731f40acc027131e015ebd58bd4804f2504013870d0eaa015c03d88a5192a05644a940578eaa250402b864b18952dce10787988c97009c386864b16e62fc44ab90e3004e1b04a0898072b5532562b088a5004e1c3468f95cf283a1accb60979a975f003cade46e5a1ca01ac3724bad914e) (q (ReplayFast.packedGroup 6 0x10cc8cd896b2a661b1c4c7885112560fc423e81b724e6543487146998c321a642614fed8c92193c38f871b153a439471497749d87316cb268ec29fcb19c427f86509fc719e46b04f7f8d9e3dfa7efcde5018e2d9a7dacfb519513f2e50e8d51127231fa7e4c3372741388e07580e71c4600d279fce0f320e226479f4fc3920e191c0d298e09f736424c7081a52a9137ae19b833b1c5253046f54fb1a6ea1f4a7d1c0470a893e365c190b901d6520a7b9cb5b0a0a08ec3f989070ede63745f2934f31ea0d04553934d31313d9e47b88f307664e827b0c8f711ea031c94c4f45882221444c189269e6b162c1b0964b0c2e1b7a795c8f72ea53c9e3b1876b02f60742792d3eb0c393c8e95281810efa1e742c584b300c20b344184f1b8bea134431092a50f393c3e1d997489e072db40138b889dfb1bc43748bf9004e2faa775c84529693b8e8318aae9c6f1bec71b4edf852a0f32421c3f510853b3664986ed18cd3b0e5d18c2517ee324cabb89f714ef2aac5038a7691ab1f3446a85429d6f1de425891e09d330fb41f3819f244d3a5e284944700f63a5a604d0b1181255ba74bc89728fd3a0660483689c1f641c7074e6f8ede477c0784e49867a0514b064e3b8f9e23acc8382449c571c4c3b14e1599265bbc49a4e11846e4bfa6fbd1ab20a20fa26f6c5d90ec507560bc819503a937ae0d286489b7b17c43278649034a36f26aad3dd1aaa0fa26eccf612ade24da6e9c3452fbd373eafd80609b7b4dec07b861d00261b6426e4db5841e01826bac1e320a9359e4288b009aab0d1c79a44eb89ce13ac66241b38d7206ca67cd3eb0c3133c6208898e99a7328ca868b9c99932524a694cb58e2250da64ac927124a10247a64b8da54a504a4a0d9032bc1190e5ab98b689eb069439544c78ede378c5ad84511a350efe27c84cb0a7d07ee0308d931ecd038e0fd867b1896250427a8061077e0ee402287f923b6344c5c680e3016e268427c84c70a7d13d61df87f919e10efe0fd867b2a1e0efa242c8fb11fa130a1dfc3bf128207ec33d83b9008a3254192831f00c2038c05b864313422e34263853f090a310a071c41101c60ee40228daf1f1a5fcc19e81c309ea268264acd5503f52e3620885870b1224aa27ac4c7001e13d464a4afd987a549461f4485841a4adc3cd8e9700710efe4a083b9008a12141df8afd016e31f43ff8b8c95fb07ec33d83b91ae9250607183b9018207247c6448581c60ee40228c7d0ffe609c19b84511e264e821dfc3b9008a0efc05b8d6718f90efe1df87ff18f90efe02283b903f619ec0718c7d041a609c76f8b6b2e8e12147fb41fb81c60ee402281351b6a32d41df80c5016e070c0fd8cc919a633e457e8dbd15fa332407183bf038601141dc8135018a1fe44a08d13001e3c0a6ded50f235a1504c4e85851776018257ec0e3008a0ee409a80c52a1e038c1df8045077204d405b80c51992070c669803909f2003c5b58afc99f3194427b92669993332465a80450ff213f42a185d500c233c610483251dbd33260718045077204d405b80c52a1e310c5c6d82731920cdc55041fb81c601141dc8135018a07eca87902683f7038c1df81c3008a0ee409a80b71b6a1cac6698b8d008a0ee407183bf0386334c6da8135016e32d40fd8cc899a707fca63800c999301141dc80e3026a1cc605b925483f71cac00a800f0bf622bc5b595490c9e240c39781fb15d654acbc4472b8e56009c3984cb58772030408dc1c91f71038e071811b0ffe54a4621411b99920cdc65a811b077203149d9861f2ca2162cbbd4cc982360ee465a930b018a4ecc0e1861f2ef603fc2c58cf89973009c0fd4cb5aa1e038a321c1ff06761044aaf40e38c860ee40e1804501c603a49858afdb04e310a321c0e302360ee40228afd1f72334c6b381c90c86439427d84f50b5633242a2801101ca2bac104806109a6310a321c11b19a632e407183b9008a0c7c76f828d03fe08dc65a80e709ee190c32398b095fb038c08d83b9008a031405b80c1022a2bf4b758cf10a8213d427b90e501fe0c7cc544afd802a07fc95b8afd001a332427d8f0299e35bac263942300c20c9467840e382360ee402287f923b6344c07190e509fa334c2a18541018a02dcb7585af0996625c6f18dd901fd038e3fc83b9008a476c08d80e30346070c0388fb909f203042a185410b0a508cbf680609a2708e418f828c992b175429f411b992a046c1dc8d1306c61044a118c7d09aa3a8a6bac0451ace310a3d2c97d0f49325602283b9023632546b3cf150ffe609a6aacd131dbd34861068c429a3b0bfc1264d13841a325267cc33d2ca133c6677828d093e0e041264cef80f601dc18f828d00da127a669c3b9008a3ee42a1854103921614667d4232a0e018265ac24d00f601dc65a4cc9806a03fc663c1ff04660a2a65cc3b911ee36bc47993a118f932d62888c9d802603fa64ac67b1885321e3b787f10f2d31762d785bb0ed530ce1c982231a263ae236ac6d523692fee32680eb15452fc619c835d2576031c16c806094bb38ac465892a94af19bc65e480791fa35823c5c1ed11ee23f447d98dd0f9e228c40e90ff00191c364a2894703511bde77d864f0e4a1c9c051803521ca229c70a46bb914a227c28546878ee2470c3ce820f040e4dac2c080608a6f506c919817d1b25136e3b78fb08637) (ReplayFast.packedGroup 6 0x41d64288f109ee70ea4ba48f4f13353ab623184651d5a002a750c3b7008a1ffc1068aa1256e615470488f7067a132cc7a419b808a41e40768ea1033641d268dc90717ca3dcc11d8b5b1a36068c1c5850529c9427e013909f105a20ac9b0805f26a9427e013884910964d549b088328c371c9c392861aa1374ee4bd442eb926a0bac49c50638cb21d0282ec7ff1bd1402e005871720151b5e64a8d930dae102c49450518df6494a5fccbf924da2fa2813c771108e24943cb858b15713c16232800a9dcb61046244a9f98a63074c278c069537580c4aa85bb12ad2a2e7a7860d27f529662c68618947b01ec23749a18672101c1f68c1100b6017c16786df13351d2632d8ee48e8b031c66a47338c3218742c687d48dd70ce420393e5259500e6813989c806f0ce42038927125235146c9885d02ea592c1038c10802f415425d87d2801f06dc33287448017002c006800f0046524c52c8039002e2a2c80086eb12de00da01cc02329260034007800b0072186c3998901112a03c451e40238046259454d40239e0a003c006800b004626843754023804643541d08037804643543a4800f001a002c56597c7308600dc54f502b906a24aa7f9c03d0ae93a1e1cd82231a55371e33b91ae94b3008c86a90e5001e0034035800b074229643754baf90da634236ac97724661b544934b6f908e1dc488d461b8c36008c86a87e30e9240048314aa38fc641ac4368e871cf9186e30d8a9ba0021baa52cc3910736356454d461b88e6186c87146e5920228aa011c6e5001a003c0058a9f2f8e008ca49874921c608345518a5911e62404399827d1b8e610a551d0010c352966035800d001e002c01c97c714561ccc3728a9f0e922a2c01b827d308528ae3f9876f0fa51b96011949320021bac127800f001a002c1cb86e5153522de16a83308c371bac007800d0016186c4b78a8b1c3e2eba372c9050dc9008e80086eb12ca24bc3a4800f001a002c5458023072e246c51587d92f8e438c10690b3116e44444594023801a003c00590010dd625943a48a8b0d9a466c497802321ca01ac54d8a59315a4acc1c58f7912161ccc77b946f002e5164be38cb90ffe2dbc71b984294570034007800b0e922a2c01c806b14551b3680086eb12ca1d24006800f001600e403586cd10d62a2c55183971457246c54f87d92f8e1f4401b87330fc2610a514c2c905111b36782900114521bac4b28749001e0034005802300d628ac55889a515460e5c219891b153e1f64be390e31246083499682890d9a49ca551d001125e003c006800b15362964c5697c721c6101cc114a598752438a515c6eb12ca24d2514c6eb12ca24bc007800d00161b9c37886ed28de28a42fc8aa311ee242c483928b08de1ccc5458ff31d22390451592c514b13fce39a800f001a002c55889a5153e3fccbe3501b99aa24aa6fdc96d1bf54006007800d00162a2c4d0c9a121c53f767a6892c9e3b0cac4008f6c9df3088c6e44ebf9c161bec82e4d5988a60e1267cc6d125d91d6e5038a2108fd1d26007800d00161d243ad85f1153d2cee06181cb02611d6e32a800d0016003c59d946f153e1984939802300725b748728ebf0a7a33e43ad813099f303148714a57a8361b4416d9232945b177c7ee4749801a002c0078749002e356432a803921ca295c933954920025ae4373873312064a2ca498875258e2a2cbe390e3153e2aac01b8eaf30863ae43348a2d280a49ca52bc00d0016003ca3796dd1676198454f927321c6295cbbd48af8da218723a4c00d001e002c54f8655001a003c005803921ca1d2467c85f12a911d263a48655001e00340058cb9115e2cec93385f12002240c39748af801a003c00588af24e619a477c9842915f003c006800b14ae22bc2f896dd1df31fec51e4a578da23c12457c6551df11d2632a800d001e002c01c802321ca01ac78e98432dba198c3349267115e2a7c8cd92730e2617c452b87490e9a3be696b90e28e9b1d3477c47498c32187ca66874d26e61d2409b97cb064e0ca47634f1d8caa0034007800b0072008c78e4d598caa0034007800b0072008c3ec901b0e661f846ac501b801601ac00690e5001e00e432a87d9115e008cb6e8f1d8a822a7c75fc4d72f8d22be45789070fa53566be398430a82135c54f4cf9801a003c005803900465b7459d85e50fea150a1cac6550cba33e2064c8511ccd00de26b803900e201d40398023006e452433b86d11ab22dbc2a0853d0c4651bc3ec87f10ff61ffc2df853715b21ccc00b90d529261bac78e83110df621d475f92c6806f135c01c807100ea01cc011919b006e1fec6b388510a8214fc3cf88f90ede19ec2f08e2d0e6649cc3758395019218821cacf4f041643543f18d9c806f01d403980712336135c01c8023002e00dc36c902a806f41443b788f911e6135c80d8923007201d401190c50c42195433d80370bd614fc3c180c992564be49374037815a00d4038807500e6008c01b805d10b6032449589a1133649841ac8355072a0a14961505180ea01c403984d72036005c8cd905100ba017c42d81fb0f3a1f643ff90d5042226844b68b3b20c7362c375505180ea01c403984d7002e466c01c8023205717ac9af853f0caa19ec3ec87ff24e643544b68e56a03744dc33686d926bd355e33b8d569fef016c151938e9fe71bac1cb80272926))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5be28c7c1970305462627c9187899214ea6f5c7790a0a5a7438895491f865a7213ccbbb0caa37ac3f88b950be209e28c2d37328a546060cb87649bd72eec32a8deb29d609e45ca516b8f321e5c10784d900c1437e06386d30c393cb680a9737116616e4b4e4279920e1dbc26d8d5304f137ae2fb85f50be201c45ca820721bd2eee74d8bbb120e27b4bd28deb11fa17ec2fe807118861fc408294b31ce20f047968c4a9fab3d343b1929d124a16244314f2d882226146d8892728ba054c7a64deb93da3a6c4838bbb0caa193cb4e81a51a42310a6e7c00b048a5a7a690c76f0fe232ca65dc2d9042532cec8498e0890b1fcc24242799bd609e25ddce9b09fe27b25d0c77700f6228465d4b3798fe31ac3768c60964723dc1ad492388960f9a451c8a300150ae6065872123860ae2434c44b00151c8602e805b081e03048b388688197104401980cb0e4111c603b8fd48197032c01980c11b26310a065c41100660ecc23880ca8f671f3cc6e88b2819700cc20880cb0e43459c62140cb819600cca2e8db088e30cf4690835a84f3241c47e833b2982193a065c03301961fcc62140cb8066032c7b38c428197260c4bc841100660ecc13c847101963f4439088fb066e0cf40df94c131d601e4c848ab68e4300cc26d8c4281970ecc47c88fd0bfa4e846d78f5b019511c642382b8863f069c796427980661ecc13c8985130625e44af841100660ecc41a831f08e212163b793a088e33a8c10688fb06720cdc19e81bf08e2132caf498ea88e323f447d807931be642428191850f9a1214816886b099601241478305189a2cbc5558aad12b639fc5d0827511850c7e7ad96f710c50ae60198c4284f300cc42d8c42837f23ec19d833d2c2100ce1d9803300ea16342c185890b1e3a8c15c81bf10ae4c24426841106b649f40ff80710ef217d45fa84c30c32012428194c104f2344c0059663130a071c94a84a284f3195427183b308220d6c93e82790d0a5e444c284a1084e31fc629831f08e2258463244718df618b44ad8aab320624f218fc99f18c10ae605f85f70c4101ce484948928e901c60388072837f00cc03a858d1d4631f203ac3b3203e508c6e74033876623ec47b833b067a00ccc7a81bf00ea0ae4268858d2382333c062835108e10ae603a8033037e23dc19e833b11f663d447e83b31d46217c19582b90b06163c5fa8621018a0d44c6042b980ea00cc0df8ea310be0cac8e088f7067a0cec47d98f511fa0ecca118ccf00c203145dd804909f22fd43e6991911961c8203ac033037e23dc19e833b11f663d447e83b31c5a01d47518f5b063e218c66782d9018a0ae218fc8fd11f6160c2c78bf512450ae64318325051e0a1c024823909f22fd43e698df1166009c2b44075876613442c68f5b10c6333c16c80c508e100ce19b8339076620d43ec87f70ff21fcc03a858d057200cc7ad8ccf018a4b049848db112be261463f9903186231ec6358bef247a301a019c74500650ae63fc87f30b1a13743fb885f24fe2cdc01987bb018a012494f40758fe61fe43fb833d067623dc47e88fb0572017c2c1858f0c4203141a880491246217c18f84852c7a01ce03a807300150c7e3f987f710be0ecc3e087b9050a0c7c9404923867a0cec47e88fb124636c426189852982598a15cc7f30ff21fdc19e833706720cec47b88fd0766508c591885f1eb6218c4918ccf064a0314024929f0f821eec2428cb322d615a415c80df257a598cac58e2ea2d701e4b20849f094226140e94cb391ee23f447d802712f215a4802895296471fcc01980c719aa31f2390c4a90332108a0dfc03306a20cec47b88fd018e335406280bf0eee0eccc7a8471037e0184192828f009213e45fa881d0f9911c62c684c900c2012465941bf91ee1ddc94988fd00be160c94084c317ea1f24024828a80671ddc2388721164623dc9498033274606fa591c3b306ba5944952858d0c411c8647a88fd0bee17d4b8481ff31e906fe1d993932cb65944434888d250100ce23883b327261ddc4238cd5006621347a78daf06c65abcbf98bf111fa0cf44918ab30c421324258992d0fa622841308ed7037e060c0cf849e88e30ecc9c9872123022c8c5298cd5006621347a795d306c6060c5f88279093e067c2384b238e421fcc3fb83b327261ddcb3d88691646163445087b70c42002c6a988fd0bea5c240ff80708e431fcc3fc87f707664e4c3bb807b114608e48b5967b10d2163431088f50bea17c4390516ba7261ddc019884d1e9e36bcb5788fd0fae45ac31051818fee1fe43f991810766002c4508b2319aa00cc9288daf02de5fcc76c833d1246157c8044b238fe61fdc1d993930eee59ec43492810b1a5c2431081ff11ea17dc2fa8b22a3030ecc9c981c7037e070c66a8ccf2cf616348b7c6230c4217c4342516d8afa20aa8adc05d236a58da89dc1490d6144c603b82ad27c2112c2525129921208ec3fb9128a257226444b800aa2531ddc8c3512792fe648288dc7250e4e13fc199800aa2330b24197511787564362798ce2b1af61c4c36980f51e61443633b90c4a20308646e450fd8cd625ec6bd87130ece065ca7b50ef912a42e2872c97b0e262562871d15b2341382e06c8cf51d3a382a86ac85104a9432e0f18244a17f0314858c679115d419e57b8d411c15267e37d899f15ed340e8338d031d0d) (ReplayFast.packedGroup 6 0x1bb473c41bf979a23546248bbd188225b4621876f03762ec43f48eb7189602ec60a81bf190e5c8448d839b17ce574c05b80c1066e2424784879d040e5d3c2088927125638944bc852f0bfa3134917815b205a299450d8d510d0e3e020dfc8d51892310c5e68c4b017630545de876f03762ec43f48411188225b4495858b037e1fc42658e6f0f320184103817f00e2574c19e8be72e720e6c5dd891a837f1fa4620896d2e42385c25a8e2524d62f9a05dc8d518922ef46208c4306622ec405d87f12a2630a205dc33117620e8446a8c490fd206fc6268027187e312c4808bbd188225b4621876f179a0f6c3e987cf10d602ec1038a95106a1e5c25889bd2a3d2a563f4896d2a2639f46148a9112b638ea05dc901004e1dbc3cc8e0910b6364c25891b51a46547c05d84ff0c050f6e46a8c4906622ec41d087e9037e31342398bbd188225b4621876f18962f3410c83db17fe2a543cc8e0910b6364ca8991b51852132c05d807106764adc120936481770cf405d8360952b2354624833117620c441d087e9037e31345de8c4112da310c3b78bcd03ee081c12b89f119ae3cec48d8be7192e17f4b0a43db86721cb41ed8207137b17f4a7343db8672101c3b7879923ca46bc6c980c102e20f6a198c1bf189a009c2398bbd11aa310c3b78c4b179a1fcc0dd820d1cde211c1988235137a2ffc19c89a123ca2a84be049bd979a310c46a8473037e3134625876f0fe639bc19882190376216c106941717ce0e5c6c98163108e311c41a8ea3004e30fc4808bbd1882312456d8b6516423cec5028a0b14fe27244de87cd096238ec69149bd920221ac45487c9102e205494d98e1052a0a4c2a5818513790cc61068ea30fe624043b786e529fa2a544558d23066234320dfc47311aa31245de8c4112da310c3b78c4b179a24bc4c780372e262ffc61f842f1b062ab45588e7f134a3e149338bb10fe606fa933c96d0fd20e841888e0d12361cf423f505f806e211c94e8d45000a06043434f85ae2621acc73884710564a746a2858120bd2ef646a8c4918861dbc6258bcd177a1fcc5d88f8507e2101c208841708322ffc60a8f4d1b2625bc9198c4d085e41ac50f8a1d13f635441e68e91052221ac9c798e69f0b310c5de87f317621fc43ec88d518921dbc6258bcd15b230541d0896f1d1225dc6268e4912563d343a58759041e1e7470b84b509625a7461e961d12353a26493892910ba3d325decc430ede312c5e68e6f1e9a2ef45d881bb10b646d474481bf979a312c621876f0376032c60a885b041a505c5f3839711aa31244b78847188e20d462698e708663724911821915562aa45038a7f273a205c1488f8511ee2a540df4f85841a1dbc55081f524563e12803c0bb00e12ef66258bcd18861dbc7378f4d177a2b6460a4eb79776395c5cb4e6f90ba2dca5dec8d51886312c5e68bbd10b646d47248e89189939266258c43108e311c41a8c4912de1fa45e698e71cfa2a3c5468a7f1aa2205c7488937052256445ff4bbd91aa310c3b78c4b179a1e5c919899b189a2bf65ff892b085e31244b78c4b179a0fc48da906b0afe287c50e89fb1aa20f34748829110d620bcc7348d598861dbc6258bcd0fde214486a987311aa26047a6892d082246d471398a491ab310c5e6876f0fde312c4288799040e43545d8879730e631049338c150742235447a8901120e24246268c3d192e63e45f386f11556281c4ad939d1b7218b493780cf0432138c61487d1099607ec8958e4900e123566209267182a25c45e68c4b18861dbc86a8bb1074223546149721159523565e68afd066e31049338c1512e2310c3b787ef189621443cc82070f2e61cc86a8bbd099607ec9c48c3f00e202ec734835d189a0eac3768bbb172e011c0db88d51c76256c5348aab0e82360c35a899b17fd235619b80bb06ba0eac80387d322560ddc72485fd0d0223544934e3b89c613fc9394afd9882499c60a897118862f343b787ef189621443cc820721aa2ec43cb987317ce39bc75b84e324d2629471d897510d6313421989371556256c9378c29177a13fc57e5273aa4a30f2937c9710fda3baa934c5232a95499e6218bcd1e8a312a928c71724a142065a38edd210149662dd872aa4ab2ec45f3972d30ad494e25184a905e60cba8a2c6e9309926ae60a8bb106222b6c5b28be72e5a4f3479e83932082282450383f307ea367c51089b104ba45144d552518e32002a758cadf1d6249b2927d8cd2eea07c41a3c34700e1492600a877b20a948fe3c68620a47b498c2da882c9127005400893f90f761e62448c8911126002a91dd35121fd22ce0088e7124f216e4459522f840e1044107892b0d6a33a439f902d245717f426d4a3d80f228f2914c33907d9489e47c9225905a16d4418521b905a20cc2c185648bfb17f42fd8070a4230eb46d5520f91721cd4613949f245d482e03c807b08d92bbe63d8c3118ee2e7c63c8bef09da3f3c06c8aeea40f0fb41f3819f08dd47f643a926ca3f72aac97851f99eb6249a8fbc46108be002a8f7c7270015003e4b985cd001d47861f4975723bf05d403051dd817a01c28edc40107cd385670a8c84a38313443cd51af8ede38243cc858d256946b6bbf81d29ad717fc6b5519f85565dda800c45708aa40028cdc97b11ea4bba8cbc5f70bea01c447c8b0b89ae2c2a514c1fd1452)) (q (ReplayFast.packedGroup 6 0x31248da896f027e1a1c6268e4917620834a0b92b517ce329c1db8b971c8210cc6e48aab2af22a1450384ad0b3a0dac22280d104511a1e4bb8e88827f310c62580e510a202ec62288471dca3ed418d8c15027e26845ff874b084e11743438be7108a5cb4682474b98962f3462189a117fe00dc18d8c1501ca2144624896f10b646d405d8c45108e3b94623885d106a47c476c8a7f0faa2a3c8f298d10e95268618d8c43189603944288bcd10b646d405d8fb51b262a549e689a10eb303043ac4a9598820c6c60a8c43189603944288c4912de2f3442d91b5108e311c6c98835017631143438bb107422ebc92b8a91172e281c06087592fb91a1e18d8c151886312c0728851189225bc5e6885b236a02ec7da820d282e4ad465383b7095f5e9448d413f98962f3462180e510b646d44288c490636305405d8c45189a39245d8820d282e4ad46538ac1076e5e92072c31b182a02ec6228c4318962f3409f8e6f234a1e5c5d887e301ca2ef462684af188214bc5ff8407133633a42c58c3f00c205fc0ba8d9d06ba36b45cb84270756361475992548a5f312c05d8c45182a2f3462191a5176239bc5de84af07421f8c3cc82070f2e0f142979837302e6054c3d84cb0aca16d403d90dc8a5f305462689651886312c5e6868725f21354273d721123512be4c08f4d314a24b42f191b481cb2f34621813f234a2ec43cb8c4b1cde0c6c0728c4d182a312c5e68005131e3d344cd8afc81cb0c6c60a8bcd188604fc8d28bb118920c441d080bb188a1f8c3cc820703ee1e5c6258e6f137a31042579257172e03945f3972d304233ca072c0272c2a24141d585fd096a4b0c0728602895f312c5e68c43027e39bc4de8027017631148d28bb10fc61e6410381f70f2e0c6c21384af2c2a24142fe84b5152a180a257c427182a312418880bb188a1f8c6218c4b179a2f9c9e68c3317fe21ac772840713363b647d391de827f0c6c05d8c4318962f3429784e7189a2ef46548bcd1896310c18d852f09ce31345de813f084e1dc405d8c451dca312460a8aa3279a12bc5ff4bbd9cd2399c4ba91b50b16161c3cf820d31492a8e625852f0636139c62689bd18863c344798bcd152a109c2328463027e002c7348e6712ea226c8da858711cd2a566208c15179a342c46a49bd9e9a48ca4d0cc15189225bc5cb97a527091e8e6258bcd124e25dc62087a311ab36745cb44af9e1a23cc20392cb1db23bfc7c4809b05ee47941c781f7041a2f9c5d88311186504fe18d852f09ce31340138c3f18861dc46238c1518962f3425788d507e246d42b7813f080e2ffa09fc3cf079a0a4c09f48d598861dc405d8c451dca32a4624831b0a5e139c62680271e1a30546258bcd124e24ac4bb8c4111aa3cd43cf48d5817631146218bcd03ee08345d8831124ae30cc5cb8be70f4702dc3acc3ab06b912be18d8c15189225bc6218771017631147728ca90a5e139c6268c4718962f345088a1313f628cc7578e7f143e337c10c84af041a2ec49338aa312ee3102257cc4912de009c3cf84c5000a25dc620926717620f248298c292e4209d49168521060a00ec14443c99e6a24aa09fc295052e02ec6548c49188a310c5e68adb16ca2c840a0813f079233644d7854d137613bc7628a7314f612bc4d284c520d61e7c3a5c20d1761139e6218771188e23e460a80bb188a312c5e68adb16ca2c844b2887f0e96387c7a68c491952266c97c892b124a2ffc2b783f1085e3a44abc8aa9155a2ac44fd8e7f134a0f341e7830f20d60a5c09d8bb1041a1e7c829857f18521ac42738cd9187d1d2e05d8c4518861dc4623887f182a259449787751e1a23e44798c4b179a2b6c5b28b210d0e266c97c892b124a2ffc2b783f1131e10bc74888b915562aa450389fb079a0f3c14b829302761d2c61f86ad0d6216cc847879f041a0d641a9925522065c44395474b827e3364029854d151220f45424687988202ec6228c4710fe30544b2892f18962f3456d8b6516421ad46748c3f0dda24d455489fb141e29fc34886930a9204ec4d08bff085e442471883cd102e0fc41f9892700a6263c54488b9107914be6218771188e3c3447c88f30636305405d8c4518962f3402f805b041e105c6ad92f906b60d844af8391015a02dc04c8b970a5e31343d183db122a1f8c6548bb113025c3c1938c4117ce06dc2198e411b922aac10c89d7051200ec089452f804e25dc36f43db92be3674620874b0eb219349d88c3c863702ec6218c4b179a10441ed8ad918823d14493892b189232a44af8979189a14bc3b88f0d0eea311c048868700be083caca960106b62f9c04d83b3091a46ac18d4687988e02ec62288750d6a312c5e68adb16ca2c846748c3f0dda4b1c5558aa91d5e283c53f8e630d221a4c94d84ad0b3a04ec6088bff221238c40a088171072089a297cc43179a312c05d83db1e8a1044493895f195224ac56c8e6f234a1e5c5d8858b2e722e5cbd28e5687b7312c6218ad9179a312c621885d10b65ce45cb8847017621446248fb51b263104bd2896d037e083472b8bb0837f31244b68c4708225654b00835b2c962f9c0b883b326120c6c91b80588177310c6258bcd11aa31245de8c4112da02ec60a8411037e032c42d8d9310ba2ec43f48bb11d6e0ed4b9c80c106760cdc19e836317ce01c43c8839b26ee246ca608c968663) (ReplayFast.packedGroup 6 0x83407287ff1ad90396620896d09cd01065e68089066e2f9c05b8c15072e0ce45ff93cd1896310c04c8c4d027e31044b680bb188a1f6c5b28b2117625cb4bee831124ae28245038d9f1a0228847468eb91c7e3bac02088771ebd02de5e68c4b18860264626813f188225b405d8c450fb622e4044833717ce0ce45ff8adb164210444bc930920be249c6238ee5106a364c0b1817f22ce2ec41cd950914e629ec7578a7f141a2a4412b97dd0876428204ccbcd01120cec19e8071066e2f9c19c8bff11ee23f447d80bb188a310c6258adb16ca24bc8e88099189232a44b08875126e2aac5548aad140e3abc53f8e7f1d0e1e9c3d48bb109c608ac10680e50f321e6c85988351b26132c62388c102c630a4b3a82570b9202dc4cc40e5817631145e68089066e2f9c04c8ca9189221d419c91d112c224dc5558eaf0f5208ac3d384e317fe281c7438bb1155e3bc45568e7f1552283c49788f711fa310c6258adb16ca32e43ff8c3f185259d405b8c1515b23104b9082750dda48b42e382c52212266205bc87512c224dc5558a0708e60e5cae48ac1019e19543274099979a022419b8be706722ffc47d80bb188a310c62588511c3e43547a2852f18822ec460a8cb91d0e30fc50391fa8113310c6258bcd01ca1f6404c8c41011231344b180b7082230540df8c490ffa1fec5d897211b1506fe05d80e5197230fc5e68c4b016e101c5ff8089189a104460a842f07e2026462086ed12c6449455489fb079e050c0a083cd156226945558eaf0fb231146218adb16ca2c8443a906b0f4e1ea45d882e503be1ffc2758c28816f02646208089189a258c05d80e5197230fc37687d9188a310c6258bcd016e312443a893515562aa47578a0f0f520c3c4c781bf17fe3da4b968a1b02765ed435a8692837f02dc0448099179a312c62180e5061e263c23980bb188a1f646268c4910ea31044b18cb9187e1bb449a8aab1d5e1ea43d38aaf1de22aa453f8a0f13f62b6c5b28b21221206fc62390f10d6a1a4c3488e8f0282050c2ce84ad18523aac3ff8bb0837f21d494d8257063626c421f89b714320fe41e78141037d0c6e2a584ef10361a540ef8cd884af20e41498816837f26bc4db904d1376286414a83f9079902de04c80e518861fecb908c290ffa2ec46208089189a258c6258bcd1e8a365460a408981ca310c6258bcd01120c3c4ba80890132310405d80e50fb2310c6258bcd189225b40df80b7041a5c3c3ff8ca709cd02de5e68c4b188602ec0728099188202240df8c15189232e46228bb1101202dc5f3972d06220c6c49582570dbe13542c083db06b60d843ce853107810f6e62483110fb207dc3c38c3310d620ac7724257873603943ec80bb188a312c5e6964b02ea07dc12b89f119ae3cf46798bff084e36b218dc85b1b261e44a4b430f924e24a46c987912c9506fe4bc905f124e216c6c98791037d02de6248089189602645e68905016e30541d395d308a625e46999725022a128a05bcbb1013231044b6808901ca1f646218c4b179a0e8405b8d930eb212ba05bc0890132310407287d9179a02dc18787a32e8d0c3e04c8c4112da03943ec8c43179a1e1c10396150bfa325c24140b78fb21d6446a40899896026462080e5017631146218bcd07e2101c2088417083246d45ff8c151b2625c405b886b061e31247728771271e20ac5ab857f158a5f641068353176241040448be6861f30543fe8e6712ea2ec42c388ed060a0cb4570812b17cd02de04c8c4118962f342088c1512e20394621830f18525c8405b87fd1b2a2ec205bc099061e5c846208c4b179a104460a8971017603943ec880907fa2f34621830f185202646208c4b082230544b884191b2602ec0728cb90fb202dc9828b96816f0ea478a8905041a02dc78696150f3a12d43018af500e10c3e04c8c4118962f342088c1512e246d42b78c430832364c2038bff01ca1f6405d8c450a261ffc3fd84d5176231241d0831113560c3c1d588270f3a07dc18d82191a290c6e1d0933b29cd0c3e60a8bb1074231044b884ae8133310c6258bcd013204fe34384170832364c4de40998176039465c8c3f0fb231146218c4b179a2b6c5b28b21189a0c6c04c83f1080e10445ff8c15085e259449b8aab15522ac475789fb134a1ea43d383cf079a050c0a082e503be13ac61487ff0ff62ec48358c48813331340728c4318962f3409f874b182a2684b878bb10132214472440999896249c5e680e51896310c09f874b182a26841b0835b07562e5cb878bb1072202ec622831b189a1f644c08c49061e517404f809907b60eac1c8890b1d362b02187c31112ca02ec65c8c3f0fb231146218c4b179a2b6c5b28b21133643c45ff8c47085e3a44abc8aab15522ab45588eaf14fe39fc4d2953725363834187920108fe165ca3949a1989a25945e68c4b0176311418d87d9188607dc1068791041e1e4c5d88f4d0742266c49690f117fe2604623842f1d223124404957915562ab4560831109c627d473f8655118a097c2df803b0a791d2e4c283a706b61e441078fdc827f2f3462580bb188a0c6c6268c4315b204fa18dcc4d10ea387c624413f97ce305421989651886329c07287d9017631145e68dc92e5a08343ff835b12360edc4f640e5817631146218c4b179a2b6c5b2831b182a039441a884710a2216c7da8c471dca))) (q (q (ReplayFast.packedGroup 6 0x13d633d813284e7030c0e4890508a62eb41399457001603a478481a911fa53940ba932e84e72eb42298905075e1dc413988a50b6e16cc5af88332c8a23fc1c385f703d601c2139c905075e1cac27a8c4529863c24097826504e64704a724bad80f601dc3958bac9aa7211c642883f1096470c7108fb31aa5402e4af961b204a12ba7d9cc5b0caa312c32e8e4b1871354e6a9867900093ade3908bc09aa7470c423883f001a319c4248d531896392e06186d309ae188a6a9c1cb1c96257c6a986d30009392e61c8c5b191e38dc6258c930da625fc7c24e2198b63214b2f8c4b01861b4c33c94430c4617dc2fa878f09ae01c461c865d04fa0e4495b8bdc9c2b319c63986e918b5366e7668e149ad70d1c2cd4d69991e324c6428c6718722e8c62d865f8cbe38da6a9c1cd22c9352ec858c9299a73adc5e248ada0521922411cc73184a06dc5d1481f9c963092391d02508ca402a300c20703e90e666a98fe100e10dee6498c0f17ee316c5e0839917450de6254903b094500366b58029004e470c424877106f2453c19b800d1c4a242430085ff00e2081c12095952c964ad40fa83ab1046207c710872324160e3a006c00d1ad61dc41bc914f108e009c8e1883f191e324c64280bd000a135c81f4379908e2fdc002884700520034013883f191e35acad7884b238617cc9dc8fb3207e031c3ca84d70c3a30e46698d690fce0cf66158c24829b242c456930f00e102f643a8c7318b630e49ac8d4a801b211c0068bdc8157581c91d400d909600a40028fb30be602f40068cb92c0e009c8e188490ee240fc0638795015601c419d92b72ce20d84486817306f25e3c35840ab818e17cc013814d067a354c95a80ab06f624326b4cd292a8e0cec0384a63829a01c23c5d2b7200e0d7205ec84b2c0e21242fc87090d5a1f548e28004801b001405e884b2c0e470c3b885f32b6a1e2c89d8d9b00191e2e42596070be656d48e1978b229202f400a877126a2208c40e800d047e1e2c30c903f1b9a19acae287230fa223dc3c881f48f171dc4cac87950f1607d205ec84b2c0e00a48e18771000a17cc8a4978b2b6a3ecc038814d017a1ac46b48a63242a47149a8881d2b8a656400590fb32363ffc47b80aa9f6717cc2b184d12135366e153989a805300a46b5c84717b900a68e1814f1096212495c8fb3233e208c01486b31ad65882014c84b1f66207c8e1814f10924ae48cf83392eea009c7d2800b2b9e366c014987d0b6e166c7b492972c96432c3c8914d8fa224327d9c77130da5a02014c7710672009cae780290b3621248e192b9288a3ecc0bf96af06ea28f28a3c61731724ee21a3c345068d32d63388cb48dd705fc7a786c7017e0b2c37542f1920a0e1c17884aea207163c25184a102f60b540304f5f8c4a1cd43748f5f2ac94376a599518a1b710440658926a1434c242c78926a12323cc47d838b03de4b0a81dc2f3289540d60629309076a504c9c98f4e9fbb323c5ed80c52ba53ed601981ba9f63216c26c86d90b213e163b3876d0e2e17a27c0c0c30d9218727bec5f50db23d3c42796df0542489c2b24f5f804e31927aac0c52cb93d3655489389e6b24a436d909081cf039ca264effb1fa6374c848efe9e1b521c22887d319663bfe1c090a89dfb103c24f4ee5834e63f2771c5f32772186430e953509a61f52769c0c523b13b1689587d09d6f2f242198bde97d32fb477e8be8991317cc64486b32bfa535a644c601002601e46444ca791f60cec6534e9d895212840cc924a9d3719348e481309d2314147ec4e6382fa0b5c1ac841a9c931d0c7698e829c7f0fb4bba82ae9c774f647a7885d2541028619f845d175625542dd97e511624e9c17d8b6307de102c050815a9b7b0bf41254d5b90ea639268ac7a117922e9c5ef90c308663be2686c7131cd9342e03c81c70e2a4e62682c50b0b5601e47934ce98e4a226c73648a7914a229c00546ab8d56141c7394cdba94e1d9a654c6ed1ef9329e19b833d29821a1a643c54b27ad311e27691bd1c71311600580e908a240ea587c6ab161d310602f805b0dbe572a61ec6490c9e36f40d2937b0c3d30ce21e8cf4985347a4573812b1e093056055807095cf48249288ae697ff25540d3895297cf115c25240ef82ea45341f481f1055d00d60778034977b45f46304bb197be2e3c5e48bd1178e2f3c5e286fb30992e5e17f82f111d12bf619c840723ca0fb404d81710dd52b6e4ab845700152a8e03b987e952b1fecc3d49ed825612ba4efd7cf29e526ae475849711cd268e2c792a523c126864bc89051dc23c24478d25912a912be4828dbb27fe12ba46ac6d11ea91e8e215842d07e651923c3c777228d1d2e4238771158a16641e446879f621f32301c9a3001d14c61db97408a5f10444c2892c837f4cec0df44e7883247e2257c7170015120e8d48f8687fb3b8c89243db979e40d4378802717bd0e6606c83991d063a7482b434d8182436a18dc50511e10c3e00a8775303d09d64ef869084571dbc10681bb1b26247cba041bf9a9e59c2072c0d924420e641118c2e81771dd410840b785a20cb204cc76f19b5022619688ea80830cec19e8070800b2f346258c43011223ec04c8c4d0082312442889751cd200141a6879c80832f346258c430132313409f808906760cf4038833717ce23ec05d8c450fb602dc60a83970082) (ReplayFast.packedGroup 6 0x28a611a8a28a52f082c144501795ea405a94ac2cf07d534565e48bd7178a625468a529384461a62945c7131df663549cc528780c24dcc3b185850c314a061809666a4ff25544a9845f24a1149e4a9852724a12ffea658bff0a4e002a93ec1c700150cbe0e384a3094e10341974e7d9cfa3b7676e926ca4f71bf406b862e9957240c8f78eb71956002a769c3b71da5461e27b9186a4f31c4499c4ec192161c547605273875649f28f7c72523dd49be4c3832b0bca4b6290cc5dd243149a64bd8f3724a2254a8e8c90723a1499e0aa8cd0a4ab39cc48480f307021de43eb523b85e6002a7a1d12b00da1f42296c23b27820d0c3fa8f431ef2068c005912b05e662ac199852d11d548664be9218a473114c7108acea46f1c7c38d800aa3cf3acc5614cb3876a508c06091e70945039e4838cbf2a92192407580e7196532fe48388f9197e17f2711c5050a0e241c711522f8cfa49ea904c44f08a2002a469c33711a5480648594891c4147ee4c39423094612840e6832900c147e69288958a3d325f444a844d1f5d478648088950fde424c4be8697172e432a8efd1df033a366a8efd613033a056a825c8f32095474633585070c9147260e38be6a383080c1b051bd8b16137267cc98119f146e67768386a33f1fcc65c44378e0210dc49c5193a32e4d6a8bec1a301f145860f182108177135cb8c85eb1bd21e7c02f80baa29f3f2478a92b71d2b1dcc0384b8d8dd23a549db4ab59e6a2e3494e4a7794ee2ad288bc5e900f216b4a164239920a08e25bdc6c72b2e2dea812c04106c1405e2fe933b1fda08dc8b04acf865625f42298d33202e2b3c0cb9462a02f114c1d684a09fcb00146078c07178e3cce85f8deba02e081c0af4c298e2a03ac7f24ba9920a30a254dc8c111861f9c2e748078fe6131c8a94723876219d40cd423992ee1c8c8128215a4a2255a08bc9011de61fdc44a8d9115362ffc38992511dca01b479987790fa21794a2340238be2241c5b390fb11fe085405181e703da19acb4680cf0dce1c4438a8647004638a491c94af0232030c08b82f5050a2f5449786d11b262b64492892b1812257c1f8893915562ac450389a520622ea49ce8bc8842b17c44838b6721f623fc368866b0c320054c0e8807099212c42668deb1dee3b3c61e93dd0e221c5408c80c3022e24ac405802300c2085411c82d5050943ee3bc877b2dd5427e8e1916aa13719b49ad50798066469276fc003132e26fca9d8edea07722bc36880c30bee364c8c28c550171051601a81451829402e2f485ab0e223b3a7f6c67320f11ed63da82411c93057c47f4d5b98e6173464742279ff2089a128c65704a125ce4b9986291af25cc46b40bd817a324a050c027014125ae2fc8fec883b328c20e465b8cb6392234cc9691ab50ff64b583fc8bff17fc34c4fb38be6426a7ccc65d04f93bae4b88eea9d030d9474048ad808255ea2fdc5fb1159340e3f18d029f03093c9374d8392d6360a6fdc6631bf50d2617a834895eb0d0457a4f7d82a26432300c33b0c013bf62f98f808bdf17bc7be4759866e1d626f5c5fb1bd514de36885369d6f17c4bd84ea5804e4eb2710c337222d358644f8ea48bef17d46b045ef8bde5d121a1d4d1017d057e2fa8342817f0d040af4071817e01c20a5c14b00e105160a2807082a3054403840f381e601c205ac0b500e102e605c807082af055c03840a7814e01c204ec09d00e102a605480708147028c038409f813e01c21a1c5f700e1026e04d807082bf0d0c03840a5814a01c2048c09100e1004e009815e82b7004c0ad41618026058207dc01301f50046008815e9b3700440ad40f7802203da07cc01101f103fe00880fe9b172e8c3b3cbc1293630e235dc00504e7211c3b38c25107e597c1398c8f190a1f6c35d86550cde1bde9c28ba28d7709cc2f88767001a470c4248847107e20d43b88db709ae13446c589031ae21bdc6b5850b0d7638826c5cc392cbe323c64287db2dde262c66d8c731b36354e76e8e5e99b71b4c8e2817719b51d9e13988472386362c2f887670cd6437c5ee476784e6362c41f88470ece323c64291c3109220d475b8d529c433bf439294569aa731cc2f887db1c4236dc26284d71872173472f8663152228cc290891b1aa600ec5ee839103923b5275bc83f108e1d9c64791c310921dc4b778eb71ae13bf600688490ee24d5484f81f110653ade2f88e211b6e13449438bdc9c4319543378d529b17211c6254c4587663bf23b3c95f2c36554c8099795232509ce423883f190a316c1398ba31b163884b2f961b20162fdc002883f108e597c4af91c310921b4c3b392511f322f74a118f608ecf1b4cb2f81cd12be1d9c3b486770b7e30e48dc8c45178138864238273107e323c64291c31092316c5d186610fb64ec46259647188a30926c5c84718b609cc5d1883f191e32143ed95531b164ec46124d8b908e20fcaa98c5b04e62e8c3308c8f190a470c4248d538fb6312cb238c4597ba031cb2d4273908e20fc6478c850fb6470c6a995532c8609cc622891b17ba0e6c75b4c4584e6211c6a99643107e554c6478c850fb60cf2139c84717ee312c6a9883f108e09cc8e195532c86030c6478c850fb6589478a8bdc914b362c5e04273908e354cb21883f2aa6316c0068c67190a323c8e181c9075e312c061827319265bbc75f80bd019e)) (q (ReplayFast.packedGroup 6 0x508c1568555105d2bce3bb87d7290a0e2a3dcc7770f76090412187310016157c41541bf8eee1ef43e081bf279e2d420dfc7c10f721ef43f88b610eee2d440df8af300820cdc28293d596aa2da41cd865d27a506fe19d8b51040e59c45d093d307220e941cd94412eba2d245aa80c530d206fa9e9cacb12be00148328b84974319749f58b6495e723fc2fe84bb0a1216c45798ba0a79f61d419c839916c94f36bb28c1496e71dc45b952d1866e4b429e4c04100e937fe1d98dfea78f1dc40068ba51bd1370e33b88f51b854f0e03093731b814efe2b18346a77b218442a9734a75b584c32953a982be510a809c77130d10426389897f0212404a9d1c97f1202227c9c6501392fe240c8099399a7fe002a90cc97b12b2400490c85dd0652123c9b98768a71b25544a9845524a1149e4828526a7171dc4447882ca71323cc4ab52cf8ffa4b3a9c1c5b324c61e72772d9091dc94b5647c92d4a703009c594537d930a41129bcc5fd215d4db619b933b159a4362992c4c925fa187a82fd51d06c64a94c344f238c2e18449504f118fde32e267bc15519ed034e0d980d3044d32464858d3882b31044646901b02b103de7778d49034a03da646c3372b2531360af866d2a0644dc30f8db7008e01c403084f7264930ee5008c14984f43fc39586a897871e5cc5e8864801f003c6494ba58fe232e2007c98f192231d45ef8f231876309c63f905f26da4de46468c4d1bd634849ba8621174a3a54063800f1b263c445e15379aa2650d29bacdeb1a420314310536d989a3484813c4d92bfd3c8e5ef898f18fe001470bcdeb09ae34846d3c6211d2a031c6c98da7125935164238d45204e2b144928f230ffe385a79ac29505d9339e67393d51e69339e6738924a2775d140c0817d2276158c60a536b800a2f745ea86790da217da387c6bd02aa1c3c7175367926a49b466686e7179e3fb45e253658172187a9b0c0150efe3b729afc6c712554d6616b817d00c14d46731892aa69f0804105806114c62392527c0cf149d4d3626a8544a6872acc03d9262a67f14a4098523d8ee242cc4238ae30f2e48f441853398ee242cc42398150f2e498c26a84cb00f62acc76e5329868e23fa993c33731d20102992c5870a794c862fa861d0c32030c66a93daa62f03149504f8f9f1e22d2907c19f1b353b7641688310b6a1592662d01511692a5e76e88c48fd70f9c22d84590015035e06b80d31989003e61387eb241e003c54b509580f657a2756c07b00ee1cacc884e519d5a51d2332c5b70fa1003e1cf803d0fd606dc33285cd13b628dc7788113212a003c0568e50a62b1dbc8d252ff80e20d72977c8fb0ef61de403889caa5cf23e42fe87cd0f9e141cb3647498dd21d22970c7790ef601c296ecf4f254a0b5474e419381ae064a512d4ab14494b6e63b8c7910da31ea96cc45123594b563c2861ea58b3214647886d19154af6b778c84a16b2fb463a90b5199933ee67d97750d5a1ac42d9800a99f7055467d52b391fa1862954c90112fe648410a4df7a1f237da950cf1b041e368c30f835d09a2010278dc35f1e360d8a94dcc25183a3cf45e452998df21bf44df523f872217c496b91c50bee327c05c890b15e93c6e47d8f1b00813cf679e8d219e9e105c6904f3d9bd63cf48ffcd93018e1064310879509a2409279ecf3d1df2606c74ac7751d293cf66f586211df3136497c4d218db63d3c6c9820f1a420d846e3c8fb00823646268879c9a433d3c10786db1b26185c6c843c99c760ce46908f4f0d8e247410783c906c236463ce8bf31d29348619c8deb1336364c42d80c71ec23f1c91f88fe9707241c5c1867501d63484b4e48899b2624b2393cbdd174e008c5eb87e317922f140028bd50e4e2f7c4448eb914f6283479e8bc71c76257c4bb979f2af922265ee8ba717ae1f8c5c78bc910d62224855885127fa36745e9488984e641943b88975105a2b8c56290b309ae2022393c00517ba008c5c78bc5179262545d38ef91b22430c99a8cf917a5008e5ee888925322e3c5e48bc500462f3c33080d92fc62f1c3938bdf19a62594833472792021c9c5e9897724fe22a44558d47a4a24a9c0054727979e19845e48ba712e20f6c3a486b527a655f43f48bda80472e3c5e48ba70e4e2f6c01192a1120e25dca0c87131a8e47fc9408d7b0009008e5e4872717b625bc5d38b8f178a62545ef8ef91b2221ac5e9929b0cd22f2c5e68eef00463522393c047171e2f145e49895174e1c9c5ef8ef91b222f4c954866917962f3427f87f51b8d4aa64358bc917be259494dcacb253536465e48965174e199c5e6957d25562f52393c9071de622544ba8d471b221c9c036869717a9222694c8b8f17922f149548bcf111225bc4b88bdb17ba2f4ca7892b192ca2f7a444cbc5171e4a649548bcf179262545d38bd5179a2f742f892ab2afa270c32a8888a5571fa4874885117b54aa650589c917922e9c3308fd30dce1bec5ee8bdf1de62f6c3f4896f2af94a665c78bc5179262545d38bd1004e2f7c4b292990cc229dc5e98acb17aa2f348a48bcaa543495c5e9529997a22f3c5d38bc5179262540138bdf1df221ac5c7929925372f2c8798bd4a5332f245e8802717be2594a334ef9971e24bc6698bc9178a259477c8bd7126e2aac5038bcd273a33d40678bcf1a92519c5e54d15979224bc5ed89691a29) (q (ReplayFast.packedGroup 6 0x2e1419595d30822260c6b784a908a25262863d0c716aa2e14ae980c50009431e5c4852f16e2431c0df8b4d01c60e441b2936d28462e1419589831ade12a4b2081c90386179c3668de529394db65c4852f16e2431c1b281bf169a0cac1c88b850822260c42b84a109525df4b2081c30b0e527436652b3837e2d343ec87e116ea2de44309314a18f06fc5a6806700ca018c028804d009e3da4c5a452f8a5e2d541cb8b5d16ea2b645c24a9395262df254cc961037e2d340718b610fce021404388c5151a354466680052aba2d62297c1bf169a2a645a483a316a22d7419b800500ea1b3c5c28b7510b614ba54cca9916a1378e43581bf169a0204043886f10ea2df45bc823b12121ddc3eb8de309c61fe428f8b60a02f06fc5a687e70fb62d845ba8b790686201a54cc1bf169a0cdc54c8af300093b463ff8fc895e74cb40ff815e953306fc5a68337000a189e062932d0412510a12ec90b202d096605f84c9256506fe12e8a9907360e841d28b5116aa2d745a4862716d206fc32a865d0cb22bcc5b28b6116e24f6c93941bf8c4e2da412e83a116ba096404180871da22dc44b186f10e8629ac73f81bf214f2d945c090779c5a2e12768c25d074a357e5a48b5116ca2dd47998b84952740f45c241bf84b2018c032804f00ce013402881bf15da1f8c042808710ea2312313c25d074a2d241cd8b5516a22a641c881bf049e4cec9b681e327f22e1212ec25d15262e1212ec25900c601940278067009a01440df8aed0fc602140408b8112c221d48af8a91151a27d47578d5104ba246c11180050caa2d5496387a70dce189c271907716d12a4e5a88a931c3e2dc2549cb5104b2018c032804f00ce013402881bf15da1f8c4b1891b000a2dd432a86590cc64fac69090c6950f0cdc208959284b32d445c4825917022e144f5c975283126564828337132909665c28b8900c601940278067009a014412c8b51027e62d212ccb8916e209645ae8b5112f225b40318065009e019c0268051037e2bb43f18085010e4c2420893cf0d6a249cbb88835152509665b8896d00c601940278067009a01440df8aed0fc6021404083a116a22a1c12e89eb04b12a1e1d0806300ca013c033804d00a206fc57687e3010e367c4fa8a2315225024790800516ea20d4690892a93d72d441d08b7112da018c032804f00ce013402881bf15da1f8c0428081010e0974853821d03ee007c4f58a871da250245118e7f118a357c7904ed196e20cdc1d0896d00c601940278067009a01440df8aed0fc60d6c1d58ed116911d2e3b886bb158a1d2c415857f23694f96373907aa0a71bb4b1c425984462d520dfcb5104b206fc020800516ea2e14268937484b30964a08895f20a6500c48d4259970a50745c08b49037e010447e824f284219a412c93e4a8435044829891b177739bc5ba42599692195413c82591776202ca0fc4c90c3150765c29419a82a0012a08c1bf049e1f643f693e5a64e2d82829c1bf15330e6c5a8833716a906fe027806700a201940268063037e62d212cc66716e21b445b241bf837e39bc5c08b651c9a22245c4890104b122267378b8112be25944b18b5d16e22e143688851294109663b78258837f1dbc0df8b89120209660028b8516a237ac47f41bf95322d843f6888903ee013c033805100ca013403181bf15e202140408f87170221bc8af8a91151a27d46a890a704b2488c1c8839b0432109c5aa8909070d3e1e0028e4d170a2d444288d2125f12a6644493e520a607dc5c087f10ede013c033805100ca013403181bf15e21fa47378a99120e2da47c380049533021404087d30f9a086443582591532457a9f2cb6521c220d48298b8109fe2da427e888903ee013c033805100ca013403181bf15e2021404387e91f0e4f944fa8a91118e39be4b7896d1cde2e129f2c0850102429c12c839107360e8410c8b5516ba48241c34f87a1c220d45c0808511ea2404a918b8916e2575c3788f86a6bb4d745c250538ede00146b38b84911322245a84e6f96ba2b645b84889970a414c737895f27e62d742088b75000a031c69088889cdf4fe4737804f00ce0144032804d00c64f94c5a540987e21044c1e8b5ca7f30e441d0835b08222d729f2c76f12362b2c3f4800516c2359c5c050539cde414c5a483a527f22e141b084170832246c5658b750fb22d843b781faa0a739bc9f28b5d07424fcc5c28361000a246c5658b750fb22d848298e16a7e74fcc5c253e5876a0d7a737c04f00ce0144032804d00c64f943dc8b61170a62d43b782790fe2030473781faa807019c032806300a20134027827931691ee633487b8a7f32e141b0841116ba4fce4b8896f16e2387c5c053e58caa2e141b0841716ea00146f58da2837f06fc5c253dba8461b3c2698622a79f198c333865916ca2d849e78b48a2ff13148bf53d781b204429eac83f27a71ddc446882c837f2dd43bb81bf108e2d4499c899b1a422d9299cd0b30a6639bc4238797302a4ce42bf96191e9e4be2299d7550a6506fe033806500c60144026804f037e62d29e7d52916d12e86264861e95e719843dccb65018a2d220dfc7f116c206fc484890727a906fe5a887f116c206fc9e982790cc62e845b28b71018a42c45c241bf874a2d240df839107420e6c5ae8b55066e5d747848af30f76090412187b900160d7c1ae820f07f6) (ReplayFast.packedGroup 6 0x9f45764cf7845633dca1d8c9514422d84841891b16d21f844838b7899ef25c44b79074992b08aca1d8a2121062da45b5c0050cda33da54cc0050caa2a645b8866319ee2d8254cc65511ee06fc5a68cf716c219a46f14a39947232545b58a989c0b41dc5b24b6ba08e2daa67bc1bf169a457c0024a8d810a021c3ed8875118a2a346a8893695332dac54c895f19ee2e044b78b85202e2d7267bc95f11e64d745ba4a9996d606fc5a68a9916d200145ba866d1e252a66085822b010a020c3129083121a2884534892f08fe3c0c5ae8a991c09325651c8b6b11ee23cc1158085010624044838b8916d23e1c5c08961208e420c5108aab08fe2bdc9118b5d16da2df4bb5855b192a5c147de800b19ee10045c2508393ae358e6b18aa195422d22823c1bf169a019c032806300a20134027865521b62d927c3cf8716e92dae1158b6116d62dc4331904716ba25c448d87e10fce2dd45bc8f871701411e5b58b7116c2198c5c2822b202e257c4c18d77170140e6115827ca02f100447b80591346249a5b5cb61202e2dac81c896f208d40e6115891b170a1f9c81c501791ee06fc5a686692105378e80b8b489473042c5aa8de3218e10cc5ae8005243e2d84331866916e22d2451c955d17b9487e6f18655037e2d348afc06700ca018c028804d009e436e78998b4a18f23dc0df8b4d1712240c5b486590cc22dc4841cb4916ca405e12e8b509e271ffc9cd4de382162d5480b89d30032378c5a48f1317123c0c4818b6924422dc45ba8b8512ee1b5a789c10b16aa019c032806300a20134027843316ba3c4cc5a507f92c6258483acb71208f2e1481ccef717013c4e0df8f131699405e0858b55037e2d346f18b491ac62da44818b8908662dd45ae8f139ed22d426f1c06700ca018c028804d009e2a846f18f129543019c032806300a201340278aa131693c4e47981bf169a2dd45508e6f170209545a84ed182960182550c8f711e608ac0df8b4d12361f645508b509c0b2dc437490469bc762d47378b811adf21445c24d6382162d54115808101064f5a64ac05d00ce01940318051009a013c8e198b496d72d7454ccb85147323dc4c28401192a268c494410b82162d423d2c96d12c62e045c28b8910a23532297c5b72411042e08581bf169a00146b78f54821706fc5a68b750216066e3138004821708ac5a480830102042c0df8b4d16ea3c54056811313b228d40cd8b710752019c032806300a20134043804f16c214bc68d8aed0fc2270c290800512da131474a8b8520ea2e02366c6e90de23c0a0cdc005169206fc5a6806700ca018c028804d009e066c29798b50c4f0ea43ff914e8a5f2d240df8b4d00ce01940318051009a013c297947528da068c9a480f92dd63c54c5a452f96c2042c11581bf169a0204033806500c60144041804d009e2bb43f0976d1472277408980ad1e2a2dd20cdc10b04560204033806500c60144041804d010e013c485866b0be23b040cd871124f23b3c32691d116c2138c0678aed0fc2147c84181108337042c11581bf169a0204041800b28aa08dc23184272412358c5c48b5d019e2594a1d921f0221042e19b81bf169a0ea41158081010619540cd8b490cce19a43308b7116ca2d845b493eb1d82242c93c800b20fe515411b8463084e48246b18b8916ba033c4b2943b1442275c08580ad1e4a22bc1af939506b9066e19b81bf169a066c5b4865916e22d9412ecaf30c4d066e32a81bf169a0ea412e890b15ea2dc42fe93cf0cc6066c5b0422b837e2d341c8852f16e208ac5ae83a3072e2d245aa8b51066e1b3432a86590cc62da45b08b6515e6066a366c6cd170208ac5ae8b51072e2d541c881bf169a2dd400287fd229d1b361158b5d16a20e5c5aa83a3169214bc5b88971037e2d34033806500c60144026804f0d9a1e945b48e212676109c11d8aed0fb621d45b58aad126d1e96366822b16ba2d441cb8b550a5e2dc44b88391037e2d3404180870de21d0c5358a6516d635443f38b4716c22dd45be87711da11b361158b5d072e2d545a8833707462d242978b7112e20e440df8b4d00ce0194031805101060134043804f17123c0c48286cd16d21ba43a18a691466256c56e80cf28da0e2457684650fb65db4002991326151b361158b5d16a20e5c5aa83a31692388499d846329e61c72115c391037e2d34033806500c60144026804f0f4a2e045c286cd12f22e246f18b55073a2d445a48a9910ea2de411598b49bc706fc5a68b5116ea08345434b6b9cfe28d45b546cd8d9a10445a846cd837e2d343668325125235ce7a780048d9b0e440df8b4d0d9a2d541ce8b511692104425084a91ae60d8c1ad812306760a1486d96f49ae706fc5a68d6f80ce01940318051009a013c10698b48d9b14bc1c886cd16a2104419b84a125b212a2366c7a51702405c2978b7112da06fc5a68083010e35bc6b98b890d9a2da432c874314d229ac5198e7f16d7378c8af46cd8d9a1c7683d80048d9b06fc5a6852f1ae62e245b883910d9a48242db8ecb16c91b360768b6b12162bd42fe84a10e3a43647898d650d9a02fc2db90389ae724142298ee112aa1c742dd92591dae537a3d2c7a516a135be033806500c60144026804f0dce3b845c486ed16da3814c5a47a5837e2d346b78b8512fa10446b987a49adf06fc5a683910a5e431c5a4839d16aa))))) (q (q (q (ReplayFast.packedGroup 6 0x10419b8c9d0269042e5908661160a1964596865d163a195426b810b037d08ae3ba877326c906fe062861f25aa188c47e879d02a64dca085cb0d040e03140af861e810f23e4598879b010e057c59040879662081c5864085ae8a298c60a4083866e08eca3a83a928da3bb487d835c8103314c5cf8e4517dd019e23083e705460fa46b98147203501961ed8bd280c70aac1518151028e1564030405180ee01e43f59206809f28fc2a7401b809a006c89e8042809b019c032806300a2013402798b5037e2d34041808116fa1dc408587ff1bd20012040c4351702018c032804f00ce0134028863f15da1f6c737808104320214043886d14e2337a085c1bf169a2d845a884351702018c032804f00ce0134028863f15da1f6c0418e6f010208ac8d282710216246a31fc083037e2d343b781bb16a1020e0418b508c5317f427f8b82821706fc5a6820d0f723c6c5b24083837e2d340418b5d0766083400286291e35020e21a8b811cde020410c810b16aa08ac04280830c7e2d64214875b1e7518fe002863f10b62e1231fc1bf169a08347e38629818e364c5c244359ade2d2431f8b5d0c5206fc5a687fd010208640858b55045602140418af117121e94213847f1442281c79d8b5916a210d45b54af1969218fc5ae81bf169a1ff40858b5500ce01940318051009a013c6198b51143a469498a8d510ee22bb47208af08f4b25ec5cb91f924a222549c487a504992d263148b65037e2d343fe89870656379c5c28a9990a2359446a463f92be18a40df8b4d0ffa02040858b5d12ca2e245c288511dee2e5c4de811718aa0932314cb6516e218a431f8b5d15322e245c28b5110a234847334a99810208640858b55045630cc5108a071b7118fe31f8983170918fe31f8b849473053c71748898cda135c8cb8db68f4b078c3cc463f837e2d343fe8851251218fc2c389248c7f06fc5a6832b147260b2314c1bf169a1ff44af897112c62d745c48b850f4a0cac42897bd1aca39a2040cb650c5202044af81bf169a2a647378b810c7e2dc45a48b8912ca22245ae832b1bcd2d260408a991cde2e0431f8b7116a204fc5c24a9980ce01940318051009a013cc5a46cda1fa1872314c1bf169a019c032806300a2013402786290ffa62d231fc97120ee2d72314c62901022a645c08e6f100518a60408629037e2d343fb8b8112c225b45c48b8516e22db445494ca810306fc5a6806700ca018c028804d009e1b3404087f331690206033806500c60144026804f316a1b3431f808116e22dd45a481bf169a00149f58b690ede2de483c8bdc96eb001454c8b6116d21b3411581bf169a270c5a887d900664c545ba4b698c7e2da40408b7115322d841158b5d1a8e2d2400293eb0cd6270c5a887e721be4acc5c04d478d9a18fc0408b710c5200145b4867302162d549f58d47086610a45c48b590e266444a824d478ce6042c5aa822b010a020c23f8a21143a281c6a88d47019e0daa6a3cd7b0c9a365c5c446cd81022dc454c8b610d9a19a46af4cf78bba002a666c6cf22f532564bf928a9867042c5aa822b010a020c219847e8d9b018c032804f00ce01340288aed153240e45b0463f95322d84115806700ca018c028804d009e19746f186cd15322d8432e86250c5208ac31f801791f2005a366c06700ca018c028804d009e62d454c86cd16c12de633c903a8d9b08ac0df8b4d000a2e145a8820d17763a540638f991b2606ec5bc408182162d540df8b4d0106021c04086cd000a196c5c28b5116ea2d246f5820d018a2eea040ca9916c2198c11581bf169a02040418b69000a4fac5c28b5116ea0834690950d16922eec0568e95018e044c86a8d9313b22e043ce8a350fce45fa5ddcd210c42136426891b520492db64b78b8516ba4a3c9cc4b6b92f649a479b889b1a8d2a868cb90c4953306fc5a68b85000a2d445ba87ff041a135c8cb8d210f362a4e74a8620951b1ffc106835b11f635b40204a39837e2d340028b8516a22dd420887ff22ce083426b8e950f3518a651c8b590c522a4c5468b6115322e245508b5d000a2e145a88b7512f2385a550c10b16aa10a48238c94953328e45ac862915262a345b0810b125e2dac4864a8d80c601940278067009a014457688f302162d540df8b4d15322da44818b89087a2a345c08b51170a43545ba4a9980c601940278067009a014457687e111ee042c5aa81bf169a0204043862509da1974486851f16a224bc5178f0300324edc7ab8b71169209740024a9395262d749f98b5095272eec853462992022e2431489611f0e2e02314c90716d228e45ac862916c2197454989d31ac52a4e4808b8902162d544838b690cba08ac66b8c33154118a60858b5514722d644808b89087a241c5b4822b15262d74a1d8c95144228745038d5120ae18a48924a9394722d6482381bf169a042c5aa8901171210f44838b6921062aac6668ac310d62dc478e8b8124462a4a51cc1bf169a28e42138a9919ee2d74224844b089a002c5c4907f16da2d847028b81151a2de448387f909fa2da43e8908310d62aac49b4e0594722a642138cf71c0a2d725b6c42719ee2d742268b8920fe1124225800b02163c4c5b4890d21062a445558af716da405c5c08e071709405e04280870fce231c91188351f7a2df2789d07f0456019c032806300a2013402789071bc7) (ReplayFast.packedGroup 6 0x134015953a969b00ac0268cd8910b00ac026888487ef01341fb4431809a00ac218443f8056013421f4b49809a00ac82641b9805606e22e2c02b0b89265e0158996968f01340159060800700ac00149938056264a5a2c02b009a330a4dfc02b009a26fa4ddc04d005626ea4cec02b009a2672034c02b009a01a24dbc04d136d014e0268052936701344d949b1809a26c24d7c04d135d2d060268eaa967b00ac0268e30967301346834229809a08a23a2c6c725f21d148974adf8fca2b7a59ac655192e4b5c59f4b31a0fa2ee2596c89d21c9290633e8a409653088c5e04271871609c41c34b25871645f41c34465a6e64712138c46501f1099e02083370fae3a4498e827104ce0d8a590c7e319052c761118c848387070c0758132805f25f4674802e95a319d47c684ff15a255243bd8a0096330bbc88c4b158822406c8789390961b2c342068005162319ec5824b0d800a0ed433d80c515ea36bcb9c84d30c3e057ca208c7c960b2bd4ac244a9839e010447b83b5160a4e340998c5d069e12a2584c27512692bc602088fd0cf62bc2582c8f723324ffc64e4af5808223f4578c0c5174112a647b897f27fe12a491d84a28f171c4438a800a8a3b073c9174087a13a1daa015c02b168100c61078f230f3900be7b5800a805b01043c5402b80562c640028087166a2cc4016802f21c200c459e89831c9a1fbc6b2836fb05a24b41948f4e806300b45968087166a2cc4002802f21c22c74331802b163225b43f39049161a28bc2088d211aa243c49af8d4d16722ca41988b44805f00b45968b3100562c640028087166a20d44288847167a2ce40178979168a21bc0188b290be62bc4a75836f0caa14746a08b4695e325b458e86630fce397cb86904880632cc44288b3d108e2ce40158b19005e25e45a2886f005a2cb44b6883500621bb473c8aab155a256c73f952506de2c74576c7e71cbd0dbe00293eb164a021c59a876f0fe2426a017cb3100562c6442d8d65000a21747a78928805b2cc40158ad9163100ae017802d15da2c441cb836d00562cb45788aed000a021c59a8a091b3e2bd47c08b3d16622c743b78d67168100ae5a08aed16220e5c002802f005a0dbc0028af115da2c441cb8087166a00bc015802d1412367c598876f15ea2cf48888d6703ee2c743f68dca95eb2bc45768b11072e00bc01587e91d190dbe1b7930d161a10cc58a8b45080e506a578c00516822c245788b0515da2c441cb8087166a00bc015802d06da2c345988a0b04f237ac10689db021e02b45dd4af196822bd45a2802716522c345788aed16220e5c002802f005a00c485f9405165a2c94617952495eb001458680c515da2c44017802d08660dbc5058a0713922aac57a8b2d25e22ca45a09405225e2c9432a851c95eb00145868af1217e2d02578c00511fa2bcc5864aed95da00145988b411bd62c32576c087166a2c347128b3094e30cfc203927293e30eb468d489391261f4a319c4ff0ff232fc66540e78ff213fc33a80e68a3b00b4018863315ba1bc49c08b448217255473695b323dd021e0858087164a00ac018800527d62d045868b311a42385ca868b1d160a1f843348ff914f228dc28e84c51b4d1ee66dd812b23dd1a8e39286a28e971c447f643db92160ec457a410b82160f6c4c28b4087b72cb41ed8b31161a021c5928b2127d619b48628d2116810f6e3dc83db163a198c824874b145d1ee60858b3d13062d023d7c79b0f3e23ec3ba877310c2401c1b047a1841a0ecc19587fd256e0a3c143875b22ce5c3c54696f50092048c6fe475b87661ff4106832b051e4adca11840f10a634943cf87732a3a1354398804887b7042c58687d90fb61f843f18b3d163a2c24598820d07662a34a1188531f51042e5868b411662042c3ec87db0fc21f8c59e8b1d1612214410690c90009042e58c810b16220e5c017802d00624c6c3d5410b96822c645868087164a00bc015875b07b62c243f1810b12ea2cf474689f10e9734b47fc410b82162c345a08b31131e21443a58b1513363484002474b8216263c5a283db16121f8c5988b0d066e021c592890b16822c644af87a100620f14217957916721dc42cd93390bfa233c103874a82170f6c5848087164a2c345a0875b163225dc4c08b4502162cf21edcb31161a2d0458c895f041a5c3c2038b150f5e2cb44bb8981168a2cf443a96db07b51ebe0438b25161a2cc45a0820d2e1e1ebc5828407162a0fc478a80ad0eb62c644af802b005a199c08789d71442394c48d8b45164225d47eb47af9e2a0ea44858af50bfa1cc43d2c7731b0d1d6e58c83a307422c145849405000910d62db8cc90a15042e017802b006221d43ef87ad1a223a32043cb41010e2cc43f18b090fc22c743ed8b3d086a2d14085897510a22494590863fa192082c7a74435810e10d4594810b005e00b401886fb0c6a29446808dc516721f6c3f18b3d16122cc43b8883f234a2c32043cb210eb619743308b1d160a2cc432a810b09ae021c115935a886b10d459686590eb610d45968659004e2d14018802d0de218cc598802f14a234046e28b390fc22c749e38004886b2d0421a863f163a19743adc02f005a00c48df463f9642452459844358fb62cf46938b3087b700bc01888750f5d042e58687d9005e00b401891bf02162cc20e2c0c52616097402283b7038a)) (q (ReplayFast.packedGroup 6 0x9ae429879e824b09ac09292b909b231f2092c4bd04d61304a9a8157067204941ad81e30a31049601384bd04d61304a9a81570ace1754046812508de053c1ee83a90bfe4b24553829f054a32e4030832d0016134c2c685850e1616ec24445ff897a09ac260953502ae159c2ea81250752011c013808d08de0ce42f9949108b242ec1ba870b0b6e16b447f898d1ce607a465c836128fe185401c95408a33009c25e826b098254d40ab85670baa0234092846f067217cc7e8835d06b60e144848615040607fca488459217632e419687331dc61c2c2d6848991d65502237c447074e3e2c1c24125897a09ac260953502ae053c19c83dd0be611bc28c877b11fe17fc092968306c20d6c03d85bb0b6e185432287d1157612242468fc101bd19163bd85f31c261efcb2c8732824b078c10181e500c24b242c6949108920494332800a8bff07fc6ff4519897a09ac260953502ae159c2f98027121a1462237c4bd04d61304a9a81570ace009c0a783390be611bc15292c91d3217fc28cc51918f918e65cf866118a517fe03d83dd00da009c479890d2b76080c03084d30b1a14242ff446f86720f742f98027001611bc90385bb0b6e3e2c14f81f300c223fc2c6890d0bff04943e845d58672009caae80c528be49cc1b08feb03ca481a2b3c4bd098217cca859237097a09ac260953502ae0a9496482f308921c6c1ee806d06721fac2b388f316fa31f22b3c3390be623fc7e881e90ef60f041b08cb905121854024852912d509ae13585f3097a13043108e9518f913069dc86c50d36100c2ff426b897a0ce41ee85f311fe13042b3870b0e3616ec2d685b304d617549dc86c50d3617feca38dd300e1175603d85f3067223fc25e8027239e1884b318b81018a0f7c2ff8cb90fea1efc42f85d516d21f522ffc53f008e07fc591970f04de45321efc2070bfd09ae01385670e1656942d985ad0e360f7425e85f3067223fc260840325720fec9dc936f0b222634310966317020f7c1ac81f504d6217c2ffcba50f3509ae2d685bb00f61ec47e0853f04d651fa2b3c5f3067223fc25e83dd0016159cbad8639249e186420193b88acf0f7400584bd0be60ce447f80271fd61af43108071054a159c3008c7c8acf08f411f890c8983009c2db8645001614247c98fea897b0ce42f984bd098223fc63e84d10ace18e432285fe8acf0f7426885f3200a1a8419c88ff0016159c81f80271fd6452438796991972143cc5f84c28e1f134481f8027121a3a8c1e084e100c2393406f46a1a8be540c395456787f60ce42f9802708925dd467f92c9029e0a6c1778061099a5d6c30c8feb0ea21d4c25244c18ee631f225ec01506720f742f980270ace13045c186bd27721a84201870f24e627844798779097a1ef43f592c900f62394af786530c26522a3dec3392772100c93986bd07ba009c1f282cb05365a9cb87800b0c26576c3de4b8386725cecc7684030016630c3f549e18be65a6478f8339004e4ee4201927311cb1ef41d4974889830ce42f984c10d524ee43878c7c8f7b2cfcad292cd2c8d1c3e2f9877309a262f45af88ff0f7a32e2260c567029e0ce41ee85f322f2157435085571e521304c61973b25721884964844918fa1384c5f919f1d8d159e19c83dd0be6239435984032eea45e21eec07702aa00a41ee801513c2159c19c9865034e1c3a4f0c3dd0be6616c2b1877d21fe4ee4151969705b647aa3dbc45b30c90f76014815507ba1c3eaee8e2e87bb0f741a385f3034e0694a4789e121fd0f762f9834700f20f740d3948f02aa0fbc7be81eb1f4a009c38785f302aa54d4310871f034a069c2b392671b5a03141aa83851d85159e5ea802982aa01e42f987b700520d1c5c191ab07de23cc9dc88e521fe06944f085671efa160c0f2986893c305541f491ab0ab63e0c89d8060805327840148cdd2cee0a8c9dc49e189a21dcc00a87b702aa01dcc32833913c22e1447249e1b17a467c4f04b85802a01dc2f993b9055e43fc31091eb0aae4f740be93e108492e0e28c8d6b1ef927861c1879d05b64a523dbc155034e23942f987b7172e2e1465c85f3034e055447287b7172e2e148cf861f08b6112c7178b830346066438789e119423f145c44b9782aa069c47281a30be66564b1d84d100520d1c62a8c1497131844650868493c3278426d8505068d1ede0aa845b0896069c71788e5170617cc3098617170a32e43f887b7233e012c1dd97f48f6f17cc0aa88e51c5e185c5c286130d924cdc97e8c891ad61edcbfc4b8580f262f474f877307b913d639383bb09ea3f125c1c6c5328e083c95d8ec70c2e3a548cf879a8bab1aa487f8591001617547fe4b81ae8a055c358416987a60f540b48b4896fb002c03682f90c012dd62f98cfa94ef307453b8c6a809f014c0274b71800626fa5b6d37117950c5e18b86d91e9e359442e8926862f538449242c185820c5a5b4c2032cb1034e47a937314b20182026c04d01a52d960269036805700ac026929881af00ac02680d696c300ac0268ede96bb01340158c869087013442147a380561e8a275c02b009a13aa5acc02b009a3fca0c3c02b009a061a46bc02b11ad18c6026863092e700ac0268972844f01341134999809a2662186c02b009a0c325aac04d005634da18bc02b062d1c1e026802b0e0d15d6026802b0ae92b4e0268ad296a3) (q (ReplayFast.packedGroup 6 0x289423e40858efe20c2014c041000a01c430e8c150caa497c01a925d153d00465ea80051256104460e841907e224944af92f9133604ec0ae80110026477c05480770342067c05380710c3a188432a84d307be31fc73389d1005230ac5f74029ac2a2414825895d071e0ea43e18246801b151c0028029001a021401385f30d8e4d7c35489250d620fc4373895f027605645ea8c7f133610441efcc07183a5ab41e790852249056600285f30d8e1ac409d86a90dce43fc492812502b213642c8995317c253342d690f90cde1caa0acc02717be0014363892512be4d7c1f8959727ba2f24bb78bc7085e4232092c00525f2136406e4085801a00a42a38bd118c2021406ec0051bd6348430c8621018e3a548b5879d041e081c1ac806100e224b42c88b5f11c214ac3ae85ab0bd902160148bd1001a00146308d211df100c64e18b9a801b00a40028031001a2f44630807f9a4237ac8ff405789821e54310400d8a8e001401385f30d8e1aa435880571b26217400688512a6605c40b9873301be48543a884d70f1213443ca94ed017e130403f95a680af00142f985470d8e1ac409d86a90dce43fc0138bd515d231fcbd5891f00ae216442b8e071bca26044208a5d11ba1ccc3ea8c1d207e053c6358c790caa301cb56912515562aa4503895b13f60f541488813052a0a5c0428bef071a0e5c6dc939d04320c0c91b800b18a6638c2c986f301ba12b45b840858caa0cdc1b0835d07220ea448d8cbb16624b342928e7280af00145ea97ab004e31fc2a386c70be61aa43738c7b00ae017c426858d01be31e4c818fb3299a0cdc73c898f1552111c53f91f080af31ec0028bd52f56247c0138c7f15d217cc2a386c70d6204ec35486e700ae31ac4c78473010a0b6403087330faa058c0a786552ba6301c5f7843d1fde2aa455789fb1de20f541e782bd07f228644db85cb0ae61cfa042c6c7150e056406f80c7207e1d1490283630caa01041c883b306fa12c4264880b26ed015e00297ab123e17cc36390ff0d621aa43858751001664bc399874505360ce43f580de806300144af80312a66015a018c00512be2f446308d2110b657fa014c547000a2f7463e8c67004e17cc01880850052586c9428861207e437c268879500fb01046944029800a2f74042945f174631f42a38029006201f42f9910d187219a4024800d191620d40138c93024a24dc5558aa9155a2ac44ad8a7f1cfe269440b83df191e1f9cb2389c3118208348cf83911f210f7e148800517ba517c5d18c7d00fa17cc8868c390cd21cd40068c8b004e324c45c886110aa214c063903f21be4cf426887950baa303c020835f0e061c1414a829306c258041c889bb07e2309456589fd062611ea092c00d1916009c2a38125000902162a38029006201f463e800d1916009c6498bdd000a561c0428125a73e204c4308853018e40fc268879500823f1c1b08c0f07e205cc1e686af13f61b9c7a64085804e324cac38c7300fa31f40068c8b106a00142f98bdd126e2aac5548aad1562256c53f8e7f134a205c148808510c2215442980c7207e4cf430e84d709a21e546078655187201041af83612c020e441f88c251596394c5e0932b174502160138c932b0e31cc00285f318fa2f746478aed1872431426b977b226e2e9432a862118b655dc58f8e950c5a189c1ef8bc309c6011ca95807080fb31f40068c8b106a009c6498bdd000a1af42c786c9277231ccac38861191e4e7c9118aad1cfe01f45768c3909ae2e945e1407d800a23ec74a8152806300c403e80050be61aa203ecc7d17ba00140188645024a08345e080850842031c74a807c8843009c00285f318fa2f7430e92150caa135c26c84d118720184020901f250a36546124085840e00142f9834b06ae0d4c30e921509ae1364268806114c602140c1863b02421d4c3424125800a17cc5ee90130ace61a40928cb911f61dcc3ba8e95325e1e7c35883611a52298c210464580521b9c0188027192600142f98c7d17ba016c107807d2026159c47d8e95024a579c3588361181e24f409d83f1211900c60138c9318fa2f7400286bd277231ccac3820f0ace61a46428cb91d2a432482f8c390722198c13e4029804e324c63e8bdd000a109c34d8645006200a4b5496b7074e407c33286c52772083caca4665800a17cc03e96bb209501f600285f330d245ac10799591e222e9403086190b221d3c7fe40298be604940148cff0ee25c1403e800a8063109c00285f300621aa49dc820f2d4e3a54c344031884e0014b5496b7074e17cc3548b032772412c018464597ba009c649869b0c8a199234dc339066e5ada332c02718fa00346458bdd19261994430939f191e20d421380050be64b1c5548a7f102e0a4434d92c9024a4a94354469b804e324c63e800d17ba199443080052d525adc34d86a100be3eca350c86505b2565234dc58d0f2a5652332c00500ba031c81f84d10f2a01047e386648c8b009c6498c7d17ba0014373864500ba1b24063903f14721e54332d6012d5119163738427004e324c00285f318fa2f7443086a90d661af4952914727722624abb950305aa0b3c7b892c9094a5aa22ffcb370cd6314a2eacc5b0cd631ca2b3c76f30d114663b987750e6113069f180c7177512f64358a43091324245f2446f8ffe18fc02ad19700a90f7619f87b70015) (ReplayFast.packedGroup 6 0x9742e892730cf2479447c862305b23d642c688631d3220ca1bacc7b18a62f545cf86391c662fbc1ba8ebf019e11dc9d84375925e001443596c3214a347c63b877702be5a62183cbd5080e24a44af833918a61a24002885910ae37944ba884114ba387c46c88db17e2031c63f8c7919321ca47e38307173e29dc5f783a919763d6497a81e925961fac1ba85bd31ba138c63b92cd20a10c1e5ea80052bca174493992f511f223d43e780b3a59a553200dcbd5000a02cc63f9309183a006c4af896f282a31ea00dcbd5016631fc9848c1d00220034002801b12522ad4a0a95ff09ce0fc463c8c7b0ade16342c4854b060e0314310862311fa2bcc33d867932a90c1e63d8c1d18fe301c6298ae9173e18e454f83a3060e31ac23c8112860f24145cf80050a4e46848e586770ed230c493a925114da4fc463b411394b628840db910908fa1204216830c80372f540598c7f261230746038c53002220d4574800d000a247c4bb897518d6326463d816d08f2288452d8a6915022a44183910907e602b406280c70ae217345cf8cd5074606dc21f8c7914aa277408983df2762095c3f4801a88f331ec60e8c5317aa00144ad8add019e153c23c8b9f153e0e8c260454f98f630c44e88e392a26246c63b8bb9072e51b45f74479aef62bc40ac8af307f10c1e6298c7b02da30746038bd5001a001452d8a69152244241f98479060d10fe93d83a3036e0c3421f4479983a2f541ef8004887f11fc3d1848087e731ec574873f0e861adc0d581b703622e7c18688c713a24c2c58b43df8b9a22ec618891b276205643254307980e003452d9109152229a45088c5318f605b460e8ae917aa00145768c31060e15c41ea88c10fb2326c58b8083153e2bc4af243d5917a0c3448d842d028211e41e743078e7e1d0c46186b704bf06c4186416d983a2f5400285a10b3a16543168a5112b639fc5348aed11861d0c61891a9035606dc9858b9e8167301c6298011106a2ba45ea8645016631e494e884119aa257c48f8c7b057a2aac55689f512b639fc183825f02da16842ce85950c5a245445f425f98a62f5400284ab095a0104316863506c20d7432a8919122a326431c80cf03ee0edc59d903d177246a401d825e860f2f540088c070c8a02cc63c929d12be0af45578ef11552283c4208c7b123e3354629800d000a15cc883813b030606ac8318c6b207a1d840e581c1183a437c5cf8639153e563c0af93b103fe2c5a15ecc0712723fbcb5695d317dd05b60b1800d0a9e28fc51d8a1500a6291421f8af715522ab455789fb1cfe3bc40b683d5057a0f3a0b6c13b02821a340c1899d035621f41839063153502ce4978c0718a600445748bd5001a00142a6854b0a9202cc28d8de51c5a387c0b1971f183a5ab42108c6b1932360c1f9831320ce2aac55489af173e281c4fd875901b62fbc0a08b4d072e3a0411289ba816700342a4854b0a9a20344978c0718a6004441a8ae917aa31ecc8189611cf22aac55489fb141e29fc12b8817167a0a5414b868d0cca04040b689af1366036c4c989cd016626e20b6c6b902da31ac1ef869b930a36c2332cc5315d22e7c31c80d71d7d19164978c53106a2ba45ea800d000a03140638b9f0c7233546f28c7918f6640c2a6854b12c239e475f8aa914fe205c14a829701ad174600280c52ef618841b095e520060b6400a821281b726bc5a483d5052a0a5c4dd80db1325172e63f8963001a31e42a4854b15d231ecc818e790b9a2aa45568aaf13f629fc73f8ef104ae2bb491a8dfb10221a340b44421980e30744b291251552283c4fd96ad15d200341ef83cd0d1a2cf2189c963001a15242a58c0715d23074b5683a3036e360c5548aaf156227ec77889a512361d043a1847d08fe1a341f98843117a0f544ff8a47052a0c4c3f685d080232f540068689000a249449592f912be104460e8011084254348c58b9f186219a41d185cb166e399c01445cb97aa164e70f8028884300145de904327fa31fa008cbd5000a24ac2088c1d082e24944af92f91336301c00685470022109c53796ad066e31fc4bb8e67120a31ac63d80a718a6108464c8159098229a42c98c311bf606dc5cf8af31eaa0eac97b459389a616442df8743036e2e7c062852b8cf6188a260c95b15ba246c0678477993651b458b442198a631ac213856f07e22f542a380052c2a2cd4210977b09a62e7c3108591036e0d542df87432096293c534442197aa2cd46298c7b18d610b42158427001a001461889d12cc6173426284211422296c5348a91221247d43a1868d08ee0f4c72e88c5057e1684c5a4421946632dc48d8c77072251d497740a7aa1a2e7c78383a3231600a64e8891a80230034344801117aa00144958411183a10641f8892512be4be44cd8c0715d2151c0538c7f224a0f7c5558aa90d1a3abc4fd8a0f079a0a4459e8c79106220bc3bb808511f223ec3be886b00e2305401486212a5e134c4c791c51ce9029e006868900222f54002892b082230741f8892512be4be44cd89771cce31ac63d80a711ea23f40af85f1193205641fc8af3153e0ea4119827087f32c5c48d415991fa0e8c1d08b9f15e62ee2053cbd50a8e001405384cd09a6010461889d10cc64c145cf80c512360e441d0839706be2ee45f781ff2799029e5ea80050c3218842c88655018a16fc5cf81b70746)))) (q (q (ReplayFast.packedGroup 6 0x31ec4b68313173e0fcc63f83f907ee2fba1fcc96d01b248841ce8ebf12b6246c45d8a6924690fce635896d12f234bc16a8e9d07220ecc1fc43138036001400886d102da326400686892086314c6358bd50db246d47a785472aba0314ac283b5180e23ec578939306c630c4493981512f2172a0b6c00500221b4463586d917aa0c4c63d816d07e60314a9494052ba630c44e88bb917de0e6c1e243f398d631ec4b68bd5000a2e7c78383f307ef0cdc03a8bb9162e395a1f9cb9f18f62fbc1ce891b13a2326c58b8eef1a9201d418ac1a51c5105b61898c7b000a17c400886d11e9e2f5436c91b50db61ad40068689183a08a43738b37120605b418a83df018a4ed43378efb0c9a12c4500804123810f7e60e8bb918f631ac92b8b9e862b31ac4b6800517aa50145cf8f07270908a660e8c7b18d61a24002831506ea31fc1ef8229173d05b60b68b1687bf00142f88bd5018a4ed4a028bb9162e0e841e28c3119562bc426480771cd635c41b0815d03d230ea1e2c96d29690dd66358c7b12da2f54002892f1cf2263c55a8c78862b31ac4b680050be22f545548aaf141e3bc43498e8f014e04ec61880c5276a2bc42648361040630ea189c00500221b446358bd50db246d47a786b5001a1a242a388b929ea31fc59b89630036307401c8c79060e301c8928aab155e281c77880a70cde0c4ca02833715ea2ee47c08c30862700140628c072ad60c4c71095e506c260a4165831518ed029e0538c6a862700142f8846d071a482c7a380f512161e1c326865311fe19b4971430798d6258c5ea8339060e3c647cf4039983a31ac4b182b717aa0034002854b0a9200e419c83072d8a0bac50b843724e6283cc5a8b9f1e0e299c0d9430798d62f540028aa9155e283c77886930276651c06280a7973e3c1c75d4039801a152460e8ae9180e108489283f5155226bc0298a0f14fe2a243498b3d107a05044428816803738b40024011801a1a240028011003600e47168bd526121044002950d060e029c8f98f06860f47cc59b40a797aa10448f980a68587395c5dc40a797aa4c2463f8c7b12c2104441a800518d6029c5f795d3191a031c16c8cd500c231e4c81918b1cf230c4086caad1cfe2bb2053cbd5261231fc63d8961000a54345cf839d15820dd201ccbd5000a006ca868b9f0022307408680a7236a00e4a0d8c6b18f60014114d257177236740b6c7d913a2326ca7c84ff11564da201ccc1d021a31ec4b7803917de05b45ea8005003654345cf83a30be2004441a8ae9001a31fc21989f71d6a2aac5548aaf1562281c53f8ef1134a0dac22280d1045219ac86f8cd518f2640c2a6854b102e0b940ef8b70845325bc5cf83a318d63c1c0db989f1235043601c8bef02da2f54002801b2a1a2e7c60e83a300222ba40068de510823f7ca7a816318f231ac783971f18fe15240db831308660f147e5847d08fe0b0c1fb403982da30745ea8005003654345cf85f10c4a004401c8c7f021a37944208fdf018e31e46358f071e4a1884189866d169e3c7a086cc1d0072242c5ea8337000a17c4a8680a711fe57fc086898f238a19ac30c8ec10c922d3c9a28fcc821b2f5460e80a7236a31ec01c8c7f12ca242c19b80050be220d447f95ff131e471433594cd21be12dc66a806100e231e416c877b2e1e326c241403992162f5419b80050be254346b894f518f6029c08695ff0e2647bc392894918d65154a5d97191772011c4029513186219b48c3861d007201c4323827e821b2f54002950d173e0e8c63d896f014e46d4a0d8c6b1e0e0432053cc7b12de00142f88bd50b1a2f8c053416d983a2f54002801b2a1a004400686890dce08a419b890b060e35c40b6851b236a31ec4b783de82db2f54002950d173e0e8ca0d892918d63c1c4af8975021b06dc086866d02d904365ea80052a1a2e7c2f8861d0c92193405680c709c6033c87d8cd5021a31dc64d92db1e2e2762183c90b0dce00142f88625166e17fc8e286191d8219249a284b10eca148c8014229983a006c008830717aa00343448929045225d470f8b36845324a44af8bef001a1a3c2cf86e717aa001400d950d173e0e8c2f8801115d21a2463d83df07e644dc3368eef099218747bb8c77193601c405680c7279633540308c791ba6153448d8f07283631fc4a087010d322aac11480d113710fce5ea80052a1a2e7c1d1816c87bf2f54002950d173e0e8c8c5816c860f2f54002950d173e30741d1851b236a31ec8c5896f02db30c44e889c2803700445ea800d0d120014629801b0dce2ef48218c7f14ae387c984941b12ee3f548da8419156a195433c86770b121da48e5890512022bba00dcc5300222f540068689000a006c19c84071252257c0b689851c5a4c24ac28c9918f631fc5cf830717de0e7406c8ebf2d860dd663b891b01962c5a183c40725a6574ca528447191a335493b8471259505b600d8bd5080e24a44af833918a6004441a800d0d12151c0028c1d060e31ec1ba8c7f283631ac64c816d07be2e7c0218bef120a2d8c6f0845d011a0e241c783a91f160bdc0af8f9d19da091a021c1b7072e0364910865b14aa17344ee8a0d022210c41b693b11352094c02143df880e24a419c8005018a57942e891e502be3d649659229128e483c68f8f5a86eb0c1c60e8bd5080e24a44af8339000a24bc4c78375018a) (ReplayFast.packedGroup 6 0x10bc55489fb141e0f3c1e6868d05222cf45ec87711db90af61f88bc917be2b1c00286b50db224849ee9065178e044c5ec842f155227ec5078b3d079909c600281b700862f6c7348e671e9e0b5c8498bd726e22f2c112c7fb219106de00289791a9a249c36c8d64808725b431684e3000a010c87081b501b71f9c5e54043979225b445c862d09c600145eb8caf26e255f49d88225179500e62a3800500220034374801b12b618b42718b5f0c5e033c256859d1d5e281c6c9885b108e21440b18bdb12da09c41f88d6508162f245e380db007206dc02140db978e2f245ed8bd9158e00345ef90c1022610bc55489fb141e29fc06d83cc84e300444288bdb12da211c5ec80051b261b6c0b1885d10b620d45638547001a1ba400d895b0c5a138c5af84ad0b3a18bc757873504e22f7c86091e315522ab44fd8a0f14fe39fc40b8aed05222f2c26b80db178e4f641a383e7131e0fb422387d5178a188c06c867b171d036e2a48257167a1a3406d427197b6001436d8625125225e45e481b7195e567cabe93b1044b135c3ff8a5f171d06de36d876f120206d43ec92ab0fce1f4c5d38bcb046a477402a41b5aafa246c5ad8c9e80872b1c5eb8caf16aa1ea448d8bc504320e4448280bf071500e643590ab0ede24043e687d90fe655f200dc00d0dd200440028aab00724a6c021801b1b26211c42886db082a2f645ed896d1cf24c045ef401b8a8e004400686e91556001401c929b008629a4508801b07e210046b28bc709b21b642c88d4d0b7e2f7c4b19235126a1a3443583d30522204c4178bd8803700440068aab000a00e494d804314d2006c5ed81b512da2f2c8708bd723fa47345ef41b58dd22f6c4b68d350d6a35348788bdf218224d2021c0051a42104402b892a807300442a38005008600e40b6d1b509b2216c06e40398086003401c86b90ae61ad44b8847315561ba40088547000a05b40da8e6702262f7c9ee89351c9a21ac1128b26836b00e435a8573001a1ae4021816d0dd200442a3800517b606d45e590e1195e097c855800521c22f5c26b83f10d6a25c42398a691d92138c13880550ffe432452f8e63171e624c0db8f9484e325c42398a9114422e9c819873a84bf135c3b8905d16dd06d6555800d0dd200442a381b50b421bd42a58e9317be2f646b08bd6836b29a46fd81b10fce2b1c5488547036a25cc435880f17b208963b8882a82db2b1c4b8847315562a4400686e90c4a004441a8d93108e21440be840b17b22f6c089854b02da06d45e54043801a00e435c85730d6a25c45558a9114d21ba43128011000a43c449588351b26214402b8ac717b22f6c2a591e317be06d45e5816d01862e3c0db80430e8506d65488a690fce37ec12f8e5c82275dbc5ef4043a1e225c45558a91144228443748625000a20d46c9885100ae2b1c5ec8bdb0b9a478c5e58bdf02da05c40618b8f0746010c5e28de1178e044c3d183d508fd05b600284d708e6188402a862311ea23f40af8ba70cf62ebc1e1872717ae090413840579b2600146f580c700ad00e64b88a6914b6003437480110a8e001434987410e7e04ec0d581b70b7e15c42ca8039171e348405391b51256364c0638182814f136442d8590807325c453486e90e7e16fc3a081b50356296c349813b307611cc5558a8100722b1c05383f102da089441a8d93108e214448f840b17b22f1cbb78b3d168e2f7c40b842710d63ebc8554225800a3d3c2398aab14d208945ef976f27ba1364c494225800a3d3c2398e6717b6471c5e584d70cf6624c311817d083505b61f88ac7056e0b6c20482cd13622f1c5a2842b168e2f643b88830814f29a44b88741035600e4563873f0b7e06d4c1d8aab000a029c15b885d13622d141758bdf1cd22f6c8e38bcb09ae438433d8bf317ae32bc0af887926ca3b242718b5e814f3d3c0278d9300c213642c8404f8186060a01cc0051a4237ac9ba80c509b22eec8da820f2c1d00460068689000a2f5400886b50db21b448da8c6b02da314c8218c99062630744b880a7007231ec0278a690449013e01c8c7b014e001400886d118d60c4c60e897102da326400686892086314c5ea86d9236a1ad40278a0f14ce08968e39063186206ac578930b24e62c5c422891a809f013c0b68c53000a00443688c99001a1a24821895b0c5e033c31684ad0b3a281c01c8bd5014e03140808c6b062630744b88f4f056e1b648da86db0d6a151c349813b012a651c6039109044a15242a78c7915e233546b095e524e62ff2112c18d15d22d34c5a89af139e03841cb82251e75013e0b68c53001a1a2400280110da2410c64c895b0c5a12b4503803918f6029c6358313183a25c47a782b717aa1b648da86b515d231fc4c78375156a2aa45578c79141e3bc42a48693238e418c04a8c31035606d4578930b135e49cc5dc899327a22fba01ccbd5000a029c06280110da231ac1898c1d12e205b464c800d0d12410c6298f4f056e1b648da86b515d222e4a7a8c7f007231e41838c07057a0ff45558aa90ae216544ad8a0f0c5a4424256804e814f001400886d118d60c4c60e897102da326400686892086314c5ea86d9236a1ad45cf80a707461d245348a6714ca2fbc5078d51066e0fcca7a8c7f142e360c60343f3898231ea189c00500221b440b68c99001a314c6358f4f17aa1b648da86b50036)) (q (ReplayFast.packedGroup 6 0x39f455485bf106a27ec053816d125504960c480dc8087004409280050a8e010a0c4c07f00090496092801b000a2f2c5e986d103122e3c0da8227125a23544af898517b64e1c5e442278022001400d8bd3036a506c5ef8189171e2f2c092885117b61f9c1138ad92535089e4b09384836b06245c78bcb024a00440da8d9310a210545ed8bc90fce25bc9c241b5800a006c5e993fd171e004456c924717922f6ca40938682db001400d8bd327fa2f7c00693dd05d62f1c347816c8313001400d8bd30da22f2c0928011001a19e49b581b511f223d40af85f127d62b64113826f27fa491c5ed87e729020034002801b17a64ff45ef86fb17921b44008854705d613642c88f490f3a1e5c2df8b770402062454b8311174d09be6c9885b10a2247c0e59164844f2b6400286790da22f2c87889291256506c8b990c112be364c5ef8bdb1d7e030c0e58e37019e188c0988bd7026652e427a878f04de41520dac01b17a6001433c86d100222de430c878f1256001400d8bd30da2004433c861916f21e3c26c90b10a6e2f7c11380c300c21e149b58125001a151c6b293dd059a0bac34788310369089e002895f12ca24b46b2929a836b3f940028b79216214dc0c48bdf0da219e430c84d90f1e1f649b38aab15523abc4fd891b02da24b44c2957d247e1fcc46a959e82db0fc46b29243079d049600d8011000a19544888919021a2f2c5e9865d0cd21b449f58bcf171e17dc30c861d16f202e426c80c30a6e1e143c7879300c22f7c09288f71256242c483924715b20b345e28cd3218644040fa41258022001432a810d179619749f5801b17a61b4430c8669171e2de43c28bcf1232244447f800500362f4c00886d10c3a14dc5ef861916f21e3c26c85f7001a0d1c05f892b15b23f945e283f105d6334c34790d31afd043632a80051a4237ac30c861d09b2031c8da93e8803700442a380050e6a006c32c86630206328c5ce8bcb1a425432081c00527d6195426b90c50c3e3d3c6908bf32f3e2f3c0c680b8803700440068547000a006c9f58103179e049408684d70cda44e4a75861f1e9e24745eb8bf304be2f640c680b9013a5bac0b68bdb13061fec31f939b0e4e0f0c961416d800a02e4b75809d12be1f6c0b6929b12f22f7c3768a75123608641c883d912160e2a0c6c4f716bd0436092801b0a8e00340088103179e00145e5818d021a1bb45ef81b712ea2f6c3f3895f123606d4abe410d8a8e0034008801b02062f2c0c6812512be2f3c0868bd90ee220ac435822717b6260c15e888d04e309f45eb42279796257c56380050fce05a449a8bdf036e089c1e241698b9a1f9c5568aaf1cfe3bc445f82c51d1e171c41d86b900a62a22086c547001a004400d810317960634092895f179e2b1c39a880d0a9615241388bdf060e260c5ed810d1cf220e44088aa9155e27ec7788e8f1bf61ad4346956702d22f1a183cbcb12be00444c782bd04fa2f5c1838acb174d0c1e00880051c9a424c3b787fd0f2e082c2688f4f05d624aa15ecbc9000a0e441d18c9f2066346c5c780ed1d961ff4337907b2a7216dc57d42718a8e004400d810317960634092895f179e00140db897517b635dc113d033036b2f241c883a3193e346c5c780ed1d9610d483d418d824a257c00d8547001a00440818bcf000a20d46c9884710a224740b18bd917b6152c2a487e7031a04344bc8bc912360e441d18c9f171e3b2c6ee93070b6e41ea0c6c7e7158e1b9c34586ed0dde2f7c4bc8bc9061a180ca809769171d049600d85470022040c5e78005024a364c42886db22722f2c5ed87e712da001436d8bcf125205f420a8f25179219bc9c28b8e821b2f6c4b68bd917be43040868e78824b0494493418997be43043f79334824b006c2a3801102062f3c00293eb0e6a049426c8d65179225c449280052366004426c8d6509a2135c1f88f4f0c220b5c169818915721f64b7d890b017e23fa0c4c7750ede1e14a9c982d140203cc024925b077a2baa092c005024a35945e48971124a3d3c16b8bf30f3e1e743ec877302da187c9da866d171e4c145e5416d817236745c741659cc61e72092cd8d0009040e0028043808605b402bc0050073348401c4043800a348402b401b8e6a00442a380050c4a006c690804300af04940028d21123e015a021c0051bd6348470b90272cc500e602b892c8037151c0028011001a1ba400d895b0c5a12b42ce862f1d5e2b1c01c827117be258c0da8bdb008611cc0b2818d0ede438415e8bcb0ae61ae43f3891b020621ac41590c0820717343f38963126a2ab45578e7f1de20b146fd818902062d920c6cac7019e00145eb8caf2186246c3d4839104322ce45e283851256121c18b4165836a2f6c008800d0dd2006c4ad803904e22f7c4b18ac70a8e001431684e316be12b42ce862f1d5e1ad47a782b7057a2f5c657937123fa2f2c5548aaf09ae283c7788bf30d261d0439f8091031a05942b88226857b1ba4002876f21c22f2c69a8a651aa239e449a8bd910d620aa0dac0051c5a004400686e90036256c01c827117be258c2a380050c5a138c5af82bd12563d3c0da8bd726e22f2c3fd863f174e4aacabe41b5800a424c0da820b21d22e9a15ecbdf12c6003437480110a8e001415e82eb09b2164472685e116da2f5a175c3f117922f7c5638011001a1a249ee8bc70226) (q (ReplayFast.packedGroup 6 0x61c23e409380222f0400d8c3918fa2f742a38005191e024c435819104a613642688041031a195432e866927d62e8c96b9317018a3d541da93731f8e0d845fb8c2505b6303c1f882cd062220bc87a8813191506360088bdd000a006c61c8bc10322049463e8bdd031a0012129c011003630e45e0819118fa2f74002816d1596591c1c881bf818a3c6a0dac00527d6175430f419198fa2f740da8004812700445e0801b187231f45ee8005012606440dac20f040e4dcc0af93f524e1064641a801b002231f4002819109b200445ee8c7d000a006c41a819109a201040da94232b0a362a0dac011191e2f046128311074231f4002801b106a30e45ee8547036a1e644048acb04f203147aa8fc706c22fdc60783f121ea2c1c4088a1d191635446b08dd9192506d60088c8f06220e8400d8c3918fa2f7400287711d2a322c7e383611022303c1f890f517ee3d5490641918f3a44d43cf418d9e360e4456540938022006c63e8bdd000a024c107820726e6057c9fa8d8a8127004400280930caa658a049c011003630e40498bdd000a06345fb8f55174619a4b23418f818e58020c6cbc107362f7463e800509a2010426c8c8f1596270c32e8ba327d6316c062836127ee3f1c1f88c2532be3a9c6074125818a362a049c00500222f7400d8c3902da024c0928bf682db19743348c5b2a062e8a092c01117820e6c00d8acb1871024e5e08c3917ba00147aa949b1745006e0088c7d17ba00342a3800509ae006c09280930cee058c3ec87910fe21ffc0df82731746322c2a58549036a31f45ee80050cee058c3ff8bc10f22135c0df8ba3074a1fec3f8827330ee322c9628c85191e1e0c3ec8735106a144c9f58c5b0c3e46140c6805f059e010403892b50c0208646408a7314f63abc53f8a0d1522205ccaf88c1117e0b7c1d385cf17ee2914679836d032226ea049c1250036004463e800509ae2f74639809302c61f643c887ff21da031457a8361254a188a0b1c00509ae029c30f8e9526b5024e0088125003631f400284d717ba003434486550cda19ec70a809302c6189c5e096470fb21fa40538c8f0c42031c43041639746316c63e8bdd000a2fdc58f839d01b229544ee8a0d06da246c3ec80a70c4202b474a810f0f36094c058c20d1781029e00288f902be081c3cd4093801a1a2400880050cda385462d867b0caa31cc092801b18fa2f742a386b50b1e184c30292a50dc6058c0ba80a722ce4b4480e8092814f2e8c6398c7d17ba001461288230e92418c5fb8a69066e256c1b0952515ba081c27180cf014d024e0088ba318b631f45ee800d22ce2f049688bf7163e03645268a5512b6283c4ee8a0d14d21a4c1b582e706da1cfc48d818f04a616540878b45012602c2092c01b002231f400284d717ba0034344890f122604940b686210c3e1ad42c792a50cda19dc33d95532b4a5a1c70a86e3107e459c0ba8c8b178236242a6854b181e4b4415ecba318b62be45fb8b1f01b2293452a89fb141e2834349836b06da05040a183c704362d820b6c00509ae2f7447c88fd02be081c3cd83610ff64a94aa986770c4504964af8bdd000a031c74a88612c36597caa98677024a23d447e815f0c1a4e349ff8207202a49446f6800a824b001433b80c710c2470c0628ba31d2a548c9ad910d230a321496287910ffe1b3c95282d52b2a2f048e48bf726f6088c75c8d7b14f6484c62d401b802231f400284d717ba0034344801b024a095c0b6826f818e3a5423a806084af0014113c8f92802057a0b6c12512be001426b8bdd0c42187c33686770cf6554cad296870dc62c04a11817511e623ec3b9877506ba30541d38fff252203f2092c95f000a2f7402190e109ae017c09288f311f21dcc3ba8e95189a188430f86cf0b0e19ecaa995a52d0e011c3fd853f1ff63862092c00509ae2f74580879d2aa6081c33b937302be186200dc011000a31f48708c8517ba010c5e087e309ae006c02f8125040e313462d816d018a2e8c0dac6612c8d05b65ee800518fa010c26b8125040e057c8708c8517821f8c7dd4125800a31f48708c8517ba010c5e087e309ae1e748648e952a3a4b541c88ad68037004463e800509ae2f7400d81250f3a23ec74a8360824b001463e90e1190a2f740218bc10fc6135c107820700c2057c7a08db6814f2d7c60a401b802200145ee8c7d00862f0426b92b92846006c3fd8b01219223e474a93950c41010e10687ff2191006e0088bdd000a31f48708c851fae323ca118c252572303c1f884d70a262be4006854720822fdc0218c8b258a15342a480a700361cd4092816d1442287c5118eaf14fe39fc8a18257175e2d3440883d282db508c612831107424ae41f8906b0902109c0d58823272e031433d83ab1caa04e2092c3110742284c4fd8e7f143e246c706873d0901029e216814121ee41aa00dc00d0022322c2a4854b0a9a4b145ee800518fa32147eb8c8f15f2151c00d8a91151e3abc4fd8a7f2c66337c8a1825709c608645a08b4d16be02441e987750522180200dd2c51916323c1888c85175e006c408842b2a6e088475782ec80871dc4c0a879c8037323c64592c50a96152470689bb22a900460068547000a004400d804309ae04945e986d11aae19dc47c85f527d6465c3118d6715b22e9c5b7853717b643045e4948125560c445ef926d152e) (ReplayFast.packedGroup 6 0x25c04986210dc6393464287a11652311a049c0930009025e62d8bf72d0e5694aa9895f18722f74002805d00b6596c5e0804b012e134402096012e721e545d191e1323a321204bc05b00ba0014310861f02f61a14b9c83b51966010464e812e805700140af8c3900560174b2d8bc1012e188430f93b502ea05ec5d1803d014e2d7c280863d0c6e5fbc7b581a92989029eb2d8bc1000a057c5fb8041182a5804067863b24be18f40fb8dcb1ed6546c58e409780ba001426880412c021e346b8402b800a00ac049c4d909a2508c0308041317100ae4308903000a057c31086e31c9a161c6428b4b0c3638645af865324be5a4c005402180222fdc00196872b4a554c489801b187231f45ee8547000a03140638e951746218412a91e11782321401e991d04464fac62d802b00e22d7c26884e30f3a4d5c0fb80208057240cb3840038022006c61c8c7d17ba0034002802b12be244448980931782025c5fb80a709b213440c3818d015a0314063860f0c2a01c45d1806103b600f40018c5b036a4a14a118190836b240c0da400380222e8c5fb80d90006043a0dac0050d9a402c715419197ba31f41038c932c360ca4430954f05ba424c645829f190a340c607418d830e2f7400284d1008213645fb8bc11872471462d818d2c02508c0fb820f040e1e4c3c6958500c22e8c0e68183007a647406c814b190a372c10c90551202324c37d837a831b061c00291c509a2257c5ee92852cbe06349fa83c1103e51043b789010fde3a5c343418d91ea466c5b595e9216e2254078418797ba0014268804109b22fdc5e08c390c2e18449b98153041e3f1cb008c0f250a3094b2f9093190a42dc35387131de9029e04989131222257c39a801b002231f45ee8547000a029c0c385d518b606d4a8181912c36597c685937b1af5061e006801118fa2f740029373041e425c645854b0a9a2fdc5e0801b1872151c0c380ad018a06345d1400393aa000c4e941878c4a2f7463e800526e6061c107909719161b3c35a8bc10c3e595c7e386790e8e303c1e082bd2c021bec47b8041192638645af4187800a23f4306815304ad029e0088bf701262f0448989110e6a006c63e8bdd0a8e001416f81bf02be095c0538207030e23f442987ef032232147e396010569061e4af8bdd2c36597c0c3876f12024aa49c693ff11522df20dfc0110e6a0b7c5fb801b18722f7400293f50c422e8c056818d807a0364087921d13aa274c10d800399ae00640014187978230e45ee8005190a2024c8e80a727ea2e8a04bc02b1222257c39a8011003630e463e8bdd000a0cdc04b961b2cbe0e9c699899508a6033c10c82f10942129c2069423038e4dcc26c8f9b05be2b24642409780222f7419b802b01262f04488801b18fa151c0028097030e0e9c80f806109b206320c3c0110056257c9428527113a226c0c3409797ba0cdc4af8c39000a017c02d820f10aa3d54aca909317464a14642803d012e13140df987304a60c1c47695610c2e18548d04307987216fc2ee8521145e006417590e512b21b9cb6642eb88c63c12129cba3000a21ac468825304e719ac79842539872316c9268adf1bf244120dfc855066e001474a87850a4e04acab08fbf030f4944bdb4097800a064412b86210c3e1d1c293889b2f6d024e4af801118fa2f740028093066e0ea48a787fd2c36597c70884ae812700445ee8c7d041a244439a801b187200342a3800517ee024c9b98097008209745d181bf030e136403093c9018e30941b091c51f8e0fc462d8c0f04a661342148a050d1e434a0dfcc7d17ba0014647965f00ea0ecc26c919d1d460b7c6458c8501b23f3c75e8d18812f2f7463e820d0e6a30e400285f50ee62d7c2688fe30bee1e742718ea3030e0b7c5d1866b04e63d5c75e966a81272f74106895f000a017c049877316be13443ce818705aa586cb2f892f00ea0ecc47b84231c3249d49c6409380b6017c5ee820d12be001402093c904ba597c02487fd10c20c9c8498c5505123474474402b8022006c61c8c7d17ba001404981bf09b213449e48041184a09749828ba280071894008801b18722e8c3348af9001a2fdc58f80d90d1e0b9c2728097000600aa129c20d1e2a3f1c5fb97e3181d06fe0088bdd18fa024c1068735003630e40028ea3190a06fc3ce8e952a3a06d41c88f98837f00442a38bdd18fa024c0c38c8f1d463214002801b187205b41068735001a1a241398c8b04a60b7c7e78a791392246c1c881bf1872321468c80cf09da18945ee8005174635a47ab93b117ee34cc94d42df800a4fac2ea861884a72f7463e800502da08342c792a5282e2fdc12980c52ec1094e63e8bdd22ce0cf20c3c20d000a1ff40c8879f014e1ebc95286208127004400d8c3918fa2f742a380050126061c0b6819104a621549b999630c45094e0028bdd02da31f412b99630c3d063642986cf0319064600280c71d2a21843ce820f26e601840c6c5e30b21061e008801b17ba00140928093030e00445ee8c7d000a1344020801b1872591c63e8bdd000a06341078207275106365e08bdd000a3d549e28aca830f00445ee8c7d000a134402084d917821cd400d8c390caa246432e866927d62e8c96b9317018a4ef41d583b526e62fdc612820f21263f1c1b08c85181e0fc4c5386a708522b845028a070b3a0c244fd8a21079e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5054a05434d967e325c651865527d62ccc062861f09ae314a128c045076e0d3476941b189fa176c2a1403f8b9a195c276874304a2147c0d8803f135a26fa1cac4b90729120ec5e87970a8a120c713886489071e5c2a285411092448a1f9c7750ede0fca204cae323750e56280905a86df0ce48f6422d80f601dc395421182fe10641ae40f7937e27bc11640ab8ede211c07b91510da202ac8788deb1b524be207bd065108e03dc69092f921e2393467840f7842241944af884721c202ac07b8bdf17a22f4c48486ed090623f40af80170f6a3d2c2f790f08423211c870876f0d8e16647de853301560dbcacb85ed09b23eb2055c211108e1dbc36890f10156017c02d840905ae0b34bf4856709a23b72055c4c10da243c4832895f108e438405587d9072a159c2568bcb179e1974abe43958fb21b44832895f0f262f2c1ca957c8157211c3b790b3247a2b8c2f9882d1f7a02ac45144c18da243c442390e120ca1dbc3f990b30f2e080426c84d102be4f749ac82b516f222bc23286550ea24d3c5d8421197ba211c87090650ede263c3f79111111a4f5441581e515c60b2c873815f1e9e50c41088ab281ef2f7442390e117961dbc1b7903d17b62f4c3f386632a2e1fcc8598797041613647a78d6521e1037e8608bdf17b2135c8708ca101ee4e945e880df1b9903de001876f09ae43843f89071106a03dc40a8bcf15062ab4936436f8ede359c1b744af8ede35d43cc44ad8ee200142f891c50cd605f430c85f7230a13641668edc84231dbc002892b27ba102420584d91c9a18643cb879d0c42559c3f982110cf24cda241ce25108e1dbc0018005121264e4a7684d10f2e1e743f9821115c6016c16b882d203621ac35a8b0886f31d743af837889034ccc26c807488f74cdc3104479a1723bbc6a487f5112e3f0a23bcfdf11a90dbe42889831c9a1fbc6b28a9906dd11d6276905080af104402b41638ff6058a149c29505262d72238c341164911a605f80f32585077626b85410a8a16ac96f91b726b5007e0ee801e809b49ec0264463a3d61cba220c979000a06de0db8d930db6380a21fc0bf071d10de6b28928886b354c654442d8ffe1b6c21644318ffe44e4444842d9b2618fa215c0c51e9e24841ba442982be1882211c8751cf91086545815e883b1c9475b4021844600821fcc5f122650fde2f8973c87e71dccbb29090811301ec44d808887ab23f44bc84531b7626843208aa687a7374436c861c879b0cec3bd88fe878f07fcadb437b866e49ca1bac3b72a0d0dae22e993b1bc10cf6038861c86271ddc1894317818a4c5ca20815e86272284419430d80f601dcc8d4307923a5cc466a42f19ebe316216fc07b11fe4c74c6e42bd8d8e309a15ac01729d909aeb5092e884a7188c30f8f4f17e6057a0fbc0c5076e19ec022977b276604d20dfc77917e906e647e8af2836b29dc5f740179212057c2f88241002d064633d8162831b03141db820d1e35061e47a801102bd02c6276846881231364135402b8c9a51448bb4021a5e23acc6dc401b85aa4a5a008c2352491003602d821705a23492001c005001a00445ee8c7d003630e400187d9121e245c48a87ed0fce1f845e08c8f190a083404b8e4d2126215441f8ea317ee21840198c8b09a2031c612854d0a961524020932b1f8e0d845d18049181e0fc4214802108f611f418288230512119410c823518b64a0c048984d140a1a3c4fd8ad280432fdc6128c0f08522be45108a1f140e27ec94183cd079e0a4c0ef8b4c800700440018c7301622e8c0158bf7003630e43318021127502c6008802b17ee31f45ee8005018a061c1c8839b01623c6a0c3c0030022006c0108c39296a31ca098cbdd000a031463e85f1276a19bca8684d909a24a843718041076e592c0bd804b040e2804098402b8042004400d8c39000631cc3318c7d17ba00342a38005005630940c380c51e2a22920c5c9090f9d061e6128c730cc61bda092c5f1018a0eac33792a0814f30e463986630d12316c70a96cd2a4a225427180f0812f1ff4045c3a9229d00ae5ee8337187231cc3318c7d0d12001423983a7203e024c26c808b1e2a4b44a2083fb02be303c31086b5012e39340158c931d9a43b461c8c851be60014080950318b65b347588b8d134e2934445818b141e44240dc409797ba31f419b8005074e407c049808b09b251040af86210b1e1ad496883fb181e3c545e08365187231cc3318689191e356c04b8c931d9a0f1474783a514d2299c5358a651746256c5078e7f1aa2540c349904f0dea110462d81430c622b7204bc337074e407c69989950ece2e8ca8197651c2a1dcc5af841d0f8245aa049cdb52b29022e0028c7d17ba3a54062833718e6024c0458905132a362c1198e488117001463e8bdd1d2a031419b8689012e201c6b485f10115025e5ee81250009024e5ee8005018a31f474a8337074e407c430825521d90086001801118fa2f74002895f2aa65694b438021066e0e9c4ca901f10c200ac0628e9515462b3c8b587ef048e081c04b95a880570cdc00283a7203e21844ca8f1525a25104049942302be188472685871696091a010c00300225a1caa98913003630e4639866318fa2f7400686890a8e0014010802b0eea081c19d960100ba025e02f901880572fdcb4395a52aa6257c61c8bdd000a057c0158c5b1c2a) (ReplayFast.packedGroup 6 0xf54459448389ae32843f8876f04a6188c9b984828c13008c26b87f10bda19ec05dc25317b9008e47a919709ae32843f88e090bda45849a0846b11fa1dbc6f486090c36008c05d80c32b46470c17598fa817723f43f8876f1bd2465c47a84d7194238242f691612682182430d80230c1e1834235815f008e4cdc2a2817d01762f748f983c28c37135c43088cd01863e8a011c609232e135c3f885ed0ede37a430d853310b6011c8ea8ad90045186e3f885ed17b9183e3f8876f121246e426b8ca10fe2382411d824122c2057c712460387023bb22ffc7f112121dbc27f85fd01ea03cc2659919098517b626b815f040e38222a4c3b30a91174e418882d2cfa16d476b45d18eea2c2a2e7c05d0cd6336a19ec15f0679172e3b79079031a2e422e3cdeb1776185474a879c83e34fc492840a39ae2240c4ae882d07c217c4416882b2fb207c45a984d10146194a2d0c0410731167e48086968b3b17dc30e86190172030c26c877507c5166648088950d2e53ec122822d28f108ae33d822a8b2b13649ba4573920a23c46dd4571ad6a5f3222fc46108be002c44d88410ae634242d98571105d15ce42088f3105a15c61eb89268adf240c6748f37001647bc9534567912a1fbc837449b89362e4a2a7cbb717da2f4c4438c6a8a9b115c066454b874a42622a4cf69041a3d9c8d28fc927421e6c2c680412cb6132c26892bf09620124960982705160a3c2908fd904320cacc3b886b113e586c5fb8ba3181e324c21e839d1b91151e28c951c8a8323dc9c6420b8ff6135c33b85e509aa151410580468a67364c061825289ab1fec26b86770bca4dcc5508fa2893b030428c8d24892f1c8c1ed85fc89270e9c2f185dd241247ea231cdf70c3a187c2c586e302ea33f21e9d8df0ba50ee63bd87790e62272a1cac00b0e223c9a1a8c17f0ed9092e45b828e849309241258dbd05fe408a1a5d4bb23dd0cee5468ea309aa508a183d0e30b0a445a17ad2bf1cc90bc61e6807085a3479c82b42bd8b9e014c524428d969e23fa05ec0bd191d093678a92c280df0bdc03741d383c6091a0e1ca410d0e0a04341416b80ee1184c3241698ee612cc3cb41338676396a094c2f118e1048e0b991de8237000c542404f9c5a41149be8a5302461044094811b123a211c66a884d109e031cae98133162a561429883b5280a072402793c911fa54fc310812f096609dc6229641033e0af40b04133818e200c024813322de2d3c26e84b1096600542fa8cbb0c3a0ecc03a86852d5e05a424e828d0c8609320b4c18319de2a7480496270ca504ce5ce80c712be0d8c1c8837c8237048c208904512be046c9be892b05423d3c09982cb053a2a1c1268135173a012494f9582826b0ed45cc41338246104449584211a423d3c35a935f208a257c529937d1c5a04cc47d8041105a20c4435967d096616d400595b32e5e0bd41a8834b0c3e127c32a81ab249619bc8168135126a31fa09acaaf1de21d046354133824610444958f4f0db6294c150904512be046c9be8e2d2b0a2e7409981351c8e36ba09ac0710efa20b4418967d0b6a074c005972f05ea0d5c24f4133882224ac1508a53208a38b42468daf00e21df441688312b665e4a094c41114a64df48228e2d067204a409995671e9e0a8c7cf8afd091a1bac6d74133867241144238cd5109a407c0638075091a47947ac92ca825317cc363901b029e46c49df8b74824704a4822895f26fa38b4406813302462f6a099ce2d1972147c5ea412994a62f7a091cac717a62f2c5e890c30cc61bb40b48934823738b43ec851f13a104562f8904514a64df433783070236048c0948f4f0db21b1c4908133022a070a099c5f105465a5c7fb8edd26aa157c2318ecf2d3a23dc7c7411ba08a17c4337830714a64df408d956708023d3c36c86c705420a8c09a8347017228041f38493091a04ca09ac66f0be2132427b877d026a4ed4bd0846302d614f208dc66f0235070e5298bd50156202428f4129a08a17c4183892b0c32359426c8bd4822b0ee42f88123208a045449586190c3a125c6b284cd09b215fc05c8831302a07ac0f8828711fe241c4014115877217c4091853314a64df482286db1e9e1b641508921064a04a430b80b9026a070c005872f2b665c14bf69355022a19420e1c0eb1e0211440d399310ca2241c1ca41358a023dba094c325077217c49da81c302ba04a426884b1096632f441898153262241c401979d050d04a65008edd182a0a7447b800b1baa1932091c7710efa1dfc05c83d326c9046e299937d02460ee4022811b19aa0b4415081290efa02e4500813485a3406c8c58d6482531b6415097a102524ed409a84c9140104a605c84f724c9048e52985f1208a4df45ea91390ee2211c12f84d729d61b6c7a782a112421e74851825326ca0e541688ae30abe14f49c78129024622d4ad9849e8237030c08d45338d8e3bf4c97901b0ab63592290c411019624aa28fca5326fa1dc442390b30f2e13642688d6516f63b7487882cb1e9d146e36d8de489eb1b647a786c727ba4f2c6e9422b89ae2c0447c822a85431b647a786c705424d821a6c34d1665139e47c861c82370ee408d44c187625d941c5434d992e2cfc062865519460d3432c84e70982188a273cb3f192e031432a84e70c3e1084b2144e7869a19646518c970983135c63544ad92be)) (q (ReplayFast.packedGroup 6 0x25b42ffc699187e3b2c5cd417b82f60c7e63181970fb631920bdc7d90c762fac4858e710476120c12185fd176a31943f68c2d18c205ec2ff831f1af918ee5f58337121618ec366868b295a31943ec9209032e141c762419798c61f8c0cb8c608d9b2fac4ca8c690062317c4b1933b0d322e6a31dc99518d200c462f896326762e6c45c863b0d3300c462f86671236319c1d28bd10d322a1a345c3a7066e0e1a332c5fd0556489a27ac6db09e9192e66a891f27c517b60b98d9a8ae749ac5da41e7834205aa086cc670ae6079c0864573920219941a5803107221a2c5da823b0ae630641d1864b17a22e6c1758951066e16dc2f68e73098115ce22989791ab206942b9468b80620e841d28c1917a22e6c22989790ae60cdc78446658cca08ec5da86cd07421a2a366cc671de604360868c648ccb19946328ef318cd1996332868b98323b84633466592022f4419b810d07220e841d1864b281a0e2c5878bb5173603b445485ed098207fc1e68f551a9d04360868bd08bdb24043bc94d90a061f5a086c03118be25b42f6810c88f7544432442518bca19c4793403197a230fc128803118d211ec60c866512de319ca7a8c648ccb30fc12886650d163194086cc2d0fce246c630810d18cd10a695c84d90f3a081c1ac842884a311ec1288c188063318423d8c1912ca19940188c2d0fce246c633810d17a11a9e3b796990fe6005a018cc65187e31843538beb00622ed404b8bd0806331843538beb08f630644b28665185a30fc3f68bd100621af633c83ab062d1a9e6308bd10cca30b435387e708f630641cb8965187e319c79980308d4f31946338e1f17a11a861b0835d026608340af953c8d3331841068bb48d2706345da45ed8bda30fa347c0b900e20f0a346c15f283e0cf2345ce1f18cd199632d800522e24434630425184a22f4232dcc670cb300146308deb17a1192e1cb83a117d62ed4a3a8bd08c8b4c8405c4643867e1fac091c12307dd18fe0018a7f103511ee23d8bd08c7731943f487e70fb631845da8c2d18c61dbc69f4635a3223b72180c301034e16ec00546318bca1fec473406385520a8c031800b0aaa4d4c768461b8b1245b2307c90517fd183622488688c13261c2ee85e30016508c7b5845506465b62302c7ed0fc630b463185ed80463182241c48318c116663aa81bc89fb24044bf912727fe13f49c64541920225fc2a0912727fe13f6454800a89071fa43f38bb5185a0cee1d9833a88f7319c630898500ad10de7778d49238a1c549bd41978f422ed2069c3a7066e482424f91ad032e01dc46983851212074a042c6cf00be23d406986190afe02121eac0c504ba23f4a21840d06e90efe0af8d9906790d060e78679199a3b54a11972b1622012a128c3a1072e0e8c5da8beb17360cdc12e41f780963aa2071c0e30cf609440fb42d18ffe08342a38fc91d4109ee928899084ef19543318667185a30fc5828b9a83f71ffc3b89192814325dc482823924fe02844ab88ab24a1079e4f58bd082ef0d14bc040df8bfa194a05dc00500471fc43b78de90176008c42384d71d462f72011c7f10ede135c05d8ea3194237a40f393a500aa17440fd81770fe21dbc011935b0cf6135c05d8ea31bd232840f393a500aa43e42e88e0909f22fd497e83bf04f6037c1328f510b6a0fac37298fa82ef05dc05d84d71d4617443f8876f1bd232840f393a500aa09dc01188ff12022424957827b03f747740fd427b81761fc426b8e0909f20efc13287d082ef02ec26b8ea30ba21fc43b78de91942079c9d2805502ee09de1a1994c82ef1fc43b7802309ae02ec7518ca111fe24040bb81fb83f62f720bbc0bb0fe21dbc6f484d71942079c9d280550ba2008ca918e0930ee037c8ee817712520efc4c7827b04ee127a0f3c0bb09ae3a8c3f8848282f744ac04740df82fa4a9402a40bb8fe21dbc26b8e091bd202ec42880df040e2f7207ec1790351037e06f87f10ede37a405d883f10c22144011935b0cf6548c84d84d720e24c9c0638621254a05d41ae839107821664ad291a717ee316c5d180d917ee316c6398c9305a2303a06fc7f10ede135c06f8337068241c206fc9090ede008c47f40bb8fe21dbc011935b0cf6011c26b8ca11c1237a41df80bb1b263d3c31091dd03ce4c7c06f89093271037e3f8876f00464d6c6f480bb1b26135c6508f4f0c42031c423867b2a46575c06f40bb8fe21dbc011935b0cf6011c1df95232136135c6508e091bd210dc993820708f633b484f8849017626240638621254a05ec0ba835d182a13f43e783d512122c641e0913101f913f61bb94fb285612941e043bf8046548c26b87f10ede37a41df8bf50b525c6223dc7f109ae3824103802319421dbc6f493a530ee1884c5f8bf500e110de3f8876f00464d6c33d804709ae32847048de922c241c4571801503ce0f549d2987708f50f563f8876f0046548c26b8de9278e02ec3e884fd243502ee45088ff2e321f1429f402389ae1fc42f680230176182433b86050fe21dbc6f491970bda0f545ee885b086e211c33d80df8c1a037a21bc95f086e502a306c4410e4d18263f885ed09071dbc2358de887ab1fc42f6876f1bd20f54235c85117b90f5647e860f004623d43f8876f232e135c6508e090bda458423585f102be37a43048047090619dc1e19209071e03e403b8bdd108e) (ReplayFast.packedGroup 6 0x13ec93140a9920203c43f783d2811f20fc9c5400998fa117419f8905004e00240779433011e047415281eb23de0e3c97980f907562f72047c45d067e2414090838f011e619417b83ee811f0cfc22e890502420e3c077875312be50cc3738009004e023c12182f7190a0f9c0b9815b0152026c0918b6b0ea21c4c9628c5b1d2630e48968c4a82470cfc48284df178211741c78243190a1f8c03d822d0246142c2b98c4a8247241419f845d07120e44a58408f920a0cfc22e8121071203bc3a994330012002c92885b70b5a023c1f38173092a09ec078886104d1023e077943324a231cc004800b0b5a16dc482833f08ba04841c483910ea63e74134876f0f9a03c404787d90eb2323a090c45d067e009c33380ef2866002422e833f004e01ec32182f705364bcc0918e3f2c26477c02e81750ad2051c9a481210bee312a0a3c64716be312a091c02708ba01ec32182f725e60a6c077875328660cfc4828f4b028e10941d583550c82361c091877301e608b20a3c40517b9048e3a88da3189503be004845d067e03bc091814730ca0bec1f74147804e477c02d81731ea22d8a091c45d067e24141c783891dae0bfc4548147048d03be004845d067e2414013811d03d603bc1c7411d87ce17b41f740ef867e009c22e812325e60024a1f8c85053e0bec005889b0b762eac0b5819d01f20ebc1d58121023a26442d7865b01de366c6f0419d92be323c3ed80ed033a25fc8768c72833b2644752800482d70cfc013845d02464bcc0a3c3a917b9002622e833f120a009c03c8077001206940ce864301d203d4a1997b707ba0fa435281f312be005409192f31e96051cbf2926102d652cc3f9947505121424c6385290f3d05ae647839118b62e8c3308da11781051e46588cf0f31002622e833f120a0e3c004943329d206840f583ee8013241419f845d071e01dc03c816b1efa07bc55381e303d622c41f781a1028e0024692416b920a0cfc22e8389071e01dc03c80150ee6079c0b597b7028e06543af88950f921eec5ad85392cde1e5c7ce83e7254a0b6c24a80612f4e26442c485830eca2d7c0e1475f80f20cfc00a890508ba0e3c03b88b10e8a091a3aec82d00c620aa134c389071e091c9088a0304d223ac4c840b5816a30523acc3c5187109ee4aa827b12b91d4e4828afe8e9325ec3b446a3a1ca1a8c44e800a8e8b00145ee809718f91cf62138f472d4220d463f88c9023631e225bc5f10c3e0d741b084b703d2082450080f307811cee94d80048e470804bb241dd8cf607721a1c23b12120d0c3b791b88e1f302c5e443c9880e0f22386c41100710cd619a88148e0b10b45504703969a1a5237bc02700611bd6ca28c1c862b01047bb84f7062a34e21dcc70d114d0a4e40b8293102906be47d83b881ab06bc06a843b02820db450389c08d4b079435246e580964762366c4e3133d191647d86448b5f16ec2d787648d3f163c52c4699905633042ac8db700c11a4e30c8dbf0b1e16044154667b0ca477c02d81731cc1196e0c08424824707ac0918f8a82ef1dfc0bb465980061a4232bd2b917e119163be882102960fb231dc6570fba416230dce950bfd18163228f248bff18845dd84d90f2a4be2214d023067237bc41f84291056018c76c4189907e1dc44168b011056439ca9640378efe4c4a018c03718322f44018839707420e8c5f58bb51736062419b932d000906265e8820d18c100c6633803118be2f440c486630cce30fc6168b9b0cb65dec6908c608313319c01b8c190062317c4b88bd1123631840c48659000a1f643028bb5041a469474a8bba8bcf3a543c695b88ae719b4896451991f2348426c8a92849b1dd43b788f30a325d941d5824c89070314af2445f8ef61a7a1c0c7731b210c7e4aa8d0f19d509de4478975108239a422f895527ba102c4798d0f201d06de447897512aa256447688f32d6a186c2f3419792f24a3c4808ddb15b500de01b8bd082f725e40db410d92f2538a06ed0e711d5015e3bf877d105216cc2d893ad245100de01b831f0906015c632403798c200dc0868c66806f319c01b8beb08220cdc34c8c3f2b0a2e6a01bc03101ba0d346278c5f18ce00dc601810d02f640bc5618aab12b63a0c48d8b9b187e0e6c349417b888231a2086c03118be25b47a28c64806f319c01880dd069a00dc7b4895f0ae500be481897d005e47bc44e928c805f25f44819291005d037606e805780ae319a06ecc6501ba120c18f40dd8062317c632896d01ba319c20882770219015e4c1805718c1043648d8c3f073a3184690950d173503760188c5f17d6242c31d80dd021a0e040cb817b12c631a463389df24050e061d3890b0a0e1414120824328e200d4469417b8d3230fc5cd907b0b6e4802086c63b17d60cdc0188c5f18ca25b4086823b18c61f6c34c8c3f17365434a81858b00e9043606e863b17d6319c0188a870822078c630820f285605eca438acc81bb18ec5f5890b006217fc120823b048617f46338a8708220434a258c610ede05ec904845107023c3485487910f2616cc06e417b866e0e9c4858e211afa127c07a91ac821b00c462f8beb021a31a44b1863b047609040bd890b150e1a645cd92011d96225c62080f1042517fe0bd863b17d6242c0188c5f0d9a31942ff896318d2319c91c97cf03a62a1a2ffcbeb02f617fa366c03118be))) (q (q (ReplayFast.packedGroup 6 0x125617593a6816b17f405a448f8cee4f0a18dc907063512263fe8a4a88d334842ff44638fda152a1bfc37f0c05113e4858468887f25b45764429817e13021e2c7e7078907161c99292828b02fc0a2410b9206042a06bc67d0389014649180508003000406b442589124372209c383159d101602f994687df113c92040a98e4a02a2126c04104990f964ba856681433bdc0504341876a0d020c3c5f1030d06c63fa81b0815702ac00243e18ede3ed21eec7f91ca10f6e3bc94a887af25f43dc43d38be2426a1c1c97b13d90d2e19f87ea869317c465543458cda461a18fc5f123a10c061d388d285ff23d497342ef8752331a174c41121410b4e952910285a3240c2fd42bb8cf6392a156c97920690a9648491d285370ea47e4427b8cee3dfa13bc3b3199d09a633b8a2c848719e459d41f38bea3f8a0f3c7f3098d070e3bb989a80d70ec403541bb8be215ca0dbc3b705a1069e44a859e834b1b648c5419d868a13d200fc2bb003d06264258b72830325dc307417b8bde057a0b5c7750c0105a64838e90828f25d45d441218ede06ea089c901069501ae07683db0bfa05a201fc6af0061009e8198bc907462e3c01381371795009e0358bcf028e01941a68bc907462e3c5e989712066093c64f800517aa2f7448b811317be009c0188c1317ae311c82c937105d229344ad8a0f14d2196435a80c917b621dc01f411397920e8c5c789712066327c1c8811310d612245eb90c3266a269c3fe8427223a42cc1c284d10e45044e749893517ae2aac5ad895b154901ae5e483a3171e2f4c8198c9f072203b41ed85fd092e2f2c0b48bd70fc2048410c806b10d605ac0898d010f5a138c0bd406ba066327c090823712162f241d18b8f00d641a405f818117be40a44ae4181993e40cc5e483a3171e2f2c1c880ed07b617f40b48bd7024201ac0898d0120d20cfc11b82190fc239640bd8bd916a64022089d069017e0cfc5e48971155a0014a6a907b0dce044a035d033193e08dc5e483a3171e05ec38e81a70b6e01aa0bdc181193d04861c88c9f20662f241d18b8f01da25c4090838502d605ec0c0cecb000905ee2138c9f017e0cfc47d8bcb072240cc5e483a3171e03b41ed85fd02d22f5c3f084e30a022d4c1758bdf2af22f64866900882d7327c5e483a3171e0c0438e4169921608ec7bc838511f602fc28294a90602194a0a3c62500ca0d348198c9f043208ec5eb814717961f846234147a0662f241d18b8f026f00145ea8bdd0cf61c12098c6b30061048e5e6822b1795048648580ed07620e2a08eca0119c503fe063808e816b280405a40ef8eee4b8a066c15f00e20cf48de861e815313ec33a8efa8147240c27d84f705d610fa047c61d0c4219b4801406380c6223c13b897510824bb473480a30826023c6b240a392ea4bb4051884104ee223c013818108360b4c1668571271e1df470d93ba814721044ba8277111e3574493929d236a023e18f858126c5018e63e888f004e1dc441f808f1056018c4bd80a3259e02a406691f90b661c645a592630c122c6a054c88f00c625ec051938d01fe1dc441f882b0c625ee44a792192c31028e031897b0ee2223c41f882b011e009ca9685dd24c6028cc1f800b08c25ee2051c06312f6223c41f808f2a5a17743b8882b004e178c25f856512b247e43a7829d0d320012031c0a901fe023c154888f107e00dc3b8882b00c61184005855f0b5254b44a1932902be0012031c0a901fe03bc047888f107e00dc3b8882b00c6028c08e911d0f3a1fec3fe804b07063b641a992b9080a0d642c091d9085219fa08ec0a904ee023c447883f006e1dc44158063004e498c2bf85b328ae3cac5ee40ff811e223c41f80370ee220ac0318027089a25f49678d89019a0e0c9c140ef800a03bc47b88f5011e223c41f80a9006e1dc4415806304ee028c0138b0103121a144a1869307d2118c2bf92b881df223c41f80a9006e1dc4c8280a3000a2c040af86850d3235aa054c0ef0ee2223c41f882b011e009c07f87fb21ce0474559879d0afe586405480cd12fa45d4ac4817b12a6018447b901f17b902a63b8888f107e20ac013808f023a2acc3ce926301fe1fec87387fd0fb202a407780a3069a54b4be6895f2c8d04763b8888f107e20ac013808f01fe1fec87380a901461f641a682f9175a0bbc5a58b91036e5a1c48d40ff907e1dc407f40a98ee2223c41f882b011e009c05487fb01ff1e649a1911c81531dc4447883f1056023c87380a911d60bbc559879881531dc4447883f1056439c07780a3011e1ff402580a9019a25f456a8b4b0a9a45d4ac488ed15660ab4247879d01fe04dcb0c8615025d02a63fe888f0ee220fc41580a30152439c047952d12ea00145ee90b71eaa2eb455940ef81461dc4447883f1056023c01385b3045a498cbeb40a38ee2223c41f882b011e009c481810b12ea028c0778130814720fc44787711206042c4ba802f1056023c013811d12ba60fc051845d08c200dc1f283d707c2002c0eb85fd1ae2157c2d885550ca61b7431a937b0305028e481888f023a2574c1f883f0ee220ac0478ab30f321e7484587fb0146586208ec83f111e1dc4481810b12ea257c415802723de1c941a49263023a1fec88e411da1ce509447540ef8ff6009c01780ef0afa16a40b4856481df19d447582ef05920cb402285430a8a) (ReplayFast.packedGroup 6 0x2922fcc76f1c76263c3f780172d3116ee0628d710bce4ed22dcc76f0fe2241c31490f309fe224a2dbc5a909b514fe41c8837135d014e0298a89107914461138097008e0e9c3b98e95104e4b4495089ab0d0a14fc2dc8510889f389448587a5089d15562f0934c8a730e9c80f809309b2188430c8e9516020fdc34245378caa5e945ce914b167d144e2cf90f90c42187426b84d10d0a055c3ba8f1e8a0f48a4bba86a489e701dc352805081cf1fd407344f18bf216ec00544d583420572178c66f120e194c87c850505e1116632196a300610f468478f2907a218d2220d08f0afe4504589863525f240840b98f2e87cb19ec6e043bdb0ca08b431a404daa4a4c643748c9b25b631e463b8b9f09e220e441b84f300990bd61d4833712565c3c1ae821103fe08242fe8f4f05e90ad63368f2484970d345ca86bd2c3d0226454808901e1044e55f8bbf0fda30da044c5b70b5651e404440df85d622a448281130a0e1aac92a80de835f503c0fa408982421fbcc398088814b11c4052838a822f1dec3bc833707565d947bc81ae82172414089919512ba4d1c29c800a8193042c00a80c917a62f540028bdd0da214dc0af932e807700ec0858779002a03245e9890106fe2f244b78bdb17ba22545b58ae7028e045cc0e94fb11fe12ec3eb410b8076042c0648bd304962f6c4bd803b120222541bf82b517aa1fbc0788d0d0aa90ad601d890101922f4c1258bdb16d60dfc08b8bdc8497092c5ee41f1920207c44ab424b86fe00ec48080c917a622e45ea83e50fe625dc3b786d71d123d2455c92a51b2605f45e687f30ede008c0c38b79238a0ad431083bd00920c343ca824a87cb0dfc5e48ba70fd240cc5ea80c917a60f94289896f117200145ee93fd28361b444bb8d9310b605e448d86551f090f961f2803a819300ec06483e582162f2a13fc4ff1ce24de2085c00500462f52064c37f0e6a009c5e480c917ba2f54428950117b5032601d80c917b6042c3738ef317b9042e0648bdb02161bdc13f8a67141e196213fc0c917b6042c331837f179225c439f85bf17ba00ec0648bdb07ca2f52085c6b51cce2f72064c66306fe1cd40138bc912e235da01dcbd517ae00ec08580c8845f2204117420b84160aec430822a8417082c26a88550449042e0028bdd10a24ff2064c37f1792009c5e98971000a2f7442888250192048c7a782d7044a122a01dcbdd00762f4c1bf8bc917b625bc6578bd712ee3a240858bd904fe20d46c9817d000a2d9c5e780031fea2a04757959f27620aec5c7427f97a64ff4002410b92ee3a241f886d7178e0dfc5e4896f108e08e483289bd178a0b5c8208d45174d040e3cb879d0ffe2b8a01dc37f17922f6c4b78caf0e6a009c01d94b5179500ee1bf8735004e2f245ed896f195e00ec051c34d123500ee0818caf06fe2f245ed896f08b21aa40238ba700761bdc2208735004e2f5c0518e8d13e627d45078a911236042c00187390e6e1a42051c9030432088c5e280ed0146193c32885fd04fe47ba354c37f0e6a009c022852daf3e246a081ccaf06fe2f245ed896f0e6a009c56b810288b332bc1bf8bc917b625bc39a802715ad040e37b8caf06fe2f245ed896f08821cd401384590c4a246c0028bdd020610740d290a326621592085cba706fe2f245ed896f195e3c84706883510d642ac3b8882d02162b8c562899088b332bc1bf8bc917b625bc22084590e6a560222cc7350ffe47542a2858715420012220c4d71799048e5e9979f0cc6048a1bfcbdd08822f520d7c76f035d0d0e3fa83370d3224241c5838727820dfc0d1876f0ef243ec00588ad06ba1164296834310ae448234cc9090ef609048dc4579918215e44624343875244a41a1852d27260184433841901050bf699d82fd1c4115f62be86e08ae717c461e443592ce10d2133c8f704cd14265c8857288471f7c2114117828e045a139cf9704e504b62d9812c862b19b418a43938fe614221b5c6d1072506b6482836a832706b40c940e7a15e039a254c97f0951130602d84c0883f017c20f4693806e1d72234cdeb08d10dfe1b9837e81af035c071468991ee329a212d74b084909363b9824c8143117405043db920e0f6a18fc711063d0ba64bc82e88cff1a2437146758d121cba333c6890dbd004e34480128cb71a246cd415b8d12056a0b0c68902c115ae344856a8ad31a242b445658d1215922b6c6890ad90576344815c8c8f1a2439440318d6200c2321c6a9006118d635680308c635bb4018415782ae00c2307ca63006115762ae80308c071b1401846018d9200c20a4c1490061053e0a7803082ab055401845ff8d8e00c22abc557006117ee36580308bf31c7c01845f58e1600c22f9c709006117be36180308bdb1b0401845cb8d7e00c22b0c561006116ee38d80308aa7154c01845638ac600c22adc55b006116a62fc80308b3f17cc018457d8ef63cb221ac86d0869099e47d82668ae73264bd94307a5820c1a257c015095d108e4b48422810318e4040457192d239f2197c077065d045e4bd81168acf18e454f45559d2e14322a6c07b1e7d04b633e812c8a97597ccaf431595e20c52284c08b0b950e4e48e92dc86d70cfc1b541938dfa064a010c3930041039e0738ad089530cdc25444f58bea4c9226fd5d72169131e4848efe89830b6cb7b44bf8e8e1d3224bd65f1655)) (q (ReplayFast.packedGroup 6 0x69418a809d236a08241b08045808a046204ec86305bd0116389841d034a17ac4bc89030be201144028ec7068a2f5403891b51fa101160d2866d1206011404e91b504120c541a284f71fb60a0c1ad41199dde25d433689030be2193432484f72dd6326c0d2897712be2f5406291b51fa20e44315404580b6240c2f882f1013a19348bb96eb008a0d2408c81fd04620c6414242f189ee13d40228fda813b25148f789030be20c6488d82f105320272178c9030be247bc4a489452caa446c04ec09d1cc90b7e0308f4f0c3a05f4495411d89fe19c448388990fea17940b4833316fe0bfc2a1811d008d0a963ee8434829341ec6ee852f1d9504a6aea8d850b3e17fc15281491aca100420a8939126e377c37386430c6a15fc2ad91590c32188452182f102510526aea8149127105c626481be829336142ff892b0b3e575437386f10c8618d40a48583091a112c09484c71b2605c4310975909662d3c7948b130f1e241c21294ed05bd131e2ff859f0c6a190c15295d51eb6450468b86190c4219bc02c90f9259645641789758825304a49118c56891b17fc2cf901b21e205c411fd1410c4105262ff892b0b3e18d432195d5091a406c878884f0ac2158c40e814902e2183c399800b0c42023c29285352ae608fc3e8448dabaa5d640118eef2ac50a962ff859f2baa24bc4c78d97124a24a416d86430c6a343cb1540598bfe167c21395d5125e016449c86e70c8618d40cf95a10c4218742bf91410d0a3594878892b2eb23ca45a7878f098e590202cc5ff0b3e559c306844900b2123415286850c3a1a7c32b90f90c6a16cc01842a58bfe167c27886430c6a154c2ae814f0cae0a946c99337011d172e2c0856a8037031c09087f31d461364268806100e208d400d45c9920e3ee4324435180c25ce41ae868306a11716020940700e116b647d877f0efa4bfa2d5c8fd280e057a240c20d1b8e12021fdc13306ba057c997804087b300c432181a11e150cd63498cd084eb0fec13a92170c1a002c0aa8ed882af053c195901102ad0cae2b1877d105507ee0fd8054858b1dbc69d41378ce604da13ac777114216aa032c06517a904de3c58bfa80cb019481880c917be04dc3fe87f3218504de00280650192327c09b90c10a3e2f7209bc335206201944358c9f065623a44c18bdc80cb245c0028bdd193e38b419a83d92062327c5ed8065022a2f640648bdf12c2000c5ea85ad17a604dc5eb82c50d6a17fc376827519510b165ea86af09b2565a09bc5f10cde1ac43f98f4f0b39019609b8bcb178a03245ef8bdb12c22b1c19a83d90202327c2398bcf0cba2f542d68bd300ca173431d893517ae2aac5568aaf0156256c73f8ef117b21bcc1628743221e17245b245ad930a1b444924335866a2f520e1c00b054e070a19ac0c9066911ae19282db2d950cd623585ad0e6a575c41a8bdb026e2f2c3f385cd17ba211c5ec90c1117e000c19a413787b204dc81845ad993e2f4c56c8bdc8b57158441545878ede2b92293d18501861192285c66d226e540c27f8eef008e14f42c385ad0bd504368b8859f22190156086852700aa135c3ff8cb10046142c0ee91971aae2cfc064842c8a9f241447f442dabae252a086c0230a160774293842d0ffe135c02a8cb120ba216c41a91971aae093c1ec802706ca0434aeb8b2717ae2f645ef8bcf0a9e60e45548487800658c202ac527085a01548cb8d570a1607742e888f311f61dcc30d91dd2dd6364c492892b0b560e441ec8027090e0e222d5c527085a174402a877323ba364c492895f232e186c011850b03ba355c59f894a8a4f2f743ff919709ae010c65888fb1d2a18840a998b283bb1ffc011804503b9142e0dd87ff07a610c474a8bdc89db19643768bd2873f1e2c28585e900164604328432d8ede2424a768e25327242241c0430980e2437c0b5829923090bb64ad89c685c725ec03c807b0bba226c3a488ed11ce07443fe805b06590a561cf803d0fca13b456f92ad14f229ec75786fd0df228dc4fc8b59052a0b8c184822105d90a960ab8634842b24144ab852711360baa095c8f512f6466c09582eb042902de8959183054a002c2ee80b711d5169e1d5986e8b1700543bc85050bfa130a25dc6510976142a2bdc2eb1659148e2e585ef00c112be11d923085f70c8c17d88ec892317d43b2431d8bda266a164c2c9063a481a225c4b9223d09563fe82548813398c3104175952a61cca13410b8d22279c3a040b5aa06134402085f10cde540c96b858b0cfe592c0ba82070169037e06f810a811304843b789010fde424c0d388950f2e081ca7d824501e20224c8388eb0a4641b2186c9070d0e638407a830082a3242411d87b2801b008c72687ef057e00349f0909302a2112c224912b21963b14a238f530922239a0a8c7ef057e0d1c8498a61057e0d1c3b7840907d2052c8b5400da7c2424c3f7876f088e242418684af0d4a0fac0a8814b2256646c03080f10b560032277c2230d390f2e3ba8f38857f1dcc268879680a7014c5548ca880a71bb4001887f141e29fc32c86952212206c2bd8141052a0afc14b83cb00a626c42e28703127a2d1455784ef0b4d1ac63b787f331151abe2f890728d5b15ec02946ab8b3e5a6212ac20d04aa179c3cf46a9a5f6014a327c5f10cda135c89b8ca51b6e3484626805f0cfd18a60f182010786) (q (ReplayFast.packedGroup 6 0x34841c480fb071a004c0d442898efa2244807938f0abe0a7400540dd80ce348421086d90db63d3c2ff86d10d6a0374a7a82890592540c33784dd09623bec18ec6e704510b260338d2101ba53d436889d108690a260338d2101ba53d44e886d1025e513a104c46102b503760338d211e9e1b4406e80c506f60c645988c6b183a3bac61840dd80ce3d3c69086d1025e2e7406e97fd08f903760338d210db23d3c06e82090c22185c26e814b096223dc2b9420981ba019c3688b9d1a421b647a785ff025e07540a58041041211720a5c3610406052a104c58b0ad201e42d98ab683af348436c8f4f033a05820eac12f00ce1b446908b9d005203747a7861308ba012448392e10ae61414020807104064a8c3fb8a2881bb019c36886db03b22e7469086d91e9e17fc09786470052123406e861709ba005407d84b102c20e3400981a9225607540a588f71fb21f645cf8d9d1839052e0a5836083ab31d400e8c1a82c30ce47e3814b8412555206ec12f00ce1b44690848d173a00a434280490842187c05680dd173a3b6a06ec33925c2108447f851b1e9e1b440ce82c90dd601c495187f705121f2c3e380dd0985019e0ea901b21e224ac06384b32836052c18e846700ce1df419b8d70829712cca0d81d521e224ac42089d1025e54349f74067a8361bdc80d80c7125643c418e806708ce45bc3be84b11ae2052ca1c807703ae05840c144b383aa43c4495884113a2406c0638ab5025e263c5b384b283ab0754a7a813f13a2506c09784b72a1a513a25bc1d529ea04fc4e8941b086b04bc9f7441d8dda3fa2146c4b7098d07560ea8337125224ac21a890b0be20a3420e4435925601fc49481d506f613cc2338435131d13ce0ea837b172a24ac03f812f0b25131e6108c1723c6308a25bc4b718ae316428b8c00896f1bec57b91252d4a478c60642e18b0615aa0eac1d505c204bc4958e1f00fe2744259c47f0897031433c90bf0896188a23fcb95123511f6598891a88db361457b8c5083ab056463f82e102b224ac494898f1bca031c23388d903aa23d40af93e30372078c59892492a9907561708159125624a44c78de5018e119c46588d910b2328c09781d508b9119e342846c85c304bca86846708ee0b84222c9d112362e7c3348c3085c32d9c06393e8803b2e746358c091b0a1bb45558aa9155e3f2c4eb8a07141e3bc400e8659173e30c45f786f5180e1adc8678f3b088a11f423f884305c22d12246cb9d08b9119ea868159173a04bc494892b131e107442b88d9119613740b4845d88ce246a0acc03902b2263a20ec5f10c421864063866b05090cce21796bf1bbd08de0628236863b24ac80d9003018e45ba0b2d1b5080e37ac42d84d90a32059431042f783fe5c3a0f7d41b066e0ea4199970f03fe0d742e28c1109e6056c18e41ad835a2d8c22e8f8b05ee3e7208cc337034a10746b8866d10c60bac273868d059e0b5408c81ef128a0c0c8f7408f8be2023a236d16f0c3a112e25a90028853156c22c43c98be219ac30c83bf22821dfc7f3882b120e3314b3e81d10b5d0b46a81866f2282137425896ff05a103fe48185f101fe0c547f0414b953a463c7144067880e0ce44cd80672036213c426865703ae031c1e081831f8e07fc0af864502961ccc3108d7120190e2642082a1156a24847a783392cf24a8c375955485e33b9c8ab8efa842719b41098d48813b24a42f889030cda1a3404e83c11fa102762f8890329ea19b434683cd0139084e97084b683ab031496b8621200600542588fd911ee456c10995f8827f34846f5813f08d2186c1e480c71b264be449584d902c905664288d211bd64be4234861b1256017402f8359203104be22586d907220bc4097849b082a056419b854f0c3611b20acc12f0936112c36c82f1072205640ea81a51216012417983bf08da216c10685c685e70cdc0ff82f286eb242c20a83370712515407a800b261e0bbe1df80710c2a18f46d9428f882a017419b83c70c421334079814d182a594c0ae428b91224eea0acc12f0936112c36c815900ba0bc42038f7312520a166f2898e83ab0e44178812f0936056422581d50c4e11b2132c42f20cd075620a86d900921a14b3183bf0d3e136411981ff06ea0bbc14289091006238ca09412f88961b640ac805d05e20cdc1c88f55018a29c41bd950d051610540ff86210afe1334bb28c1503aa04bc1328429070a2414b29920b02ba1cac321428b8896165460e83a1177108de269852a82b30bc411b86bd217e056460e423789361234225805d00be0e44178849b082a123c02484b31c3e0cdc55e823710b6171c8c242378092200c147828b046e4982259c2f1066e0e441bd835b09361236106846d983a0e8c5cf444b85e20cdc1c891b506f60d741ad80c700c2082424d4435818e3792147c04910060a3a20ac8f50be2057c0dc8375846611c21afc55700e10cce20b97fc85e708cc987838b050a068c179846c863b031c2cf85ff080e5d2418e89290b8a01842c184cd299a190a18cc41706e90bc679e82f10e7508fe1f891b51ec61b6409d8621099a01041af81ff1829035e0dc940501ae03144468ab50eee475c215823e85e30e5c5f742c58b3e17fc85f977b131e598ca09858d2bfd0a0e12084708463167c30e86210ea215fc32141fd858a1ac426c8f4f2b2d02762f889030cda) (ReplayFast.packedGroup 6 0x240c18a8d70813b1df4480889f09f246249c787d70ff201ba047c04500ce2ad469085ff0da21ad44c78389181231ac63f828b1b09019e022812f1256406c8788841018e019ca0d809d066e24141ae8fe10752023c5d99448813b019ca0d80452036031c495884121e2015c097809d01fe2cd431084c9008233b41be4067808a406c063892b1082213441a90f1156a015c4c7867716ce22bc311868d1e4a167c3258229096a0f1c0f28067183a31fc63d8bb9084631da033c0510aca070c0e08183011a067c5534051b2020c4a022c057025e0144a7a813f28360114062867b15e2038c98880671e9e1084101861f099202046b882130f0102065d980a280cf2bc406282371256107c431404580a2506c09f94f5008a019c19b835d07520f7a033c04500a2506c09f94f500ae04bc04e80671e9e1b640eb814b11ee01042648081037e326c18a94488103020437b4067813a24ac0338620813b23f470e815e80cf134c26488630082052a022c051283604fca7a86f700ae031c03386b51e9e1b6421086170c2602cc04e80ad1206011418e82f08167506ca7a83372ffa153c02392e1033902b6028941b167e019c21086d9027e53d402b812f06fa027637b890125c20f3498f8071067202040b8406780a204fca7a8057125224ac03381190139019e028892b283604fca7a812f167e019c0d6837d120a0cdc970961502be005412080a506ae07d416782b1045a5032033c05128362cfc09f94f5025e019c07540818ad216cc2da980c80cf0144a0d8057027e02b404094f50dee04bc73b87f900ce23f40208171321e160c2b4406792024b843fc931f02be019c11a8fb68103274c284406780320202028c05700a203141bd867b15e2019c241931102b23d6408586b50bfe3d3c21082030c3e13240c581ef140235240598c7e83df31fc145846c8317109c9658c088217014402b8af1262203140338159090619ec09781ef2a1a5dec273868d069a23d40f18a5d2ef21f3ca3d405180ae01440338159031617fc7a78421021619b430f84c900820d840a58203121603cc648864d182a13ec0d086748217062c2ff86b500ae0144033815918fe2cfc0018c6b2ac61bd4085418b80a2015c0c58625056907a693689350dda31420c5c05700a2019c0f78159025e24ac0418a5d2ef22164131833706c20d741d48cbb25ea07a40c5826684c708a430e862109921494020836106ba0f040ff82630fa22434732422991fa057c6f893e283df019c4c7892881bb00c4847863480cf1b4433b81ef0d1a187431193fb09a6387c431892a80a3015c09780c700ce0694030805102b20a1430b80dd2ffa011c114826b04cd08a63368289033b20148ea40dd80ae01440ac8067050a1ad42ff8229033a31fc13580dd05172aa450786590dda31aa135d2e108f1067628d86170bfe031c0d280610cda17c419c819d0dd609ac9518071100213dc1a285db0ad2002c2618fa511e63b3a114c05702b2031c0d28061001e31ac3768228851319b42f884ff0a164b843fc85c8850b0144063808284cf4b3431540dd883a31b4637408392520a144954051818e015c03381a500c219b42f886d108ee07bc89b868d0992080c020835b0afa020c02880dd12163b0493c800b047a0a640fa821312560b5418183730e7a193206ec47700ae07bc3688c7f086e3024521800318f240ac5424051853e374c028865a81071b4489b81a500c219b42f885f301de03746e98643153a32d4794406780ae04bc0338b3f0512056404186b51e9e185c30997fd008e31fc133891b0fb21cec2a28c6b2ac6301c2df83fc84cf019c02b8159010617fc1448f4f2ffa2cfc36c84210c260a2c097819d00e2246c3ec826725990a2e09780ea8107031c0338289167e04bc0418de51255020e48d87d91766020c64d428980ce2cfc063812f12361f640da8d931d2a45aa0dacc7f173e06d46294267a31205c42ed856880cf015c09786d10cee1a340f7863900ce387c17b80ea83df37ac6ab406780ae1b4433b806701de31fc62981d58df6159a077c59f08b20f4430c40678da2031c097899b1dee01fc31c806703de03ae5d9891a81bb0a7c6e98051069638d432d85d90921019e09786d1133601fc31c8ef700ae19dc34680c700ce218c247858d0b12167c9f5891b0fb22fbc63f873b0a7610cc3664067802a0104101829f00a2481c03d9683193618e448d4057825e019c3688f4f0db2348406e884f00ae53d44e880eb05a24fba075c12f00ce348402b94f513a21b44a27405780ce3d3c06e884f156a348421086d90db617fc368812f131e015c062837b06322cc402580cd27de540c3378dd122821374c0a8289262203ac47b8e9a819b0ce47cf82a3080a014451e815b0aca0a2a02bc0dd156a019c368898f1e9e213c15084210db617fc0ea80cd04ce0cdc485836107323f8416580f3182a015c26a815d0ca601e4077405792160cdc028834b00ae0a2a133c06701ba075406686d10db62e7455a898f1a423d3c097814b00820a2403b845d008222342828266819b3d3c42782a11a42108436c86d10d0a187c0668dd1228206a4b4b98152cc1075606e80671e9e213c150842100e21df4164973d03a90b267a786d1109e0a840388b9d1a42108409781a9066e1e1c22e41a98da217fc3238f4f0db62ad44c7828903b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4400980cd0c4a17c41fc86af0186035c80d8cd5010a3d2420d82cd01b607cc3b88831244a15942f485f30eca5d9c31a40dba282374441840d780262f7c00e86790da2035c0568c090026033435784c507f2030c2f8806517aa07cc293859d09b2364c05c82b7040a1e140ed80db15562aa450389fb14fe000c39d808f158e2f648608bdb178a2f1c6dc88371036572410c8291019e07d449588f707e236041e784e3138a2d3206dc5f10cf23fc4bac86e7063e241c2f498cf0c99035e368801d019a17c433c8013014a2f52042c6d120364f7433c93eb0c0a0aac042910a819b004c0329303007102ce32e8bca814b18642ce84d90f1e4f7a00ec6d1003a19dc05289810bca46843b6817922e502a6009913917a9029600e86770026019c0fd872680af43e406e401d8da200744c0802b8026350c5ea401d8da2007401580570be22d9c335861900ce43c43b888470bee13640be8061059a20c4040d2250ac900ae00986d100ce015c2f88b670cd6186426c802b02fa45dca9c83e30fb20292015c6d100ce015c0098b6721f20204015892a814b0194a648bca80573024009805716ce20d404e802b17bd02765548a7f011f000c5ec90c1102900ae33585f12eb2307c18f89070dce00aa040c6d10be219ac30c84d90bee35541a38a3d09b65dd41cf40578026019402b406780262f5200ec01300ca007402bcb950073246c06d8bda8053167c0be817301ba188200ec59f0da22d9c2f990f90c69004e00e8013005253d439d896f18f500a600984ad1c3e520200ec013095a1b444af81650071004e0978013236a1b640b2801d046e543401494f513a24fbc22586d48053004c8da86d9003a543411b8165025e00a46518057066e11740478909022e392202bc013236a1b6400e82372a1a00a46518165025e015c55a898f08ba246c06b8b3080af004c2038c09236a1b6400e82372a1a00a465180c502ca04bc02b8c7f08da2aac554895b13f6246c59883b7037231ac6298bef180e2b74067823e80af004c8da86d9003a08dca868029194603140b28419080e04bc2cf82c50102188442b844101ba13342c283d90c860684ae2925908ba246c3ec8b3111d63b14130932a8053004c8da86d9003a08dc0628165025e19e42258f25248a00a432e8c30803b004c8da86d902ca04bc00e833700ae027403381a501be1232033c013003a015c04e8b3f29ea46d436c8165025e019c48d8bb307ba326a033c013003a015c04e8b3f29ea019a04ec905066e46d436c841912ee1b540c0858d0b1209cc8d091cb0ed21c5c38c82eb092a3b5cb63934901f25bac310405780ae004c8da809d034a1b640b2840707e204bc39d8c7f173e31ac6298333180d027602b801d002646d436c8165025e2e7404e85f112160cdc47f845d123602cc3bc8b3101e651aa04ec057173a007400991b50db205940978685077e023e22e891b121209043ec924881031b642cf80ad08521872033d1b50db20594097802880af007419b8013236a1b6420c841700ae06942698677091e370c03383bf0c4623e47f08e1f109a0d54052824103d6174a022c4e90df218b200ec013236a1b640b28407003a1bdc022808f034a0204635408f802646d4022801d29ea1b640b2812f011d020662986e90acd011600e94f5002646d436c8165083204bc4bb86d5156a162403391a113a22b5a00ec013236a1b640b28045013a01140098407236a1b640b2812f003a01145ce8081156a263c00991b50db2059420c812f0b3e156c321803103422244807877708b901160408013080e46d436c81650832105c02280a9034a123c9f581d518fd02a6009808119f246d442686d902ca1064203812f13a211fc5b38e63069e0f22022d1b50db2101c2cf855b08b20112040c013236a1b640b28081013a02040098407236a1b640b2812f0152007663f801d0e7502a60978013080e46d436c8165010206d42f880a910ae0e3420c8417015a123448380b305660334310844101ba13341ec86430c625554278912b06423382066c34f25c223fa059c907079902b62cf80ef0c3902a6047809d834a06d2047cb9d00510206009806700af387c02b4067a36a1b6420c841709a619dc24785df077e167c8d08015123e16442b685b300f2074413d4057802646d436c8165025e1112022c59f0db21884118858d2825004e0978057008a2ad400980c50cf62bc4234848300ce1bdca7a941b011e3d3c36c8421123a187c264808101520d242b296fe811f004c062846900ae2bc4241806729ea2ecca0d812f2a1a028a033c01300ae2bc42418045018a11a41b08f590cf60dec55a812f00ce1b442ff8f4f0db61b64210891d131e080c30f80cd09924f4c96680a31402305426a815d0ca2065499f406780ae004c57880c506c2120c02284690cf60dec55a950d2ef624ac80d862309ce1a3479288f50b3e20d442081e3131e2ecc0e58c1d18fe31ec5dc8183084615c4a9f8c7710d6090c29487d6802704bc03386d11a420114009833708421e1c7a797fd04cd004e0228067156a247415086d10db6076469086d91e9e17fc02b812f011e05840a588fb11ee010418a801303522cfc07d94f507724e3c41582cb09720d8c1e08e3d06f9023e0228067156a247415086d10db6348436c8057025e184c038877d011e53d4bd0809d1cee) (ReplayFast.packedGroup 6 0xc4ad8eaf14fe39fc77885ab00ea17147a78815009a03a42ab845881d731dc63c800f150e07fc20897fd2ba60cdc48585fd07de0abc075800500ea3d3c0d282f5186220d4c1782a508b101ce484947528da01cc11d845121f65bac28187d72d3e4d242da85fd0b16001430a969c81f32f5406495d701f23c1c5cf80fd17660b0a07ecbd50186003cae984112ffa00140638f4f203503ee17e81d3267503e60078411018603be1bd8c4281d7003c22391da81d3003c1d68401088e286c7b8814f093e5fb403083050bf640ac46040e3801e111c20095d7075a3d94bf6849f14863d3c1828fa12acd030e63d80e301860324aeb800f18d62fbc074990312822ab473f8bd508222c344e88c311886198c21f891b106a0e6c697892b08562ee2074c0c3001e2f545868c43001e0ed42089585018a04d42d6804f01d201047ae8f5910164ddc42788310d1245a2074c00f208a013c215852081c7003c0618bd52aba310a061c0c3203a2ecc06495d70c55030e061800481972a7409840c381923c1c00780eb01d2030c2ff80cb015a19b40718aa914fe2f5420885211256290c41a8003102a31e2071c0c92bae2cbc0718be901de5c9a065c0c30bfe03ac07d8bd4818703a407580c917aa03e40658c7b01862aacab18bef173e314c4ad8fd28197032406580fb0d6a0a2a07dc00f08220ecc2d680f90b56148480d890d018e3f9c2d084c90c41032e0078411076616b407c80c92bae07a4236886b12662d0c3fc80cb0a4220ac36d86d9214609dc9e48613231103e600781a500ea23dc18a40e98192575c0078bd51e1e3d3c2908c9b01d103be21e812881d7274406495d701d33a1448d40e389be3012064c0c90009037e00784112645030e4b08b2f0df6315c600896110de030a06bc53f0525032606b80c881b7019401c40d795b2003a066c70d001d03265ea800f0da21a6a061d08717f102e62bf85648167039c47c90ee8143241438b925105d65152033c3370752121202bc88d120e1a5a01dcbd906622f4a018c5a90be61922009c579002500ae48388fd08f5009e307863480270af4462400f800a003c009803b0e76004c958800e803b0cb4495400f8026032400740118fe60042007c73b00ce003c42880b9002600740138bdf17a62f5c091802b178e00c46c18aa9141e246c27687e10fc61ad45e58ba7044a4d44237403180560074033800f0026214409180b90bfe167c495803109ae1024112403197ae009c245402b803a019c007801310a2048c5e98bdf158e22e405c802700561bb41388bcb160208ac3b88b8f00622c9c5ec893515522abc5588a7f1de226940d9857700061aa440a402b803a019c007801310a2048c05c8bd717a62f7c01385ff0b3e00ac4958bd907e209f45e58b010456015c47d80310142109c513400f8172004c00e8067001e263c05990651c7601540138bd317b632bc5eb8d1517b22f1c5d3842f24ae2b04abc8b8f22260d3205cc067004602cc3f78851057e0264726876f002600740138bdf17962f4c09180b9178e10bc06186ed1b0a2aac5548a07141e2b2c00184ed174e1a5435a83cb0912061c09d91dd019a460c0a2912a819b1fbc011818710a20f2c15f876f1c9a12248ee861d00262f1c5ef838d178a415c69580cf0432305447b905531ba2e1c515892b001618dc07e40c38fde214415f91111c9a1dbc01185ff0b3e24ac1f182d7005205cc16f93d3111a18d4ae28b570fa102e60338023003a004c2fc93dd12563d3c36d86110c2e1ac439383bb0dc902ce009801d004e2f2c5e980a98cc600e2041c5b10ac9015e015866d002617fc041913700ae1872041c67b07ca18749ee80c30105028601585ff002602849ee840b09a60f9431090f9266e0ef2050c5ff0106053c1f4402b8bfe339c4c78841125600ac9ee4031a17a2f22015c55b0062055c0aa8890804b053c06e86212fd6186200ec0130da2007401281472836028452b9233030225dc11c80851e920184431817d02f200ac054867709ae094a054c15f002a23f447c8f49120a3e1433c86070c521e6c80a93ed035d00ae31084d10f1202fc2a740258056009204ecbd917962f3c5eb86fb2851009600e86d1004a17c45b3890b0cd63b0430c809d197a1d2c07684b1001602fc05c823d2b460be40338d570a4e54e410281f4813b00942f8801300ce355c0548bcb0cd22e3a012c01d0da2004c012867704b202cc47c88f502be019c26b862317e6027415d85332fd2018430585df03c63ec4ad1812d2175027601286770da2019c26b862303f602cc0af88f5003a096400983c321f24cdc238817d03d643c449583ed106a167c5ef809d051902ce0128d5700cd009600e801300ce035c47c88f511fa057c9f580cd004a02cc1d8823304020e2c1c381f501d2482c17c800a804b033433c80d727d6019c00e80130166057c47e88f511f20ec41198201070e182cb2c80250a661e3c14340b3822602ccabe40d780ce007436880cd0cf207cc858859d0c3202fc05c80c30f1e1e4c3c293ed230a07d4166892a819b004c5ca80a98e1e00e2042c5f1120619ac38982f0803b007400980c8803b1b4400e8679010a02a44c085e50eda072c6f2892481531b4406680a9010903360098bdf010a00740098bd50026008c0ee8d14810b0214015c9810da200aa042c01d0cf2)) (q (ReplayFast.packedGroup 6 0x13dc7d540f58d4619ac07a4173811e03ac04080a91c1602b20b8c5e50ce213fc319945a81eb01e438a8ec101ea12ea0b6c1c7130e17940b2c7150ce21daa0b0c09d010e02040808e4282bb33dc1ca40b5910a26ec2218936800f001c05a4159800e19fa0abc0072d29055600397828013001c0044151800e1d1205ec0070179053e003816c829b001c2ea40a7800e029a0a5c00721d90526003924c828f001c5e14145800e4af20a0c007258904fe0038766827b001c6c5413b800e3b0a09ac0071a9504c60038720825f001cb19412d800e5672094c0070a95048e00390b6823f001cc534119800e125a08ac00719c9044e003965e8217001cb234103800e55da080c0072bcd03fe003961a81fb001cad240f9800e5b3207bc0072c5103be003966a81d7001cb5b40e9800e5a1a073c0072d51038e003912081c3001cac340df800e554a06dc0072509033600392828193001c57c40c3800e262a060c007191502fe0038988815b001c5fb40ab800e2f72054c007174502960038c8e813b001c6424095800e31ca047c0071925021e0038c388103001c62d407f800e2f02039c007181d019617585dd04e5016633b87f50bca0164032937305b60b54477912b038e021a032c9870fea01642f290d126e500ee0e6803a80b31fd433b851d2dca011c89581b11eda0156191800a809f30a43fa80e722560bfa01dc3ff0075003e63e8007800a001c716800e809b071c22884a6807718342524007801e001c01d9309009a1b44002404d800a013c0078007007625e406682ad009a0e4402a8c7b18d625b41334055801e01341d38d3126123d3c16c82d5084210444bc928f032e24041e6909d1b9e23ec9708360809f003c003803b05d234c498489790dee0ecc026804f0cce018423584c0809f003c003803b261225e469883b305a6115422b800b089a1044bd1821102fe23ec8b397f31eb637544538952809b003c6989309055a0daa01dc00f06fe001e003800480730ed40e480c10271001e0038f3d0071001e0038c7e8073001c5ef402589a2183a003c04d00b2001a00ec18d0009001e002800700720134007859f0bfe43ac0278fdd001e00e402680070b3e17fc875804f075e0524064803b004a2f4c5d38bd91796569c5e79081106a0072012c04d000e00ec2ff80390192003c02a8025015a19bc02795a703ce038c08f84ae809f001c2ff804d0076032401c8025015a1954aeb80da804b17fc2cf9567014a364c3378024807717fc00780e921e2359426c855b16dd001e0028bdb0072040406495d7001e01941b283af000e2f4c3768003158e2f64860803b15562aa44ad8a0f14fe13b434a808f0d6a1ae409d853f0292286c4e7834d179e2f1c75f809502820382003c04d001e00e403283af000e0fcc06495d7108e045428f807f069a2b8c3c98831105a4894851886b241201cc5558aa912b6283c27680ab0d6a2f4c5e7804f1caa457433d8e8a80cb001c01c804d0192575c03280bf178a2e9c860803b0fd22aac5548eaf14fe3ae4a8b808f17ae0d3433188350b722f2a032c0070072013406495d7001e045428f834d1ee9001e01c8101009a0324aeb800f08e603a402a8065097a01cc5548aaf141e29fc7788bd30dda001c00184ed011e1a545638bd917962f1c35c86b7107205045b28dfa800f03a402a800f0d4e001c04e4073926a4f940f4406580ca013407480550192575c05f80a91795016679e8004807300e402680591e7a312202ccbdb007300140268f3d009a0324aeb80df0bfe00e4498807309ae44dc06140398192013401c80df01d617fc04083652bae003c239824f00aa12f402480e3024e2f4c02c8aab15522ab475789fb14fe39fc5e38003011e2b1c5ec8bcb17ae20d441b8839103608bc91687a912560b940ef899907e203dc09e911481d717fc00785131435016606f80c9001e0204026805500b200e402480e3075a17fc2cf95d7015a458c34286e7029a18d4268913e81bf020402680c92bae02fc06f893101d6008c26b80c3226e414c35a8aa9141e13b2075c0df12620324aeb807281bf02fc37680810072013406495d7001e015425e8049126a2aa45568a7f1cfe037c5e380e3011e2b1c5ec805317ad038e1d6876f0fe6344c0a840df8102013402a80390192003c50d86a71ee2049c07140bf81922f4a040c04d01d23cf4007851f0fb224c406495d70a5901fe423800f158a0e0426c84d7017e3594027878702f643c201cc005009a3cf45ed8005009a3cf403f901d009a0324aeb8081069a00e4061c34d004610b2040c07f203a013406495d7010217fc29b913900710206040807f203a013406495d700762aa4507807322721ad4276408180fe013406495d7001e147c3ec8081069a545a040c04d0ee2211c00780c3009e44e426b81bb034a097c2ff86db02064bf404040c380fe4074026800f0a3e0324aeb87f100e501fe02680c301be0834020800500fe0e02061c00501d60324061834d00ca0134aeb8055007103ae026800501d31dc4423800f20ba07f402740c3800a013406480652bae10c4039cb9d0071013663d80c3001e2f5420880ef0192575c0268bb31e0e0b0c5cf404d81f2030c0078bd5074e2a1cae9833708220324aeb97fd03fe2ba46358f07320631e40398c9b01d6558c6298e7915562aa45568aaf000a) (q (ReplayFast.packedGroup 6 0x3461a08004805b02ac239809d0016018c060807311721bdc04a802d010e1f84331800f0f4201fc07180a9007a03940568223323a020448180d501ce28241b480d1087227cc51880f481cf00f433187e11b3e28d4680825b08c61704a9b82c081ab1bbc06a40d18cc60014c8e93eb0102088c01e87e106d20db421c843b019e034407387ab14f229ec51b89f901eb170412d82c108c5039e53f8a0f0006032427184eb0ca60a5c37381e11032196488481f90d59039605580950cc602743f086f7132a0f5c10c80e481c7021c33187e10dee038c0568223000a06b4072c0810dd2311a071c0ab132a34cc1eb8219019e02040a491be805b02ac04a809d0dee010c054800f0f4201fc023802d015a00140ac80e5010100b605587a107ae05d401640a381560cdc106862705363c54c1183a925ca038c0be904b00c20bac193889b0bb6085a050c0ab12f6028410a406592f6019407a4097815617c43358ecf21be21845c54053aa4e02aa021cb0d0155009e389897b02c9008605580210cf225ec48187132a063b3cbe28df4804302ac062812b1eaa0dec16b9442802725ec48185f10e2619ac6bd8ecf002634140d1850126fe15ec0ae40138e2619ac8728e7b1df5002e055800f0146036c04e8073011e039c0058145014a04643ed8ac115562ab455880050caa3abc73f89a5186a1e9c009818d03f60732009c0a50fb61cec064807f02523834835831104420b1c2cb851507ea235c009400b8156023c05180e70e7601cc04e80db001e002c0028043010e1f8401380ad00a601fc09182231a06008431285f11b92030404a814d10d61aec3b890df230a270c10780a907020314020811506c1014e055800f01460274005800501b601cc04780e70086021c3f0818d03b9009e0558097004e01fa021c005013a03243fd820b09ae025488e81010182014c08d402781561f8c06d89c303921af4054400b81560274051800f000a009c00587d90fc21f8c043807f041607440db813a801702ac01380ad000a023c05180e700e6027406d800f001604040608d03023601fc41a818d00860732005c0ab004e001404780a301ce027406d800f0d761dc469e8b01023e021c0918a071556002c0e440278156001404780a301ce027406d800f012e01fc3f18027018255e448d865502c6021c0a481a10391058e0b180aa804f02ac04b807f0d761dc40d88b01010e092c565400b8be616a431287351bb23fc42d2886b11160cac416882b0e0e156c2b0818500160a9c14e8523004e0182051c0050156027405180a50fb6051407f808f001e06e40d280ad01d63724111807f030e06340e6c1dd010d0696055800f039a028c07f809d014a1f6c0dc86bd015206949d78080834b02ac1d3890b0be20694c9c844e8373076448d40a3800a02ac00787a100fe027405181c304160d0402a8081010e02a4c8e80ac814702ac00787a100fe07340478073013a03f404a86ed014602b47438eb31fdd028e05580fd013a003c3d0807f0fc606e405141cd800a02ac04e81cd014a1f6c07f800f0b3e076c0869171010e4fd40eec9c30151076e0e680a5011e02740078ac103b30d340d68154839b01cc00781cd000906c62d4877103610736055809d0f4201fc3f1808f0b3e06cc0568d0301821aec3b88b01010e072401281c3121a3f9a0e4c0fd296a02520e3c0ab066e0e9c80f81c7012506ce0e481b303ad071e05584d900be1dc44248183044e123a0c1c0ab1c9e45aa02ec0ab00ba016c0e6840f06a101560558987066e0e9c249901f10c2024c26c86cf044e329431085911d2a01c42a8879d24120d6425184a1038e01520bac0ab066e0e9c80f809309b221840ba8b010bc21442012c0ab0b3e45c401281d910c206bc3108e95030506be05584d909a21e4c0d74183815645c42cf879d0c4209bc03885e30aae4632012c0ab22e2167c0e6840f018e060c310813300490766055886122d60afc47d87751d2a0cf4310878d1a5107260558493074e0cdc2cf901f22e2218404984d9194a16441af8620805b1fec0ba8681008e15540558175008e1fec1d394230126565401687730996151443d81c90f2d05d605583a70ff60cdc126817483af02ac1d383370b3e407c430809309b2180c31096631d2a2c020eacb21177d074605583d31d2a06ea0e5c0ab074e0cdc02d840f2efe608c92941c991be034a0e1c0ab0be219ac86f918500be024c206820f130e2184194838105ba0104bce960106123a54137878b1a4a185c6bc927d27cd06fe05585f1066e0e9c80f8093037e070440492b7089d070605591390b1e193a0dfc0ab1e2a3a541fb41b981561e842f88337074e407c049886109b2329422741b581560ecc1068f1b018e470c24041b3815606b42f88337074e407c43080930c0614e20d8d73d015506be02080712c0106b605583b50cde0c5a0d4c0ab0cee1a320d0c66b0be218948b881a11e49069605583a90cd617c4760890b066e0fbc03a878b00161b3c1478ecf0bae140424c85c4834317cc76095a10c69067e301918a81f702ac07d8f54833b114c8a9419793e2065c0fb41998ede1aaa0cbc7f104fd062e485833f0be2166a0c3c67703f5060633681fa82ff07ec043417b920207c4772895282cb1794128816503324eaa0acc7fb0cda06ec26b913902fe15142f0815882f3) (ReplayFast.packedGroup 6 0x161c01a80dd061e035201ac0250057013c01a40178056020407380870cba005c6bb80a4802f00ac07380170dee0004007876f120222540d387ef0432010403580cd14162724053897b02f501ae05587ef034e02c401691e1061e081c0f6886110a6063a020c0ab0102021c32e806701dd00ae00780170002039c0438041014a1f9c48d80ab0c4a1dbc480865504f2198c002809527d6053c6bd831f0e2604dc29384d1140200ac1078299234501060008017001e039c043806b01de02ac44a87ef02d2010422f922a80d702ac480889501e21fbc13c86631c4600146bd8094806302ac04080050cc20dec054401780e600040478017014a039c04387e7001e01ac05680eb006203cc05580870fce023c312890702022aac50390571386072448d80cf000a02a432a93eb029e0634a86864d009612fa080c0ab120e18943b780870fce36149118937012a030443589c3000a02a49f5831f018a04dca21884b2de100c63f3803101e742b40404031815a1f9c04789070b5200c45558a0720ae072448d80cf0be6195432640318fce023c91180c100620722035c0ab001e039c043800100ce01fc565824b01562b2c002812504f100e605580390156019c03f8087159607240cb82788073092c48d4029815624241d4823b28da01ac1ed804905e603ca00bc08f0002003c3f780e7010e015c0148017015a00e400280ab0e7601cc00080dd0102197413280d901520634077cacb00fd03760558e4d0fde17c42c384db063615a45af80408073021c058807f00961fb400287ef00ca393403080391235005e05580010ede24246c38017000900a600780e7000a02ac00080570fde0194726859f00c2031c300862109a203740148132804b009400240e7800202ee05d800e81bb183c06e40cb81561dbc3f982b90a9100c605589070b5217cc2db831b006201043298563019500c605589070b520c6c339803080d301a44f28598812f02ac4bf8096814702ac65287970f3a089c1b393730c421864038826f06ae0d642ac80a281cb02ac1da8679062d01f605586210c3a1e4c268807c81470de48c6402d815602c43f7876f120225f40d3802d0145035605580b10fde1dbc2fe831b0619002e05589090fde1dbc3cb94231c4e133c4d58897001644aa058c0ab0fde1dbc0908549041a1d6c29888608147091403b854d0c12383a01cc0ab0caa00e413c402581563934a1187ef00ca0184063813302be0f843b780250c0218841fd861d09a20ed4020860f0d0a3054572863d0619015e3f78065111a4f54845911d16ae2acc02b90950fa1025e1d38453132a0cbc7cd406d8156388499d824100da1cc4b29408592120a0a032c0ab0ede61ca02cc0ab04760ea41a140358fea05b40b8811d0f1500ce0558059006649ba016c89515a9002e01a830080030014042809d005a021c04b80a90016000405287db016202740a480870102198405287db00ca02b4c8e8f5700fe2944680800f036a03ba032c0ab132a34cc10c80cf237d00b604b80a9010a0204330800b0002029404e87db005a0194089891a80cb00144bf80a90cc2029404e87db0cee019405680d9001e07ec26b807f008e13bc1118a09141646fc68089c909c630d4317853d10d61b9c2ec900112b10196032800e810b025c0548001014a02743ed802d0016021404380a30163044c4e140a3810e19a4052809d0fb60014055810912fe021c38989030cd635ec2f88ecf0b9e46640678c9509c64a1c0d5812f00be29e403a89db21ae01fa042c001005a002c042800501561c4c3388f77120635ec2f88ecf21be13dc247805f001e06040dd84d71d2a01c4270826f1d8e0ddc167816a810b00144bf8084812f000404e802d0016025c08980a3010202847cc808681470004005802d0142001405586730e26240c0628d7b2a065434767846509621b3c0208a0109ba09740a9880918a902860028021001d025e021809700090196055802112fe34cc0e5809300be019204bc0ab0cf203141da81cf095204e412e804a80cb1b3c2ef8677091e19043b1402d8002037c016809d014a0554700402d8002037c04e80a5012a1f6c007802d296a021a016c005004302ac26b80c50cf644b4311815f044e4a94099401381560ed495b815f066e241412688fe8003002c04e8073005a028c04b807f0fc6008400780e7000a000408f81231412340400940018152021c01e8669013a1f8c39a873b00c6030445c86f700ca02040a4829510d6220c4408001145e15d40c98a5524f5000605586f7010202740a48905066e02a404386690fc6018c69680190f5603e468c8219043a1b9c0678001071e12ac175850d0bba16f42e582e105c5008604b800b014600b400780a10162048c0108004816302ac35e8004814319f40b14097814600b439d809d00160074054800f0ffa0284056815701ce021c00280970162020204bc97b12061c4cbe28096814700b404e80e9012a028c03f87e30296028c03f8095005a03a406a94b7010d0356055800f0ff6064400240a3812a00b4074809d001600740548155001e028c04387e11385028e3fe80a90e7601cc37b80a3015a00140e8914501010076055801d001d00b604e800b005a0e0c05680d50152039403f800f01ce021cc8e800501eb070c04040e784160012072c0ab01c71e8400740d58156)))) (q (q (ReplayFast.packedGroup 6 0x1ddc44f803701f901060098c9b024e03e402081d48097012c07740458c061804053805700c100d602e859f11fd004e0008013006a011400240358002017400780350026018c00480ab01d202740d387ef1d5a0224865885301e2029a074c01301560d3400580e900020174007803500fe018c0048cad0fc6246a055c00100ba003c00981050009019e03380aa822f0bbc05541158a0e02aa088cca50155043e12a80aa821309d405541058b7602aa081c3350155006e00d80aa82033ba40554007800e02aa044c089015503f61cc80aa81f7179c05540f9836e02aa079c68b0155034e06980aa81e3127405540ef890a02aa076c609015503ae35e80aa81cf063405540e5879a02aa049c0930155038e1b780aa81bb4b4405540d7826602aa06ac6270155034664680aa819f062405540cd9d2a02aa065d1fb015503266c480aa80e301c405540c7a57602aa062d0df015502f609080aa817709e405540b79ec202aa059d875015502c6ba480aa815f5a9c05540a79f8e02aa050d2a30155027e08280aa81334ae40554097a5a602aa045cf69015501f675180aa80f335f40554075874e02aa039c0c7015501b61ad80aa80d70d84055406986ba02aa02ec3390155016e20180aa80b30d4c0554057841e02aa029c2070155013e10680aa809b0ea4055404b876e02aa022c0ab16d623d44bd8339018a4fd4a2181532d4e55848fb894d1b49004e0058001001e011402580130009012e055804b008a023c007800b01b602740508087009a02040a4865d000a267c35e8134809b0114000800f007a0012025c045002e0012022c0ab00020ce400780350016006403f80a1010e1fb40e440138156004c3b787ef30e60ce40628e4d25721a82009c0ab0fde1dbc19c83ab0b4e24248d78853002602da021c0ab06721dc41249875073100f60558673018a540c2f8852709b2578a01ac0ab076e08342a38052802f02ac8b8859f27e9004e22d8280801702ac000955d00090006009800b00860002009c00b0002007400c400b800200f401280ab007a002c0008391001e00d400280c5288202ac0af81ad004203146998995049a005c009976509b201f42c084c30f82091c03d850e807b0014055803d0002003c0c6802c807b0014055800b003a104c48280010722114c9878337033a2654699901f00ea003c78a8627011600f474a80710c2609b41ba8685269225fc026400b8002002c00c800100160074021c73b074602a2005c00b000901063ed9460802f02ac19b809300b65ce2005c00b0002005c012403f8be219ac8c2402981561b3c33b80232272177c13481a90bee3fec10384991919009e0e0819e802f02ac005801700020e4406280430096009c00781ad2882057c01a80bd1c4a0272013c0ab039e4baa005c0050156002c0008393001d002e00280270016000401683d50155009e00280ab001e608ca11840f1e2a002c00b80010722061c0e38e9509b200f40c1866b106a023c52181610182121c539400b8156005c0008391017e002c014800f0ede0cec01983930fe60484751820d1a46009c47b80cb0262163425880612846109419292af094100a6055800b00ce003a005c001003a00b4055801d002e02fc00083910052003cc1181cb2846002c3428005007b02ac78a84151d2a136434f8182801702ac007982328463c5419b890b07de002c03c95a1000a002c00b81bf0c06154c278803e805302ac0cd800e802f0004014802b0052000400b803580fe0e6c056402d815a0e740544017802e02c40074029805200040168391002e006405583370fee016411d947528da482c77681a31e86045c9a54029815600b419b801700020e44014849b21b20bf499d920b1e8e09042fe80ed1212363c036402981560164a3a946d0052482c940402d800a02ac19b801700020e4480f800f1c9a024a012c07f074a02a200bc001002e0094015c73b072e02b2012c0170002054400cc73b074201fa00bc001002e02a41d2839d00fe054405640178156000400b80ad0736038c03f40178156034402180050156054404380950cc603ec1bd81032846003c001885301f2075c26c8257149a598c50786b50d21002e055890b31320c02000c001019201cc00b800b0dee240401280810056044c06f80a508e61cd49d18541018202ec043865d001e00b4056803300fe00d405480d9007a000c00c89d3021e04440b38041008a282c50389c924f606f44f189bb087221cc185821f1e690116173875500d101062d186f910e213a42e182ec8033036453e8cd7003233d41b682e7008a3d5c93d84e516a2086410d89bb09c6265ca7f8143136a02bc43580d6806b003c0728004806702ac1d98484805b15040ce80968057002c000801712be225405d802b01d2003c3b787ef02f500ae00781a7005a090403540258002002c00b8025022613f406f402781561fcc2a44025802e257c0058001112a009468680e8804b000400b800b004a0f5c035800e804b02cc017802701d1002e0558017000203fc06d80fd0056020401980870cba003c005802501a205ca005c0ab000200cc00b80ff12be036c07e802b001e1fbc3b78909066e124c1d380550d3201744308d870132002c25a809f25a100ce00b80ff01b603f44af800100660012015c0ab002e03f406d80ff000200ac00787ef00ae) (ReplayFast.packedGroup 5 0x1fa00ac0030052030c052800701521cec1d180db013a023c0078001002a007c00b80310016001c000805d005619ac02f805b00ae01ac066803510120c1c0a3403580ba00ac02d805700d603342f8866b1d82008402f890b24f215a4ae681790d1d00c606a804d0162021c015865f0101007e00380a900061cec1d180db001e00c4086801e8063001c05480030e760e8c06d80428053001c05480030e760e8c06d800f002e082c00fc9c3010d005e0038042802b003c00180db0e76001c054801500174ec40404003813a023c00380a9001e0004045807f0006038407f80550416070c0568087323a0202001c007001e0004045802500fe027404780a9002e051402281b9005202b4111800b018203dc0968a7314f6340438086ff14fe27e45068aad016a000c08589e906da206c00f810704b5002e000808b0ee21aec0058249014600ac05981af019d00a6007808f002e001c000808b004a01140dc80472aea02742238097038e00d404980c1010200c40148475010d0116003800f0002022c01280a90216270c0aa810d010d005e003800f0002022c012807f013a023c00b8045015a088c025812d03721bec07a404b8002022c00387710d762c0409e4045800e003c000808b004a01540dc4017800e003c000808b004a005c0e1804382aa246a019c05d006655d44848075088e025c06e80d1004236ac6eb805328965bac157849f07d606540ad4041aaea1fbc0328e4d00c201cc06b805d245500fe003800100ba1fbc00e8e4d00ca0f0404c806100e601a201ec05d00661dbc9ea87ef107e2234037911d021220ac3e88fa71982020a01ac90b000e000402e9575011601d404b80dd00f203cc03680050042024c01f80cd2856014c06985f1022e02fc74e40159216001c000805d031600542cd88490bfa026404f80b306e23dea015c5f10cd6031401f402180be015c063401d809e1ff4087809110c2006603980a6802b1dc40d88f1f0bfa199400a811101722dda00bc59f0366243401a80fb019a0114310400b8002022c00b8001001655d400380d100ea111ca5281d3011a0e1200bc90d0085004e000805d00261ddc003890901fa0aac120808500a205dc02c834a80271ddc48385f101ca03f2005c4490552038a003c00100ba004c0528007001e01043f4804b00fd001e0038081001e002c00c802b0026044c002891b004219740434007803a01fc00b800f0002001401e8006802f002c009800f003200ac089800100ba1bdc044809d0b6e001448d801706990226005808f015a004c05281c50e75006600780050026029400580e701d6008400c8095078a021a01bc90100ba)) (q (ReplayFast.packedGroup 4 0x2b403f8223000e011c054866101b264748df808709c61fecc384013800e02a4007802b004e04fa005c0070152003439d80010006003c02e877100c635c4089800a801b02740008003001e1134045800d01c601fc1488b19002603040048141015a3ae431f8a72802b000400780030012001c1e080210dee017408080a100e6014c00a81150412026a00ac6f700ba0f9c1f482af013601dc0ad4013889a0324aba805d0ee23dec07e80130206229c49f819517cd004e3b8805d2aea3dec07e91c3134602da006c0010006113407180c92aea003c003805d00c600bc4be800d2f82035c03580af1ea21a944ac807b06465b3c1168757007621845a5400d800625f40318001089a038c06486f7001e001c006816f032a3dc4430865b02b603b417d82af00e202ba006d57500ba1294b6783291f121a9403580732031000e0028007001e000c05d8013005a00540038013005a003c00180bb001a03fc48d400d8002022caba8023000e01743f78e4d007a0194030804100e6003406b806b0f2a057c30f86210da61a12009c00f0006001c05d8067004a004c00ac0db1235004e0038003001e019c012801300020664011808f007201d4223803301c239340654003811e001c054800f013a000c39d83a30052029400a80ad1582071432a866902fe) (q (ReplayFast.packedGroup 3 0x260018001001e02743ed87e3014a01fc00e80048007001400380a90006003c000805d00161cb4480876f004635c40af800d010e0044004807f002600fc089949a8027000c007800100ba002c396800701521dbc6b8815f1202008c008807f010e47a427e80df2935003602e872d02be014c01b88490032470a005c0050002000c007800700ba003400580090026005c0408d71002a0334080401780260034089800701524ec439d4015801e000402d8113000e02a439d83a30056010a009c0010006002c006800f003a005404c805b002e02042b7895f0025005e0078001001a002c00e80150132136404e80030012) (ReplayFast.packedGroup 1 0x18001014a003c3f4807f000e0012000c00f000a002400180010046007404387ed00fd001e000804f001202f403e858d014e001c01180490035))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438093 : (runProg 6 (evenMask 217) (s2438093,get4 s2438093 0) p2438093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  intro h58 h60 h125 h188
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438093 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z3547,Z875,Z875⟩,⟨Z1511,Z4080,Z1511,Z1511⟩,(R u121 Z2109 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2818,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z996,Z3805,Z996,Z996⟩,⟨Z1613,Z4153,Z1613,Z1613⟩,(R Z2272 u124 124)⟩,⟨⟨Z527,(R u121 Z3036 121),Z527,Z527⟩,⟨(R u71 Z1156 71),Z3940,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,Z2398⟩,⟨⟨(R u70 Z679 70),Z3304,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1365,Z4007,Z1365,Z1365⟩,(R u70 Z1940 70),Z2537⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2733,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z3616,Z905,Z905⟩,⟨Z1531,Z4097,Z1531,Z1531⟩,(R Z2168 u122 122)⟩,⟨⟨(R u65 Z405 65),Z2844,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1037,Z3868,Z1037,Z1037⟩,Z1635,Z2311⟩,⟨⟨Z563,Z3200,Z563,Z563⟩,⟨Z1196,(R Z3957 u42 42),Z1196,Z1196⟩,Z1825,Z2422⟩,⟨⟨(R u71 Z727 71),Z3335,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u60 Z1393 60),Z4028,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u7 Z1974 7),Z2594⟩⟩,⟨⟨⟨Z163,Z2781,Z163,Z163⟩,⟨Z939,Z3683,Z939,Z939⟩,⟨Z1550,(R Z4115 u42 42),Z1550,Z1550⟩,Z2209⟩,⟨⟨Z459,Z2881,Z459,Z459⟩,⟨(R u6 Z1069 6),Z3904,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1685 65),Z2358⟩,⟨⟨Z596,Z3243,Z596,Z596⟩,⟨(R u121 Z1257 121),(R Z3975 u62 62),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1849,Z2458⟩,⟨⟨Z769,Z3386,Z769,Z769⟩,⟨(R Z1426 u124 124),(R Z4046 u62 62),(R Z1426 u124 124),(R Z1426 u124 124)⟩,Z2016,Z2630⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2801,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3756,Z978,Z978⟩,⟨Z1576,(R Z4133 u50 50),Z1576,Z1576⟩,(R u60 Z2233 60)⟩,⟨⟨Z495,Z2902,Z495,Z495⟩,⟨(R u7 Z1116 7),Z3920,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,Z2378⟩,⟨⟨(R Z632 u69 69),(R u60 Z3269 60),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1320 u122 122),Z3991,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1892,Z2480⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3467,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1465,Z4063,Z1465,Z1465⟩,Z2049,(R u60 Z2655 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2698 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3577,Z882,Z882⟩,⟨Z1516,Z4084,Z1516,Z1516⟩,Z2147⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2823,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1000,Z3817,Z1000,Z1000⟩,⟨Z1618,Z4158,Z1618,Z1618⟩,Z2276⟩,⟨⟨Z544,(R u121 Z3040 121),Z544,Z544⟩,⟨Z1168,Z3945,Z1168,Z1168⟩,Z1794,Z2409⟩,⟨⟨(R u7 Z691 7),(R Z3311 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1371,Z4013,Z1371,Z1371⟩,(R u70 Z1947 70),Z2573⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2745,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,Z3620,Z913,Z913⟩,⟨Z1535,(R Z4102 u42 42),Z1535,Z1535⟩,Z2177⟩,⟨⟨(R u65 Z412 65),Z2849,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1045,Z3882,Z1045,Z1045⟩,Z1639,(R Z2323 u125 125)⟩,⟨⟨Z567,(R (R Z3207 u122 122) u125 125),Z567,Z567⟩,⟨Z1204,Z3961,Z1204,Z1204⟩,Z1829,Z2429⟩,⟨⟨Z735,Z3351,Z735,Z735⟩,⟨Z1403,Z4033,Z1403,Z1403⟩,(R u71 Z1988 71),(R (R Z2616 u49 49) u59 59)⟩⟩,⟨⟨⟨Z189,Z2785,Z189,Z189⟩,⟨Z948,Z3696,Z948,Z948⟩,⟨Z1562,(R Z4119 u42 42),Z1562,Z1562⟩,Z2217⟩,⟨⟨Z468,Z2886,Z468,Z468⟩,⟨(R u70 Z1086 70),(R Z3908 u26 26),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1721,Z2362⟩,⟨⟨Z610,Z3247,Z610,Z610⟩,⟨Z1263,Z3979,Z1263,Z1263⟩,Z1860,Z2463⟩,⟨⟨Z777,Z3405,Z777,Z777⟩,⟨Z1436,(R Z4050 u26 26),Z1436,Z1436⟩,Z2023,Z2639⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2805,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z982,Z3760,Z982,Z982⟩,⟨Z1582,Z4139,Z1582,Z1582⟩,(R u60 Z2243 60)⟩,⟨⟨Z506,Z2907,Z506,Z506⟩,⟨(R u7 Z1129 7),(R Z3925 u50 50),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1751,Z2383⟩,⟨⟨(R u6 Z647 6),Z3273,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1344 u25 25) u59 59),Z3995,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R Z1902 u69 69),Z2485⟩,⟨⟨(R u65 Z828 65),Z3488,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1477 u125 125),Z4067,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2060,(R u60 Z2665 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3593,Z892,Z892⟩,⟨Z1520,Z4089,Z1520,Z1520⟩,Z2154⟩,⟨⟨Z368,Z2835,Z368,Z368⟩,⟨Z1004,Z3828,Z1004,Z1004⟩,⟨Z1622,Z4164,Z1622,Z1622⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z552,(R u60 (R u58 Z3064 58) 60),Z552,Z552⟩,⟨Z1181,Z3949,Z1181,Z1181⟩,Z1798,Z2413⟩,⟨⟨(R u7 Z703 7),(R Z3316 u124 124),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1375,Z4017,Z1375,Z1375⟩,Z1952,Z2580⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2751 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3653,Z925,Z925⟩,⟨Z1540,(R Z4106 u50 50),Z1540,Z1540⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z2855,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R Z1054 u69 69),Z3886,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),(R Z2327 u125 125)⟩,⟨⟨Z575,Z3221,Z575,Z575⟩,⟨Z1213,(R Z3965 u50 50),Z1213,Z1213⟩,Z1836,Z2433⟩,⟨⟨Z749,Z3373,Z749,Z749⟩,⟨Z1409,(R Z4037 u42 42),Z1409,Z1409⟩,(R u71 Z1997 71),Z2621⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2790,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z959,Z3721,Z959,Z959⟩,⟨Z1566,Z4124,Z1566,Z1566⟩,Z2221⟩,⟨⟨Z477,Z2891,Z477,Z477⟩,⟨(R u70 Z1095 70),Z3912,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,Z2367⟩,⟨⟨Z618,Z3257,Z618,Z618⟩,⟨Z1303,(R Z3983 u26 26),Z1303,Z1303⟩,Z1879,Z2467⟩,⟨⟨Z786,Z3427,Z786,Z786⟩,⟨(R Z1452 u61 61),(R Z4054 u26 26),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2034,Z2643⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2809,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z3784,Z986,Z986⟩,⟨Z1586,Z4143,Z1586,Z1586⟩,Z2254⟩,⟨⟨Z513,Z2911,Z513,Z513⟩,⟨(R u71 Z1142 71),Z3929,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1760,Z2388⟩,⟨⟨(R u70 Z664 70),(R u60 Z3283 60),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1353,Z3999,Z1353,Z1353⟩,(R u6 Z1909 6),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z835 65),Z3508,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1481,Z4071,Z1481,Z1481⟩,(R u121 Z2093 121),Z2676⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z2725 u49 49) u61 61),Z35,Z35⟩,⟨Z898,Z3603,Z898,Z898⟩,⟨Z1526,Z4093,Z1526,Z1526⟩,(R Z2164 u122 122)⟩,⟨⟨(R u65 Z396 65),Z2839,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1031,Z3832,Z1031,Z1031⟩,Z1629,Z2304⟩,⟨⟨Z556,(R u60 (R u58 Z3068 58) 60),Z556,Z556⟩,⟨Z1190,Z3953,Z1190,Z1190⟩,Z1820,Z2418⟩,⟨⟨(R u71 Z720 71),Z3320,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1383,Z4022,Z1383,Z1383⟩,(R u7 Z1967 7),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z3660,Z931,Z931⟩,⟨Z1545,(R Z4111 u62 62),Z1545,Z1545⟩,Z2202⟩,⟨⟨Z451,Z2859,Z451,Z451⟩,⟨(R u6 Z1060 6),Z3899,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2333⟩,⟨⟨Z579,(R (R Z3234 u59 59) u61 61),Z579,Z579⟩,⟨(R u121 Z1249 121),Z3969,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1842,Z2446⟩,⟨⟨Z760,Z3380,Z760,Z760⟩,⟨Z1418,(R Z4041 u50 50),Z1418,Z1418⟩,(R u71 Z2003 71),Z2626⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2794,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z974,Z3735,Z974,Z974⟩,⟨Z1571,Z4128,Z1571,Z1571⟩,(R u60 Z2229 60)⟩,⟨⟨Z484,Z2896,Z484,Z484⟩,⟨(R u70 Z1102 70),Z3916,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,Z2372⟩,⟨⟨(R Z627 u69 69),(R Z3261 u125 125),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z3987,Z1312,Z1312⟩,Z1884,Z2473⟩,⟨⟨Z791,Z3436,Z791,Z791⟩,⟨Z1457,(R Z4058 u26 26),Z1457,Z1457⟩,Z2042,Z2647⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2813,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z3791,Z990,Z990⟩,⟨Z1598,(R Z4148 u50 50),Z1598,Z1598⟩,Z2262⟩,⟨⟨Z522,(R u121 Z2942 121),Z522,Z522⟩,⟨(R u71 Z1150 71),(R Z3935 u62 62),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1775,Z2393⟩,⟨⟨(R u70 Z673 70),Z3294,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1357,Z4003,Z1357,Z1357⟩,(R u6 Z1921 6),(R u121 Z2528 121)⟩,⟨⟨Z846,Z3515,Z846,Z846⟩,⟨(R (R Z1507 u26 26) u62 62),Z4076,(R (R Z1507 u26 26) u62 62),(R (R Z1507 u26 26) u62 62)⟩,(R u121 Z2102 121),Z2683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2694 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3572,Z876,Z876⟩,⟨Z1512,Z4081,Z1512,Z1512⟩,Z2112⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2819,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z997,Z3806,Z997,Z997⟩,⟨Z1614,Z4154,Z1614,Z1614⟩,(R Z2273 u124 124)⟩,⟨⟨Z533,(R u121 Z3037 121),Z533,Z533⟩,⟨Z1158,Z3942,Z1158,Z1158⟩,Z1784,Z2399⟩,⟨⟨Z682,Z3305,Z682,Z682⟩,⟨Z1366,Z4008,Z1366,Z1366⟩,(R u70 Z1941 70),Z2568⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2736,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z907,Z3617,Z907,Z907⟩,⟨Z1532,Z4098,Z1532,Z1532⟩,(R Z2169 u122 122)⟩,⟨⟨(R u65 Z408 65),Z2845,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1039,Z3875,Z1039,Z1039⟩,Z1636,Z2313⟩,⟨⟨Z564,Z3204,Z564,Z564⟩,⟨Z1198,(R Z3958 u42 42),Z1198,Z1198⟩,Z1826,Z2424⟩,⟨⟨(R u71 Z729 71),Z3337,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u60 Z1394 60),(R Z4030 u62 62),(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u7 Z1976 7),Z2600⟩⟩,⟨⟨⟨Z164,Z2782,Z164,Z164⟩,⟨Z942,Z3686,Z942,Z942⟩,⟨Z1552,(R (R Z4116 u42 42) u50 50),Z1552,Z1552⟩,Z2211⟩,⟨⟨Z460,Z2883,Z460,Z460⟩,⟨(R u6 Z1071 6),Z3905,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1687,Z2359⟩,⟨⟨Z599,Z3244,Z599,Z599⟩,⟨(R u121 Z1258 121),(R Z3976 u62 62),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1850,Z2460⟩,⟨⟨Z771,Z3390,Z771,Z771⟩,⟨(R Z1427 u124 124),Z4047,(R Z1427 u124 124),(R Z1427 u124 124)⟩,Z2017,Z2633⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2802,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z3757,Z979,Z979⟩,⟨Z1578,Z4134,Z1578,Z1578⟩,(R u60 Z2240 60)⟩,⟨⟨Z501,Z2903,Z501,Z501⟩,⟨(R u7 Z1118 7),Z3922,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,Z2379⟩,⟨⟨Z633,(R u60 Z3270 60),Z633,Z633⟩,⟨(R Z1321 u122 122),Z3992,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1895,Z2482⟩,⟨⟨(R u65 Z821 65),Z3469,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1466,Z4064,Z1466,Z1466⟩,Z2051,(R u60 Z2656 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2699 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3578,Z884,Z884⟩,⟨Z1517,Z4085,Z1517,Z1517⟩,Z2148⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2824,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1001,Z3823,Z1001,Z1001⟩,⟨Z1619,(R Z4160 u62 62),Z1619,Z1619⟩,Z2278⟩,⟨⟨Z548,(R u121 Z3041 121),Z548,Z548⟩,⟨Z1170,Z3946,Z1170,Z1170⟩,Z1795,Z2410⟩,⟨⟨(R u7 Z694 7),(R Z3312 u124 124),(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1372,Z4014,Z1372,Z1372⟩,(R u70 Z1949 70),Z2574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2747 u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,Z3623,Z916,Z916⟩,⟨Z1536,Z4103,Z1536,Z1536⟩,Z2179⟩,⟨⟨Z417,Z2850,Z417,Z417⟩,⟨Z1048,Z3883,Z1048,Z1048⟩,Z1640,Z2324⟩,⟨⟨Z568,(R (R Z3209 u122 122) u125 125),Z568,Z568⟩,⟨Z1207,Z3962,Z1207,Z1207⟩,Z1831,Z2430⟩,⟨⟨Z739,Z3352,Z739,Z739⟩,⟨Z1404,Z4034,Z1404,Z1404⟩,(R u71 Z1991 71),(R (R Z2618 u49 49) u59 59)⟩⟩,⟨⟨⟨Z190,Z2786,Z190,Z190⟩,⟨Z949,Z3716,Z949,Z949⟩,⟨Z1563,(R (R Z4121 u42 42) u62 62),Z1563,Z1563⟩,Z2218⟩,⟨⟨Z469,Z2887,Z469,Z469⟩,⟨(R u70 Z1089 70),Z3909,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1722,Z2363⟩,⟨⟨Z612,Z3254,Z612,Z612⟩,⟨Z1297,Z3980,Z1297,Z1297⟩,Z1866,Z2464⟩,⟨⟨Z778,Z3413,Z778,Z778⟩,⟨Z1442,(R Z4051 u26 26),Z1442,Z1442⟩,Z2025,Z2640⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2806,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z983,Z3761,Z983,Z983⟩,⟨Z1583,(R Z4140 u50 50),Z1583,Z1583⟩,Z2250⟩,⟨⟨Z507,Z2908,Z507,Z507⟩,⟨(R u7 Z1130 7),(R Z3926 u50 50),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,Z2384⟩,⟨⟨(R u6 Z648 6),Z3274,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1345 u25 25) u59 59),Z3996,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R Z1903 u69 69),Z2486⟩,⟨⟨(R u65 Z830 65),Z3491,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1478 u125 125),Z4068,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2061,Z2666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3594,Z894,Z894⟩,⟨Z1522,Z4090,Z1522,Z1522⟩,Z2156⟩,⟨⟨(R u1 Z373 1),Z2836,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1013,Z3829,Z1013,Z1013⟩,⟨Z1623,(R Z4167 u62 62),Z1623,Z1623⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z553,(R u60 (R u58 Z3065 58) 60),Z553,Z553⟩,⟨Z1184,Z3950,Z1184,Z1184⟩,Z1799,Z2414⟩,⟨⟨Z709,Z3317,Z709,Z709⟩,⟨Z1380,Z4019,Z1380,Z1380⟩,Z1958,Z2583⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2752 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z3654,Z926,Z926⟩,⟨Z1541,Z4107,Z1541,Z1541⟩,(R Z2195 u59 59)⟩,⟨⟨(R (R Z447 u26 26) u42 42),Z2856,(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,⟨(R Z1055 u69 69),Z3895,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),(R Z2328 u125 125)⟩,⟨⟨Z576,Z3231,Z576,Z576⟩,⟨Z1214,(R Z3966 u50 50),Z1214,Z1214⟩,Z1837,Z2434⟩,⟨⟨Z752,Z3375,Z752,Z752⟩,⟨Z1412,Z4038,Z1412,Z1412⟩,(R u71 Z1999 71),Z2623⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2791,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z961,Z3722,Z961,Z961⟩,⟨Z1567,(R Z4125 u50 50),Z1567,Z1567⟩,Z2222⟩,⟨⟨Z478,Z2892,Z478,Z478⟩,⟨(R u70 Z1097 70),Z3913,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1730,Z2368⟩,⟨⟨Z619,(R Z3258 u125 125),Z619,Z619⟩,⟨Z1306,(R Z3984 u26 26),Z1306,Z1306⟩,Z1880,Z2468⟩,⟨⟨Z787,Z3432,Z787,Z787⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z4055 u26 26),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2035,Z2644⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2810,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z987,Z3786,Z987,Z987⟩,⟨Z1587,(R Z4145 u62 62),Z1587,Z1587⟩,Z2256⟩,⟨⟨Z516,(R u121 Z2936 121),Z516,Z516⟩,⟨(R u71 Z1144 71),Z3930,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1763,Z2389⟩,⟨⟨(R u70 Z667 70),Z3284,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1354,Z4000,Z1354,Z1354⟩,(R u6 Z1914 6),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z837 65),Z3509,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1483,Z4072,Z1483,Z1483⟩,(R u121 Z2096 121),Z2677⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2726 u49 49) u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z3613,Z900,Z900⟩,⟨Z1528,Z4094,Z1528,Z1528⟩,Z2165⟩,⟨⟨(R u65 Z399 65),Z2840,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1032,Z3854,Z1032,Z1032⟩,Z1631,Z2306⟩,⟨⟨Z557,(R (R u60 (R Z3077 u59 59) 60) u188 188),Z557,Z557⟩,⟨Z1191,Z3954,Z1191,Z1191⟩,Z1821,Z2419⟩,⟨⟨(R u71 Z721 71),Z3321,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u60 Z1384 60),Z4023,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u7 Z1968 7),(R Z2591 u122 122)⟩⟩,⟨⟨⟨Z141,(R (R Z2778 u50 50) u62 62),Z141,Z141⟩,⟨Z933,Z3661,Z933,Z933⟩,⟨Z1546,Z4112,Z1546,Z1546⟩,Z2203⟩,⟨⟨Z453,Z2865,Z453,Z453⟩,⟨(R u6 Z1063 6),Z3900,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1681 65),(R (R Z2354 u42 42) u62 62)⟩,⟨⟨Z580,(R Z3236 u59 59),Z580,Z580⟩,⟨(R u121 Z1251 121),Z3970,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1846,Z2450⟩,⟨⟨Z761,Z3382,Z761,Z761⟩,⟨(R Z1423 u124 124),Z4042,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R u71 Z2004 71),Z2627⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2796,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3737,Z975,Z975⟩,⟨Z1572,(R Z4130 u62 62),Z1572,Z1572⟩,Z2230⟩,⟨⟨Z487,Z2899,Z487,Z487⟩,⟨(R u70 Z1103 70),(R Z3917 u42 42),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1741,Z2374⟩,⟨⟨(R Z628 u69 69),Z3262,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1317 u122 122),Z3988,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1886,Z2476⟩,⟨⟨Z792,Z3437,Z792,Z792⟩,⟨Z1459,(R Z4059 u26 26),Z1459,Z1459⟩,Z2043,(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2814,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z991,Z3792,Z991,Z991⟩,⟨Z1609,(R Z4149 u50 50),Z1609,Z1609⟩,Z2264⟩,⟨⟨Z524,(R u121 Z2943 121),Z524,Z524⟩,⟨(R u71 Z1152 71),(R Z3936 u62 62),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,Z2394⟩,⟨⟨(R u70 Z674 70),Z3298,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1358,Z4004,Z1358,Z1358⟩,(R u6 Z1925 6),(R u121 Z2529 121)⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3539,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,⟨Z1508,Z4077,Z1508,Z1508⟩,(R u121 Z2104 121),Z2685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z2695 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3574,Z878,Z878⟩,⟨Z1513,Z4082,Z1513,Z1513⟩,Z2144⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2820,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z998,Z3810,Z998,Z998⟩,⟨Z1615,(R Z4156 u62 62),Z1615,Z1615⟩,(R Z2274 u124 124)⟩,⟨⟨Z535,(R u121 Z3038 121),Z535,Z535⟩,⟨Z1163,Z3943,Z1163,Z1163⟩,Z1786,Z2401⟩,⟨⟨Z686,Z3306,Z686,Z686⟩,⟨Z1369,(R Z4011 u62 62),Z1369,Z1369⟩,(R u70 Z1944 70),Z2570⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2739,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z909,Z3618,Z909,Z909⟩,⟨Z1533,(R Z4100 u62 62),Z1533,Z1533⟩,Z2170⟩,⟨⟨(R u65 Z409 65),Z2846,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1041,Z3880,Z1041,Z1041⟩,Z1637,Z2317⟩,⟨⟨Z565,(R (R Z3205 u122 122) u125 125),Z565,Z565⟩,⟨Z1200,Z3959,Z1200,Z1200⟩,Z1827,Z2425⟩,⟨⟨(R u71 Z730 71),Z3339,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u60 Z1395 60),Z4031,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u7 Z1978 7),Z2601⟩⟩,⟨⟨⟨Z187,Z2783,Z187,Z187⟩,⟨Z945,Z3689,Z945,Z945⟩,⟨Z1553,(R Z4117 u42 42),Z1553,Z1553⟩,Z2213⟩,⟨⟨Z463,Z2884,Z463,Z463⟩,⟨(R u6 Z1073 6),Z3906,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,Z2360⟩,⟨⟨Z607,Z3245,Z607,Z607⟩,⟨(R u121 Z1260 121),Z3977,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1851,Z2461⟩,⟨⟨Z772,Z3401,Z772,Z772⟩,⟨Z1428,(R Z4048 u26 26),Z1428,Z1428⟩,Z2019,Z2637⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2803,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z3758,Z980,Z980⟩,⟨Z1579,Z4136,Z1579,Z1579⟩,Z2241⟩,⟨⟨Z503,Z2904,Z503,Z503⟩,⟨(R u7 Z1122 7),Z3923,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1748,Z2381⟩,⟨⟨(R u6 Z635 6),(R u60 Z3271 60),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1322,(R Z3993 u42 42),Z1322,Z1322⟩,(R Z1900 u69 69),Z2483⟩,⟨⟨(R u65 Z824 65),Z3472,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1468,Z4065,Z1468,Z1468⟩,Z2054,Z2657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2700,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3579,Z886,Z886⟩,⟨Z1518,Z4086,Z1518,Z1518⟩,Z2150⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2833,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1002,Z3826,Z1002,Z1002⟩,⟨Z1620,Z4161,Z1620,Z1620⟩,Z2285⟩,⟨⟨Z550,(R Z3050 u124 124),Z550,Z550⟩,⟨Z1172,(R Z3947 u26 26),Z1172,Z1172⟩,Z1796,Z2411⟩,⟨⟨(R u7 Z697 7),(R Z3313 u124 124),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1373,Z4015,Z1373,Z1373⟩,(R u70 Z1950 70),Z2577⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2748 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z3625,Z919,Z919⟩,⟨Z1537,Z4104,Z1537,Z1537⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨Z421,Z2853,Z421,Z421⟩,⟨(R Z1051 u69 69),Z3884,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),(R Z2325 u125 125)⟩,⟨⟨Z569,(R Z3210 u122 122),Z569,Z569⟩,⟨Z1210,Z3963,Z1210,Z1210⟩,Z1832,Z2431⟩,⟨⟨Z745,Z3353,Z745,Z745⟩,⟨Z1406,Z4035,Z1406,Z1406⟩,(R u71 Z1993 71),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2787,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z950,Z3718,Z950,Z950⟩,⟨Z1564,(R Z4122 u42 42),Z1564,Z1564⟩,Z2219⟩,⟨⟨Z472,Z2888,Z472,Z472⟩,⟨(R u70 Z1091 70),Z3910,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,Z2365⟩,⟨⟨Z613,Z3255,Z613,Z613⟩,⟨Z1300,Z3981,Z1300,Z1300⟩,Z1869,Z2465⟩,⟨⟨Z781,Z3415,Z781,Z781⟩,⟨(R (R Z1450 u25 25) u61 61),(R (R Z4052 u26 26) u42 42),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2028,Z2641⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2807,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z984,Z3762,Z984,Z984⟩,⟨Z1584,Z4141,Z1584,Z1584⟩,Z2251⟩,⟨⟨Z510,Z2909,Z510,Z510⟩,⟨Z1132,Z3927,Z1132,Z1132⟩,Z1754,Z2385⟩,⟨⟨(R u6 Z653 6),(R u60 Z3281 60),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1346 u25 25) u59 59),Z3997,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R Z1904 u69 69),Z2487⟩,⟨⟨(R u65 Z832 65),Z3498,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1479 u125 125),Z4069,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2062,(R u60 Z2667 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2721 u49 49) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3596,Z896,Z896⟩,⟨Z1523,(R Z4091 u42 42),Z1523,Z1523⟩,Z2158⟩,⟨⟨(R u1 Z379 1),Z2837,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1019,Z3830,Z1019,Z1019⟩,Z1626,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z554,(R u60 (R u58 Z3066 58) 60),Z554,Z554⟩,⟨Z1186,Z3951,Z1186,Z1186⟩,Z1804,Z2415⟩,⟨⟨(R u71 Z714 71),Z3318,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1381,Z4020,Z1381,Z1381⟩,(R u7 Z1962 7),Z2586⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z3656,Z928,Z928⟩,⟨Z1543,Z4108,Z1543,Z1543⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨Z448,Z2857,Z448,Z448⟩,⟨(R Z1056 u69 69),Z3896,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1675 65),Z2329⟩,⟨⟨Z577,(R (R Z3232 u59 59) u61 61),Z577,Z577⟩,⟨Z1215,Z3967,Z1215,Z1215⟩,Z1839,Z2435⟩,⟨⟨Z755,Z3376,Z755,Z755⟩,⟨Z1413,Z4039,Z1413,Z1413⟩,(R u71 Z2000 71),Z2624⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2792,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z972,Z3724,Z972,Z972⟩,⟨Z1569,Z4126,Z1569,Z1569⟩,Z2223⟩,⟨⟨Z480,Z2893,Z480,Z480⟩,⟨(R u70 Z1099 70),Z3914,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,Z2369⟩,⟨⟨Z622,(R Z3259 u125 125),Z622,Z622⟩,⟨Z1307,Z3985,Z1307,Z1307⟩,Z1881,Z2469⟩,⟨⟨Z789,Z3433,Z789,Z789⟩,⟨(R (R Z1454 u25 25) u61 61),(R (R Z4056 u26 26) u50 50),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2038,Z2645⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2811,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z3787,Z988,Z988⟩,⟨Z1593,Z4146,Z1593,Z1593⟩,Z2258⟩,⟨⟨Z519,(R u121 Z2937 121),Z519,Z519⟩,⟨(R u71 Z1146 71),Z3931,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1773,Z2390⟩,⟨⟨(R u70 Z668 70),Z3292,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1355,(R Z4001 u50 50),Z1355,Z1355⟩,(R u6 Z1918 6),(R u121 Z2523 121)⟩,⟨⟨Z840,Z3510,Z840,Z840⟩,⟨Z1484,Z4073,Z1484,Z1484⟩,(R u121 Z2098 121),Z2679⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2729,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3614,Z902,Z902⟩,⟨Z1529,(R Z4095 u50 50),Z1529,Z1529⟩,(R Z2166 u122 122)⟩,⟨⟨(R u65 Z402 65),Z2841,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1034,Z3861,Z1034,Z1034⟩,Z1633,Z2307⟩,⟨⟨Z559,Z3198,Z559,Z559⟩,⟨Z1193,Z3955,Z1193,Z1193⟩,Z1823,Z2420⟩,⟨⟨(R u71 Z723 71),Z3328,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u60 Z1385 60),Z4024,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u7 Z1971 7),(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z161,(R (R Z2779 u50 50) u62 62),Z161,Z161⟩,⟨Z935,Z3663,Z935,Z935⟩,⟨Z1547,(R Z4113 u42 42),Z1547,Z1547⟩,Z2205⟩,⟨⟨Z454,Z2878,Z454,Z454⟩,⟨(R u6 Z1065 6),Z3902,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1682 65),Z2356⟩,⟨⟨Z583,(R (R Z3237 u59 59) u61 61),Z583,Z583⟩,⟨(R u121 Z1252 121),Z3971,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1847,Z2453⟩,⟨⟨Z763,Z3384,Z763,Z763⟩,⟨(R Z1424 u124 124),Z4043,(R Z1424 u124 124),(R Z1424 u124 124)⟩,Z2005,Z2628⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2797,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3739,Z976,Z976⟩,⟨Z1573,Z4131,Z1573,Z1573⟩,(R u60 Z2231 60)⟩,⟨⟨Z490,Z2900,Z490,Z490⟩,⟨Z1105,(R Z3918 u42 42),Z1105,Z1105⟩,Z1742,Z2376⟩,⟨⟨(R Z630 u69 69),(R Z3263 u125 125),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1318 u122 122),Z3989,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1889,Z2478⟩,⟨⟨(R u1 Z798 1),Z3439,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1460,(R (R Z4061 u26 26) u62 62),Z1460,Z1460⟩,Z2045,Z2653⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2815,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z993,Z3801,Z993,Z993⟩,⟨Z1610,(R (R Z4151 u50 50) u62 62),Z1610,Z1610⟩,Z2267⟩,⟨⟨Z525,(R u121 Z2944 121),Z525,Z525⟩,⟨(R u71 Z1153 71),Z3937,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,Z2395⟩,⟨⟨(R u70 Z676 70),Z3299,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1359,Z4005,Z1359,Z1359⟩,(R u70 Z1935 70),(R u121 Z2531 121)⟩,⟨⟨Z872,Z3545,Z872,Z872⟩,⟨Z1509,Z4078,Z1509,Z1509⟩,(R u121 Z2106 121),Z2686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z2697 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3575,Z880,Z880⟩,⟨Z1514,(R Z4083 u50 50),Z1514,Z1514⟩,Z2145⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2821,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z999,Z3813,Z999,Z999⟩,⟨Z1617,Z4157,Z1617,Z1617⟩,(R Z2275 u124 124)⟩,⟨⟨Z536,(R u121 Z3039 121),Z536,Z536⟩,⟨Z1167,Z3944,Z1167,Z1167⟩,Z1789,Z2404⟩,⟨⟨(R u7 Z688 7),Z3310,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1370,(R Z4012 u62 62),Z1370,Z1370⟩,(R u70 Z1946 70),Z2571⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2742,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,Z3619,Z911,Z911⟩,⟨Z1534,Z4101,Z1534,Z1534⟩,Z2175⟩,⟨⟨(R u65 Z411 65),Z2847,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1043,Z3881,Z1043,Z1043⟩,Z1638,Z2320⟩,⟨⟨Z566,(R (R Z3206 u122 122) u125 125),Z566,Z566⟩,⟨Z1202,Z3960,Z1202,Z1202⟩,Z1828,Z2427⟩,⟨⟨(R u71 Z732 71),Z3341,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1402,(R Z4032 u26 26),Z1402,Z1402⟩,Z1979,(R (R Z2615 u49 49) u59 59)⟩⟩,⟨⟨⟨Z188,Z2784,Z188,Z188⟩,⟨Z947,Z3690,Z947,Z947⟩,⟨Z1561,(R Z4118 u42 42),Z1561,Z1561⟩,Z2214⟩,⟨⟨Z466,Z2885,Z466,Z466⟩,⟨(R u6 Z1077 6),(R Z3907 u26 26),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1720,Z2361⟩,⟨⟨Z609,Z3246,Z609,Z609⟩,⟨(R u121 Z1261 121),Z3978,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,Z2462⟩,⟨⟨Z775,Z3403,Z775,Z775⟩,⟨Z1431,(R Z4049 u26 26),Z1431,Z1431⟩,Z2022,Z2638⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2804,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z3759,Z981,Z981⟩,⟨Z1581,(R Z4138 u62 62),Z1581,Z1581⟩,(R u60 Z2242 60)⟩,⟨⟨Z504,Z2906,Z504,Z504⟩,⟨(R u7 Z1127 7),Z3924,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,Z2382⟩,⟨⟨(R u6 Z644 6),Z3272,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1330,(R Z3994 u42 42),Z1330,Z1330⟩,(R Z1901 u69 69),Z2484⟩,⟨⟨(R u65 Z826 65),Z3479,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1476 u125 125),(R Z4066 u42 42),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2059,(R u60 Z2664 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2703,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3591,Z889,Z889⟩,⟨Z1519,(R Z4088 u62 62),Z1519,Z1519⟩,Z2152⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2834,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1003,Z3827,Z1003,Z1003⟩,⟨Z1621,(R Z4163 u62 62),Z1621,Z1621⟩,Z2291⟩,⟨⟨Z551,(R u60 (R u58 Z3063 58) 60),Z551,Z551⟩,⟨Z1178,(R Z3948 u26 26),Z1178,Z1178⟩,Z1797,Z2412⟩,⟨⟨(R u7 Z700 7),(R Z3315 u124 124),(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1374,(R Z4016 u26 26),Z1374,Z1374⟩,(R u70 Z1951 70),Z2579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2750 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,Z3652,Z924,Z924⟩,⟨Z1538,Z4105,Z1538,Z1538⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨Z422,Z2854,Z422,Z422⟩,⟨(R Z1053 u69 69),Z3885,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1661 u41 41) u49 49),(R Z2326 u125 125)⟩,⟨⟨Z574,Z3211,Z574,Z574⟩,⟨Z1212,Z3964,Z1212,Z1212⟩,Z1833,Z2432⟩,⟨⟨Z746,Z3372,Z746,Z746⟩,⟨Z1407,Z4036,Z1407,Z1407⟩,(R u71 Z1994 71),(R (R Z2620 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2788,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z3719,Z951,Z951⟩,⟨Z1565,Z4123,Z1565,Z1565⟩,Z2220⟩,⟨⟨Z474,Z2890,Z474,Z474⟩,⟨(R u70 Z1093 70),Z3911,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,Z2366⟩,⟨⟨Z616,Z3256,Z616,Z616⟩,⟨Z1301,Z3982,Z1301,Z1301⟩,(R Z1875 u5 5),Z2466⟩,⟨⟨Z784,Z3422,Z784,Z784⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4053 u26 26),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2033,Z2642⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2808,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z985,Z3763,Z985,Z985⟩,⟨Z1585,Z4142,Z1585,Z1585⟩,Z2253⟩,⟨⟨Z512,Z2910,Z512,Z512⟩,⟨(R u71 Z1139 71),Z3928,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1758,Z2386⟩,⟨⟨(R u70 Z661 70),(R u60 Z3282 60),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1347 u59 59),Z3998,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1905,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z834 65),Z3501,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1480 u125 125),(R Z4070 u50 50),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2063,Z2674⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2722 u49 49) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z3602,Z897,Z897⟩,⟨Z1525,Z4092,Z1525,Z1525⟩,Z2161⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2838,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1022,Z3831,Z1022,Z1022⟩,Z1628,Z2303⟩,⟨⟨Z555,(R u60 (R u58 Z3067 58) 60),Z555,Z555⟩,⟨Z1187,Z3952,Z1187,Z1187⟩,Z1805,Z2416⟩,⟨⟨(R u71 Z717 71),Z3319,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u60 Z1382 60),(R Z4021 u42 42),(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u7 Z1965 7),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,Z3658,Z929,Z929⟩,⟨Z1544,Z4109,Z1544,Z1544⟩,Z2201⟩,⟨⟨Z450,Z2858,Z450,Z450⟩,⟨Z1057,Z3898,Z1057,Z1057⟩,(R u65 Z1676 65),Z2331⟩,⟨⟨Z578,(R (R Z3233 u59 59) u61 61),Z578,Z578⟩,⟨(R u121 Z1246 121),Z3968,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1841,Z2440⟩,⟨⟨Z758,Z3378,Z758,Z758⟩,⟨Z1415,Z4040,Z1415,Z1415⟩,(R u71 Z2002 71),Z2625⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2793,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z973,Z3733,Z973,Z973⟩,⟨Z1570,Z4127,Z1570,Z1570⟩,Z2228⟩,⟨⟨Z481,Z2895,Z481,Z481⟩,⟨(R u70 Z1100 70),Z3915,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1733,Z2371⟩,⟨⟨Z625,(R Z3260 u125 125),Z625,Z625⟩,⟨Z1309,Z3986,Z1309,Z1309⟩,Z1883,Z2470⟩,⟨⟨Z790,Z3434,Z790,Z790⟩,⟨Z1456,(R Z4057 u26 26),Z1456,Z1456⟩,Z2039,Z2646⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2812,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z989,Z3789,Z989,Z989⟩,⟨Z1595,(R Z4147 u50 50),Z1595,Z1595⟩,Z2260⟩,⟨⟨Z521,(R u121 Z2938 121),Z521,Z521⟩,⟨(R u71 Z1148 71),Z3932,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,Z2392⟩,⟨⟨(R u70 Z670 70),Z3293,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1356,(R Z4002 u50 50),Z1356,Z1356⟩,(R u6 Z1920 6),(R u121 Z2525 121)⟩,⟨⟨Z845,Z3512,Z845,Z845⟩,⟨(R (R Z1506 u26 26) u62 62),(R Z4075 u62 62),(R (R Z1506 u26 26) u62 62),(R (R Z1506 u26 26) u62 62)⟩,(R u121 Z2100 121),Z2680⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2730,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z3615,Z903,Z903⟩,⟨Z1530,Z4096,Z1530,Z1530⟩,(R Z2167 u122 122)⟩,⟨⟨(R u65 Z403 65),Z2843,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1035,Z3866,Z1035,Z1035⟩,Z1634,Z2309⟩,⟨⟨Z562,Z3199,Z562,Z562⟩,⟨Z1194,Z3956,Z1194,Z1194⟩,Z1824,Z2421⟩,⟨⟨(R u71 Z726 71),Z3333,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1392,(R Z4025 u50 50),Z1392,Z1392⟩,(R u7 Z1973 7),(R Z2593 u122 122)⟩⟩,⟨⟨⟨Z162,Z2780,Z162,Z162⟩,⟨Z937,Z3670,Z937,Z937⟩,⟨Z1549,(R Z4114 u42 42),Z1549,Z1549⟩,Z2206⟩,⟨⟨Z457,Z2880,Z457,Z457⟩,⟨(R u6 Z1067 6),Z3903,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1684 65),Z2357⟩,⟨⟨Z590,Z3242,Z590,Z590⟩,⟨(R u121 Z1255 121),Z3972,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1848,Z2456⟩,⟨⟨Z768,Z3385,Z768,Z768⟩,⟨(R Z1425 u124 124),Z4044,(R Z1425 u124 124),(R Z1425 u124 124)⟩,Z2011,Z2629⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2800,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3749,Z977,Z977⟩,⟨Z1575,Z4132,Z1575,Z1575⟩,Z2232⟩,⟨⟨Z493,Z2901,Z493,Z493⟩,⟨(R u7 Z1113 7),Z3919,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1743,Z2377⟩,⟨⟨(R Z631 u69 69),Z3264,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1319 u122 122),Z3990,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1890,Z2479⟩,⟨⟨(R u1 Z804 1),Z3463,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1462,(R Z4062 u26 26),Z1462,Z1462⟩,Z2048,Z2654⟩⟩,⟨⟨⟨Z315,Z2817,Z315,Z315⟩,⟨Z995,Z3803,Z995,Z995⟩,⟨Z1612,(R Z4152 u50 50),Z1612,Z1612⟩,(R Z2270 u124 124)⟩,⟨⟨Z526,(R (R (R u121 Z2945 121) u122 122) u125 125),Z526,Z526⟩,⟨(R u71 Z1155 71),Z3938,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,Z2396⟩,⟨⟨(R u70 Z677 70),Z3300,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1360,Z4006,Z1360,Z1360⟩,(R u70 Z1938 70),(R u121 Z2532 121)⟩,⟨⟨Z873,Z3546,Z873,Z873⟩,⟨Z1510,(R Z4079 u42 42),Z1510,Z1510⟩,(R u121 Z2107 121),Z2689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438093 ok2438093)
