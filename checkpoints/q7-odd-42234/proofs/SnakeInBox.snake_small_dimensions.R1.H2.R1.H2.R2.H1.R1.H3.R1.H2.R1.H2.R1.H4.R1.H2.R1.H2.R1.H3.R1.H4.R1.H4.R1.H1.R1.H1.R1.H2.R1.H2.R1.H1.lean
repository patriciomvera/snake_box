import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424531) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6789194545579406164104) (lf 116559507521576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834058006599) (lf 8302034753247350751392)) (node (node (lf 1450129) (lf 3178833) (lf 1450129) (lf 1450129)) (node (lf 35737416622121) (lf 12885934144) (lf 35737416622121) (lf 35737416622121)) (lf 14832738507) (lf 130307900137643)) (node (node (lf 1269787) (lf 1089553) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 16644030584) (lf 136901614297269) (lf 136901614297269)) (lf 1540279456911376406) (lf 132507192107185)) (node (node (lf 106113677910169) (lf 15704580202) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956087) (lf 68725987057755) (lf 1720445434923434078))) (node (node (node (lf 1122437) (lf 3408169) (lf 1122437) (lf 1122437)) (node (lf 129204227498147) (lf 117659824472116) (lf 129204227498147) (lf 129204227498147)) (lf 8486466157489772093574) (lf 16040911015)) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (node (lf 7084346957107568115856) (lf 128657088397396) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449731143) (lf 62129722662989)) (node (node (lf 981871590655615122) (lf 14227767301) (lf 981871590655615122) (lf 981871590655615122)) (lf 9150449853405433495704) (lf 48934106505241) (lf 9445818463007429755056)) (node (node (lf 93469629776035) (lf 12482723857) (lf 93469629776035) (lf 93469629776035)) (lf 860289795624386718) (lf 139103322218709) (lf 70927023611969))) (node (node (node (lf 110512261243017) (lf 3473719) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686315) (lf 123157516910646) (lf 11879686315) (lf 11879686315)) (lf 8560226109437932765320) (lf 62129454227497)) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (node (lf 1396149973103861798) (lf 126458467762266) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 53331750395977) (lf 1957999)) (node (node (lf 14832378013) (lf 16912449541) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 136903762043081) (lf 1761463)) (node (node (lf 30239724216359) (lf 15436226662) (lf 30239724216359) (lf 30239724216359)) (lf 141300197728433) (lf 69825498701911) (lf 141303956250817))) (node (node (node (lf 9961593105864873607174) (lf 3547567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449468967) (lf 128655343566906) (lf 7449468967) (lf 7449468967)) (lf 129206509461699) (lf 132506789159081)) (node (node (lf 84628054252196339615170568) (lf 3219847) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524816023607) (lf 16643981412) (lf 66524816023607) (lf 66524816023607)) (lf 8855446076609906933904) (lf 132507192058063)) (node (node (lf 14966595743) (lf 12886007872) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 52232909840411) (lf 1153058409375531192)) (node (node (lf 8486322024707362447494) (lf 116558433779736) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1613893) (lf 1008928926708973726) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123400) (lf 11275108392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687883331) (lf 9445746396616225063072)) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446953) (lf 13422592072) (lf 62126769446953) (lf 62126769446953)) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 50031738707987) (lf 11274616837) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703145) (lf 14967054551) (lf 141303419347177)) (node (node (lf 123705863938201) (lf 16644104312) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705583) (lf 53332555767837) (lf 14093889002892771967038))) (node (node (node (lf 73735) (lf 3162411) (lf 73735) (lf 73735)) (node (lf 129205167055019) (lf 126455917625396) (lf 129205167055019) (lf 129205167055019)) (lf 99135754527527676485877828) (lf 62129454243941)) (node (node (lf 117110136316053) (lf 3490145) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 14228111444) (lf 1482805) (lf 1482805)) (lf 14966989007) (lf 139104396091627)) (node (node (lf 1286173) (lf 14630821978) (lf 1286173) (lf 1286173)) (lf 1414164371881811994) (lf 53332287332377) (lf 991285)) (node (node (lf 88253503491431971867082756) (lf 13422960712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 96716463925156082222497824) (lf 139103053717709) (lf 70926889394241))) (node (node (node (lf 237585) (lf 3391803) (lf 237585) (lf 237585)) (node (lf 11879686309) (lf 131953610063926) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 66528037642313)) (node (node (lf 100615582834835) (lf 3441009) (lf 100615582834835) (lf 100615582834835)) (node (lf 1396149973036613654) (lf 138553095848026) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 101553901283135817486237712) (lf 62129856897103)) (node (node (lf 8117414157133615939732) (lf 1105937) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 136903762026697) (lf 8120901689)) (node (node (lf 56628003266595) (lf 16643981329) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933595545760) (lf 69825364451415) (lf 1157563659344150720))) (node (node (node (lf 1433735) (lf 3162439) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 12483280954) (lf 11879702695) (lf 11879702695)) (lf 1053955576194228418) (lf 1080992019110232232)) (node (node (lf 84122774184073) (lf 3441021) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542185) (lf 131956831289446) (lf 35737953542185) (lf 35737953542185)) (lf 121510599237829) (lf 1080995317913796782)) (node (node (lf 12819095703) (lf 14228185172) (lf 12819095703) (lf 12819095703)) (lf 139101174472877) (lf 1558297154224209946) (lf 14020102025498287898684)) (node (node (lf 89464347826477860678582280) (lf 10201366552) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 112713432342723) (lf 1843297) (lf 3227913)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 136350717116456) (lf 58827831877675) (lf 58827831877675)) (lf 113812943986883) (lf 1892455)) (node (node (lf 10403111059) (lf 3490135) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 136352864600136) (lf 97318524526761) (lf 97318524526761)) (lf 8707854109071898132676) (lf 62129722712165)) (node (node (lf 120407194837147) (lf 12214255621) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 53332287348821) (lf 141303419314353)) (node (node (lf 8265006124671624773776) (lf 1106046) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405487) (lf 139103322218715) (lf 70927023841393))) (node (node (node (lf 1122439) (lf 3178801) (lf 1122439) (lf 1122439)) (node (lf 1053944579064430763) (lf 138550545711156) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128106595147973) (lf 66528037642343)) (node (node (lf 7822230220957683957892) (lf 3424615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 126458199326806) (lf 103915996881045) (lf 103915996881045)) (lf 16040714443) (lf 139104127639725)) (node (node (lf 6241394717) (lf 1089636) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 66526963769369) (lf 827477)) (node (node (lf 99517413531813) (lf 14362484822) (lf 99517413531813) (lf 99517413531813)) (lf 96718788228421268019740704) (lf 9298167940976811344028) (lf 70926084087873))) (node (node (node (lf 1286277) (lf 3309885) (lf 1286277) (lf 1286277)) (node (lf 15906218149) (lf 105565599039546) (lf 15906218149) (lf 15906218149)) (lf 12175256455500821782594) (lf 136905372803303)) (node (node (lf 6715326495144419672198) (lf 3375481) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855785096552431766) (lf 128657893703776) (lf 855785096552431766) (lf 855785096552431766)) (lf 132505178595529) (lf 69826438324303)) (node (node (lf 6375612447) (lf 11275395112) (lf 6375612447) (lf 6375612447)) (lf 106115557187765) (lf 123709622395033) (lf 17249018041)) (node (node (lf 96218610196643) (lf 1032209) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 69825364418591) (lf 3187075))) (node (node (node (lf 1695919) (lf 3408201) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 119859653066816) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 61030211084363)) (node (node (lf 101715094446217) (lf 3408255) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953443865) (lf 131957099724906) (lf 35737953443865) (lf 35737953443865)) (lf 120960776315076) (lf 62129722695729)) (node (node (lf 1318945) (lf 14630838362) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 999920078253801626) (lf 139104127525053)) (node (node (lf 92919941079177) (lf 136349643374616) (lf 92919941079177) (lf 92919941079177)) (lf 7822338331541218279556) (lf 106390194929471084095471648) (lf 3260685)))) (node (node (node (node (lf 73733) (lf 3522847) (lf 73733) (lf 73733)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486189767) (lf 1612345848116068390)) (node (node (lf 46731190542357) (lf 3440987) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 119860995244116) (lf 106114751766697) (lf 106114751766697)) (lf 5302214727) (lf 68726792478821)) (node (node (lf 102815008776339) (lf 12885426181) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184537) (lf 53332287348809) (lf 9445818464107210014896)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 864796144299327662) (lf 121510733455517) (lf 70927023808609))) (node (node (node (lf 1122313) (lf 3375413) (lf 1122313) (lf 1122313)) (node (lf 4094009387) (lf 109963377180726) (lf 4094009387) (lf 4094009387)) (lf 128107668906181) (lf 66527500754985)) (node (node (lf 30238650343447) (lf 3391851) (lf 30238650343447) (lf 30238650343447)) (node (lf 103366241058964) (lf 138552827412566) (lf 103366241058964) (lf 103366241058964)) (lf 8781650092566125297862) (lf 1135039063399415980)) (node (node (lf 12684861595) (lf 16107044869) (lf 12684861595) (lf 12684861595)) (lf 104466222637210) (lf 136903762043093) (lf 2040023)) (node (node (lf 810742502202318980) (lf 15033573472) (lf 810742502202318980) (lf 810742502202318980)) (lf 141300197744825) (lf 53332690034775) (lf 141304224686305))) (node (node (node (lf 918828892453732484) (lf 3440961) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 136904835915945)) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 15033417824) (lf 31339772813337) (lf 31339772813337)) (lf 132506252353737) (lf 110620845065368920025317422)) (node (node (lf 86441664369572614550798358) (lf 12214919222) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399665325) (lf 9150593986187843141784) (lf 141303956185305)) (node (node (lf 127005338443943) (lf 100065759117336) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 123710025162959) (lf 3350935))) (node (node (node (lf 401425) (lf 3162443) (lf 401425) (lf 401425)) (node (lf 16040583343) (lf 128655746220096) (lf 16040583343) (lf 16040583343)) (lf 6241787981) (lf 1630363545496281130)) (node (node (lf 7969714099905612644488) (lf 3539327) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94300641405253634983526424) (lf 136355548954736) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 990910679573102740) (lf 111225898279995991998988336)) (node (node (lf 35736342732825) (lf 1106020) (lf 35736342732825) (lf 35736342732825)) (lf 35738356244535) (lf 122060489179290) (lf 139104060407996)) (node (node (lf 128105521160357) (lf 100066832859176) (lf 128105521160357) (lf 128105521160357)) (lf 954875284611965060) (lf 123710025212065) (lf 3211535))))) (node (node (node (node (node (lf 1204357) (lf 3227925) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 117659019165736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630151028807) (lf 9445746397716005191840)) (node (node (lf 1712273) (lf 3211601) (lf 1712273) (lf 1712273)) (node (lf 62126769446959) (lf 116561655005256) (lf 62126769446959) (lf 62126769446959)) (lf 15906480331) (lf 131407411765419)) (node (node (lf 50029859676187) (lf 1187973) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115288719529) (lf 16912466044) (lf 106115288719529) (lf 106115288719529)) (lf 12617996333166656798742) (lf 141303419363561)) (node (node (lf 123705863954585) (lf 16107044871) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956079) (lf 53332555816989) (lf 1720445434923434046))) (node (node (node (lf 1220741) (lf 3424553) (lf 1220741) (lf 1220741)) (node (lf 129205167038635) (lf 119858847760436) (lf 129205167038635) (lf 129205167038635)) (lf 8486466157489704943750) (lf 15503777959)) (node (node (lf 117110136283283) (lf 3375457) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 131955623329876) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449862223) (lf 62129722662957)) (node (node (lf 981886983952629915) (lf 14228168788) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 66526426882073) (lf 1024121)) (node (node (lf 1351717) (lf 12885426193) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 123709890928797) (lf 70926889590897))) (node (node (node (lf 6198790635083801870468) (lf 3506487) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611234469) (lf 12214632502) (lf 11611234469) (lf 11611234469)) (lf 8560262138234951729288) (lf 66527500738633)) (node (node (lf 47832447049751) (lf 3309935) (lf 47832447049751) (lf 47832447049751)) (node (lf 1396149973103861782) (lf 128657491050586) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 62128917192781) (lf 62129856929895)) (node (node (lf 12684861589) (lf 16912523388) (lf 12684861589) (lf 12684861589)) (lf 35738222026797) (lf 123709622493385) (lf 136354878636214)) (node (node (lf 56628003282983) (lf 15704662122) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728417) (lf 53332690001951) (lf 141303956119745))) (node (node (node (lf 1302673) (lf 3424579) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 131953878499386) (lf 7449600047) (lf 7449600047)) (lf 129207314800843) (lf 136904835670185)) (node (node (lf 84628054252200188107210760) (lf 3375485) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772715033) (lf 16912449636) (lf 31339772715033) (lf 31339772715033)) (lf 1744981) (lf 132507192058031)) (node (node (lf 10671579287) (lf 13422362631) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 1558297154291458122) (lf 2072701)) (node (node (lf 8486322024707295297670) (lf 117657945423896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530236715075) (lf 1008928926708908190) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034107016) (lf 126455112319016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687948871) (lf 7315726437)) (node (node (lf 1234000593027235859) (lf 3408215) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 91880723694654925561987088) (lf 126457259802696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14832738501) (lf 129758144315562)) (node (node (lf 10404224882845128286226) (lf 11275378728) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703129) (lf 14564384919) (lf 141303419347153)) (node (node (lf 123708011454617) (lf 16912449543) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705567) (lf 105181121517887267174711324) (lf 1720444884026638398))) (node (node (node (lf 188423) (lf 3260715) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 128654940913716) (lf 129205167022243) (lf 129205167022243)) (lf 99135754527527676485877768) (lf 66527500755045)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464596172608667668) (lf 119861129461846) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040730831) (lf 132507057873101)) (node (node (lf 1946378261) (lf 15033171973) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 66526426865689) (lf 1024101)) (node (node (lf 95119098552483) (lf 14227767313) (lf 95119098552483) (lf 95119098552483)) (lf 96718788228421268288241712) (lf 139103053717661) (lf 70926621089889))) (node (node (node (lf 368657) (lf 3440955) (lf 368657) (lf 368657)) (node (lf 12685025453) (lf 136351656640566) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 66528037642281)) (node (node (lf 118207768879251) (lf 3457393) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819308727) (lf 14630764634) (lf 12819308727) (lf 12819308727)) (lf 114912858317001) (lf 62129856897071)) (node (node (lf 1302559) (lf 1187975) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 119311307448473) (lf 13872528070709319761976)) (node (node (lf 56628540137507) (lf 16644186232) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595480224) (lf 52232909938719) (lf 1157563658807279808))) (node (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 109964048269376) (lf 12819243183) (lf 12819243183)) (lf 1053962173398221003) (lf 1117020816129196200)) (node (node (lf 101715094462613) (lf 3539325) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 136354877866086) (lf 35737953542169) (lf 35737953542169)) (lf 121510599237781) (lf 1080995317645164718)) (node (node (lf 14966579351) (lf 14362001415) (lf 14966579351) (lf 14966579351)) (lf 139101174472861) (lf 122610379350219) (lf 141304224653533)) (node (node (lf 89464347826477860678565896) (lf 126454038577176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111478853827) (lf 53332555800657) (lf 3178765)))) (node (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (lf 118210990497987) (lf 61029942616103)) (node (node (lf 84672462880915) (lf 3539287) (lf 84672462880915) (lf 84672462880915)) (node (lf 106114751783085) (lf 138551887888456) (lf 106114751783085) (lf 106114751783085)) (lf 1695823) (lf 68727060930667)) (node (node (lf 102814874558611) (lf 12214902838) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 48934106603593) (lf 132506789224625)) (node (node (lf 8265006124671624741008) (lf 10200743953) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691405471) (lf 123709890977949) (lf 70927023841377))) (node (node (node (lf 1237127) (lf 3211569) (lf 1237127) (lf 1237127)) (node (lf 1053944578930204834) (lf 12080627764) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 110514274869385) (lf 62129454243913)) (node (node (lf 1237015) (lf 3457383) (lf 1237015) (lf 1237015)) (node (lf 103366442524836) (lf 128657222615126) (lf 103366442524836) (lf 103366442524836)) (lf 14966972615) (lf 139104396091597)) (node (node (lf 6241624093) (lf 15435874309) (lf 6241624093) (lf 6241624093)) (lf 103916399583387) (lf 66526426767385) (lf 827445)) (node (node (lf 774711505958748292) (lf 14630469649) (lf 774711505958748292) (lf 774711505958748292)) (lf 96718788228420168508112928) (lf 9298167940976811278492) (lf 141304224751857))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 15906349229) (lf 109963645616186) (lf 15906349229) (lf 15906349229)) (lf 12175328513094859710530) (lf 132506789404873)) (node (node (lf 7896026202252887867526) (lf 3408249) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (lf 123709085556937) (lf 69826438324271)) (node (node (lf 2080595991) (lf 12080021511) (lf 2080595991) (lf 2080595991)) (lf 106115557187757) (lf 136904298930329) (lf 16712016089)) (node (node (lf 100616656707747) (lf 1187966) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 123710025195735) (lf 3195139))) (node (node (node (lf 927837191354318982) (lf 3424585) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (lf 5436448843) (lf 59930564976683)) (node (node (lf 119309428007061) (lf 3441023) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524816023593) (lf 136355146301546) (lf 66524816023593) (lf 66524816023593)) (lf 120960776315028) (lf 62129454063665)) (node (node (lf 35736342749209) (lf 15033171975) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401632412) (lf 122060556427418) (lf 140754468831452)) (node (node (lf 128104447402149) (lf 138548666662936) (lf 128104447402149) (lf 128104447402149)) (lf 918844288368394372) (lf 106390194929471083827036192) (lf 3293453)))) (node (node (node (node (lf 172037) (lf 3227941) (lf 172037) (lf 172037)) (node (lf 102816082665643) (lf 105565196386356) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 1612349146650951718)) (node (node (lf 83418980840616371656237060) (lf 3490139) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132503030833321) (lf 123159530176596) (lf 132503030833321) (lf 132503030833321)) (lf 6375989323) (lf 59930565189709)) (node (node (lf 120409073901723) (lf 12885991488) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 66526963769431) (lf 8892402629997261095088)) (node (node (lf 11208532131) (lf 12080783412) (lf 11208532131) (lf 11208532131)) (lf 864796144299327646) (lf 139103053766861) (lf 70927023808577))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094042157) (lf 116560447045686) (lf 4094042157) (lf 4094042157)) (lf 128106595131529) (lf 57731273269289)) (node (node (lf 47830836387863) (lf 3441003) (lf 47830836387863) (lf 47830836387863)) (node (lf 846777897163456660) (lf 14362329174) (lf 846777897163456660) (lf 846777897163456660)) (lf 1712209) (lf 1080994218401956012)) (node (node (lf 14832345243) (lf 16107217008) (lf 14832345243) (lf 14832345243)) (lf 103366643761306) (lf 119311441764505) (lf 2039991)) (node (node (lf 1368103) (lf 819217) (lf 1368103) (lf 1368103)) (lf 106115691323553) (lf 69825498701915) (lf 141304224686273))) (node (node (node (lf 253969) (lf 3473729) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 123157785346106) (lf 4228259887) (lf 4228259887)) (lf 129206375243971) (lf 128108608430249)) (node (node (lf 31338296188951) (lf 3506553) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524279136309) (lf 15435874404) (lf 66524279136309) (lf 66524279136309)) (lf 8265082710607389065360) (lf 132507192090855)) (node (node (lf 10805829787) (lf 12482723847) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 1794139) (lf 141303956185273)) (node (node (lf 127005338427555) (lf 102264782405656) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 122610245099727) (lf 3416479))) (node (node (node (lf 663569) (lf 3195211) (lf 663569) (lf 663569)) (node (lf 8781505959783715651750) (lf 131954281152576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315529805) (lf 1630363545428901930)) (node (node (lf 7969822186296669536392) (lf 1105925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719541) (lf 138554572243056) (lf 106115288719541) (lf 106115288719541)) (lf 1761367) (lf 111225898279995991730552880)) (node (node (lf 53328528777241) (lf 15435874311) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244527) (lf 1810525) (lf 1153060608667254972)) (node (node (lf 101716705222793) (lf 102265856147496) (lf 101716705222793) (lf 101716705222793)) (lf 1630279) (lf 141302345490649) (lf 3244303))))) (node (node (node (node (node (lf 1335429) (lf 3162391) (lf 1335429) (lf 1335429)) (node (lf 8560081976655523119240) (lf 119858042454056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687899719) (lf 9445746397716005126304)) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 117661166649416) (lf 35737416605737) (lf 35737416605737)) (lf 14027432133) (lf 130857723322570)) (node (node (lf 50031738724379) (lf 10200743941) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 1540282755446259734) (lf 132507192074449)) (node (node (lf 123708011454623) (lf 16107233392) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956063) (lf 53332555767885) (lf 1720445434923302974))) (node (node (node (lf 1351813) (lf 3457321) (lf 1351813) (lf 1351813)) (node (lf 102816082649251) (lf 123157382692916) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 99516339658901) (lf 3408225) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497320592) (lf 136353669906516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027448523) (lf 110016824868412175078228012)) (node (node (lf 981886983818403986) (lf 14362001413) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064422427) (lf 53332287332425) (lf 991333)) (node (node (lf 55528357437477) (lf 12886089792) (lf 55528357437477) (lf 55528357437477)) (lf 35738356162593) (lf 139103322218701) (lf 70926889525345))) (node (node (node (lf 7379382255801213173892) (lf 3522871) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992683) (lf 126456051843126) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769480) (lf 66527500738601)) (node (node (lf 84022336846697872777953286) (lf 3375473) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1396146674501730326) (lf 131956025983066) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 62128917192777) (lf 69826572574827)) (node (node (lf 14832345237) (lf 1032197) (lf 14832345237) (lf 14832345237)) (lf 35738222026781) (lf 136904298930389) (lf 2039929)) (node (node (lf 56628540153895) (lf 16107044881) (lf 56628540153895) (lf 56628540153895)) (lf 7121298999747529801888) (lf 69825498701903) (lf 141303419248833))) (node (node (node (lf 1695889) (lf 3178821) (lf 1695889) (lf 1695889)) (node (lf 91277957943850287122169894) (lf 136351925076026) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129207314768067) (lf 1117024664621465800)) (node (node (lf 84628054252200188107194376) (lf 3391869) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136297) (lf 1032292) (lf 66524279136297) (lf 66524279136297)) (lf 51132995510293) (lf 131407411994831)) (node (node (lf 12819095707) (lf 13422878792) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 1558297154291458074) (lf 8658067565)) (node (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 1008928926440472734) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 128654135607336) (lf 1400875) (lf 1400875)) (lf 98530627489893313900199942) (lf 7047258149)) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 128656283091016) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15906480325) (lf 130857655943338)) (node (node (lf 10404368998033204142098) (lf 12080021509) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184565) (lf 999917878962077846) (lf 141303419347121)) (node (node (lf 7084274890716363292816) (lf 16912539772) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216672799) (lf 123709890978005) (lf 2105473))) (node (node (node (lf 319495) (lf 3457325) (lf 319495) (lf 319495)) (node (lf 837765199746654370) (lf 131953475846196) (lf 837765199746654370) (lf 837765199746654370)) (lf 99135754527527676485861384) (lf 57731273498697)) (node (node (lf 6641530511650192507012) (lf 3424613) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 123159664394326) (lf 103916265447573) (lf 103916265447573)) (lf 13893198023) (lf 132507057873069)) (node (node (lf 4093878299) (lf 15033475168) (lf 4093878299) (lf 4093878299)) (lf 1414164371814563866) (lf 66526963769417) (lf 1024085)) (node (node (lf 99517145063587) (lf 14228267092) (lf 99517145063587) (lf 99517145063587)) (lf 96718788228421268288241696) (lf 9298167940976811344076) (lf 70926621089857))) (node (node (node (lf 630801) (lf 3522875) (lf 630801) (lf 630801)) (node (lf 15906250925) (lf 138550679928886) (lf 15906250925) (lf 15906250925)) (lf 58829979639883) (lf 62129453998121)) (node (node (lf 100615985504407) (lf 3482023) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 15033204832) (lf 105015642742935) (lf 105015642742935)) (lf 132505178595533) (lf 69826572574767)) (node (node (lf 2214846491) (lf 10200743943) (lf 2214846491) (lf 2214846491)) (lf 95509714816837451367415836) (lf 136903762026649) (lf 17249018089)) (node (node (lf 56628540203047) (lf 16912449553) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933327044768) (lf 69825364451359) (lf 1157561459784024256))) (node (node (node (lf 1433759) (lf 3227975) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 116561118134336) (lf 16040468655) (lf 16040468655)) (lf 1053962173263995074) (lf 1117024664621220008)) (node (node (lf 119307280507029) (lf 3359103) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524816023605) (lf 138553901154406) (lf 66524816023605) (lf 66524816023605)) (lf 119311307415701) (lf 1076488969238724782)) (node (node (lf 14966841503) (lf 14362402902) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 122610379350171) (lf 141304224653501)) (node (node (lf 97318121824421) (lf 128653061865496) (lf 97318121824421) (lf 97318121824421)) (lf 117111747289283) (lf 106390194929471084095537232) (lf 3195149)))) (node (node (node (node (lf 873787397950718084) (lf 3277083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831861283) (lf 11275321384) (lf 58827831861283) (lf 58827831861283)) (lf 127007083520195) (lf 1612349146718330950)) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 13422805064) (lf 132503030849709) (lf 132503030849709)) (lf 5436465227) (lf 62129722712141)) (node (node (lf 120407060603027) (lf 12482723845) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 66526426882133) (lf 141303419117745)) (node (node (lf 8265006124671490523280) (lf 10201735192) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911309487) (lf 121510733455565) (lf 70927023841345))) (node (node (node (lf 1368199) (lf 3244337) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 119311039013061) (lf 62129454243881)) (node (node (lf 30238247673875) (lf 3506535) (lf 30238247673875) (lf 30238247673875)) (node (lf 103366442524820) (lf 131955757547606) (lf 103366442524820) (lf 103366442524820)) (lf 16040714439) (lf 139104396091565)) (node (node (lf 10805813403) (lf 15436128358) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 123709622509781) (lf 696373)) (node (node (lf 810740302977712260) (lf 14630920282) (lf 810740302977712260) (lf 810740302977712260)) (lf 141300197744829) (lf 9298167940976408625308) (lf 141304224751841))) (node (node (node (lf 1679517) (lf 3375425) (lf 1679517) (lf 1679517)) (node (lf 8707709976289488486564) (lf 116560715481146) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 7896026205551489900678) (lf 3424633) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 136354475212896) (lf 35737953558581) (lf 35737953558581)) (lf 132505178579145) (lf 69826438291535)) (node (node (lf 4228112411) (lf 12080701492) (lf 4228112411) (lf 4228112411)) (lf 106115557187741) (lf 136903761928345) (lf 16712016057)) (node (node (lf 127004935774371) (lf 92369177608216) (lf 127004935774371) (lf 127004935774371)) (lf 5033746499) (lf 123710025195727) (lf 3219847))) (node (node (node (lf 139273) (lf 3457353) (lf 139273) (lf 139273)) (node (lf 12819226791) (lf 12885721152) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 61030076604459)) (node (node (lf 101715631349897) (lf 3473791) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524816023577) (lf 138554169589866) (lf 66524816023577) (lf 66524816023577)) (lf 118761551593620) (lf 111225898279995991999184976)) (node (node (lf 53328528793625) (lf 15033491552) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808193998979228) (lf 999920078253801626) (lf 140754468831420)) (node (node (lf 128104447402121) (lf 10201579544) (lf 128104447402121) (lf 128104447402121)) (lf 954873085387358340) (lf 106390194929469984315408416) (lf 3326221)))) (node (node (node (node (lf 303109) (lf 3227943) (lf 303109) (lf 303109)) (node (lf 129204361732267) (lf 109963242962996) (lf 129204361732267) (lf 129204361732267)) (lf 127008023044291) (lf 16040927463)) (node (node (lf 99516071190675) (lf 3539291) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607917) (lf 14227898452) (lf 132504104607917) (lf 132504104607917)) (lf 7449731147) (lf 59930565189677)) (node (node (lf 120409073868947) (lf 13422362629) (lf 120409073868947) (lf 120409073868947)) (lf 7084382990303170461848) (lf 53332287348761) (lf 9445818464107209818288)) (node (node (lf 11476967587) (lf 12214255633) (lf 11476967587) (lf 11476967587)) (lf 864796144299262110) (lf 139103053766813) (lf 70927023743073))) (node (node (node (lf 79790579942186610048679940) (lf 3359031) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315267629) (lf 117659958689846) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443769540) (lf 66528037642341)) (node (node (lf 47832447000599) (lf 3457387) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (lf 53331750412361) (lf 1135037413930401964)) (node (node (lf 10805813397) (lf 16643981317) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 123709622509769) (lf 1892567)) (node (node (lf 30239321546787) (lf 1187940) (lf 30239321546787) (lf 30239321546787)) (lf 106115557171361) (lf 53332690034719) (lf 141304224555201))) (node (node (node (lf 385041) (lf 3506497) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 12483067962) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 136905372803273)) (node (node (lf 48932092846103) (lf 3539321) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558569) (lf 15704342628) (lf 35737953558569) (lf 35737953558569)) (lf 8855378520966094717072) (lf 132507192090831)) (node (node (lf 10805829783) (lf 12483354682) (lf 10805829783) (lf 10805829783)) (lf 139100906021045) (lf 52233044189259) (lf 141303956054201)) (node (node (lf 8486285992611741450374) (lf 105563317338136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624729795) (lf 122610245099679) (lf 3449251))) (node (node (node (lf 1187977) (lf 3293515) (lf 1187977) (lf 1187977)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (lf 14027432139) (lf 131407546245323)) (node (node (lf 7969822190145161576584) (lf 1089543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107974313) (lf 16107159664) (lf 101717107974313) (lf 101717107974313)) (lf 1540282755513507910) (lf 111225898279994892218925104)) (node (node (lf 53330676293661) (lf 15436144742) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244511) (lf 53332555817045) (lf 70927023595583)) (node (node (lf 128105521225897) (lf 105564391079976) (lf 128105521225897) (lf 128105521225897)) (lf 43435608825923) (lf 141302345441441) (lf 3293455))))) (node (node (node (node (node (lf 1597573) (lf 3375385) (lf 1597573) (lf 1597573)) (node (lf 8560118005452542083208) (lf 123156577386536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834057990211) (lf 9445746397715736690848)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 123158724870216) (lf 62126769446957) (lf 62126769446957)) (lf 14832771277) (lf 130857723322538)) (node (node (lf 50031738740763) (lf 10201636888) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297241) (lf 122610110881991) (lf 132507192074417)) (node (node (lf 106113677893785) (lf 16643981319) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705591) (lf 68725987057749) (lf 14093889002892771967038))) (node (node (node (lf 1613957) (lf 3522857) (lf 1613957) (lf 1613957)) (node (lf 129204361715875) (lf 12080414772) (lf 129204361715875) (lf 129204361715875)) (lf 48933703852103) (lf 1908841)) (node (node (lf 117108525703317) (lf 3440993) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497287824) (lf 138552693194836) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027448519) (lf 110016824881924623227781164)) (node (node (lf 981886983952621714) (lf 14362386518) (lf 981886983952621714) (lf 981886983952621714)) (lf 1414164371881812010) (lf 66526963769429) (lf 991317)) (node (node (lf 55528894308389) (lf 13422362641) (lf 55528894308389) (lf 55528894308389)) (lf 35738221944865) (lf 139103322218653) (lf 70926889525313))) (node (node (node (lf 7379454313395251101828) (lf 3178809) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218155) (lf 128655075131446) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443753096) (lf 57731139051561)) (node (node (lf 87421443301523) (lf 3408241) (lf 87421443301523) (lf 87421443301523)) (node (lf 11437260579666835849238) (lf 136354072559706) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 101553310987325458780586000) (lf 69826572574823)) (node (node (lf 14832607389) (lf 1089662) (lf 14832607389) (lf 14832607389)) (lf 68723839311931) (lf 123709622493337) (lf 8121032793)) (node (node (lf 30239724199971) (lf 16107315312) (lf 30239724199971) (lf 30239724199971)) (lf 9445602264933595545776) (lf 69825498701855) (lf 1157563659344281824))) (node (node (node (lf 1302663) (lf 3342661) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 138550948364346) (lf 11879702699) (lf 11879702699)) (lf 981897982156300482) (lf 1117024664621465768)) (node (node (lf 88520954929301) (lf 3416479) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279136281) (lf 128658296356966) (lf 66524279136281) (lf 66524279136281)) (lf 12544200349672429617172) (lf 1080995317913796814)) (node (node (lf 14966579355) (lf 14227767303) (lf 14966579355) (lf 14966579355)) (lf 139101174472885) (lf 12765570287955624935450) (lf 8389501021)) (node (node (lf 89464347826474012186542088) (lf 123155503644696) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 97926090784102505085681668) (lf 1004422578034032798) (lf 3211529)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 32438613270563) (lf 131952670539816) (lf 32438613270563) (lf 32438613270563)) (lf 98531217785703672605851654) (lf 13134568226422339960868)) (node (node (lf 10403094675) (lf 3473751) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645356941328) (lf 131954818023496) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 15906611405) (lf 1941613)) (node (node (lf 102815008792731) (lf 12080685108) (lf 102815008792731) (lf 102815008792731)) (lf 101716973658265) (lf 1777753) (lf 141303419314385)) (node (node (lf 8264866511433774596240) (lf 1032199) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405495) (lf 123709890977997) (lf 70927023841401))) (node (node (node (lf 581639) (lf 3522863) (lf 581639) (lf 581639)) (node (lf 1053937981860438178) (lf 136351522422836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119310502125765) (lf 57731273498665)) (node (node (lf 7822122132367603810436) (lf 3359079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 14362116182) (lf 101716973625493) (lf 101716973625493)) (lf 14966972619) (lf 139104127639757)) (node (node (lf 6241361947) (lf 819205) (lf 6241361947) (lf 6241361947)) (lf 105016045559979) (lf 53332287234073) (lf 1024053)) (node (node (lf 99517413499043) (lf 14362001425) (lf 99517413499043) (lf 99517413499043)) (lf 96718788228421268288176160) (lf 8265136760400524181660) (lf 70926620958785))) (node (node (node (lf 9887797121271134814212) (lf 3277117) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992677) (lf 12214845494) (lf 12684992677) (lf 12684992677)) (lf 58829979607107) (lf 66527500509225)) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282290327) (lf 126458870415456) (lf 12282290327) (lf 12282290327)) (lf 123709085573321) (lf 69826438324327)) (node (node (lf 4228128799) (lf 10201653272) (lf 4228128799) (lf 4228128799)) (lf 95509714830349899516968988) (lf 136904298930377) (lf 17249018073)) (node (node (lf 88858040197222780681601030) (lf 16912621692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602263833815416992) (lf 69825364418639) (lf 3162371))) (node (node (node (lf 1695903) (lf 3375433) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 117660629778496) (lf 11745452199) (lf 11745452199)) (lf 1053962173398212802) (lf 1925227)) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279119913) (lf 15436071014) (lf 66524279119913) (lf 66524279119913)) (lf 121510330671253) (lf 1974385)) (node (node (lf 8191210140627843104918) (lf 14630469639) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 122060556427466) (lf 141304224522429)) (node (node (lf 101716168335525) (lf 131951596797976) (lf 101716168335525) (lf 101716168335525)) (lf 117111747322053) (lf 106390194929471084095537184) (lf 3244301)))) (node (node (node (node (lf 1089541) (lf 3490079) (lf 1089541) (lf 1089541)) (node (lf 10994520702001000833058) (lf 100067638165556) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393167559) (lf 1612349146718330918)) (node (node (lf 46730922074131) (lf 3391835) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783081) (lf 117661971955796) (lf 106114751783081) (lf 106114751783081)) (lf 5436465223) (lf 62129722712109)) (node (node (lf 120409073885339) (lf 12483338298) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 48934106603545) (lf 9445818464107210014928)) (node (node (lf 1335331) (lf 11274616849) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 139103053766869) (lf 70927023808625))) (node (node (node (lf 1630343) (lf 3309873) (lf 1630343) (lf 1630343)) (node (lf 3288703019) (lf 105565330604086) (lf 3288703019) (lf 3288703019)) (lf 128107132035269) (lf 66527500755017)) (node (node (lf 47830433718291) (lf 3539303) (lf 47830433718291) (lf 47830433718291)) (node (lf 101167217803412) (lf 136353804124246) (lf 101167217803412) (lf 101167217803412)) (lf 16040845519) (lf 1135039063399416012)) (node (node (lf 10537361557) (lf 15704563818) (lf 10537361557) (lf 10537361557)) (lf 104466222637226) (lf 119311441764553) (lf 2040039)) (node (node (lf 810742502000967812) (lf 15033171985) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691389105) (lf 1826911) (lf 141304224751809))) (node (node (node (lf 1679533) (lf 3408193) (lf 1679533) (lf 1679533)) (node (lf 3288719403) (lf 117660227125306) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 136904835915977)) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 138553498501216) (lf 31339772813353) (lf 31339772813353)) (lf 132506252353741) (lf 69826438291503)) (node (node (lf 6375596055) (lf 12214255623) (lf 6375596055) (lf 6375596055)) (lf 139101174472891) (lf 8265118743802991411352) (lf 16711884985)) (node (node (lf 100617059377319) (lf 98966247473176) (lf 100617059377319) (lf 100617059377319)) (lf 1450199766641705027) (lf 123710025195679) (lf 3227907))) (node (node (node (lf 270353) (lf 3490121) (lf 270353) (lf 270353)) (node (lf 16040452263) (lf 126456722931776) (lf 16040452263) (lf 16040452263)) (lf 6241755211) (lf 1630363545496281162)) (node (node (lf 6789122479188201341064) (lf 3506559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279021593) (lf 15704506474) (lf 66524279021593) (lf 66524279021593)) (lf 120960574849172) (lf 111225898279995991999184944)) (node (node (lf 53330676293663) (lf 819207) (lf 53330676293663) (lf 53330676293663)) (lf 1564735) (lf 120960977551514) (lf 140754468700348)) (node (node (lf 128104984289445) (lf 98967321215016) (lf 128104984289445) (lf 128104984289445)) (lf 954875284410613892) (lf 141302345490653) (lf 3162383)))) (node (node (node (node (lf 565253) (lf 3309863) (lf 565253) (lf 565253)) (node (lf 102815948431523) (lf 116560312827956) (lf 102815948431523) (lf 102815948431523)) (lf 7896134315035445444742) (lf 15638257831)) (node (node (lf 117108257235091) (lf 3342685) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607913) (lf 126458065109076) (lf 132504104607913) (lf 132504104607913)) (lf 6375989319) (lf 68727060930661)) (node (node (lf 837756402579759250) (lf 13422862408) (lf 837756402579759250) (lf 837756402579759250)) (lf 9150449853405433594024) (lf 66526426882121) (lf 9445818464106941382832)) (node (node (lf 11476983971) (lf 12215001142) (lf 11476983971) (lf 11476983971)) (lf 864796144030826654) (lf 123709890928845) (lf 70927023743041))) (node (node (node (lf 79791760533807327459983364) (lf 3424567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651620) (lf 119858981978166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7969930299079227113608) (lf 62129454227529)) (node (node (lf 47830836371475) (lf 3342701) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638307581975) (lf 14630551642) (lf 34638307581975) (lf 34638307581975)) (lf 62128917192783) (lf 1135039063399170220)) (node (node (lf 12684894365) (lf 16644087928) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 136904298930391) (lf 1892535)) (node (node (lf 56627600613411) (lf 15435874321) (lf 56627600613411) (lf 56627600613411)) (lf 106115557105825) (lf 53332690001999) (lf 141303956250849))) (node (node (node (lf 647185) (lf 3522881) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 136905372803241)) (node (node (lf 84628054252200188107210772) (lf 3187075) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737953558553) (lf 16107044964) (lf 35737953558553) (lf 35737953558553)) (lf 8855446076609906966672) (lf 132507192090799)) (node (node (lf 12819112095) (lf 12885426183) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 51133398212635) (lf 136904835801273)) (node (node (lf 8486322021408760414342) (lf 109961363914776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 111063963566275) (lf 1008928926708973774) (lf 3482023))) (node (node (node (lf 1319057) (lf 3342667) (lf 1319057) (lf 1319057)) (node (lf 62125695688749) (lf 138551351017536) (lf 62125695688749) (lf 62125695688749)) (lf 13758980293) (lf 131407546245291)) (node (node (lf 7969822190145161560200) (lf 1187845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107974297) (lf 138555109113976) (lf 101717107974297) (lf 101717107974297)) (lf 1540282755513507862) (lf 141303419363565)) (node (node (lf 53330676293657) (lf 15704342535) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956091) (lf 53332555817037) (lf 69826438225983)) (node (node (lf 128104984289417) (lf 109962437656616) (lf 128104984289417) (lf 128104984289417)) (lf 47833655337027) (lf 9445746397716005191888) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c2f2858d0bcd30563638780980f30546034c1f8dea30764768c1b91de231260cc6eb0d09305660a8723139d305e05480fe982b2fdc03280630b2e16842f14c138d861852608c7ab098a14b42f64c0f81460ae218fc31f01520c82606c08301021ecc328871e8fbb22c43ee88f30f01302e0bf85ee9813071430b4bfb898a17b25fbcbf717f6301e39c89ca980b1e7c1c08b931041300e4798c0191ae20fa5ffc8f317fb235c4584bfb8e4e26b25fcc3870f152e1e44888ab108523565c388d497ef26b403280630bca179c2c8872d139d2fd60d382aa97e71cc44de4bf1817a13fa5f7c2890ded2fb63628780910b1e844424beb8b2e15ba5f4c33f0ef12f9e2c8877697cb1e343c04be38f662f425bac37f16e9217e47c83ad0fc71f8c42f4be1880a2f7e367861497bb17043c04bdb8e56273a5ecc4c50de92f5e3d884c50df92f56367861697a70bdc3a54bd18e4a272a5e7c0bd179b0de41614bcb8e6226b241ec0e3100f20f44778806979305f43f6c7ed00c1230e05e82c48fd70d041d647d18fd6013a3e7c7d10f9d1b6603086d90ffa22844614bc7842208542b28563020a0424227844b16512f163cf837f0f0d21e646f887897870f6c23f83f696f31eec5e08b650d662de25e0c7770eea16ac5d64b6586d62d921f8c48b07e12efe24583f696db2db45df89ff0c822a225dfc64d0c7e28225decaaf0c522ac25b6cb6d15bd2eee48f864712612ede5d586b50d66250402c8baf86d61dda5d5c7730eea0da44a04b97957614e45544b6d951e191c5074b35966a2a2c3238a0a966b18b431789fe9283167459a492b8f3a2c02492c315031603f248ec5510c0d24661b382b4922305042478b96921b09dc104488983a2081a43ac8cd10e9221e1c38ba08b0f0e043c144e78eee1dd415a81451649079e49e8877120a079c169891109ce221c44444e7928a1cdc4998739124a007c00d850f0a9a15542a98921123a24ac39a8bab080a1704486891909fa161c4458b6d09cd24460f3893d0e7624445d7890d0e5e0b544a087b712312ebe3a782d310ee221c48241e7927a079c444c90d0e6624ba442c5c110430e043c241e790ee24145d78821110a22242aa855303ce2474495891917571cec39b8911126625141c084050f422d662e08ba111ff2d8c27e488d91ae2232442c3130a1e221a410c74f110a21dc410890491130c4c443c8ff110b2edc4904821862623fa0f3c877120a0c4c442854d0aaa154c490891d1256079c41048858ec21cdc2a685550aa624cc4a28921123a24ac20288210b82221427e47db91de22220f3c8870fb6079c5d548ff91fe005c0548b59056a2ee612782b6976f1cc44974bb58d6a0db43ba493986de0db449c4b99880a18525c0c4ef05712dce1848b7292731acc02c47ff86a20aca3ecc0610fb21ffa484c4c50be521c645788ef10dd161e2bd858716fe2502410c01f0036139c2bd858712821ddc1b38b9883cf21c4410801f003a0064313893903ce10b448484c517012ece36a8780976316dc3c2482791ba079c3f18826975f1ce4492461b8d8e186a411c8d710452eb63598b9697571cec4884ba98d8e18525d3c4050c312e9636386290c2d2e8e20284fc974317043c24b9f8f022e765b388a2973709d40394b878fba229a49cc01f0032189c5c3842d098a24e25ccc73512192e5e35a8058901722ac4054b958d9e186a5c9c8f30fba20fc1604b918b3e2e3e1f784f0971b20f4477885497171f7446a480f91be203a5c4c8d511ae21625c3c6510cbe24cc0e2890889471e142518782970b0e0416047f98b76018408687f9102323844084b8386ae0ce25c0c65f12712dfe1b3877696fb13f425087808fcb1f944768784904b0d7419c47df8fbe20925bdc3ed09e12de62d4877291cb239c472483996ce20e25bbc79916eb16ec3c24b73853e0f3a5b8c36716c30c24159487796c221da5b7c58d0ae52d961b4805890ef249443b8b6496db239c4434b6b8f2e1b1c3a5878316d323445b3c8ef11d92076467881c96cb1ce449e4b61817a24445b088778e4a24ba3f0c7e110ed2d8e44688d711e521b6467886c96c31cec49e4b5f8d9e1e0a5aec57b0ac52d6e1b383ce90572054460882a96b313cc27a82b5028e2d5e245805896ab0d8c02c4b4789022d1a10bc257042d2d4e43c88df10c92d46115868c969f1a4433c4b4d8db61a325a5c483048e01625a4c4830aed2d1e2418772968b030c0608b4096872104459c8cd11652d060e581cd0fa71f4c0004b3f867205b42b94b3d823a15ca59dc3fb09712ce605e82c2966f0714160488591121f944424b358b360162599c36116492cc6343868d04a6120c02c4b2f84ea06823f6c7f90fab013c3ea87ec965b1b0c30b47cf8f9e0002595c4650d152ca6000804f0f9e237c3f54b2791de20f2592c6b10d5e0162591c35106712c861c38782963f117c1ef47d380c21f4c47087f8963b1fe40304b1b91de234258cc3db0d092c5e05184f4962b06b415b4b13815213d2176c2ed146d2c4651b8b0f85e627e2586ca9f0c622a8a585cb0b155a14b45424b0b8a36147c5434b0985b60b8450d4b07960e2b84575862915f12c1e5838adb0c622b7a583c62b0c7a2ba2293caaf0a362b3228acb070a2a2a5c28d8a9a8a2b149c28a8aac960f2a9455b851115a92c1639287271539) (ReplayFast.packedGroup 6 0x1fbc02747d78fe2013a000c7d7000132862478058968b00ac5a24b41805a2d02488c07f12212ede3dd8bb680cb1524032440f863632ca147c31b19410a3603c828c851701e414741a980f20a2a00ec01d0351031601580c4839f00b40e7440d805e10321f3c02f081d007e00f83e6898f01ec263403f803200fa01ec0190079026e00d809a899301ec2644cb58f6e32d265bc30d0ffd20fe040883e98bf020c62f43f1804e0fc25dfc027177d24ae3d5892a89c3020c2704423806e108a20fc037083d108601b842087eb009c1fa40478062011a26dc08309b5137e04184de89bb020c26e40ad804602b2057c023015d02c601180b08547020415142a181020a82153c081054d063603f818c832701fc0c940438062010a0cac07f032901160188044842f08dc10b418f80fe063a068c03301a1035601980d481a700cc06941e1806a078206bc03301ad0a9604082a4837300940dc419180fe06420efc03503bd078e01a81e283bb00d40ee43f7804e0fda1f9c02707e50fe601383f8836f00940db41b3804a06ca0dac0250369322603f8c8898a311fc6284bc3804e2f0a642c1ad036208ba41fc24105491d9e2aa89e085d705fc17583ac89cf26b44918767071e0e44554883f0f1a139c14f8c85154e0d5c3bb877519922eb418b85a7154a1e6454d4c85853e1e344b489ad12461e3c3c98aa515360c5c39b865f190a1d82273c83f0f1a2aa44d6892315461e5c3c88aa5154e0c5c2734c97808203f241fc83f190132563628c68907f26b44918317107e0a7c3e08cc9196d32162a9854f008a0824105819b03c520fe18b89ad124620fc54d87c3190a2a9c273c4e718aa287a476c35717cd20fe65b8aa3192e1d9c1c78a3b15520ddc39b8a9f0d8e1ce454b85c10f1223b447788a311e6235c41f8317135a248c1ab84e70eee287c2bd8bfb150632cc64a44e786ae139c3ba87770ffe31dc24781b100b1332e60e878299930d5c48883ce998f12dc254871e99371c6425587208dcb118c3728684992b2784643c2d9167122f646688bc961b010407f47678ece2c345418c87153e1cdc55286431539321e3b3862d15392c3664d8c970ece321c14f8aa3161a1cdc552863d15392c363b38627135a2c34552831719661d842a78c94990f325c6434cc58d0215da41dc8d7107522e647388b8998704d41e44c87990e0f1a660c21b04f5326e1a883571936287a65fc167067124463ba89110eed32f635586ad00b132ee11183368fef1fdc0304cb9848e08ba130c26304c20b023b3c76719011fce02788a10fe532462e484fc8ecf26b449183170ece324465bcaa7190b1cac54e48cb8f22131460f8bdc8ecf1ce454b8c8515061e343e087b70f862aa45518aa71536146426285c1196e2f7447a88ed119a23bc46588a30dea1d9c2f64cb795521f045518cad8d8e1cdc54f4ca5817a0b641628b870a0532461ab87750eee0f1c1e4824d091e050402c4c85990a321e18b8309190e2a92646c229066d32166408cb9153a325c6428c9112d226b449187370cc61d8454f8aa90a9e2a6c646827d053e2a8c65b879d0d8e329264acc95079132361e383cd06a20d541a98c89031e0cf40368cad191a080a65ccc971966320265bc68f0d3e2a9c65ac3570ee932ce3318cb18aaa1d82657c691154132b60ce81b69957010407b4ca989760fec2224ca7833e0cda652cbdd1947307437b4ca18082155407e4c9f817a278264ecb6317e1326e3978aa6992f325c54e4c9984860cda64bc7250e562a943db8aa68397072c30b4c9599120ce2649c6cf0f0132466458c80991f0d441e44c8d833e078a645c739152d320e1fd8c829913056c09a818e990f1ca450f4c858e7632066408aa4990712ec21f4c1b8dea22be60d88ae916323cc3638629116132063928a9c8d730cf419b813916611ade35b80570d7121a646f88689163235c458861698ff19045f74c7d870e0ca263dcb210f0631e61bf8a3698ef015402986ba98eb165c3bb8c298ae615bc1298139168e01621cdc0bd185231ba1ccc39b00da0e62639c5d10f0931c660f8b2098df02f4290850098db312c3c14c6b9162235c634c8f30f05319e2d585a900b131962d285a700b116fe2df85f3092e13f2631c05500ae0dc2630c16d0739317e24484da98bb0b7462dc37905812e6e01a8b9a98b3008c01384f498af092c1b84c558e6a1ccc54e4c53827215da3fbc8df0fed31461ed8468989f008c0a18bac927324c449c8a26989b008c01384f697e72fcc4d64b5b8f6e2d6c4cd40658cba019237ec2890df922b646b88ac9013235c4044c4b989623d2439c8d710e521164308844989722cc30a4c4989fa1854623c8b3111d0196041807d12960194222844707d6108a622cb690f01270e04180810d821b3c38e86a91385310e47788ed0f0131063148ba917fe1e125fdc51917f530fe5ed89bc982f305c4cd4c3d8a661d2a61dc6c51873307c5f64c3791ea1bec61ac8cd119530ce3a6877498631cdc3754c2f86fe1e0a616c6c7080a23fc3c04c2b817a0b7c5f8838118532e1c1614b5b810201fc1868b5a8ff71fec0304b1b91da2c6c3a54c278e4a26f2612cb9d0bdd308e1c3878518060b0a610c17f0f5e17bc46ac8d50e9522a645588a8982f01fc03e83130a9a305a603c17f17e217bc5fbc7db1145018e6038bf700ca)) (q (ReplayFast.packedGroup 6 0x18e0318d6480ff008c01389230b4213e2031c07f0106018c3044d678b4213ca1b4cceb1a320da46324d6580fe020c3034d6385de0ba453e4d4385e2350a61bcc370f052fa62bd8be89ac30bc40bf83b09abf1a8c37b4d5d837e185a6adc3db1ab311fc1f94d5199e213da69ec37f1a7910a66a884289aaf0ffc27e4d558a6e13c26a9c53b09e5312e2cb84f2976711fc2bb44038daa100c6258bb299c301ec6704d518fb621ba6a7c7370e76291267bc81711450d061a08cf69a9b0dfc3c244a7894e137a6a2cd450add352e2c18d4a85d70dfc1a082ea9a9704142b24d498aca11dc2b44d4799e215da6a2c1670aed11e62f984790bdd33c609b808f015900a6017802919e2258a01ec03d08550e2e1c583891639350e1bf8d3e9a8311f426d4d3f868e34f60bf83ac9337266c004800d0016225a69dc14101fd34e6005887a9a6f002c4604087810e13fa69ac29d079912f63678aea803712f42f940198036006443b80e09a67022427f4b7d8b9e2df2698c5cf11fe2eca44fc5970ee61ddc44f8c289a5f28b43638a289a5b170427f4d2b959e34a63678ad09a4f2b4c3628ad097272e4c3c14d1d9a3a2c945d54d2595020de45274d239716212a415c6c714ed0866086882b0431348656f86c515b9347e53c86c514f534762ce8bae9a3708843434d17801a002401a46a18d42130c37a489f86d62d945a3848d0aee345c27b458b809e227c2c54c298eee30a43b94d19964a1dd263ac4af18a1314e4068328989b165c3bb877304a6313463a8c53028601645a385771a2f023c4c64c5384a6165c62684f309ee152424683f300b20f6c6294d158d8a2c82406c80d11f1344e56786c715a53446262852f0bd930ee34884c51875343e4df897b0fd934363278a889a17070c0df87d29a1314ec27844c18afe13042f64d0785120eaa682c1c517a9340e57884c51519340645485ec99ff33fc54d8513150d33fe2888519150533f65b1878099f71f8c47c4cf9880a312267bc28905d20eaa67ac3190ec133ce1c382c2850b0e2c1c487ec847f24fc4e58cef15e506960d28343050a084411f4b2982122ca2678c4c5085501de03d80770be533be67585ab0b522c945b2877499db2b3455785b9157d26d64da800d0012002c430490b8512242a408c811021508fe34e823e99d71dcc3bb836b164933a65a383df091a122c3b9481190222c72555cce915562af42e48aac955716ec2e08aaa99d32b6455d85b91595339e25484b3088933964fe864114f5338e11586b899c3130c25f87ec886b10d421c871a99bf1c8c4604cdd81560d9415a4cdb817a140a66cccd913f20bdc4ec4cd985ce0b944ea4cd7948e1a645214cd582c2063a13bc27304ee0682669ccbd0d09334603884af0d1a24a41164ccf8c8a3082666c4b3095e0f7a664c4a909c132ce0bf85f093132ea44c44c7986fe0e1c51b4ba98f0a261463c4b8395ee1a645724b6b930a29245f68a4693231b0c33b498d82ce047a4c4ca51104228d2349c69315e21a6456f4985870e1e124c0c4c5007610aa4bec4b70dd625e603685e48bc3009401182b68bbf178403785de92eb01ac03385e492e325c44ba852d0a66279a4baca870a62277a4b8cad513e214bc548496587d610fa4acc96512b125b60b580d68c9719043258ae0808f01f4023469f8d3e27e416f89d48d3f0bc416e89d88d271a4c34f8adc92d32b3429889e892cb2594556852313cd252e03185951295259628d853113c52586466851b11cd25761ed83ed129d2526007894892b32b5455b851d13e125565128a210a3628ba4a8c055023d253e34289290d7d252e2b58599125201624a4c0a312870adc15a824f036524ee232845d0ad60fcc278493786f20b741d5493588ca0f7a494c685048e1a32485c37905ba07141608b8d075518c63188b6a91f71e4c5ee48ef8c522ea200ac93b0029239e49388ee91c3248c47348df9236238246bc91311bd233e4a188d6919b24b446748c1927e2332455c9471181228649b88aa9137247c4504897921e226a44ac907112d224649a889490fb24c4448487b921621f2431c91710f52186494886290a70e3c5c1484d9206218241fc90110a500c6010803080eb005c426407384ce20fa023c021008d010e0108042808b0084022403f80ea00fa01ec075007900fe014803e807b00a401e400d801a01ca005c00b00e500260048072802b261400a48ef92da0052473c969002923864b0801491bf256400a48d7931a0052467c975002923364c480149183264400a48ab93020052450c9650029226e4aa8014912f253c00a489592fa0052448c979002921f64a8801490f7257400a486392e20052430c94b0029214e4a4801480d301a400a406780ce005201bc037002900d601a8014806300c400a484d91f60052035c06b002900ce0198014809f214c027406191420182424c8a110f91f5e46087d68003233c000481b919e206a401c8cf10051fa646787e8905f238443d482991be20a2402c8df10090f5e46b83d68117235c045482d91ce225a40cc8e71091205e477889484cb2184132415990c20562406c86110992006430880c8fe322ac3f847fd9156226a3fac8ab112108fe466823e87af218c1eb4265905e099211fc82d047d056640c81588fe3205c0ac408b9002022a030c7fd00c1013e3fa804e8fdf) (ReplayFast.packedGroup 6 0x5c1808dd4829f06ec10340e38b9213fa04cc931000a000c00385e11b81025e2e4878480ff16e427f40518ade009e25b8684804b053c0a8878480470bf415b40179262001c0028003002e3752010c81d1069005e013891b1226374400380050006026400a8021121e008c01282b706262254188887b05720cfc03f850f09ca009c48d801711ce37d429f8541124624b448f8bbb02fe1ec401d84c5075a216442e880910e622a407280510859005e013891b000e00140018021121e008c01282b7062221ec04c801505120c4c44a82b9067e01fc28784e51226240447e8017017a0b0c420884318021f7c40587f510b20ea41d5817f02e61e9c49688cf0a9e377c6dc891f177600ec1ff8c6f03d2038424f81bd0382025c3e94099800e000c0028021121e008c01282b70626225403f875d0572143c27280271236244c48189470702241c467835d0132249c6f38db9125a17246ef88610b221dcc3988938813300844878023004a0ae40018005000e241c467835d122e244c013891b07020adc1898895062221ec19f807f0a1e139448088fd1bea14fc2a08923125a247c3d0817f007634f442c885710aa2024600881916ce038c07282c102ae0ca42518785016a02640e087f8920f001c0018005120e239c6fa8dca920f241c03f85c11b9a24b2483c02712361e544898381000e000c0028021121e008c01282b70626225415c833f00fe143c272882111e623e444687e3075a05fc496853f17e2249a44bc35d05711396010890f05a6178203fcc591b69014627285f48043009c48d891300fe24b44a387a10702225c028890711f21f8c01049079226371c49380271236251c03f8885125901466e3892700fe24b44a38027123601444894897800e00140018ddd112e37cc4834051980223cc4424021922601fc44b8907004e246c16a80510046008416180b301f205c40c8815f02b6009c48d891305aa001c0028003075a1fac19f8dbe9b9314ec27a4dc7912e241c003800500061cd4470853b18b136fe19c886299bf09e41cf4b8997120eb22e7c5cf080213f203fc07f1b8d1fae16a83790fd524fe362878280ff225c4838007000a000c271807f1b9105760ae80d6912f001c00280031bba000c00280071b92000c00380051bee009c48d8897125a244c00380050006147439a88e11bf221842dc8c2b128d225e0018005000e37b46e44027800e0014001802519be37ec49f8cb7112e36fc4678ded19be000c00280071b7e233c6fd893f004a32dc44b89471226009c0118e0109ea371a700c92d000a000c0038025196e225c70088e70a72371a700c50f06ae1edc3bb857b000a000c0038025196e225c70089070a9a36d66da89229c031704003800500060b6405e873511c237e443084ff1116224c42282c3105a375a6dfc0050006001c0128cdf1bf624fc65b8dbe9bff10146524dfd8f8219743b04dfb99be008c0128729121e0d4415c438d8da21fda0abc38d0586055c3c240b9871a02e41614df9804e008c6f7c59709ed378e2dd87851baf15941bb81010671213e3eb884e99bf001c002800319be233c6f788c11bc6375a6f8cdd7118101fe0018007000a23842a3807e9bdf000c002800719be233c4a389131bc6225c6f7892d1be20b646f38df791ce1cd44708df58a7231626f8c003000a001c66f88cf1bc6225c4838df11be715346e34de7922e0e1c2e08de69be3008c010800306321ce407f80fb0302035a6f7c0050006001c6f188971bdb1cd46efc007000a000c470854500fd337e0038005000636fc00380050006377c66f4deb87a611426f4c8450589379e28e8db89bcb030c27f4ddf804600946ef4de3804600946f0c3670571377e18682b69bbb1ca44604d738316180c30285511ae5376e2dc8db09bb31ef43bb4dd78e52225a6eac7251181374e39388c09ba30e044a34d759aea03826e7c72b119d24de14489369b9b15146e5c72d1245372639788ce982710146094dc78e6a248a6e2c0ff01f605740c84dc38d521a126e0c733112d129e22184a7088d36fe39788969b7b05c42f74dbb895e15da6dcc0bd0586210c3fa8bf09b6f05840c84db58e6224c26d9c7a10b822622650c2b505661dd43bb80a504a232826d8c7b117f536be29a84f29b5b0c4c6d5c0a9056921c602a80530d7914062808801988e1862215c4050c7600ec30c887108550e960e280bd080a18ec01d8c6f111e224c3ef8801108a07a407183a5058d36a632e84469b4f0db41b7805896af1dd43b9836d06de2d5a6d2c7351551368e1af836118ce016424687729b4331342cb87770ee60d7c1b0848d00b1367e08b85769b3b13642224d9b87b2108a6ccc4d90c11365e3998ae49b2b1cbc5814d9386720cf412283749b230ce4122833c9b1f0d1c4854d8d82b6180265cc339067609c465c4d899ade16346788573127615da1dec5a10ee61ddc1298d8900b212242ff8609077a362e0b0818c9b13050c6b3401f88ea007a6c3c9b90016002446640d182c603421ffc3ff0a012d5666e8b549b0b0fbc6aa4d83801600340194d818a66148455b4d7f8b922aba6bec4d70c1135ee14e871c9af31ee43bb4d778c7a28226bac801112535ce25284dc9ae3094c1b84d6f8b1a13ca6b6cbfd173135ae3c08bed0d8e2b9a1b4cceb0b4e0da26b4c07b00f21bea6b2c6cd0f05))) (q (q (ReplayFast.packedGroup 6 0xb7c70645318a623082374c79d17a11b9e031813700b116c637380710dd116b62d680550b610e9616e83a4999f14c46674d0b805a342a215c521085534f63d08d429a5b1e8469e4d0f8f5234fa677c9331a1d308617a8c2085d71e841754cd1896e3342609c63318250f4e29a8d66803f0f4c00f484d833a2132068c09101a1332e031800b001200344484c1780c6002c004800d11bd2e6e0318b9a9783002c5e04c0d86ae1dda5f1c381038a33ba5e4c17717912f6e5ce837c97a317045f64bcb8b82140c5b18ba096b71cd44cd49d38022047a4e7c0a913970c3c15b49c7870233ba4decde9116d018e03189bc93871f0467a406380c6274a4e0c51b00fd26e60ce81b2909f0d743bc434d909e0d324d2c0a905710ece187854b01522c3212dc3ad0766096c146406397a2018c4d2872b0e662d6c4e749b197fe1e223f3cda91b36111200dc5c5003500fe3f3803e935b06e40d0499f8b761e02031c0630e4a1cec4e549998a2234b2032c19b0365018e4cf80651332018c70a899585ba18bc0e28617010722dc4228b8480c72f6c4cf806513320e0403189b90f421b0404188f90fc61c944e589b1138230344e382891ac226543988733182e26b24d8c6c7138e1ecc4e14083810627044cf80631372221439e89b081072f6c36389c717c6270a040c6c5199631fa032c0830102385c4e380650d821c944e5865f1c0a1c7a4d4c7a10b762082032cbd1133e0e0403189b90f4201943c1407d8d521dca032ce17138e23cc32f87390e6e270403e862d135201945e5407d8e6e270439c89b117fa020c040807d1732185430b89a907f606ec70c4e17933e0e0403189b90f42020c040807d1c2e1c944e587390e6e26c44e085c10c521e244798bfd173223bc5d289a907f606ec3318e19888a1d5c1044e178d8e38564e0873717a11f960bf87e5114617ca61fc5c10a3a2ce45c38cda80c7018c61f4d6d9ada23ca709c5c917453846007811e96af0a0c5ab4e0f8e760e7a2e8c0bb0ba213fa5bec7db16ce2df25f9c6c5185d018e03187b517e5309e232856e80c7018c5f9cc271395018e031854517e538361c08b389c17047419d4e0991061322703c8b311ea23ea155c33f055538163d98bda984b05fc6124e03823a15da700c6331b6937ee399899a9bf31cbc4cd4df781fe03f404680d69beb0ddc3c24df3815213ca6f6c4451b36111a6f3c42307ba1a1240fc061103e073a6efc38f1bbe04dc5914ddf85f60ad26eec35d066d375634886769ba71e5c3c04d59963235626e8ca3514d2341453043f1828a0fc46e6c011015d372e115868a9b7f0adc15981431b7d371e1598dc186b20d6c02c4dbf84a60162597c67d04a22cbc35c4d6584b635926ddc339067a051c12280589b730c4418980428ffb1ff447b4db58a4233e26d3c53909e1368e247814700b120466d085a716ca2cc41af877482ab15a42b18155025e20426d0c7770ee60d845984d8392460dbc3bb4d1d8d2a112c33b425d933e002c004800d11ad00963c184a3004a097458e4d19814602ac0904d179b7615ca44ac99500160034004889499df0b541604585898616141be458982fa16242f74ceb828602b2671cb3715612d5e14387ec8007000c5ab4cd38006368265ec0031b452d560018b549943000c6d34c678006360a632c0031a3131660018cee877b000c1de4c29800630a25ebc0031a392eae0018baa9783000c68b489f8006227a5ddc00319d52ede0018ce280d3000c0344975800625d25d6c00319a5252e001894a80cf000c0334033800600ca035c00300d500d60018034806f000c01b4911800624425bcc00318cd2d960018c648d73000c35c4b4b800632f2599c00317812cc60018bac964b000c5bc494780062d924a0c003176d24c60018940925b000c5a5405980060162493c0031661248e0018b24923f000c599491b891a0fca48bc6c319f1244e2e48780921f152c07c490788fe119a481c24b0549240609c811e919b1684439c7b90ee5207640e87b70ff12136121822c903b000c40e836700d221cc4268309054609343ba484d90e60d9c5bf8003109a0acc15a8249028a319c65080ae90e70d9c3bb800306ce233442688731a3220743ba848f0d76094415948fd9ba62382439c36710e60f3c466c30d0ff121ce1b381410eed20761b387bb103a1ad43ba48358e6221f240ec7bb06ce1ddc0018835061a2304426881c90bb05040c7485b8276048240ecc67103920d61b38835053e0a740d982b2906b000c3dd836712220f3a40ec72711c1127e24f87f987fe23022e5c2b505720c440d9449f800600d439d88d7109a2c941b786a9002a1abc358868f00ce01a401888ab093e0e7c46f82a50f3e0e042e582b50566051409b81b30eee209410487b510c6189c32c8663119a224444d86c70bc3131463845cb80060dbc00a887d006e00c403583130622225443d81b30512190415c80ab028a0fdc3bb87b50eba233426f843f1ac2226c42d8c3517ad13962e085111855127e1b783ff11820c343db8777085b051415a43ff8e4a21f20acc00302b10ea617e81b286fb17042f6436989a612420acc7bd06d1055e18182d081bf02f406f41518cbe1d8204cc5c917d9005e2dc84fc800b02ec0024007820e0df40ac40058b9613fa001c003000e00144988dc10006001c00280991262) (ReplayFast.packedGroup 6 0x199c0d5825503fa371c73e4f1b9e3639f278ec52715c13c6e0d7861e9e33199433681d5034206b478bce7d1dfd3a2e7458f158baa3c34789c7790ee60d5c3e64e8b9d163c32788c5c115993c3e15982b9061e02ba786cf031dfd3c2e56f872515f1187e30f81a09e132b343928ad49e0f2adc782c725155d3c0e395872d15393c067808f0313c2147454d4f038a22145c4f34f01955a2a5c29489e29d1715d422a8e8a8aeb15d419887789dff3bf457f4efb9df628ba77ec72515c53bee3928a269df32b843958afe9def0d8402c4ef5822e050c19d4ef38e6a2382778c00d1ddf3854776c72b10f93bae24786849dd3016422e8bac9dcf1a1c3558b4b1c7f370471f416382c6024406b4ec98e5e28ca6bec00b1d911f163e28d7c9dcb345c62885769dc7345c2bb8c5109ed3b865d68b4b1ab111f61f4844108fa0f7a716c1ad1c593b7e2458eaa923b136448e4edd8b72146c27e4edb8a7637ca76cc53b1daa02a4279848b16f2328476bc1b105753b560548dc8965304145944d078f5a0bcc6834ed3971630f2076c4f701da13c22fbc5fb0bee13c220ec41d006d0d2e1a583ac9d9705fc56c4ec79d8e3b2a768c72515c93b3e1c783388f471e8c57e4ecd84d61c7274ac731155135e63b98e951af13b2e0b684b704f23b26004800d11553b1e25b816d04f2002a762ca810f5a2bf2761c71f0e2e0934150481b90361fba717ce2f066d3b0600680090016239a152c209040e0924152482785ee00ec413874a9d7f246c27b42a384920a8a75ec5471cc213ca75dc4170a193ae65cf85f09d6f15dc2b781670bc93ace24787b71d660f2c0a080591d6b091c19b4eb3891e093402c813b06713ac618b83c707920a640a08058871b1b4c1c64eaf8ee20ad40528b309d5b1c4438482549d570d941b180589d53123402c43078ae615bc08b845d00b10c161838305008532ee1af8cba9d4f0bf46df4ea59d4a277417089d89d4b0bd41738a369b1718246c585fe9d472ccc74a8ea18eea1dcc2d48ca0846309141184e9f86ce0acc3ba8b7f04a2123c35d4e9b8f623a6a72dce5b0f011f7636787dd17a93a763db8c589d370a246b04e99835a0aca74bc7770ee63a563598ca0844f089c0054e938e1e180a748c33b02ca0482747c5811bc53a360c6860086ab0d541a980589d171de4744c3611d0f0d7c02c4e8588961fb218fc2b3063e0ae2408c7b910213a0e16e81bd17093a06478881918f939fe090805902ca0d7c10f83369cfb1cac3978a269b471b7436f80088c73368c504863915b5368e31586451415018e0318da29b73018c6dc4dbb80c636ea6dfc0631b7d371e0318dc69b07018c6c1481180c620426d0c0631b41056603181588007018c0014cd380c6334a65ec063197932860318ca098cb018c6324c5980c631621dec063077930a60318c28989b018c6264bab80c62eaa44fc063113d2eee0318bba976f018c5db4bad80c62eb2005c063001500260318008801b018c0064b7980c62de25b2c06316c91ae603186b89697018c5a5493980c624e2627c063189d2cce0318b329663018c5984b2580c62c924a3c063128d250603189409263018c498492d80c624b2021c06300850116031804480b3018c02c492780c6249a491c0631245247e031891e90b70cec19b816510b539ee35486889cf3018c2cc859500b139de2dc8ba29ceb0bd4291874a96ab02a45aa4e7380c632843ba8e7184a20ae269bc063001a34da737cafd070229ea736ca41038a2b3a735c381058531b6363863318d939a63018607090e13726e0c0631b812d560318dab056e2d54127814706e5399e12982510575399603189230d0d34e6031800d1a7132fe0b68cbe9cc713cc27b854307e53986031859f0b46016272fc519174539763c48e5b97fe185a4d8c6c713622e9272cc5950aed395e3cf8e5587021e2224fc0630012003424f4e538d161a14139822c9ca3018c2cd859d19423192727c0631b061dca726ca510f3629925ebc0630f6e2f5a723c3170e6e28a439c8a211c8e287433187610f6e38e2725c72d143d391e5198151145a101436386330c2a018c5198151145a1b1c45988f51c8e289c3958a311c9228943988a1f0b4213c43b98777091a251a724c8b50fea14642e08ba29c8f1f0c3db8a2511f628c2722c1c50c7618620a8c3170f820542623c4050a42304c281cc470a05390e0098461045d38960b18e249c8305b40b285729c7f045c19d4e3d8d9e28aa71dc6611a7d38e6513872b146138de5ce8ba09c6b05b430247e78fce38ce03181fb0085350618d8b0c894b12946a042c9870e0b22718c3fb189138be10686789c5b07541034b2f80c6119422e8117023a01645978068902f1b3c4ca46d996ce205c3c287810ac6098c24e86d89c57018c32e84d90a9e37f42ff8319062e010c6d4844507b22efa714c5110b7217b2713c2d505d227e2712c091023d388e16f83791a1d38863168629151d319e031800918cd387e39a8a289c3b18543178629141d386e0dd827d04053866252847d09bd385e5e185790ade04ec24585b4885305c414741938322064c09e804101f50f962888629080a0f94262842917453856031800b001a00244674e05884636ce2218445090a0fda6a1c041041534fe02082089783018c5e043a58a420e92667c3a31b6530861798cce97a3)) (q (ReplayFast.packedGroup 6 0x2c265848aa70e6a28c2584c72f1c951f2653c8b5f14ed10ae0568b091c823e3c772811d0662045c3bc8f910ade10ac1c887c91df23e7c7cac5e512ea12dc25483eb07da016439b874d1af63cac3348e7d1de306c479b47c98bb63bc2215cb091f1e02b4772811d1f2215bc2db83310ef2045c19a8e4106ee3e5c1cf8cdf00e209ac03483eb07da016412a87c91df21cdc3a6842b0cd23d4e0d88f408857189c32f871d036a12ec6d68f2f1f423d4c55c8a4d15262bb450989f3038a10aa7a9cf530f2a23cc7ca4fa38d9e1e2a7d0c78511e630047a98a7f157229345e889f28f93174c39e8f830e721f2438e86649f3f17547784f999dfa34da7c8cc5107b601aa7c7cb091c823e3c3bc8ee50ee63c641da8c4b0872356c2b785fb073a3e441cc4f8f961239047cb83a11f1e3e7c77c85451f313e7e7208f97074201c42f287391df13e761598f409f37356c2b74e3d9c7a28a27c8c0711f213e667728f1909e53e5e39d8ef89f2b1e2c7c9ca790d9e29da7c8c7410bc934f63958a5d14ea2b945048acd13d234f46a64f8f80e231442b74f8d95ea1b3c5764f8b9ae61cac7c4ca8914862b7456d8aaf0a0e27a27c3ca5d0e4a29927c2c30f05693e0e21b848509b53e0600480149ebf14945564f1f838a2cb2584cf1f1ebd0bb61768a4b05aa29f2176cb0905d93dfe3cc8ad29ef72bf456c87ab16012546006800912a20fda7afcf031ebe2eac1da87789ebf0e6439d8c80920324043bc4c8199021cc43938ae08f1f1e3c580879115f13c660478f5e988f3c645818afb0f3a2b5a2bac437090a0fe2153c05500ae0dca056c0ad1c82002c7b282a7015a15d4720800b1dca0cc43bc811704d609c413c8c471ef63d027becb0315f61e7c53f4f7b8e6e004c3a68f471e7e19a41f78059035e09527a3c65d0e3a12141f94c47854e3d1c77242a7815a3904153800a8f472a4c57a8aed15722bec4f9850714991e3e3c787a28a0f02f4623441f8a0e107a153cf65054d3de61448a749a7b33ec69e4f778e4a1ca451342a780da15d400782a7087213cc7af8ee4854f02b46288013054e0fca7b9c6931ee62b8a7b8c72b16053d8e13a89ad844a06822bacf63015a004c1fb8bc307ea015c2ba816d00162e6c1128f710cc63c0c42789ac9eeb1e4477f4f7395ea1a4457d4f719e06213c77dcc551df515d62ba8f029edf282456d8add14862d7c7b6cbff1a093dae5508a3b14da2a745518a9f14021b144ca4f698f0a1e0c1db86c707753d9e39a8a549ecb09e413886869ec7004c1fb8bc3054f01541534f618f6a3c0a153c2a71eb705b40b28570854f003c08f8576815b02b41538f5b087201bc0078d171ebe13ca5f0cbe1015606bc02c4f5f826e047a7aaca29144228945198a2d143a39247aa4b0b96162a4455b851915a93d765b38b5e9eb701bc0568013001e0fcc02a811f1a2d3d665818af50fba2bb27abc73315bd3d565148a211456304c50e4f499416297c53b834114513c3607d80fd027a02c2736ce6d140d34ae4a3877897c33aac1cdc2fb05650a9e056807100de0e8439d80ad00e201bc1ce8f0d0ef20ed43b940ad854e345c1988779015a004c1bb86271e92197432f865107e6015c23f84851b9615bc2db85db0baa2f840dc8dad0e763cbc6958a931572284c52689f315da1014171839a9a5734ac7a9cbfd1ea31cac7a64f2f9e5e2c0a5f0c56f0bb612dc2db8dcb1a2e0cc43bc8be11e9f32dc7a04d2b91e61e143c587931a552f86328865f0cba01c41bb862705421c743c6875b05663d2c3c288f317fa39f45498ab915ea2f845764f4d95ba2abc56d8be115113d2e73e8b029e93345c7a3c3310ef23be677c8efd8e463bf27a2c30b1b553d0673e8f3a897b12f45794f3395ba1b3c56d42a7815a004c153865d07e90a9e056801307ee2f0c1fa8057090a194c33082a683fb185c0fe42a78aee15bc19885db0baa12dc15347a59da22c02153c0710ef20a9c1c78742854f0a843e4871c83fb2bac3938a9e815b07f478f87371a2e0cc43bc8117066a003c1bb83e10c4e02b42db85db095e17546e58f41087210ec33183ef09e6016415381a3035e1cec79d8f330d263c8c3d28d6b11e622b43078add15b628245218f43838a1f727a0c6691e5639f479fc3111d313cae5498f2b15f53cf65578adb18262a2279bc31105653cbe3958ae49ae71cac56f40ad83fa3c7c39b8d1706621de408b833500e201bc009800f06ee0f84313856f0892115423183f300b21ce421c843b0cc613cc15381a3035e02b439d874d073e3cec6b98f2f1e6e3cca79dcae31e731ccc5184f378d261e947918d6b11e623c445688b90c1e2b7479ac6c50ced3cce57e8ae915e22bec5078ad314921b3c0e287931cb93cbe7978f3196062ae42e08ad69e5f3c8c3958f119e222aba1ddcacf0b822ac21dbcafd156a170456942a780e201bc12a82a7076e0eec1c78cb71bee02b2796caef14ee2b3c5588a0b15ce27ac3748cfb1d353cae5818ab915ea2b5c5768e4918253c9e55a8afd15d22bc47938f298d9e3122793cae9080a2a3a78fcbc31e3d3c9656e87dd15b53c8e5728f218e6628ca78fc57706623c6e3bc8f039e062b8c3988aa69e331e9457e879315a51e963c887a515b13bfe57e879514f53a2e55b85c115a907f67458d1706621de408b83351e320fbc02c8eff1e36) (q (ReplayFast.packedGroup 6 0x1cf42f241579df23d6c7f2815719023fcc2fd877283fb0c844a141579df23d6c7f285b7004602b43138e810cca199c21c8ff307ee2f0c02a80570aee047c712800f04663d4c3b9878d0f9a1d0c3d28157036a1e040dd88f317fa07f27a9c5b1020216dc2ed87411ea61dcc3bc878d0f9a0cfc1e0827b0f4a06ec0da90050f0223cc4788bfd1032185c63e8a5e9d033be47ad8fe50b6e008c3bc8ee50ee60cfc080878d0e7e1e948028f871d022daa802ca430e4a292a801c309056d400634282730d153ffe52e8b2114853ff67fe86c7149226145314ffd94be26145224eed801238540058eec9b4708746d180689ff32efc1fb8bc300aa015c2bb898d1fb7003c7294da383a20682631c1ab034121ce2b7846309e63eec439894980da1baa113c6e5177e0fdc5e180570d1635141138e528caf06c4159432b8e56290a0eec6571dca3fc4279409189623142011c0ad03ba3be47ad89491fb6198402a847f07ea3f842bb8db71a8a1de459285b702022634048807d067e318c6d180230f1a1a2410687a51f0e31e45d4880d065525260ee894908723be47ad807d12821de43818ff907de312c650814306e209147324ffb94a20e0451a4ff997861a127fbc2210d152f765408a6f17ba29ca6dbc56f1fe215da4a4cd5b0cd61b6c34248738ae63eec373808f1a36019a21dcab315a23f5c5d041dd9df23d6c43981dc88570e1c51d41dd9df23d6c7f2894908723fcc1fb8057178615dc02a898d001e08cc3298661087602b40ee81df0e86059c2ed8f530ee61c0c21541dd9eb63fcc5e1857707ee01544c6808f001e059c71285b70f4a1d042f2807103ba0b44169877312821de43c68db7067e2c1407c8a6515aa29f44f88d4d1feb33ec6964ff39dca312c7f8c1671e313fbe3928fe292933be47ad8fe50b6e02b43138d5b07e60fd42bb80550ef22c94080898d1c4a1dcc19f8c63011e1e34625850f0046252432a85090e8525264a482d30f4a262447988f1171620643a58a651fdb31f452540238e7e19ac17e802303e60b427f5cbff0f153fa64f1851f13bd05765338387149903fe07f894902ba03ea7f3ca6715da2bd452686cf16413f962b7865717853f8e52e837f14e93f866ad83f3091615ba7eec6cf185d3f5e530837f14f13d6e2cb8bbe9ea7002408f4ead8b1a2efa32bc56f1f7601bc628442b8e2209ea13cc37914e906d60da86c70d8a2b9a0dacae90d9e2bc2056c42b1fba3d6c056848b1fc213bc2cb8e7907d606d439b86691ea60ed47a041b588563d6c7ee80ad1fc21cec73c84ef0b1a3ab432b80130cbe3f5c1cf835304f206d47cac30d056909e60568fe11cf210ac7ad8fdd0e763ab432b83db07b216347eb839f06a61ce42cb8599002600447ca82789faf1d347eb4fe188563d6c0568fe11e0630ce1af8c329fc324c47814fdf9b823d027eec0ad09163d6c21583f709de165c7a08dc10eaa0ad219ac65d07e509e62bc83350662095438982789eb702b45d98c809d5b0f6c3458f6516320cd42bc816d1eb50b6e52182db144d12e6111868a84f33ab412a82790e0e12e40064fdb8cc20fca32bc16d0cad3f66034839e9faf01c47c182789fab2ae45188a4d190e27ca7e9cf6504461a1c3458fd188c61baa7e7c06b0dd5392e5198a2d145228747258a209bff296c51a89fb14d228645298a5f14ae276c0e285c10a3237fa7e6c56b0d0a12dc3754fcb91f6295a7e4cfc91f962b4c3cf8a729f971e743d08a7a9f932b6457e87b115013f1e5548fc58e6a28ca7e1cf7b1efa2be43ce8ad49efb1e6c3cb8a7a8b27164c02c4eff9dfe3df27e0c145028e0ae27dfca57017a276a7decdf91c293ede5518a9b0f6229b27d5c2ff056d3d6e25b800c9d9b05a40b2809300cd356673e8f2a84f309e4766442b815a10ac2cb84ef091635647a08f5b061a3e6675582b49eb71cec1cc4d7b9af62b5c3d08a7e9af71e543c98a729ab302b42158bb38b2e3be247ec7c11af5195e037816518a215e2215c0ad17862efc008842b1e0616442bc816d19021ce42f280710e760e82215c13b02ca047a1dacdc1057102b61da8bb30cae39041da88fd1f6e3eac21580ad1ab20fac6e7cdcf10f935666ad8577066a1a2a4a8c35f1e8123f672083b5085602b46138b3d0ae601a443e806b06621de43958e148caf0ed421580ad17863d6c701856f12a21a1425b800d07ea01ac47e865d0cae1baa4a8c279163201a21dace411f6e25443bc8773076a0e724a8cfb7015a10ac4a88e411f763e640048d17096e3c647dc8d589f333edc056842b12a239041d08fbd07d601ac39d8f989f7b356c2bb811f00a6394a6accd590d093eee2b785731ab63c647dcc43909e53ede7b2842a9f6b3ddc7d9cae11f631ccc5174faf94860b9c4f4495197863d6c7d7895119a215ba4a8cbc312a215da7d7c2790d092ece3bc833106be0d845d980589f5b2ffc5af4fab801212bc7014fa9967a3e467c8856e9f4f2bd45268aed1a0a284a6e8ca5f1ba227ea7d2c72f1c293e3e7c78aa88f1f1e3c5818aff0f2e2bea7d0ca5f0d8e298a671ca3d19c6280a7cfceab05713dd61948a649dff3bfc7ba87a715013e3e54a85131575392e2028c6c922f2bdc54a8afd1576245c577490596022bcc5488ab715d62d7c2028bff17bd006600c89048a0f2a8454b8a3b15062a7c4f085071545) (ReplayFast.packedGroup 6 0x144c6244e878ef20fb47434efb83723be44278f1507da3bea78bc73115493c560dc83db0aee045c77c8e870ef12f563c2881f17da3dba588ca4b070229f24a8ca751042290a0f9c21b03e6095248bcb1105c20b944fe4905895212dc38e481f94f2208452340519a8a0144800800c8e233e3c48b47038f262b447368bd5159d06e60dc90351f150fd65578a8915ca3d347248acc85432b9c57b8a8d15662b440da82259c922e620dcc3f5004606e4150822487eb0a843bc8f16844b0fd423f822487eb15dc199868a844b3a2478b41b983721e343b98f8a8373416c0dc8225032e008c15080ad0c4e25442db8c750aee35147c58f1503ca19841fa8779164a32f419987030e22417400584930bb61e947bb898713922bcc53e8aeb120a0e0c1c28381103e1f7282ec1d104f53c567c5802312a231d42bb811703720a843358f150ef125460118225054202b44a8505b85423d043bc8023015a0a840dc822512a231d42bb81170cca3d0478ac35f00b20fbc77d4df1836a1e024a8c9510c3f15bc2b9847f022e016230eca47070229e2112c02305423ea463a8e031be106e60dc8023015a3e2c30e877919761a141b0847f00b106e601182a1044a194c32a8d5b07e63b947018057037237c477c87790666187a112c023054202b478a8ee5023604743fc905b0cb63f841128f131e81328e5f686c5194508960ea85d5001626b411281f70c3a09ea82dcee5022e19b41f7805912a3087c4a883369e2b008c15083f707ea2f0c02b865b1c0635142b781b90ff23c544d6c9ad03b6002a82cc35f0ef1414e10f81a09e5b3cb457750518e6621f2796cae91e8e3cb2826caef142a2a5455d8a4f15020e944fa501995d21e4457741f383e609ea7c5c2a11e813dbe7378a489e8f29dc1c08a4499ab05fc4f54c9984560cf2150c023015a4134150848b09de39e43d1cdc119320ed2150d0530ea6414c39b904d09e6028c7c5802320a6213c05690191fc21ce44ba9053004641344278f8b1be602b427990191fc216dc6ad8dcb0f4602ac66a83f300ae35142f28071096e0a82647ca4314ea0e047b742a18cbe1d343aa8f47191e0a823d1c73b0e721e8a7c4cf8915bd406605180ab20a13e2e8298737209a414c2a28d6f014602ac05690130046213c8288d5b07e63f846a29019090a16dc2ea873b1b9e213c6e5800b044a0cdc1a88d8b0f7e1e8e7c587a2a0af0d447a2505594ea1a6453c50538046213c77c505187de370402c8337043e373a826cbbf2099413e15c80f305654136011884f1e05412e5588a0314de2acc40b8a3ca06f2a7c5008a6d1542205c51d50038236175c2b849ad935a002a7adca4b14fa0e0448242a78d0a4004375402380460a9c7ad90349fcf3f8c7b748739d2a2b92153c0230e6e008c7818873054d25e6038897890e719746ad833509161d4c823443b9af63f9c5ee843b13121b3c1dd42a7a06e008c78180ad10e63d046ad83f300aa122c3348311054e411c27687590a9a400c0fb83cd19aa32242b850498e562b32153c48b054e0ad427690479b6e13ca439cf4100463c0c43984ef208b40c473c504395da2b8c57d8a1314fe2934820c6c7132940c63aa9031049e0ad281fc72b14b921ce21c8f0309e640b478183ef004610e427980ab00b2028c81b88730e7225d44be8d1a9b1f363c581503d8a8a36dc6b7503b861a3d0281bc0231e0615146b78ead206e356c6db50399c7240e43998ae2a0731e447ab50379e823c0c1f780230a8a35bc05680ab00b240dc1868eab0f860f1c12482b2a06f008c78185451ade02ac7568df3086e1d346c54fe791e63f9c5fe8dd10e56290c1c38f6e868329244fc8341146d40d63a68772a06729a45778afd142a2a044858a4ea0631d5415b502f93ee302450b502d9b6e3b94628902b80de3c62814c72f1431409e4fb8a1b18ba285a812c387187f0b8c61f4c19a002014460c4d8f94d22bbc57e8a151502363c527502395b61ccc5144f5f878e0f2c18c818e99ff33fc5428f5f152d408615c82b3062602ba71bcad516162adc71b837ca03f2b545488b0116162adc8058ba116c62e8a80ec6c7185d31760e28c5ca0371cfc52550198ba615ba80bcd4d10561e027f3cfa717fe3f9a7eecacf14b63f7453950158e260f327f4cfe91b02148c54250138a8e37ca7e5c7851fae1b3c8074b619d562d825b5cb6b1f962982692cd2514d14046532890506fe29f2807ca5f06fe29da806c38114a1402e7458b00a0133ff43c04fcb97da298a5eecbdd185e299c7e58a5aa00f174c3a1405188c601427fcc21d05260952013c463004d3fbe1bf8a5b1fb7170452b482b905629ea7ddc2fd05653de64be856e9ecf118c2ea856e9ea72ac45f889ea847b1bec11e86f49b1b044402c4cc38272330a671ca57147a29bc1bc8ce2928728e45d18a4490372a7c54b8a9b1cbe2a0a372cf671431007640d801c844f1b9451d41579ef22822011cef91eb6008c0ab806f1a8a314422e8d5b0ef2251c21c84370ee61f342eb8d8d0ae5055e77c8f5b02ae089c4a187790ee63eec2fd8d6f1b6e11746508fb49d033fbc768494382ae3be47ad83f71786015402b85771fb6047a113c1571df23d6c01182270cca250c1f787731a561f32046c08d0065250e7ad8bc31ff215ba372c37914d9089e0ab8ef91eb61b941138fbb0467))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2e1ac86569b9711746e54e3f828a016241cc66b08ba1a2a335ce3f00b113561ac829b044606c412a41a789aa2b840d387091df21ad435989310e6628bc155cca10eed069e26a8a1115d619ac1fc8ef920fe2bcc36781a714ca0aac3c088f90fc632042cb8b250ef213c453e8c33067e152c56a89f105e234b2155cc810b2e30cc6aa900a834f1354575907f15e61b3c77c83f914222b843358c810b2e2c944278c331aaa28bc74581a71ac61e0441c82aa8be3220c2f8507f9df20fe426a8ae10cd641fc640859720f63ec236ac6d508161852839c397072a34da2f8cb1d099205dc2f844d5a0e613543548ef889ab19ac8398c8109aa3be42cb9087a0f63dda842ce79060d3ee673c8d9101563ee2841cdc120f11356355845d09aa0fbc2ca84909a73002469c5081892e185283fc6a908ba13542cd8490a0fb13542484ef7a0f232ec77b507b99421de283cc339066e045c83c41c383861b5c30b50798446016283bc02f005a186283ac45d092130ce2a18c329373090c4dc50739eee19ac77e8c810e4a25046bc85971d463ccc5048a75159a1c2417983f90ef2213c3f4833f14ba27a47fa8c2e9af316443dc8d788557165c27b8779012a0aaa3bdc7b90ef504d60ad8135031941c627b854b19e141be17982f513a941b652f86cf14c141ae05184f6a0d3234c46c88b9186a19dc833caf115a2340c37a4d07949227e46838a36a0cb298c5908a48a0c722f447a4b138ba614f428647e98a962c4a064c0c9006500f63f4803c9b2302ac6c850618b1a404a82fc7850f023dbc3638f46a0b714242785049836a1e0a75ac3531d692c465888b00a06f39e42b94fe79526101455c4fcb86be24c26b6cd6d0f01020e0e280831a090cf619e827b0236002a7c1c46507be1a1425a82a69b2339e427b45b58ae615bc08b845900b1120608e8b3d1b220ce42bc8e790b26051c24085b49eff0d4c65390529a6f002469b4f7b801600340048ec10a3e226a646cf651919164e2c785929cd3118c36e8684986716342784bdd89e213dc05485589757093c73c4b1986720cec138822e92032bac5ef8af287f3000c39b89008373003408d85788047165c640400396322f745d58003004606e424583f907ee198c7bf8bc30af216442ce80110c4e3f2c619811f00de0a9c39d8d3d0e6240dc5544d3d9fce2b92619c1b917ba2c64619893097bb008c6404b1980463c0a47ec7530e9a39a2383cc791a4915b6650904e89d3280c5588c09147910ee54d84c515050cd66e0902083bf28040e28a3a815b06c415b402383be000c0dc87390b1a0cd42cb85990c4e02b4011801107b60fac2bc811f00de0a9c7bd40ad8372122c2cb8e7909de02b42b6433583be000c0dc848b0e720cd4008865d0cbe356c2c685971cf213bc2cc80ad0c4e15e4274856d023e01bc0368f830dda23f421d456d8f463d02274c1df0cba356c00185790372122c39c865f008e0cd42c685971cf213bc2cc84e90af602b43138b191656400425c86c10dba1c1c1228243001a38940ad856d01f233047a0873b05760b4c5ee8d3d0e563c448264bdd99822b5c55c8b030b822f7281ec69914e940d601b80330a193f7e39a8a249f97311c5d58fc89eff19741fc400392021ce40014efb95de285457b8a81149e29a478f8b4318b915ae6b98afa8a072e642028502800724040dc856b0b2e33543a6800299ab315450f8731144d2eae3db8baa8ad73c0c48087370ad515b61e5875b078915ae77d81b91cf215b41f58cd50c4e25f42b58f7b9e56338e39583f515b515b60dc856d015a338a2b5c1b90ad62c64344822300453bee0dc858d1e05338e6c8802299ab06e4480848b0cba0fe42cb8e7909de40c47a04bdd97ba23cc47b8c0117fa22a46718e9319aa3bc68248ad69d27294c4ff8a8b147231745354cd58a322e642f78cd514ed35ee7bd8d598f2e3dfa5d9c56d1b75240664081df976606e60dc83db120240d40ef856e931b15346f9475f8a8a3a4a0efc1df03720f6c02889011e061d4c0ee41f38baa175c00641df83e606e41ed8d4503be0144480875f00e21ce42f2475f87b615dc08b8d45001a176c78183eb07da016439b8d590cd23704778429186a20c342ba41f383720f6c6a285d5001a014405689010aee045c0ef8f0307d60fb402c875f0cb20a442d88fdf03e51d7e39b86688aeb0cdc13383c683bf24046bd8f03015a06e400883db120201440ef85750ebe194432f8627131a14e421dcf2f0e7610ea4c6c1b907b601442ba81dc8ebf1f0478190470ebe15dc661898c8aeb24042ba8d7b8f661dca2bac5751e0533066bd8b0315b21ea4540457583720f6c2bb811707da01644808d4503be02b439c85e51e8237043a68337048224120efc9010f7e1dcc0dc890103be15d240fc72b14e915d61ed903d1e05077e0dc85d70baa003448083db0aee045c05681df1e060fb402c821b0aea06348098f408aeb0d5419b41df87b615dc08b85d70baa00343df81df0aea1d4c30447138f021b3c40f41df8f7e194432f80130a8a0fb439d860900b2077c389870519813a4e7498600920306e41ed80111df63be42bb8d451201230e51d88c313c109e613c8a5c9f1f3f2c3c04f7d9d8a2c0457c879f14f93b167be8ec49f173e2c5808a7d0f422b527c5cf8b0f361e645394f8b95b21ebc5404f15880a) (ReplayFast.packedGroup 6 0x411439c83f50e563caa056c0030622198c3af80ad1ab63f841fc856f07da1afc2778e66815b000c331873906221d7c0ee9071015a373c0d68f3f0ea613c42ca8e791d5636fc6d18ff71fa20dca056d06b014602b473c5071926a41c42104d3d9e06000c3af86690a92419431390910d6e0fe40ee90450fd213c462385951cf234f41868eab0e9a0acc12483c7079e057c0c74fff9ffe2b9269ecf2f1a7a1cac82150b7836a1b0c57b50918ebe19a4001909107f20fbc35f82510eaa36fa848c75f1bd2000c3348549208a1fa427884f50086165473c80a30eaa42dc1598dbf048a42447c1868b087e118c21150b784a206bc7c18dcea0cb1cec00150458b1a3e062a284f09edb002c7c04af195e2283c5248f6d20c9035606a8092a04b2ff45cc8a969bd31ce40014849801221223afc75f16dd30fe05e8de88ebf3cbc001865f0cba40945498f030ebe1ce456b8ab9080a3d04509873b208a29340ae8c3f13e503fe05483130a9a03fa812c0030cba3c0c39c875f0cbe1cac5448a5d14122b3455784051e821cec8228a43204a27a285acc03058d42ce3998a18a08b02a42a690451be540563df865d0cbe011c18c818b0aa603f43038df702d2405201ac19b00692d662028b58a1631cc452a4d91880a14646244b6f95b61cac576475f8b1a2dbc2a2875f1b2213ca215c42b14a942be54686cf152942b67998ae4a1572a843678aa89d2730045fe8b991d2542a62cb8c28a14f298c4fd8bef14a1429639a8a1aa1472ba4850ca7b14923174507509f95662ce44f6507180de004422f811f0af1095e09c8058843341c4278414d87560eb412b814d0431427651d909b8e6a285a84cc1b11f75253e231894ea0eb10245a24373924e09141b94fe582be05a407e4f9986123e62775c45d1dd53ec614c83c49cd3123c2b7489f913e2baa728c405168731745a18e449b23056c78c4b6183be0b0451d4901969639a244fcc5d14952126005800d10f91fe656d8ba3155d127e52f8a571746294a218ca9f152e2e64541405188ca01420eec0531b21073e0528f848197032c019400380061e92011c8b3186a1b2c30b82590ded000e0118003039e2b7c3cb8ae0839f000c3c68ef900461c9457c879f0f3a29f456a859116fe3ec2010cc0d113d000e77c80230cce079433286271902165c4248adf15b62b843638f771eb63ee44f4800312d239443e68add07460d9c3bc868f18ee077447988f111ea2ff45c588b9186a2cb43a586790dee0b9c12b8199046e06a401081ce83bb2b742cb8c9316be16dc7f28f108007212464080230cca3be42cb8ae11eee3d6c4f48fb915b62b7c33385431ade30cc24f87bd03ba028c001848d07d63b9453a87f90d7610c417a821f155e377429183770c61212677c8c810b2e008c33381e50cca189c2ad87250e662bac57c8a2f0d8e2d8456a8e5115e61a447dc87cd07460d9c3bc8c7720ea23cc47888f517fa22e461a89011baa2d3c35086f70dea12541ea8257046e06a4228c84908a141d6579859719262d7c2db900b1fcb0ddc2b78d55125a37747f24fb98b2e1ddc3b9835d194212342418ea79b6e13da728c5971c9e1f341b3877912461ac47dc4b618e4a320401186651df2165c3998a2f1eb627c457586670a8635bc61980ab000612347288ca10d762bcc77281dd1fb606c45b0843114fa3a9c5af8ab7149614ae4798c0117a1127e728815900a641d424f8a751f7227a47f182f50a562a72424c849106d425e42f8b5ea12b248c2ce891f0eed424e6788ee4a123386426f84ab0d09423e1118e0a833f09bc0cf81e2a11b08345a74cc589621baa335c117198a19aa845c30906ce195c4984fdb8f7a2f9a77bcfdb1fb9127e2c8805520f6014c77b866b060e09c411585d50bae127a728c59112460fe47288778a0eb154418780a503122c32728c5911c9e32843b684d320e92c4e7288e4e88634184619843116261d040685089836201627a6cf5b01521fa47a68e78a10f3a2c73c507f9daa3d6c76f8f44a0b72da46e9501d95f629fc80e8a668a5714ac31850118b1e134c2ff4fed8e562ae2011c0230f493d6e2a58df29e9b399c0014ee38d56372a6c3c1b3033a20e2387c7770e121de21aac2710671008e011878d19023be40e8c597166601f43b98b31189e04e477141a7801a361a079c35507220f2a076c30903620802011c627034e198477c870f00462bac5488af30d9e32042cb80ed0b6e324c4798bfd17322adc079905b0a123fca079c5971b421c241fc905a81db3be46408b250b2e1c3c0118af315d6069c33086270ae615bc61481011ab61c243bc833f01da29948088f4d11e220643a08fec81db165c2b984f7011e1de4278856f109e046c1af8e89066233c42da84550a7603b407988c11a6e3d6c0e882d09e9b29943678c2f210d008e3878ef9034e198431380230b6e1c9456d8a8915ba324c4798bfd17163d3458285d30b2e2c945668a750a5a1d2c7bb82f51e2f3b6c4f440238e1e3be401187251e663c5c52e8b05164a15cc53a8fe318520404617870911e21de440c833f06513c5e6d08709109e3dda387cef920fe2b8478b8fb10d520fe483d8e4f0e1e41d278bc5971e2d421e4a08a7ca0ff3be435483f900461dcc3879075210d41e61aa907896c3015c1ac81b116c23eec58844d58d5a135235ec48d0d79)) (q (ReplayFast.packedGroup 6 0x13bc8164e298afa38a2667c323199d38862898ba281db0a640764deb8c2242da6a1c5191ced1c1e19187069853165c27842ed85520bb25e1c2fb12312cae3a28fe8883f12cc20f49bf80e2390a23ac4751bd50fc627783f0920f0f6c483406384a6018a203c7d50fa22c7420387ce92670c546a145858b8605dc2f744078d96072430b43e5839a185a150c5c11925053e78190c70e72433c87d8f03029e21cc2038cd50e762f5c7e482a107ca13a431990c889d32a2471090bc87cb295452d8a5714a60f9452e42a199fe0a845744407829e43ec78180ad19aa2c4c2038313178624c43b7876b056a0acc04e8243035e2cac34380691f9d101e781814f10e62f5c87d87451e02424439d81e714be296c52b8a5113b628d436385c1193a395a0f3cf011f921c1c03b8f6907762914479888d1ea501de3638f0118f623cc6008e491dee1b1c63d88f7115223cc4468c0100ee27747b58a3680ef3004734888d17fa300436385c1133201dc27e81e7081630a45e7842c829f1ce439d814e85432b4c5318ab514f6438c547414f829e3c0c27487b50f6e1e3487d8873036a0a8452f893312f626fc54f8acf14ee2ac4574900f07762b9c5228c7b0a2223cc47888f7111a2064454899909fa16142c480c3018215cc0808329065a0d0c10982150fde33bc2038000854302b478190fb09d21edc3da8f4919aa21cc848814f05422f0e2aa856f1c322f0a77dcaef1df618d450a50758e6a2882813c73513ad3dae5e780bd133229ca7a4c7390e763c0c27487b50f6e1e3487d8873036a3d2463d88f3180239243988a75148627a45e78aae9e933c0452d8a5714c6276c51a8a610b8232743744f2d9ea62912724ca9714da27845e78a3a8dcb120c35d414f9e0613a43da87b70f1a43ec05689310ede3354372873b0e7242c41898873212206d463d88f317fa053c866831310e642440da8c7b11e62ff40a782b3036242ea150c2a10c52435a150d08b0541053e54f8a9d1c923dac5d281b10082053a372c4e91e0643ec39c86e49c4f1cc45664b618e6227a2372c57b0f6a1edc3c6874510e61cec87a81b51e021b945b08e271def1cc45574e2798f623dc45488f317fa22346008e2714e639a686f8a409c4f17044cc837d00ee17bc27e81e7097e30a40bf8bf1146d30a64f589d913d218a483a861696c33c0454d8a9714da278455085c1184a1ba2372cad314f627bc1db8c25185d15b6372870718f623cc47c8c010fc63d242b68735204d15b65368a1f1c4e2d82274cf0309d21cec2b644e98b2239a45f3877304a6432c27483708adb3c0c6148f030b3602b47968cd506263bdc2b68760a1ff1cc45724e49953e2aa48558a9d1c423922796cf030b3643ec66a8ef719423cdc86287391e592bc657e8ae9036a2bc2796d0fd1e5a42ee3988a75141242ec56f50fd9ed62aa264dc7211936136a87dcf0321f33f4466a50f794de1e8455650f594aa296c52b8a5114d2276c2728a34901f203c0864c9f993e2a5a879ca9b0f262aa2878d0f10c7618cc50750f1951e18d44ff50ef949a317450950ed9482317450350258d8e18cc8124d418aaa3502875c55321cd43a62a983130ec1439e18d8760a1cb330467f8a9b152e29b45548a8321c70dfc5ac484da002213434550e199f62e8286fcbcf13cd343e1138a3b14da278416f8a9b152e29b451d89e11a1e43765c68bce923b1efc2a78761123a1f9a67ac7c30aa633d25e7c2df179d363e77f8d8e97872f0c21e83dd095a108a48ec7bf09b224742ff80f51b5211141ec8eac8fcf1efc26c86070bfe05042c9818d00de01b43f390db8e421c7c35686eca1b3071428050d78c662a2286ac08f026e02ba40bcacd15b2281c5398ad1102e2902858d0b114b910b63988a4286cb0d942164c798c762822056c003015a31e462685970eb213cc2b984f1026e0fe4491902ca1a72abc868c73314413bde2cd8931194209443ba44e9827215ca150c1b51f920a8427488f317aa31ec77b50cb97ce16444a38b470add419639a8a9c9c932a0c54b8a9b1c9210c263ccc7919a940465548a9b0f4229b26f4c7330e62287a63cc0ad0006189c7349065202231e43318de9219e422e7e890c92116432a63ccc79219f2a7c866c73115b539a63da859117ce1dcc65084831cd1432e1fa8fc92195422e3db908b16fd43268648b1317ae1e343da8cff21962a245728f11185a2aba865ce950d8e42f452b8a53044a296a85ec6c7217a31ea864cfd12121431e3da859118510f962e083e4a17b23cc5fe87310861404600180ad1fa22b7c00180ad1fa21cc45514c79800602b47e88669217a419484890c520223f2439c8c78a0231ed42a78be720223282862cfd10f6e430e1868e9e81031a4404050c194ea42fe3988a6ca17b000c0568fd11bd22c4c5eb878d0f6a424439d8c7998f229a452e89fb146a41045284c79a17a189c63c90bf14021cc450450bfa1761cc45549041147542f65668ad9140e29048208a72a1772b947888a43038a0b746024c79950229bc51b89fd105631e42e090b9838a3972848caa320e31cc456f4fd18f662ed44988e96815b02b45b74e938e562b6a733cc6700123c32056c0ad1e81368e57d86c7160534f656f86c715c9252603789488ebf123c35f44e997fa3a4c27440ad800634f43318f030ebe189c05686b707f2) (ReplayFast.packedGroup 6 0x309c18d905d0ec207fc07d45078a0e1cc47c44931804e22ac78148e7956a1e7c53748df951e1e7c53548ab8f6a24c2388caef152a2bf431987108c0b009c3028f029137120c02c48918e5627a22c3c8a11136005444888e711be22ac46b84050c663b8a240c1b50b0d0e9655c8aed152627cc50983a5149906e60dc811b0902326403341b980da01bc0dc46058f6a16445f38c55181a0d847448489168e18142ff90030aa60632851caed1606284c5268da302ba42e27accaed142629340e28f588fdb24bc4bb89bb0fd91dc63db8771181942560eb8208a01b07144fe500194b643b45394be394ce43bc53f435586aa0cea518caed146229fc5098be31499309661287849ffb1a6451541b7836e13a2389c7131e8e1e127e6c5f30de60ec27d6c4450886121426f4f49a146298a7a1ca75148631745044f3794a227ec52e899514693bde1618cf320192ea67fe8ba91ff61e22775cbc10549009e39c80268c9b43c45748a0b0c9a2a2a773c38117253b8e1c08bde9c3b06d44ba88f311ea2ff461a8e1d14ee3b8c5734e2f8d1e1db47174bdf9f5a2f7a771cae9141639063488c7e9c7f0b5416e89f69c2f1ccc50b4c69980231a2707c2d50585382e5218a470d2229226c3c39f066d32fe2f98b9d192525d64ba8f4712ea324c30e4c8594ee27f47a18a7886eb094c1ba4931a12a31520f3cc851371009e66a81e7004d20e65728d3d11f51cb670a872d1e9101de77b8a96804f335441c8f03126233543a2807706ba3cfc39d8fc9004e32fa498c9311e0533365668ad315a2020450349318e8a01dc66a835d004e24c408e8e0b163232e412190cb0ee924c666a8fc9004e24c439d8cbfa1fa309e3988b4995b62b7c5728a090c6a323a4bac1b50f1124c63a2807706ba3cdc0d88931218a2c64427848d0906046c2b78ccd12e919ae115866b1dce1b74005811b06763b8c6e0402799aa009c41ccfd11e0519ae36f82291dcd15e6540817f13e90cbe1888663054902861ae866b211e32ec03480671c1d009e3a2807719aa009c781822b001e0d746ee8f3f0676045c49190211fa6361a013c74500ee335439d90c9065e009c15982b90626435419d8339044608a41cf8c2700de019c72086eb01423bac02c40279b820d6422e8c271b9e04745a48579004e0a9a197c74500ee0cbc0d989b904a2093c7e98336865f1d1403b83110362309c6e7811d169220e419780270bca0a9c65f845d1b812d2635f875f16910cbe08e8307090215e4197845d1c7e0ad2613c4651c2e1afc3af848d184e3514666cccd0bc9385e2328c191f0640047e68e16a1930d7458990c921971d4415950c9a19206cc1288fd3197543260d8866b9262213c357866aa18f306c53550c59b82016408b8b18996310147224875862632c201ec875007a1fea85dc73b142d39562e08e54a117170454050718e76293a204c4090c293fb60dd8fe980da0a924c0c4051301064e03681929f9702fc000417b82f617ba60dc6c3098a304c3198c1a9ed700bc015802d0a0131563b98fcb0ee906e623281b8977b1e143c083770d822eda553cfed155d28661958a4c9363154c6fb414f829e42c24ccc2dd1709201e81f8a668adb1efc2a784d90ec236e46f6414f99aa053c2db8f031fa216443da87771c9e0cfc6508b4710e606d439d87070f1623c440c8329020215da03bc077190113a6105820704d2078a06fc17f05be2f3c40380de80ef01dc24fccd503cf3c0c5eb90c480ef433c62a807714321cec52b8a5514b6144452889a1122a053c2db8a3503ce298c3d88a690d8e0e043c488f3111a2ff44cc8bf1093e13f44ed840b08123dac5a289fb0c6a185a0f3ca551fa23fa203bc73b18aa26c45538fc9029e16dc781807714422aec5378ab5147a417c4798c0118ba280c5de81e71ed6422a03bc07713622a9c85d407798aa053c4d88aa70ada3c0c7e4907100ee422c31984e9152901de7b5807721fd15b63838fc90b6e28cc5128a1b1a5e28b450b8b590a2230ac50e89d71ed615b2812c9e91486343e5f88b87179d2a9e0a790f90e7633042db8aa71a1e3dac3968b0314fe29345098ba918063172687c70719821cb455c8ad716062d645494aa79e021cb455c8b0314fe293461589f29363053c62a8a1f154e3f4454e873b14da2aa41bf8aa30b6e40444d88d4d11e6409454181e71ed6077a553c14f0e762a9c5368aa90b6e40446a688f31802343c51d8c5d14023dac87248af8c5231fc4578c08a17b0c5c85bc6630ec140b632f90e6863b1d8439d831c9b33153c6cc50158a9e13640a8900f808637b27f9cb87190d317e38f8c5f0e313fa63968a669f9f0c642aa8dfc9e9300240068f489ed71554020866319ce17940b58161051d3d4e004800d0016226a7a4c00b11c13c7e3618aa09ddb43dc55d4ed98912137a73bc00f1ced0ef63da83bc9cd3165c73448278c9e209a3b8c77119693ace3168b989cff18d478f4deb861e3b626efc6ef1bd50d6e1ad8dde976b1ee45da8b651d2d19ae3358058804b01e40124b598a322d6273bce7f02490ef62a283bc9a63102c69842198b2e0862011c629004539ce80a8cf481070ba40414575872215d2734cff31851395e0068eec904f14cc41347718ee23aca597c681165d38ae3e08e2a9c93015c739429187220a420e1c62f03851e8e02b87a29c87))) (q (q (ReplayFast.packedGroup 6 0x2fc21facef91a8e147c64085d70b2e2c1c2db87a50e4a2b745218bed11e622345c583f51eee3b6c4b489e905ce1d2a1facadb148617841fa4d47843216443de8b7f1eed00863de85910041147e64085d70b2e16dc28f863f0c7a2b9456e8a4317da23cc446873d0bc3149c5578f7717e2178216dca4305ce0b6c2f0cf5b13d1147e80285b704321e942f085970a3e0b9c7bb87251e2d147e2f085971eee1c9476d872d12d2147a2f0c5e116371c9452145e18b2e2c6c17387251eee1cb456689e906ce415c7ad877914ba2a2434785e092ab143c4ac8df312a92c6e392872d0a4e147e58d8dd28433147c77c900719021f342cb8d471f7208643bb8cbd1d1230a46f78b471cb2383c29d8cf08a3f320428f8ef91a8f39a46a385fb0f99351e2cb8e228a3f147c78545d78e4a2b7a28fd0af1df2163428f8fb9197a1ddc6148def1d12151c5a38d468a3f175c2ea85d30b1a16dc2fb85fb18ea3b946b78e030f4a40147ec863f17aa23cc6008b8b1e0e42e45708a7515120b8428f874aa1731c943998a7d145e2f4483089f09fb30fac1f78e890dce1de41238251066e26b47ec50af9df21f347dc8fb4a11f0b7c4f84f6d801a3db2450c00d0012002c450506393fa0bdc4ee50219f824082800d001159d417630a8a9ea0b3066c0f1503d848608ba81bc2870d2e1bda6bbc0bf011509e613c8a428c8b192c57c864515bd192e3258d77142134fe31f8af915be190c547463f9a7e18fc5484d3f8c7a34fa6f2c2e114e9170e2e18de4961f0b84587502986861f5231bc6371516190c56d4ce599ca29d280ace171485403e3998a749a4f349c52d50038e66289221dc43b154535c63bb8d710ee53f4e5678a9b150e388455643cb879603bc1e346458c8a283a6c6cd8d206d230e4618a26823f0164771811e9ce3018c7384c9795ea2bec4c88aec81bf037c53a4b53862a325a0bac17519c111d600f8b5308e908662cb8fb90ee61ddc10c82530d753f0e20a83de9187290c13c88c284330fbc24182190aed3e263f39084974f2a4c5d38ab89ec3294c52e8eb314ad35466a885729e4f2ab47598acc9dc7165c35890589cab06c41024e2b853606c410546378c5618dc5444333866624b43bc42bb81520aea711c7730eee3ee46b8cc771ae1383e6068fc31eee2bcc57c8ae10d22383a65eccbd0eed383e5488ab715e62b5457c8c1b15d534fe3248a888c7f18fc5704d279482316c5394cf981460d62675caf315c21a6457f4ce98c8619144ff4cb182fa0eb21acc3b506b2090c19d4c9994e629d4535863f17b131e60bf89e898ab2f9c6fb4c279b363eb25f3c191027a05042794bb3813e13d25c0d0dd1c452cd6031825117011a366ad868c96130c4474549b194f626c453c434b85862e341a540df959a27a45218a5d01be2aba518ccd3185126f62cb8fb90eee334c67584f6936329dc53990c714dd038604a80e09303147431a898092db10140e282e3017a26f47224931a052299a48ecc011c1d23b65a38e0291cf289c461caaf1486321c4f448ab81ea010a438c8c3152d1f9e11186ad0d0d1cb66908ae4866b29d419a8acc8e3f1b142c74711843e0cea2c9c6c50d22163e33b90630f0515b639b814e893f1edc60643759a4e2b6219acaaf15ca290c2e088ff1ca909ce331831b1a7d09c68578a8a83731efc32f90ea829f1ce4058c027029e009c05881b904e23f3c32e90150baa38aa138c02703721f0c058854f217a09c465b8351061a0a4415183cf056a26e40c590d5067509c601381b90f8623b458441ff8f86153c85e8cf5201d07ee44889f28373009c058854f04e21efc32e84d90ec21cec0fd81b90ada43a42ea87e683f707fc2eb815f0c0d06e60dc80270162153c138865d0f7e1d8440884d9123a17542eb8ded093e19740fd872d0e3e1c84139887106ea0cda0dcc027016209c432e87bf0e7613640dc891d0bae07fe66f81ff073d06e601380b10a9e09c432e87bf0ec2204426c81b9123a17546f68335093f0c7407a8d990b1e2eca19ac65d03f61cb436f871e84e3009c66a87110e76127c13883351dfe1206240872b16910cd63da859106ba1dda138c0271156164c1388dc10d7e014c847833484e3163c22e900319be0e7c138868c893f1c4466a849f06ba3c0a46fc63517dd120677f8aed16062bec53f8a13149a2bd42408bff1cfd164e7b28fd3073e164c2eb83068e23335401380b10a9e198c1888f610ec1193622c84908c0b2bb45818afb149a28c45098da3108218d40e288b30c2d17e651b879f149106e62eb81b88b0f07143638b928163009c058814e867b2cd419e8a888a0f2abc5448adb148632c450440b18162009c4088f02893f0ce419b8117023a26e4810433d98f22b6a19ac25106690cc653a8795191d0a4e66b861d070240f2041c99b1a72305c0068ccb04ba020c45041ff84d61c7a058c0270162053e24f814e81e71cac53340b1804e18142ea85d701621f0c0ff85f90b1e16442c9872d052603ca0ffc02701621f0c6068f0283eb0c640c589b08163009c05885911e0502c678186050b6e24c438885b10e76009c2ea84210bae1ed43bb877306c20d7474484831c0625b405885070aa633a42bb8331066607d432690fd036a161c46f88e70a263c9c67c879f14ed07d618d876101f607fc0fa833d0061161e2d885870016) (ReplayFast.packedGroup 6 0x143c39e8961002a18f4424496180160034004803700623dec4b084d90ca61112692ccf50f8633c4186876087ff34dc004800b001a0ffa680c54d0082103c18d8c5500de01b46f687151c76337e82c820a8f8f2ae466087c699af2cc405583d299a721545b387850f4932ae76f84f4992f1cac5644c3389160ae47e084ef0b5d23f639c873b19ea062c73981f500de23f2616cded00de339c2ff86070282063260ac7c30a9e42f25d9c3091d152e6e3de8c0d16ca06c43ff4b838b82293a5a9cb0f0a5a1d2a4cfcd0111ed26063ce86c7133d0b3e1678980965b1b1c31989d8961b13c43b98777091a251a57fc5c918592a3e0b580fc93b3381c5cc4991891616ca4aac5451add24ce1a290288f8f1f1c4f9492b8e5613fc4f480bd1485207e40f8a7e924b29cc52089e7179e296a3e3ca7f149a2c0c79887c6923b295c295c52b110921be4428c03179d1f1e29588208f1f15f4603471f86760cdc0b28cde8c7f0ddc19b861d9a4a1c1c7fd45eb94a21e5453345d999ae29322a8cb831605142e55f8ac90d322b0a265ca3f070229c2243c9e3155a302c53744418e0e0b0221fc3470ed110662ea84cf0bfd04fe09f815b0321105e4108381123a23ca1f4ca6314ba23bc52f42eb85d629021e6cc7b1ff61e0a175ca1713b228dc1758a348797195c02c43c38fba3f5c72e43c1817a147403f43158a9a2eca167c86f0fb6350a166cd0f149d05ee2c1817a810f131424b85eb111a160c2bf8b4f1322066411b83d50abe1f543f78ce110d6000420680871aed0a665698acf182a2b6214bca9d157e15f456641878bb23aea0b4cdab1be6033e0318ea0819b36b4054876f194202361f784f8806b1cb47ff4033878200cc020831501f602a4781808d0066010418a80fb013a02a40668035103a2d4c0c08411001a0a5c0678b9b04e63202073cd7b15f224ac56a40cf80820c5401980fb013a02a40668035103a2d4c0c08411001a0a5c1b383cb0f6e3202046c041062a00cc07d809d0152033401a881d06ce2494067805903620a640468932819f0fa4221843f0cc2132c76c84870ef1033618a80a5030e2c32063caf915d62cb45794033878200cc05484f51eb6122c7cc4033806602363318c80806b06b41b38f0e8067031c1e08041006601bc0678181076600d40098e04806b0f0418a803303022c3405283b3019e031c066804100de37b427481b10562016424384891e3500ce01a80c707820c5402080a9013a02940738033011a05a422184110826319c06b8297212900ce00981ad1112002c01984171b6505a604683e91d56016414c82cc818f0f0418a80410cb607640638c6708320b3c04e873f0e7a035a063c65b062a010471683c1018e05a40c08067161a10540528445088612147558fb100b107660ec829704110f062aa854b19010b361e08209078a0b340f143c180e201b414b820917360f12167c31500822c342228443030e12147558ed700b100ce01980d7035a074c1034035862a0ad4020803504120f0431f4035862a0adc0d682b506a23e6448c804103da0f0c6a080f7161a0b3c2a8850b03b21884311847d006a18741d08bc1079a132c3e38441091a10d21e1c315056a0f0c31fc919081e3be2285c3150082350407b8b0d0a160b3c3a14035862a0104019803519560efc104461d818e0604655428185020dec6b045e1895612dc30345a583ba02ac02a8cd319421d7415a458b861a337228fc7370e724132256c3670f6e1dd223ac7b50eea1dcc2d28ca088a30ad46e380ab04a201621fac5e909f62b2c5558581180d0b6e59986ff0ef1000e0018ef8826311d464b40038bae086400181311635000e2cb856f215215cc1fa80211c3211242878c29189631446ad847f1c86187c2568d2b04a21a3c75a83770772371c67887a50e3e2b4428d8ab30e7a143400180e9088904c6098872515b904c676882192152165c2b9856f07ea00843928131160e18fc39e8f1117da23cc44685e08263165c2b78725004215cc09884511e220b6c29b8d550e7a312c23f83eb1c862b6c09b808f1a56016481a863104a20ddc7bf44518d8a00842cb856f0892356c61487251e222a2429d8d5113d20d9c1738c3d0ef21a3c83441318d8a138c2ad8bed11e623d447b8b8b186a22a4392874b1ad224bc56682db02622a221fac7cd0a3e356c61485470a6a3a941fa8a8f13de2bf453d8a4915be2ad43218c3d11a22c9c5e843f59ab630a42a38ea50a1e112431f874b11a622e41fa8a4f148e382c79a43f59ab630a428785471d4a1d2c4688b270a6a11241fa8af70c3a114228fc5970a8630cc6258c5108fe390c09b806f00e23a241998d8688a3356c6148547213d0fd61fa88d116ce234c45c8ed10d8a1e0c6ea838114e90fd63928de50e95086610c878f07ea2c0457c879d0f3e2b5428f8a7c87eb08643c78ec50a3e35ea098c52d098a304437a85f302621a5434b858a843308641fa8aff08a2147e0108c8088a32bcc58085b714960e8c2ad8ad508a2147c640445195f21b145708bed11e222e45a78dd511ea30d44798bfd0d222c1c5758ca30d421bd401188ef1cfe08dc0d484bf07aa114228fcae115e62c0457c85b717da165c479888d1496255428f863e92ab2b543628bed11ea30d4479888d0d22292c37a84c51522147e3998a2f1eb627c439e8ab712aa)) (q (ReplayFast.packedGroup 6 0x1cdc4d841558b2e213c3db8a810f1a0d746258c290156123439b892308a232140aa42258f6e1ed45398a8113ba16ec12e82250e7229ba12ec7b715021ecc3c687810e6e20aa112c8f3111a0f0439d8a36834f2294451882d16ce378a0aac301146d047e0bf852f0be9020e6578a9c80eb31143a540378d1e1de2018c6c311bd00862e4815509fa0f54229401584820812006c00907fd002e49187788013020c006800b0012047c00a87391d8200dc39b8ccb1afa1e743cf87910d8e069c60b88cf006230547a98633173222d43fa8e1310c200840a74031801600340048d39077a002c004800d023e005439b8ccb0c6a00dc6be8791119e1e740d3879f182e0564450881d13361ce47608031057a34140e282d703ea22dc61f8894806f1cdc006800b001221f401b81a70fca233c3da858713361cec12e8d7d0c7a305c08f801500622f0466582250d8e265443d8311065e3d4c03a81690c051f963b18e568b0f00dc0d385870f6a3e922c3c00b001200341de863d182e1f9469c82e91afa18f460b83811a72002c004800d023e005439b8587199520d60e28b928fcb0aa46be87391d82002c004800d023e0054041803118ce1cec12e87371996089436387e5112a103c18d8f531e1a2bfc72b8a3110c11f966be863d182e0e0439c8ec118d2321a38ac0e30b9233f231ec00b0012003467d887c8c07332c6be87391d82002c004800d023e0054041807515fe21844de8dce80eb332c39c8ec100160024006811f002a020c03a42258e723b04005800d001200dc0d385450a9e3d4c08f80150106332c03ac14f15fe26d201bc00b0012003408f80151afa1cdc66586c70e7217a46be80090016003408f82251ea61cdc6658ec10b82020c01b803100ea1e0431388f31f5a22342aa873b112a2fc412e40758e723b046be85c10f0223cc5fe80748bc7165c771830680eb1ce476084090b82002c004800d010620fc03a87811a6223cc44684ff0c2e2d141dec73b11ad089639c8ec100160024006811f002a1cdc66586331afa1b1c112411f8e72002c0068009006e00c441a8f5301de069c32e83bd182e1cec12e8ec10bca180c2a484431afa0e7c1f785e310c22f9c31e811f1f2118f6006800b001200c463384ef121e14ac44a411f801215cc27981371e32047c8418fbc8bc7003400580090c0620d47a98031006e21f407781a7077a305c6be8ec10bc61cec12e89a911e622341e0863d1129180e39d825d1d82002c0068009006e00c441a8f5301de0ef460b81a711c2180c2aa88631129180e005800d0012238401b8031106a3d4c07781a70cba0ef460b873b04ba020c22287370976053c4da8d7d0afa1e845ed89a88bc720d47a9865d00160034004803700622f043f285e31d82180c44a8555081e09cc38a84448bc720d47a9800b001a002401b803101de319c39e8541029e178c286486389ca35f23f2c00b001a002401b8031106a3d4c07781a70cba0ef460b873b04ba020c2a48739088a35f476084bb07021e842e088490fca2252424c65d0e6e340241ac8490e723b0439d825d106a22543018d3912da1cdc66546039afa180c1de8c170e760974041800d0016002405e88c1119e1ecc0e889b50b92038c687888d10c623cc40889a9034d230632f8d7d0c060ef460b873b04ba14ac0d387bf0a8a1d841888df8906b180c1de873b001a002c00480310a9a1ce441a87b30f7e3854460831b18a92306004800b001a180c39c873b006203fc6fc48358012002c00686030a9a1ce439d8031205a18f607f8dfa8c07002c0068009106a23821dec00d001600241de899b103a3bba1dec3bd164a3e921dec00b001a002477940ef8a9e2d6a041c3ff0e7603bc0418d7c81df180c44a80ef1eda0024005800d07fe1ce476080311f9e07d47a98519034d020e004800b001a0ffc301889501060c4c828899a81f7168403e40838c0622540778f6d07fe230431e850f001a002c004803118ce1cdc07e80fb01520ef409e88cf03221ee42d081b900fa020a301c0ef1eda0024005800d0a1e0ffc39c8ec1006e00c4290851d1ea62d6c0d343bd9182143c006800b001200c463380fb015237e2077c0ef1ea60ffc006800b001200c439d87370e7209746658d7d1d82101428c8521034e22540fa8c170f3e0e0463640ef8dde258446083ff0a1e002c0068009006e00c43aa87390ea23eb472b8a310b42359c1de85e701de180a4b0c00d0016002443e8961182e33ee72b881d1bf52586006800b00120ffc43e873719961bbc1d18cfb1a721cec4b0825c99f7003400580090062198c7754961a08235f2460c3ff0a1e002c0068009006e00c46338bc111c2230476085110a26145c0d38f53112a2d6c00a896101fa399c0b8818b0e760cbc39b8c1704ba053c69c8289136a35f416e85c90f3e0e044108cfb076125860058009001a0ffc47088c11d82145c4b04d2b8b9230125adc65d1b39258644a831316b5230639c83fe8313029c0c480f88c7b18f466588c11a6e18ac42448c18c7a332c005800d0012230400a86291091230639c88c11ea6143c005800d001200dc01886271b6618f4665887d0c5e21ec39d8151088a13640d38ec11a02147444a48c18c7a332c006800b001218ec43d87391d82146429081a70372225231ec00b001a002431e8737118118f6004800b001a) (q (ReplayFast.packedGroup 6 0x139c0a087878e6a288a0a0c56d0b5a02742738fdf0ada16b404e84e7028216ec7e2414189ce237c2b6857b0b5a02743db8737196a123c1ab8eb106ee0e3c18b85af02820f3c14f8e1f0f0e23cc7e28de911c11e1e294888d0e6a42745f88a33145a34bc7238a210f3a1e1c2a088f7143a22a468848df89ce15b42d6809d204e139c2b685ad013a1edc39b8cb5091e0d5c7588377062e16bc0a083cf053e387c20787391556237c479873115ca238669e878a91bf0274446873511af28747108a20919f16640a7413b86723ad409d805891830d5c19b48a195de2a045278a1518ba29a244aca41130a296a00ac1ab002a318a20ac415087b0fac21e487d87e62c5c033487b96562adc4f885211521168e05585a309e5218612881b28cb32b9456685bb157d10760ea81a088370e4c19b43cb872600320f3c06d03cd08fe5808ab70e2a2b1a0fbc73719020766184806b091a120c244848f20d60f2c35986af06ce0acc6d581ad00ce3f0c1ef84f1008a106c20e873f03ee0764006823f0e6e2f7211fc7bd030a38d41e441f78a1e0fec1848367056636ac32c81f70ab22e6c7ed87bd078e0ddc3d28f0710c208fc5638797158908fe2e484fd111a23cc3c5872d0e4a08fc431c6c515f1218642d875900d31c9455f406780ce01a21e5c7371df101ae1848cdd1d560f2a034c06b00d2003242dcb0113e22b1c5258a65156e172464e8984907f123427b482b80aa32840e746e3815613da104c65f0a9a1cec0228cdf04111b8637186e10019145e05789e90a2e2aba40eca5f14ee29145e789ea8c831904509478f815601623aec0a90a8e359a3adc09716c6038a3acc5c911fe025a344ce791eb5172e3928a748b4f0bf47458b79109d16260cc8b4e8b0b39e475344df8b421dda131c78104c61e1224bc51b0bdd10462e48f14877b1724794426f861a1f0c3b0425da1d2404c05490311cc1042e3bb85a718c9035678f8aa2815f2abc53a902514b90026308809d015e03540378f190011035630880af0156042c02b8dad09be0354159865704a2010c3ba874d1bd9035630880af0156042c02b84df1b721d546f640098c2202bc055810b014636b404e80d500123cfc02181af05660c347e483bd0b2e13bc555825d0ea21dd212ec6110d1e1ac45a4826f1c3a320c12e43bd9f9218443bb87791a2e1d6c34786b115562d241378e1d19520972137cefb15f909763088ba9036a23cc47a8f37180230d485086290de9042e5bc80590fca1de206ac611015e02ac6d683eb082213c45bc80d50566195c12880430eea1d3422140d587d6184404e830d062236e47e4844312ca189c3ad84bb0eea31943478af11bbe3bec60f83cc815f36b404e82b50572312c27984f51b722de42d583eb1c9206bc3ad8009184e01bc09180d4813b0d7412e87b50f6e1ecc057800f0022042c30883bd013a028c39c82b50b960c046dc875b0eba015c27a8cf907e60464613815580e20e7a04ec25d02aa042c30880a10f661ed43c6809d0e7609ba085c73902161cdc558410b84ba1ed40508aab015e1ecc3db809d06ba05541de837702162b644fa8ae51d2a14743c680a3056a0c043ae8a4f09e615ec60340a1815e0044007825d0f6e15b41ff8b3d1c0641ac0508c74877b02bc007835d104a023c3d185ca82172aac042878d06460ef439d8f0102162af44f38a41193a025a085c10b13ca2a642728a3e877b0044007878d0146303c15a85cb06220c043ae805704a2090c1ac84f30e3e040408c857b073e01c42338689199a125c2c289ef077a29222c2c6e911e223e441687e30b0a1594502458581023a6c4f4449793da291c1dec51d180d042e04b88f311e223dc446882d115213f427f810b193e2a7c39f8a3a821716242be8e290b0a15942b185ef092e042c1ea817f102627bc4368ddb07cd02be12e87b30f6a027405781550e7615b43c6873704df1ce403b826f15563c043ac83bd149e2aa4565878f13e90ef61de85f48eb3279c5208c9d053117d654c8aa31476327c3638714877b10b42728b6084df27ac5778ab1153e29142728ace815f0ef4057884f0bea09bc12e884f0f661d6435d87e5891a13c23acc9230c7b02ac27946038156248a137c25d0f661edc039809d06ba1d743ac854905661144022819d13721abc117826f041117d612e80af109e0d746ee833b02ca1d4415a84511a3212342d2c74f1851161e27884f3091a1b9a1dec0af109e09741ae80570ea21142057c25d013a0d741ff885b015e2de412190ca815f40840ce8243015e05143a882b4815f02bc2e5425d86ba1ddc1de825d07ff165c2b643bd86ba1dd43bb848f001e0cbc63280591972023c724432f80a605142e5425d86ba1dd43bb848f10b6091c5bc8059204205140ce85ca813b0d741898dab05660ad42b680a5013a0894121805904ba1dd4247877684bb0d7418982b5014a36ac2b6809d044a0acc0ce82430f6e1cec12e806d045e248c004805900de1ecc22d8c310d0909760908355073e0ce2004c06b00d2019c004422586ba09720aac7b706ba29d40aa83131b5642fa0aac7b702aa0894538425d9d2237720aac35d0f6e1ed43d990c10f1a165c427868f02aa0c4439c84510d5e123439b84f10a9226c20aac7b70f6a29cc54087b32182165c427868f0f1a339439c8a6f0b8205542d285491246) (ReplayFast.packedGroup 6 0x89c39b88f315ca42b45fc42278d5212b20f4ca751fc61e8461241df83be00fc3988a89034e2b347818cd50e4e2b8404e8a5d0f661ce439b873b0eae3a5c57280770aae2b6c5218eaf070e2d6425687a114e9077e01f8731034e2b3454485251e0633543938ae1013a29747e8873b0e6e290c56d873915ca196403b83870ff22d6444787a1116629d40a88506834f3c0c5da8cd482131a5c10886788107347430a85650ac62f1c08381090932113c0414087814a0bfc15a40838cf21a5c203403f960a001e5528737154a021c5548007153e00fc550808314022a8c0d38a9b0f3a18d40a78a990b761f7439d81de834f335401f80071e0605063e190c2810f2a9401f8aa30106280454f8007154229b40a08a3b1cfe22dc42280871551050639d8aa481ab12dc2f24087940228ec0ef8998807f3c0c01f873b0106021c66a830d1bfa1e1a043ccd514da020c5008a3b05ba2a7c0ef8739152e053c54c8007013a29541138c5b180223cc55490ab0b921e2a01fc739000e2a840a78a990a1e2a5c0418a01153e00fc541863b080a0ef4554403f8106053c54c8a9f0a9e15542a08a9b0e76278401f8a008107053c54c8a9f000e3c0c66a8311013a1cec51d80830cbe1ecc3b08aa921561ce42158bb5152e2aac54d878b11e6223440d83c10ecd020e39d8cd506222a747818a9f029e001c5518087010618a455481a701aa143c0a087390aaa17d454b40d5800e2a7c06a873b14763c0c66a809d14aa021c5548311034e2c844798bfd153a2a8c31487610e72198c21841a795461e7c74f8a6c82832a0c0038a9f01aa2a8c0a78a99154216b454b853f153610ec2dd8c38810f2a7c54e8aa30c52001c04180d51e06335404e8a55029e2a6455089211356259c3c687b70f6a069c5548a6d202e2a6c1e18ca306fe07a447988f105062f7c41688b9169e021c5e34007800e3c0a01fc1df14760b8c51d89e1152e21c45c383c0800f001c01f8cd519421dd43548b131c9e3194085814519aa073c7db8140839f0c341b2414194da1ce454d857b1532335454b85b9056a0c041898a3b11c22782003c7b315522a8c65681410f6a2a6c3db8a6d0f662a8c554878d124226ac4b381cf0d1e248c0948a9d19aa027452a8c2f11e623d447c8bfd186a1cdc63f814f153e280454c8ba50c5210b40d381bb0dee1a8439c827d16ae2a5c1398177000e02ec4f041cf839e1ecc5518737153a18a454f41cf8f6a2a6c3db8a6d0f662a8c554878d007e24844d58967039e12fc2618cd5013a41ec52a857b185e23cc47888f517fa20b461a8a9d0e6e053c54f905d1532069c6a5856506fa042408383d516ae357c203437d834e158a0e7c7b714da1ecc5518aa90f6a1e3401f8cd515360274650907b14aa15ec61788f511ee30d445486fb0512280439c8a9706fa3c0439b81cf029e16ba0a0c737028107a660f8c2e82831ecc5418aa315521e340a78a9f15321b1c31985ad191500fe39b814f153e2a64781803f15061ce45548a9702821e343d987b5154633fc57f414183d22aa439b814f15321ce454b85c90e7600fc78186af00ae1dcc5a3877516ca0504345833f10362954215820d1116206419341e9807e1cdc3c38cd4807f3c0c3578737153e053c54e8cd5013a12b423a8a5514da2a6c01f87390e762aa48088077155628ec113898910de23cc4f08c010aaa0c4c62e876114021ecc0208aa318820fec23e8db2807f1abc23a8a9b013a29542568425153e11c431386630cba2a8c7db873b14da28041448921135628ec0ef822718ba0b74485884118020d0c1a287df10b21f540f48e9b007d1e1e0238a831402053c54c8a9f0e721cec5548a971476077c20285c912da39144f088b5116e0c4c3fa88451c26141440d850f016603f40c5899914d91cd66a18a9a8b5b2e645ff891287eb1ea428e83f489cf1b7436f800c885b18a436490810de9055603781548853122c27a4417814e051c279439f9d121ecc2d48da0873b01bc038839c85ab3c8c331831105aa1d842a4887285ab1ce43da87b321fe2aa439b873b0a922bbc004876f171e32820d3c7b511be2a6a0c9ca930e562a220a0c56d0b5a10b43b7878d028202742bd8aab03263c047e382d50e6a29b454d8a99034e278216acf0113ae28945118a1b034f05fc0d385ee832715b42d6842d15561ecc3c68141013a15ec0c98a1f145a28945118a1b144228cc28882d51352244c50b873f1a5d0b5647988f7111a22a427f8db10bde02cc2148a1c83271cdc39d856d0b5a10b43d9878d028215ec39a819282cb0cec19b8165073d064e18d8aab14da2a645518a3b152e2aa454f82d511fe34ac20b8663008215540dd80b301fa064c15244e58d8e244a216c56d0b5a02744878fdf121e15b42d6809d02821ce439d842d213615b42d6809d214a41d42b685ad013a1cd44eb84e5146510b6487856d0b5a02740a084e70e721cec2078737214a10b47e28787135223cc446873511ae28a2487c56d0b5a02740a084e70e721cec50f8a6d15362a6451d890f081e1cdc40d8aa9111a258647989a8921f2a5c78089e11856365a47fca8315322a6c54b8cff1bb62fdc5d148e19e02301a273c56d09ce2a6c54c88df8b762aa208fc7b1023d139e2b685ad013a139c7e2411f898a047a273c56d0b5a02743c385bb1fbd05062b685ad013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe43b0454181421adc01f8541208a0fe44aa858d1c863b9408d808f0a52418418882b11d16370430f83ef07da17540228067111200322a0c0a11e8215040508c470e6e3bc419f8f73007e0c4439c8aa70e562b7c5728add215a2b6c41c8b2d11e22a2447288b90a92198c3b486770ec215ec22487cb06a2411a2abc5c11be115060508c470e6e3dcc5818af515c62bec57686290a82068c7a083110e723cac79886630fba386c651454181421cdc01f84e30ab61ce4098cafb15c62bb43148af516063bc47b98f2b154e109437488f311e222b45fe88b90c1e1b54098453f8dc21892294c0a11e81127e50d838114650f1e5208b831479057e1e783c702be2172050c0a1007d0a3e02a8c7720f509ce1888b1483232a5460d8aee81af050c12782b106e102860508c4d01ae390c3a78c4a81af02842d28c4c8143165c24f80d7014203ae8078a1a81af028406b8a2b0e662b7206bc02701ae0284074cf571459035e294874f0a7e14a43da878d0b2e127c050802709e2312c7728117023a046c67881910e6e035c074873b01d61ce41478d5b0ade16dc6f888f317fa1ccc79e40eb8e662d22074cc4b0142165c2788ee519e203a407585290f6a046c24f811703221cec39c8df681af009c513827313ee1ce406b8f548a7f028479140d7851e1cec06b452987fe15b451887770a9a3a2447689bc84eb09d40f045258d8e3b9a28fc611143627dc5198d2f0a270e0441a447da0322bb221dd01d15d90e7e5668ad10d222b4a132c5bb192507462268e84804f1cec013407d880a20045d14027885a0e7c013865f0cba011c132873901fe01f40e887b308fa3c8c2e48512873f10b41cf851703a2009c32e865f15062a645008a3b14da322c2028e45168622d452a87f510221cd2216cb25007d0e7e28b80270ca22a7c59280270ca21ce45778517004e194454f826503a2197432f804701fe10b403e426584ca1ecc751803e84cb0744013865104ca28a439c839f085a2bba132c51f1c2e009c28f865f04ca009c32e851f08761ce429289d712da2882292c7330a3f009c32e86510cbe28245448adb148627a439c896d155d145e271803e8a272afc3998a2288fb2abc3998ea314410e7e399807d144e290c57280270ca22b6c32f8a0905ae07141cf82c106ee0e1c3b88a5c873f009c313865115b6197c50487b3108222cc6828add18b2419203ec739004e197423e803f073e009c328865f00fa282452e8aaf148629d47288ada80fb434401386512046385c3d980270cbe194401f839f00fa1014722826480fb22cc47a88b7108a22d43fa8e5f2002168403e861d1e461ccc71e878a88fb2a2421dc7331439074601386510f6607440a7439f8f660e7c59942cd94d227d41668a8086d70e1c59c41b780de01b43764027836e009c59887b308fa1ddc627836b1d2e368435487370e761ce430e803f03a213cc2a485450a9a147c6ff843b11e630042569014836f009c3d9847d0eee313c74b86b50e7600fc39b84f30a9213dc3ab854d008a246c00981b68127024c03345118a9200fa175c2eb149d12b646187331442286c5e789d6890f3bb4243447d804e1ad45bc803e88771ce4555873b0e6e1e2c21d86cf14ee353c56789a9158110ee5238a7915a226a45614147870e3e8a013c7b30ee6009c2d4803e804f1ecc3b98775028e016465089471d12092c01384318b4200fa216cab10b922b02215cd7f157d009e3d987190d821cec30e87390e6e326c01385af155615243b082d31e461e2c47988f918021f8c215884911860bac39989d714362f44510442ba046405459b89f70e6628221e1c7331485009e39b87b303a2009a14bc5c91a1d02063cf808085070d7444b833b011e04dc11242738e4a1ccc5178081070242ea132c73313ed083e5068699141104ee2478063027507a62e48d4c83bf16843bd41c99152047a0d3c5b904e505d62f781750bd900fe01f8c8081071cf4575403f9e063354041803f00ef1ed41de403f807e1cc41e18a75041e2a2466a8f03013a29740d38acd0f621cdc56d814f157e0a5c572865916ea23cc47b8c01111a22a40e489e90aaa1cec7a186630e72010403b8511192232a471441c98e6214a40f440839e0607243da80828393069c01f8731078629d4572879f041e2a2466a86ef01061cec2a7873716920c4485b40838e6e00fc3988acd034e1bbc3968cd51e06027452e8add078629d457281df11e222e4084882d11e62ff447c8fe30f3e26ec4bb892f15b6053c55f8659052e34741418d4b178e15943e8844f089a020c33c810716521fdc37881c904c90f0e66a8f030786073e3db83671776073c63243c399aa3c0c3db830d034e1bbc74f420f807e1cc466a8f03034e1bbc107878d078629d41868ae50f3a2b340ac8e9e8787083c0d3803f0e621e7c572420f807e1cc41e18ae4821b0ca41938d33021a204c40a8001041e1f5a1e1c03f0e7201dc2898731034e15b455f8aff0e6e2b6a1dece4f0216018c23a437d933e35321b2c0bd05c62fc45c38cf2814b029469d43018ffa1592141c57d0b763e3c3fe856284e71ec46034227880a0ef20efc79f185d069e01f873115be00fc398872715c23c0c66a8fd10f66069c56681df0cba1ce403b8ced044e21d44f442278e621c9c570873b1486027452e8fd1157e03641e08517111a) (ReplayFast.packedGroup 6 0x221a198c6c10e290b5e39b803f0ec607d4349854502a2010c107873b0bb217ac56d87c10d1e1ce4177896d1026197426c80ef03fe12d438b41f58e8a1d8c67581f506261cbc3ef41f58ec633ac01f86930ec6153439b873b0aa20b5c3df81b903ea1d84313833085af1ce417786930e6e42b43b185510e762b6c2a686a30f2623ec4798c0117fa0b5c0a8877b05262d6440942d78ec6176456d869305ae083c28381c51bfa2e1453a47d78b821542351c6a315990b5e16b8ef88d471a6456842ef95661a6455742d785ae1fe43518f731f9e1cec3fe42d79002083c3ef82ef19d60b5c3eb4813951a1a6454448019e82284c3fc86a31ee63e5c2ec82e519d63f3c3fec719007d1fe63fe8a130ff229fa3fec20f0e5629d43fcc2f305ba33ac3ebc73b0bb11bf64ec8aae8d471a8c2ec87d70bd61bf410747df9ffa289a3ebc6a30bb2284c4f986fd85ee1cec67546a38d46284c17189f28d47083c17185eb93da1a644f4447b835e0ae2207c5ed0bde11ec5e440fb8f7203ea1f4c5cd070a1e12079c73701e50ba6363879f05d10a962a689c2819f16f40678e4e83eb15140a88fcf008e07d2079ca5d054a009c07942a594d2297c531903f0d8e299c1528a590e7642c462687b514b6028c5288a5f146a3cdc3eb8739123a276a152ca5f207e299c5348a630d8e297431490b1054a143c2078a5b0b760fa43ce87810f6e1cec62c88f311ea29845fe8c350d2237445ec90bd14a50fa6534903f14ce0a94287840f14b629442f58a5f0dfa23cc4468a630d8e1cec39c8a351e6e295c1f483c113b5103e85885a10f6a359c27887770ee6050c1298ea8854b29a452f903f14ce298c36382a514b61a8c52885eb081e1cec39c8a3514ae3efc38a440f94be1cec2078f368d4729740ac8141216512fe3da85a10a8a2c32152ca6914be40fc5338a630d8e297431490b10b761e743c088f311ea2ff461a82a50f6e3164530869117b2294c2a4873b217a3742152ca690b76297c53186c70f3a1e044798c0114a20a944ed873914ae2f4439d8a34854b29745318a5f207e299c53485bb0d8e1e743c088f317fa23d461a88f7115212fc2c18a510c521a8444689151342256c15289fb1e6e429c14481c31aba1d0435186fb14ae33843f7807f08123f2a25fca5114be29a436386290f3a1a8448a89a112b617bc2f6817f02fa05dc25f89db16ae0a9437b89fb0d46070c67043e9900e0a9652f8a5114d217ac3eb8a59081e296c01386fd11e62ff453186c714ba0fa45d283fb03761ce4207831b14be3d8402085550cc6110c61380710549103e5288a5f0372298c53485eb0d8e40fc533873b0f6a0f3439c840f11e62ff47b047d7829e144c3eb893106e31534139831b014216d42cb8c291896411c49180d706e20fe4125820b0082356a3ebc0a3100d144e274814e85d30ba428946fd8b761bf23e5c14312451be637b86f90c92131a3d9c38518e517ae1d185eb1c9a1e7c0138a62880f41dc20347879f9e3402328c0270ca112b619184ac8beb13ec2fa45258f3e14921bec7a106f91dee0dc884887eb14ac1fa47718f5e2d4a220c2bd088104963d08b7481472f5c05040678146019a089c11300cd046608c8066813f027c033411d823a019a047c08f00cd0216042806680230044092412180220482093c011024d034e00880d2801f003c09047678fb631ba39acac515921e4456547278a422bfa37ec781202e3e8234fcaed1592368c54985ad157103a607489ee874b0e9453f41a78a3a069a2facf2d128613fc5d180bd13bd166634f89dd13fa0b8c51b458b8c6a1bf229ec58b007d10ee2dd8ac0844b2bb45f18c03087505760ae8fd4822b045403341878a7a061a0a2c14516f2165c051824304490c561b381f70ee903a6074803e84e7029c2cc84f283eb1ce418c818b03ea2a3c47e40e981d2153405484f50bea1cec38c831501520c4c2a689cf1b5609cc0d8806707da105c02c43158a9a003c00883151be6122c43e4719808e1ce407f46f181523eaa370cd5b12ba246c3424651839e3a7a151c3510ffe0a4415183ce8beb35cc2fa464d9e9a053a30fc8f10f0917d657d80e90aaa17d406690908beb0c4c2aa816921210d7e2de835f123e2de43b945bd8eee16ac63245b58a9a02842cb8c4b014e002a10bc86510ce20a43fb804f042e16f46a545af9cf213c42798ee507de1b9a2d2c0a91b8915f60508f2e8a83184485680a10a823dc22b8c571159d15b6056865f007e15143df8761007e0c6c188856c8ae334a456c456d92aa41142c690928aaf197c18b81510f820a7c2a4820900e2317a2a0c73701421382274c3110a9a02a46f98f8517560ada270cf8d0e5642b2056c737007e02847b986b70ada1384313866307f24114778856b1e820c4479781b503262f644628b670aae35ac55385b71b4e421c05641919ee606440da819313b2232c57444e1814213841888f4089c302842708f4083232bdc0c88afc89c3028439b803f0afa150479f84e90ec21cec2a6854909c113a62a080a1007e15f42d287ca89c3011435b84e9036239e42d7906b09ee0774033805908b2193466484e10b6a40ac2b845af89da0ad22d2cf3f0e9e0ad403580a30b2a2dec033457d8a8200fc4aa90450b1a390c772808f0a52195c79f90c507da019a2b6c78d188e3bfc2a29045062e)) (q (ReplayFast.packedGroup 6 0x29c1cbc9231d0d0e5666080271f910a4656c8afd1f92242207aca1501ea2a5401f873715de18ec148873b0e3227d439c82a2868f009c7a5429194660a4457e8305804e3652148c29115c90a8e55d85211576293c05e840521b10a4637782cf0e562c0c3da83bd1e4103d607a87b51e5d03d607a865d059e365c51983bd1e5d0a262a7830d196e0a441a882a313723e5419d841b0316435468c800d0b1a106207ac54f01ea09bc791410b8d0e1a2c258846681eb042c07a84310ee503d62a7873b0e6e042c07a84cf09a61d840788289029e41144aa858d07d60c1482185e10b460ab4157806700b209dc68d8e4320a609d4653427784ee1baa182c73b059e363c7918dc10dfa323400642898a9e1ce439d8737021603d426784d30ec203c414482cf1b1e3c8c6e08db9191a1bac6f38685120e110a144c0f11dfe153c39c873b0e6e1d84169828901d23dbc5248a0f15d22b1455a80bd012e071485a428981e2153c39c8737021603d4267876105121b0441a87d71bce1a1448384430e5e36e471c428981e23bfc39d873701ea12ec1828a71140a2b0426582890c6a30da182c0f11dfe1ce439b80f509760c1453f8a1315da2ae4144863505dd0c16078854f0e721cec39b876105a61cbc28f831301e22a9c50c88910b9202f42ec42ef85de1bea085c0f1060a153c874810b1e810c76518814e82170c740858923082e00fa18ec859007d0c1607a84d30976153c3b082d301e20c1439b831d0e761ce415582258d1e1adc35f8aa700a6094412382530572089419b871f02ca0cec7b1892900da023c5978120844b07ec50c8eff01e6363c112836b103e21043958c350ad62b6c2c58a08865f0cdc1cb839500190c1602180f5099e134c2a7876105a603c439b831d0e761ce4182844308460f7400980630af61a3c197886100b20ae41238dcd0c7e168477f86b7154e24a438f80f31b1e089440f8347087d0c1639b806309a6111418285b102160fdc59a875e888b018c00983eb065e21846e682b8860b0c144248bbe860b133c26986b70ebe3ab4233892881eb153c3b080f101ea17fc30388ab088e11141ec87370e7230b487483050b422efa182c73b0c0903d62a78761096a010c6dc80f50c120c1439b843101e218163028f230bc31cbc28f44b58a9e339c2a787370e7237b2078c03f10ba153c32e87bf0ec2136425a84f501e236a225ac7bf0cba1ce439b885d0a9e1d8426c83eb07de12d407780f101ea255475e86070bc201c403685e68bc33b0c2f0846721b61bb438082410d1512d66cd8071096a3b0a42ec4d90f7e19742a780430e6e1ce461642cf9e5e2b941678f2090b316843da84bf1f0232f46b842cf859e145c55488498b421ed47c084df08ea19462468ca0859f145c7978ad915fa1f7c050873715de0b3c3288a1505aa1ce454a8abb155618cc6c8465195de2bdc3ef88490f6e0c643288f2290932bf45408fc915ca1a444579070859f1cdc5778aa9059e1ce455d42cf8fbe2bf405089f5109228545658ad909f60b3c2dc8a950a92365c519809d10b21cec1b3800890b32b6439d82cc90930b5439c8a9515762aac7004839817602dc3e942cd93ea147416647b38166040404945d18f662d8c2e847df8fbe20d639b81b4905303a45628ad3156a28b45248ff30781206e56d8add0d862b7a3efcafd0e6e1f7a409c0bd100314843ad47fd94261fe63958a088fbf377c57747d79b462bb23d3ca4115b20dd459047658dfa0d542b98577095e003237ec11b167d1aae3628dd483232db40c846a39162139234cc4050a42336a349c40514d519ae841866b08ba1aac2ca857700a2047228fca1b145a1e7c28f45eb95c61e4456f451f943628a450b8e3f0a3d176677f905f11e6300416282c3070240347a345a580b239842ff848509e10d1e1a388e911d630043f18f490f4e0eac14489f9167227522a8cadd18262b7a285cbef05df307448942d795b642b45448ae50dfa2b320fac7bf0a8a1d8200bc7630e4633ac00b81f50bd5005e3b1872319d61ce43b1872319d61a4c00b87bf0d460b5c82a85510b4a0bba00bc7630e4633ac34980171026154406c82d720aa1f7c34787390a160bbc35185a58e7614ac2ec450b8cba13642a787210ec238cc61644e1861e169221ec4130879005e3b180171df1135e17f8daa802f005c3fe41f58e5607d2149c05509ae122c6c5420f87f2411200bc42505ae415434c8763080a1cec2ec80170a16154414984e111e62ff4722820f0ada1a8c29585410bd63acc0fa44e185ae41543b185510f2a1f7c0a788850f0a1a8c2db90450b1a3e6a00bc7630e76176434c8405002e083c72288b311ea138200bc0170d461d8c39d85d90d32101434981b90bd631bc44688f309c3154416b905505261e5404b40178ec61cec2ec8699080a0b5c82a85190f521f5c00b888d11e620842a842d79cfa00fc3b187f919d61a4c18682d7102615246fe42d78d261d8c3fc8ceb007e1ce41778425102a17ac290876305ae1d943ef8801111a23cc2a884e10f01205639d82a50cbe1c62400c7630ff233ac39c82ef05ae2e8c34c42d78ec61fe467588010d461cac16b48018ec61fe467585510b821ff639c82ee8d331f7c34c47f98ec63bf23efc7630e461cdc675477b807e15b42ab45db8bba176c006469995b61a6457345079806) (ReplayFast.packedGroup 6 0x246a07ec0fd09cd0b3e39d81651ec60cda164c1b91f9e03c207ec04701fa05aa0c1c58d016105ae0138f4081fb060c3df8553062643a407e870502d6181a14bc50f0a2a37cc4ac426799d2343450441ff852e2c020aece610f1e398a0a7c849007d04661ca8f8a821f290451b87b10f5229240138a4c813f2c1c57c8aeb14222c0452586c7038a0e1c72e407b86a215d203cc391066e099c1e2402f8c922f62015c35d09ad00a603c80290e6e25ea014c07900521ce44b54029931e01ec0148119130d00a6017802912de00ac2e48505111e22cc04f8983004e043a03dc02912de00ac017807b20ed00a6014807980f2261a08cc62b12ed00a6308802900ee043e4c5872b12ed01de0a785450f6a0c72016c7bf029e16344aa854509b2366420c813d03fe362a014c611029e263c014802d005e25cc2e08077111e224c44688b3108a23cc5ca897f013e260c013898b021e1e4c4a68ba10a3a0ddc08c873b12ad04664c7802d005600bc65282c912a619ac079410f8a9a1cec4ab89c3110a257a04fc02d005e186a03bc98f12e61704015802f0a0900a603c898712ee00a44c180270e56262a014c02f005a189c4bb8619116a1fd404f895300f2261c015802912e6263c395898b00ee02840874029805e00b43138619116a1fd43f0809f12a601e44c38611005600a47b585050a3a16e44a6896f06261932087c96f0b921412014c9630a3200a204fc73312ed01ee45a87f50a0a17244c740798e4a25da02fc22b04460464087845b00b10176036806f065e059202dc7bb18b200fa026c0f3009a23cc600872f02b9013659083c70f01012e43f84528093012420b89cc80930b3c29c89c905de265c01f80491366028c050859706be012c4c985130b6a15341b88e890eda312c1de8dcb013d012e18289af0a72272402489b3007e02841af87b5136e028c4d189d10a56122a024c5391392009c4e2805b00ba012c02f8049009a0b3c67789d100f218a44dd4079860a26bc16a805b00ba012c02f8049009a0b3c677807900f6132a182c5390e72272216ac53913920b5402d805d0096017c024804d059e33bc29c89c90696273401389c5060a268c4e8879d136e0bbc4cb8c15134e18cc36380a31366104425f89aa86970d2c29c89c905de265c1cb89a3096a271432f831703ea00fa2d9c59f0f8904ee1ab8c0d02761dd22d8c11300b115f605489cf03623af2177c2ef139214e639289ba89d30d9c1cd42ef807e105c4e684e9136e12fc20b89cd09d226dc3da82cf0a8a0c744d9805b00ba012c02f8049009a33bc01389c513a21b1c31a807900f6268c18282ef05a913a620b89cd004e27144e8879d00b60174025805f009201341678cef082e273401389c50d8e18d46b488c917fa302424544cb8d8e0bba245c73b133911d61f584f0859f012c026805b00ba017c02482ce882f012c026805b00ba017c024872b0fd90e5e3ca89d0868f1b6c34343058f3e274216ac739135d0b3e3f687370e4a27220d4cd6503510a6e18487fe8523150c5c841ab80b239845c740f5822e1d9201ec03f15ca3c8407a803d059e06ac23a8f2e81eb00f42a280f50f7e197c2658760835700f46cb8a331e5e1ed42d08d82807b1cdc572873915de00fc0d582cf15fa14e407a81e50c523dc416a8e9d152a00f414d8c291ab615bc2bb904712fa045c5a88397023900f655d840515fa2b6426285191502263c4e88acb15560a446a18c4902ee05fc44786cb0d9200f20d5c03f01ea14e40138b0303563b2418d80a91b5637cc27482cd89ea105c4c841ab83560d1c2be82cc835706ac18281ab0b62009c07a853916060c6c27984f5091616cc20b872f056a28ca2d8c02716060c140548ec8860b009c5818ec9059b03d429c81510e721cec16641ab81ea14e414d84f30b62411c22e8305146602ac02c873706221cec0d5854e8b630a6c29c84f301ea009c581872f146602ac584866b210a3b1c774435f86be313229cc737007e15342d88a330e7614e2148cad915962aac6a18bf7052116c601f8f2f004e0b3c3a780ce8a732bbc4fa8a4f0a1e2b6427185390a922e5c54a85b1114621542ec8a81072a05fc39787eb160629a401382cf052216dc2f18aaa8bb336943978b03004e3a7416745b1880a1d9a2c5c987127a1f4a16cc2d9184512d63c889d0869726dc3c989d0858b1ef462c429b896a00fa0d5c02701ea15240a88cc115022b6414d8b030cbe293c39c8abb0f0e27d428e80bd05be2e040bf8a69161228cc1a583771b2633c427a83eb023a06ac829820b037600e441e82c48a9f197c27480451c55132e07a83111e4512d657285971ee1101e0bd80b7080d11162328fc31f05000e3b183670736002c00144438196024a085c013021510fe2cb877888671b7c343821d1dd110c60e186d7070631aa211caa70856172464b43fb8a9e09ba1fbcac50b762b4a1fac9ef14f629245e78ab481f310cc07c40f595ca03d479043dd87f6110a07ac7370e723cbc07a803e854702a46d584f507de37020e7c313029e1a240548bb91b5503d615185490e76073c57780f5004e02747e48009067e40ca166c9f51576293c5408ad915560fd4166809d1605073e18682a3007e15246fe82cf039e3cba151c3dd13ea2a5439c8a150e6e2bbc31d873b05450f7639d803f0e323c8a1dec4f309e2))) (q (q (ReplayFast.packedGroup 6 0x28e5768ab915263e344f980bd0a0501de6ad8eb71a8a15bc25480d5198e1c5c12686bc80a304e408b811119860f3c13583a0802f1ce439b80b10e76005c0c18955208a15140288ee51c86028c2c3825304a2091c19b904500ee00f42b6827520a604747d483eb03e616dc19e83911eb21cac64740a38e721cdc0588017208a060c0288ee50a8a255403b803d0e76083c692856d014603c46ad833d0ade323c2db872b1eb1028e0288737002e01dc39d856d0901014639b801700ee028c7a087390e6e02c42a290450b460c44028848d211236fa028c3110e721cdc05885450b4600b40c18f6712aa01dc1078051183209bc033845d035a3cfc6e3827706e5028e00b802d0e6e1ce40c18f6701621514822895500ee028c2d19061015a014460c806708ba01640d782771a3502b639c873b0e6e123402c825304a20acc1698751061a089425d8d8a8147005c39b80771e8100b639c87370162151405181b90cbe07d401683111b11028e39c87370162151482280a304e60b2407e8ee081471ce439b80b1208a060c7b38d9b0a8a010c0778d891ab6168c6a2804d89ce2eb200bc10f0e6e1ce401e80b1009a028c05681cf0a92005c07f82451de2207c1048aa6848b165c83d814f8c06312a056c0a30e721cdc058804d0a9203fc00b810f007a1cec0568f41004e053c079861d06e23da44798c010959082629581fa815b028c39c8737016201342a480ff002e00f439d816b015a053c30e8f690a3e03cc39d873711e6300481187331e85053e39c873701620d8419540ad9c721cbc82140a3815a028c7a040ad8e721cdc058804d0a9203fc03580ac81ff16545c740ad807a028c39b8739016201342a4830d1bfa2a9c77885c1039e07ec00b873b01fe03cc05690a315c6190457d40ad821e00f405688f318020dac17187f881ff1ce439b80b10a920c346fe80a306a232dc1838f95137239e4277833b04a206bc222811c815b00f42e087390e761cdc7b4900911f60ddc65b86c113721ae200bc7390e6e02c40268549015a14a407f804d0e6e14a40e787390162053c00b85490b5e0284087803d0e7608242bd824506222c2432b833f0ed2238c5b38713079a15041dd42458b3209144798c010e562a9c53a8e0d13d1091638983bb1e22078440b88852095082639c8737016215242d7805709e213cc77283eb1c86023c6e0821f035e0b3a0f0ca73211629ba0a7c04d015a028439c8737016205062a4873b02632b8c79c81cf0f8e03fe1868dfc815b028439c87370162138c2ad803d0e762a9c77880ad0b8237c44798bfd01fe2b8c098860d1f4d03fe050804d1de23d0401e87370e72028455385c11be223cc446873b039e07ec28e892a814f419c57386331519013639c873701621cec0a0814f04120a7c36e8421009a015c35684db014e3adc25c868b1fee21340cf8245048207840238f4101fe0ae41f8893500cd078632f87210ea2080a0eecbff1d65029e104829f0d06356c232814f0dba013402b84db0d5a1b7c0a087390e6e02c405384f51e821ce439b80b10e76019c0d781a103c20c442a740a78e9e1d4c3ab87210492092c7ce404d829e082414f84e70d82050439c87370162043c01e873b1cf2351422e8d5b0d060bbc02c8d8d03ba029c77a85b701e601344c28a21143a28a418e88f2853f08240a787390e6e02c414f82bf1cf20bac75b856f0d0a161416a8cd085d708240a782bf1dd21ce439b80b10282356c0ee8f40857f1ab44948687094a090438e874d0e350a7e39c873701623e243f3894b1dd2045c2bb876502860bba104c141053e0824778429f8e72050455342098282043c01e87390e6e17041048aed15c62a4c7c68af51fce146431685030fba0afc5ef4209807a170439b814f02821ce4058810f0e76082419e81910e2623cc446829f0a263d0214fc3410a320a7c175434194d614ac4ef431d97fa223434c8eb313d10bae4f5862d13d10a7e2e0852b19b61a4c53b42098e6e1ce467141918cbe05443bd8317053e0a9410480451219053e0a087390e6e2a9c778814f015a0644795414f82821cdc7788739154e00f40c985190162043c175814f0a9a07ec29580bd103e0c1c4038387179610145b743078e721cdc058831d00ae117472c830718323adc4be84b3091a2d4427b8b1f011d0c7639c873720f20e441c9800d129e118c7bc42eb807a170439c87370162043c39d857b0b2a0bac44380f320be37d483c42eb91e623dc44688a917f62ba434c80e8829f050439c8737016213c43708d5b1ef1050639c87370162009c050859706be1d3c6148d5b183215dc3588586821f00f439c873b0e6e353c18e8a4d004e2924363834b01e6050405880a3014201dc2cb835f021e31ec3a788f91852411c3f183db029e0e5c49d8fe0829f03cc0518707021e009c50b82eb06e20d020a0c03d0e760c7452680271492053c2fc879d1482056452181411c2d053e39d8a431c2e1cec18e8a4d077a053c52043bd8e760c7452680270e7228f401e8a3f0b921cdc1a5900911e622346a785e91a8628e41e18a17007e0e5e39d831d149a009c6a78739001300242a4836d19422de45c740098a9200221b0c36107fe03d21a5c73b063a293404e901486573b8c02c431d8e760caa182c55702a20c5c14f86df0a920822177c4f709e615246ad42d58026) (ReplayFast.packedGroup 6 0xfa031c19101f9014656d8a7514120ba4513402d805a1efc0138017021e00f439c873b0e6e014412e80ad01462bb45588ac113d602f403180f114ee3d1c54587951001018e39b802d00a202b40518a0b021e1efc12e89eb05c61ce455880bd002e2b042a2803d04de018c32e8f9515160254290803b1aea038a051c02d00a202b40138545014609bc32e8193005a014405680a30162151413786270f7e0974013873902362a9a031c5450b4600b43df80170e723aac1b185b30b4a018c0c283bf120a179a08dc10f03f610140e280bd0a421402058c02d00a202b401387fc815b197c18881f4814700b43df805104ba009c00b810f007a1ce407880a313fa280c5028a1313fe27541c087951025028e01680f10f7e014412e810f0e72028c55789e912da2a22051c737005a03c439d87bf00a2097401387390e560e92028c16b005b01447a0802d00a23bfc39b803d0e761ce400b842320be23cc600810f103e2a9c056898d014502b601680511dfe1cdc01e873b0e72005c211905f11e6300440f8aa7021e028c2cf85450e7615f4189871905462d52051cbd103f5018e73087e500b101462a28d670f6a21242d087730eee1f2c42c402d805a12fc81d402d8a8a1f0c3b0802d00a2079431384bf007a1cdc33485eb097e005c39b8739007a108c087847d038a018c051872b0fad028e7f5861680c7043c25f81e50f8600f41c380f305121ccc71c4051805a15143e1876100a200f425f8063097e1ce408781c5007a005c21186271cb5014639b84bf16dd00b625f87fd0a8a1f0c3b08627002e12fc01e87390e6e42f4016869f08463a4c01e84bf00a2018e363856a80a300f42a287c3217a12fc3b081930e722a9c3138d6c805b00f439b81930e722a9c00b873508fa17242b587910d8e36d44f9857d1e81005e01e87390e6e02c400b878d00a20d7c0318545005a3bfc051811b217a0c5c05687608237283c3c88a12815b005c3c687390e6e02c4028835f00c600b477f81831ece1514822820f0eaa1b846ad848d0d7e1bac82382530ae9028e0288063005a1cdc0f280ad0cd20144031802d002e1e3439c873701620d7c0f280ad03063bfc051854504de3622056c7370e7202c400b878d00c60144016835f1dfe00f405683fb207102b639b87390162005c3c6806303060144016835f1dfe079405182910a8a411410786bf00a602b47a040a38a8a411467a818b0cd210dc3044063802e1e3439c8737016201441af803d188e0e5418280a100c6153418c82a51f9e09cc0238901169610cc1fc800d09e206047f28d351cf102865098793140d018e39b87390162005c3c6805106be311c1ca803d00c61e4c4f380a1150e15246fe8acd061a400a050c10f0e722ab439b896d159d018e00b878d0e721cdc058805106be043c5768ab91e6227cc0e28063152618ec34c888f11662e9a031c737002e1e3439c80b100a20d7c0a08c4680a3005c39c87370162043c01e873b014201440c18c47072a018c0a8811b15722b5c7988a1302be27cc28e813115da2a4c31d80a282bf054439d8fcf0e323cea08dc0a1002e1cdc39c80510306311c1ca806302a202c4087803d0e761e4c5568a071cda057c45b884502361df414989e7054a3f3c31382d7102a400a149c0bd05c60b1a08dc15f116623d439b873900a2060c00b803d0f262b442b88acf0142311c0588e79072a0a742ca88cf0f1a043c3c5814706ee03cc6dd811b06a63d7a0afc017007a1e4c39b873900a2060c0508c47072a018c0a88a07159e1cec381862f1599018e05080170e6e1ce40288183188e02c473c8395053a16543c687530eae15342a48c9b00c6057a028c0a1002e1e3439c8737016200f439d805119823bfc4aa90450a8a15b47218ee501e2046c6ad833d0ade16dc2ea800d1e82418414986e70436370431f82cf0f1623cc5fe8f511f4d0b3e7c687951f250126024858a8593012420340298052012441c42bf8052012420742178052012410b41d1809200a40e8429f809224ca0bac02902e90436014804902190086024802900410076024801c850b00a40248b5684eb00a402485f084d700a40248b28849700a4024838c849300a402486d8844b01241a6402580520092104c02900920e2a0f9c04900520a12000c0290001073e01487ce837300a40248b1c836f00a402487fa8323012401487f682db00a402487d880c300a4024806082c301243f9404f8092013a08ec0490fdd03fe02487d481fb01243e840ef8092342a03cc02900922f1a03bc0491681014600b878d0e721cdc058805109e213cc772807707f21d84186831919e101de39c87370162014427884f31c863b94050858704a23d3a028c0a1002e1e3439c8737016215143a987570a92311c03b84f700a2345c2b9857712f217940b0816d094a1bb41e487170286094c44d40518e721cdc05880170f1a02842a287530a92311c03b84f70a9a1d5c39d8c8900a233c407780fd02360d4403c800d079e0a7402c8455099a124207ec7390e6e02c400b878d014215143a98549188e01dc27b8db71e3212940db871681df1ce439b80b10a9a005c3c680a10a8a1d4c2a48c4700ee13dc678875701de015c1288dbe81df1ce439b80b10a9a005c3c680a10a8a1524623873b0eae32240288191067a143c087803d00b2120c2b785b719c6)) (q (ReplayFast.packedGroup 6 0xeb41d8855f06860a7c379832d1066220c109828d0c9e1322034cf77109e000c2ad87250e8a00fc3b9877920f61e3419f836714ea043c2b0813d1db636144f48a890a660bd432c872514ba3ddc3a28bb515ca34fc7f18068827b10ac3d2410f8e4a3ddc3bc8367109e1d140878fe30f4904ee2a584f882371cfc583410f80061c947bb877906ce29d419f87730f1a213c52e892f08922b946a680eb11e2157c40c882d064e083403c868b15b903c60bf82f5171230f2034c3291a461d2a001c725089200fc77e800300d2165c21f856f0ee615dc19f85b70f1a04047bb8ae5109e0d9c075ca5d14ea3f8c194880d1a9903a61bf8c5280073bf439280e9157e00fc22485970aee04042b785b71a8a1c947bb892f15ca3ee43b680030d6a1acc4a08b310f721aa416d870d0b0e1b9c53a8117159a2b742878a5d1fc6353447988f1180222345c58819065a083433a8213042a03ac521839905c22e1473581bb04f6176c0068aaf066a124c2e180c107aa0002075c50f056a0b4c17e874b0e7e18e2001c03f1eee3ee43928ae50892165c2b785b70e461d1456f800300ae1abc246821915ba1cb42c285f717da1f34478838f117238ba001c72515be00fc7bb8fb915ca24bc22485970aee04042b785b70e521c8c3a280eb159a1f341d1800304a201642c386e70252045c2878bc314ba290c1c3898511e223dc40c88a9065a0ca411c834f10a2058426184770bd9000e2cb8745000602ac6f040eb807e3ee43b685971a8a15dc2b787230e8a17542fd800d208e161c122821b065e0862074c03f0f1a01a47dc8f7680f71f7c03d40cd835a0a6a051c9e90a462aba050c6271caa099a047c0091df101ee4318af2805b352c0e84027956e24f44f88959005208fa00bc17d02ee203c07e4009801200fc7a080270a9a00240168017011d009e39d802d004e1ce400487c700f61cec01680270e72002444887c680f701ec087802d004e00f4395809d94ea14ac566408f9b5a02a4166898c80f71ce403d40278e72009c03dc009154d01463638b9f1a21009e004802705523d02013c0270012005c564872b157d009e004802d021e00f439b802700a201ec3eb803f011e344c1e080e9013a1b1c2a689ea811f00b40048c47002e1ce4555803d0e761cdc445888d105a23cc804829906a23a3a03dc02d00120144623830d002e1ce4555810f007a1cdc3c088f3111a01ec5768ad71cbe0f0454989f30aaa023c01f407b802e002401e802d00a2311c39c8aab0f0223cc446810f00f6143c01f809d07823bc204ec009061a2244047cdf320ae02a42148b5480f7005c004803d005a0144623873915561e04479888d00f600fc6d680a90a9a32ac4c6404b809e012a03dc10f0e72005c0168aab17e22242028c30d00a214446fe4051802e002439c802d155600f439b805100f61e4c5768a931cbe223c459808f1d662b8a047c739002e00b45558737001200f403d879315da2a4c72f888f1166043c7c6808f014218ec0e28ba6811f1cdc0168305007d01ee0048739002e00b4555810f007a1cdc56b8a8700f6223c459808f0ae202741828e2721e5027656784051c8a0282000c001036d023e0168737159e1ce4793407b950e023c5674051802e1ce40168aab021e00f439b8051159e2a1c03d878111e62234047c6991fa620544f3407b8f820c3400b8739005a2aac087803d0e761cdc360857100f6223447988950f0a0d443f38bbd06ee3e5419c83c9027a1b9c047845b175901ee5438acf0d323f4c4f383050e310146028873700122dba028c0170e7200b4555810f007a01443c088f3111a397c1e089df102a00fa028c7c1061a005c0048739005a2aac087803d0e6e1b040288a9304e2160403d888b114a23c41e088871742277c079837720ae0d441e48cff1b7901ee2c080170e7200b4555882d0ac6112429e8bac80a31f0418680170e7200b4555810f007a397c5ac888b06ee0e1c41680f3164601ec3ff83510202330c19b8569033a090c11784491759009e71c8009807e1cec01380a30e72005c0168aab007a1cdc1ca905f11e63004028809d01d6033400489251559033640e8ab0801323cc44680cd004e300404e80f30e761ce407583f511f21f8c47a8c3517fa00b41ca80171556043c01e80090d8e03c43198bd902362e6434789e30ef20b7c19f8d2c82630ac4156820a823723dc45488f30af60c7408f89e281e30d0454240eb8a9a0c4c4c68dad0ede05a2004c027005a1ce439d8008819b005c08787390e6e29bc5388a771a860f0453589dd0a920334189816880a3028c01e810f00a20e04807849e80a300b40288a250e662b32028c0a301d61cdc811803d021e028c078873b004e1ce400b802d15561cdc1ca905f11e630045e88829111a397c08d854900a2147c51189d7144e0c6c02086630d463fb462a40518a921cec39c8017005a20a4087803d0e6e1ccc4e3805111ce06ec18d80410cc63fa462a411b95121ccc72540f18e72434a058cb790ef102b61a48cb08147028c3db80270e72005c0168aab021e00f439d8737007e3a743ef878b11e630045fe80b1015a20a2058c7b71d3a009c86140ad8fbe00fc86980ad0e663d545148549217a18a481740ad95b6239c56e85510a9a0c6473f8a890ec2198c50440a38f6e043c01e8377070e04ec079402d805a) (q (ReplayFast.packedGroup 6 0x32842bd8069114a228c4168b6715ca378c0928a5c823700fc00085a10e4a022c29380030ab633b45668b79046a3ddc2d4857b125e1d142168adf0f56046c4f4814115c9046e01f80011eee16a46508f4481171c9401f80010b422b345bc82350b5215ec7bb80030ab61d140458adf023e04f4572815f015241fc6f58bc3151234fc5048a4305ca046a0afc725159a2b7c3d5892f1eee1d1401f89e912d205060a0806b1412192c5e941578e7a2c1a0a0c8d111b62d9c454826302f605d209ec5a10cb1047e392808b007e00042d08b791eee16a4650857b0006156c32c81098e4a29d456f87450212047608787a482371eac608852d11a9043e3928acd15be1eac7bb8745007e2fb43e680cf15b904263928acd0f5600fc7bb88f111ee20b44548565182201a40808a89015237241f582b9035e110a045c725007e00042d08acd1eee16a46508b790af6000c2ad84490dde2b9432c8799085a29d401c8add010e29746a688f311ee30044548069007e02a452e87411f0a0ae47a18243169a2b6a034c0691599021e3928acd0f32021c6fa8cba80731c9453a8acd0f3208d47bb8003007e11342258039010e25441318de307d2135c41687ed13d225a4452817a810f1c945668f77007e23c447b882d115215940808359015201a64f48969181500e6001844b0e4a29d4497872314ba05046a6834511e203f4027882d117222fc2b280790d4e00be083824b0cf10006001855b007e01a401c8001164a1c947bb8367007e3b6c043802f1bb225a2043cdd90cb100be7bb83671bb21c947bb8ae515be1e5c1b3868f007e2b340438a4317860e6c05582511246016456e872d1b0a2fb454488f5186a00ba043c7251eee2b9456f8797007e3b6c4f4874505ce021c3c2863111e62b6c5c58108810f1c947bb803f1db627a41738acd15ca2b7c3cb868f0e8a0ddc1c38a5d104a3ad42c38537151234fc3a588d9186a00bc69e873d15b500063928a75021e2b7c3d6808b1486021c7bb803f00723b6c4f482f500d21a3c497800315ca0e044108c0511e623c447b88f918022e2c45c88a90fc60b0c05c80b5023614d42d1892315ba1cb4227844d0cf2097c0cc800082371eb44f482f5159a25a40bf8fcd0e95043e392808b1486021c7bb803f00723b6c4f48a7505ea01a449780030e521c8c3a28b310d52335c0948add159a25a47c58ae5089605fc08783810646334c1d683b1013708ec112408b8e8200e2043c0390e82000c2b0872514ea00e403480871eee000c2ad872501162ed432c408b8eee1e343928a43000615842ae849b1eee00fc01c8edb13d20bd4034892f0ab62b7c04d811b1aaa14dc39e83eb09e62b6c0338095015639dc491805915ba1c442278ae5006a173429288f300ee02d4045411b8e4a2b7c7bb803f1db627a417a8745151234fc61e88d111b62d9c454811f159a36bc0558ae512460e04690878281371c9456f8f77007e3b6c4f482f50e8a12346c284f1151234fc29a8c3d159a072446d40878e4a3ddc01f8edb13d229d417a87290e8a0cfc49c835d19422b7c52e82791b0a1eb41948a891a7e3b4c42540398006156c3928745027a1c9455780691eee000c2ad8745007e00e41ae87770f1a021c3de8b251e8a2b342938adf15ca27a404d8a4305ce02f41e087150fea34f446d8adb02131d2c075c1f70c95026e1ae835b17863b3c1c7839b124634640f38ddc810f00e403487450f4a021c3928a751eee0d743bb878d02a21c94557874513d2028c6158a4301361e044798b8b023639d204dcd3d0e7e2b6a043cf7706ba1c94557803f0d662cc45da845101562b941da808713d2027452182fd13720b2c6ee408782a23dda01cc7450f4a1c9452e8aaf00d21a3c4978f7702be021c56e8e4f0d52248c3c6876d15be02fc47988f51046223461a80eb0072026c24e8499092a13f43a386f480731c945578f77007e0f5427e850505720ad428787490e8e149c05180b303460c3c0c481591412055c01c81ea81d71c947bb806914ba057c0438add1c9e1e3405f88f7115223c4416876d12462abc001803f08ee3524080814902e2125c56685fd0b4502fe52e8785130a3f8c5e18a42813704a4001845310fe21e4417804f1102082404b88f111ea23dc40c8c351152026c19682390651026e08081070abe05240b681710d9a09fc24b86f8810f1c9452e8aaf00d224bc7bb80030e521d1401f844f089a112c04d893916622c945da81291f1629d47f18141159a149c0928343021e1d6c47988f101fa27a46008819010e02fc521810704d60b8422081c70321026e001844b089a113c337872514ba2abc034868f125e3ddc394803f09c62b7c396879717da23cc4788819105a22e4084867900f2084c10a855f02d2036407580fd023a02fc0e788030136022a075c58302662b34075816b8f7a2dfa0b4caaf125e27a405180290e29057e3928aaf0d1e24bc7bb8003007e02a405589e90146248c5988add15be1cb4227844d0f2e2fb438a88f1117219e410982150051054601f80a91eb613dc15c8f851236094400981b2817f03f40f9832d042608540c880bf039d05063928a5d14ea1e6c6a688f1105a20647f1892f000603ac193855f00f1043e3cc8003089611343928a5d125e29d47f182f502fe049447988f111ee23e45c5881911521f8c3a585ef0be6) (ReplayFast.packedGroup 6 0x2b5408782971bc22fc4055888d124623cc04141418002292c580844914fa2c445e88c0111e63df441080970b6e15bc5634133807e02a40a8865109ed01e60008fb314962adc5808449007e3a8483d8779109e1e3402b833f06ce29947298a7d16222bcc03c8a11025a27c40398bcf15f2300464a407980023ecc01f877906ce2c4453e907b15c22adc580844901022be45da811b021e04ca00ac00100121cfc525873d156e2c0401f80151422023c7d980791d421e340a089f1017a01cc1718af9010e16843de8779109e29f419f8a651dee2e3449b4141807e3a840008ab716021124054875d021e04bc7ad8133852e0434548412f807e2de43b7847a821b00fc750878d14962c043bc884f06ce262453e8b1111e60b74600888d0b9e01266ab804880f300040048fb3002600fc03c80a901c23d6c75f40e1807e39c45bc4079800200247d9801314962adc580803f13e202f403982e315f2021c2d0816b14fa01e45e88a9110f6246c421803b09ee202c0704087800227c455b8449007e2b5408789590f3a2fc41b2888d14ca23cc5de80838dd22bca00ac00900023be40ea801300121cfc525873d156e2c0401f8fb3035a273c4f88015008a2dc403cc009007e2c045258fb300e62be453e8b111efa2f442958c0115aa23cc2d08291127e41ec0ae86b115e501ce5da8b2515aa14ac53e4015807e06b44e789f10342081c102801506122de453e80731d2e14ac3dc8ad4805f0004017805b80123eca017c00100122c0404780090002020c55b8ae1127a112401f805b14fa0434508864b0c5e191c57c8aeb1522046c097857b0b2e2de42d08ac7046a2b547c5900b005e01e45328d4d11e223dc47c882d11521f8c6a580870fd227c2043c281010d01e60008ac71942112403c81010aca20b44788885203501e601f871106b23f0c033402f810600040478009007e04bc2d0900b00b63e2c56a8b79046a04343258af90b562cc42cb8ac70af611245708a110c8e2a4408d8ca10c5e2bac53e8ab70c1624f42778c3313720d1c579844b005e29946ee835906ee04041808ba0805f3534478882d1172352c2b28079005e03f2097c08f007e11240008009021a192c57c8ae11422191c548811b194218bc5758627025e1de401f86b5166202ac15c806505b600fc312842f09e504be004864b15f200fc3bc86e31661046e2d486b307de41f2086c001011e002402d8083089200fc08d833f06ba32841b78a6508e216a4096810d025e34fc1f7854309a6362c3b68490825f2ed4047410d800227c453e837f156e24f456a8f8b201625640bf8ba10ba223cc47888f7111a206445484fd065217bc1ea855f025e0432096c03f015229f41bf85a9156e1d7414b84f715aa3e2c80583ed174223cc47889cf111a20640d684ff0f660ca208dc001011e002402d8a7d01062adc570803f023602740008ab7011e27c408f8a9110f618b4575873f149614ac6158ad50b9235e4563411f8002112401f811f0a862b542958a4b05fa195c15a8b79015613b4598907d00b1047e01f811d03be2b542958a4b01630bf432b80b0823b00fc35a8b3116f218f208dc00914fa00fc57c8d3f160e3df439f8a4b162203ac4f8852b17a22b5460085a10a8623cc3bc893f012e2bcc0a78ac681d700fc04ec0a91f09016e04780090002020c55b8449007e0d9c04d80eb158e027402d85bd02b22be4583878d0c961cfc01981f7149627c44ac8685017a0cc2075c367001200fc21f894115f203ac583409d807e00242ad809d0c962c9457c409d807e002404d8ab7006627c404e878d0f761ef4583807b12b21cfc11f80bd14950276004803f062a2c94583409b964a34fa041c001011e0024570803f013a2be43d280831522191c3168a1115d63a8c047803f1bd600044f88a91127a0aa43b184490f1a1ee43dd8ad5021e25c453e817f0e7e292c58882df104223cc47b88f9180222a43f180b9058217bc00d847907620eb412c813303720a7c04d40838012000404e87a515c2046c508862f0105046e01f8537011e000457c844903ca37ac4f8873d15d62ed456a810f0e823a8c5928a4b16221e3405f8a7d05be2084055817f11e623e45988c010fc602e416083b1075a184c0e6823b067e0a343bc88310af6064424a8eb8821f2b542db85bb17d62b1a061c087025a0eb205fc03f09e62de43b781b10571027600486ef02ad022e04e8a4280930b0416181bd038203040618048810f05fc65985ef08e6125429780ff04e901a64d48c0317090006391872500022b8a027c26107c9012e0558f9e8073131432488f511ee30d445486f5047a304426086a50b06013c45f4003893a126462440018006156c3928745007e00042d0808b19da046c01c804b11e60472025c72501162abc001855b007e00042d08ced0a4e223427e83d5180200e456f8069159a046c53a87af16f208d47bb85a9194215ec497874515ca1f3408780cf11e223dc56e882d1152112c2b28db1092e34cc544817102fa0ecc07e84d71412073c7418a4280733ddc01f806901521c9400085a1159a046c53a87af0116149c001855b19da2abc5bc82350b5232842bd892f0dde2b9401c8add010e297405f837d11e623c42398495111a20b427e8d4b07aa012a034c725007e00042d08acd023629d43d7808b0006156c6768f770b52))))) (q (q (q (ReplayFast.packedGroup 6 0x8e2d0907b07de0da200fc3d5093230d436386f700461bd41438473098e22044418869032203fc206810302e60e1405d87f0803b000400a8aeb16021b1c04186ef000607945708ef9055200b4563893d005e00fc2718ad50b761e0447988f111ea22b45fe882d117230d45d288ef0d4212640138a7d0f9a033c7508af30d1e328c5a7903717b2008c1068199042e007c30781a3003a0a0c6a58a64804f000c77c836701d63be41b38001002a2bac5808ae10d8e020c0168ac715aa16ec3c088f317fa23bc1ea8499174a23d461a88f11172000c017803f010e1de43478bd900462a4403586af1b0a2bcc2c48026810f00fc2d4806a81071bbc77c800116023df43ce8ad500b700fc024c5a102d5000e0008a111df200b4563803f00922c043a08ab70b92000c2bd85a90b42328456a84d713e2256402d8a7d1f1605fc2f78079914a228c4168b671bc63534532405b8e8200fc77c85a10b52328426b895900022c040168ac7156e172400a8aeb005e11245928bc317c22be427780670d8e38c41ef400380022c040168ac7156e17245708ef9002a2bac49e802f007e016c592836702d62dfc7a28af9052e1e344f886c7000608fc62486a3017602dc1ea80ee80b7000455b8b011df200b4563801515d600bc01f8a7d00b62be47be86c70b5a142c548868f1d4241ec14887cc80b7000453e8b01005a2b1c55b85c915c23be400a8aeb005e00fc5da8ea3052e3e2c001843100b606fc039876d0d520544579844f0d9e009a039cef9176a0004580801515d6112401f907b109e046c532837f203d016e000802d158e172477c801515d600bc224803f00fa1f745488af302361aa483d40498002284477c802d158e0054575803f149607140248b7900e62be45da8b2516022b5402d8a7d0b3201a2039c03f1df201245bc80011422292c5808001002a2bac0e28ae10d8e2e9445b88b3108a23d4039899914f901ce77c8001089200fc0b58b7f021e2f92024c001149628445708ef9005a2b1c00a8aeb007e01cc56a804914fa2c9457c8079116623d44c08b008093000400a8aeb1df22b84525807315aa07140168ac705ba012203cc001002a2bac0e2802f0892302406386c1125101ce01f85a1176a05ac57c8a7d20822c0202dc02f000200fc7ad8df31522143c29d8ab7201601f2024c069160100b677c8001160200fc00a84490ec6165c2b785b71f663ee43c6802d109e367c4918b3115e606d410c8df111e222e4717838f20e617543e6402d807e00047d98fb90f1a11242cb856f0b6e15dc0808b0114ca00b43bc833f06ce29f40748d4c805b00fc2cb84491b6e13dc1f080011f663ee42b781570bf62b54532878d15c21ccc2db857702022c0400a8aeb127a00bc347876d005a1aa40058af90f9a04a43638bc30f02292c04f88f311e223d41c3814f03ca22b45fe8819186a0ca4239860f03961bdc11d801c805b00fc0008fb31f721db43478597089236dc27b83e10ade1e3457085b716020054575802f15e6324c47988ad0c1e068c15c40158002016c004873d007e020c00a84eb1df2000455b804913e21cfc0168b01149601cc57c814106ce05ac3bc808703ee284200ac73f1df2000455b80490106005403c865b0266156203ccef90092020c00a80e100f215645da866c80f3000455b804913e2292c77c80830a1e005401f86530872150c57c84f71bde2b542bd8b7900f21dbc56381a70f460ad41dc8a7c81c33be40418015007e3a8c750866d0872038427b4049810600fc2a68ef9010600fc2a380010a9a14ec805854b0a1e0054024810d025a057e1b381f70ef104b600a80010106143c01f854d0a76152c2a3900b0092043432a8b010f9a0aac3bb833f06ba04b4532410d95222adc01f8a110cda3a8c384873f0219012601f80a9000215ec2d48b79194204bc508866d164a2c047c58a7d0092135c525404987020122097c30f1dad020e047803f010637cc5bc80a91c9204bc016408380120004041873d156d020e00484fb0106256439f80090266023a041c73f011e057c1ae84fb000200244f8803f1496020c2bd859716f216845638ad520160f04445882d0aca0404388802c810700040048a4b011e057c1ae84fb13e20054427870f15f2020c0b581f716022b548058a1117e20b8c449888d108a23cc59c86e906ee2bcc6ee8b231d6a1abc4dc86e71f3d020e000808282bf13ec000800913e211240478a6502ae2b1c39f8a4b00f2057c0ff8a7c82bf057c5bf40798002292c53284fb13e200fc2d0900b1a1e29f403c8a11062a057e3c6885a80f313ec000803f0b4201e20acc06709e5055e01f8597208d054e3bc825516f1053e3ce8c708267000401f85a1176a404c0b58083828227c203cd00b06ca2c0200ac009002a3be2024c2dd00022a4455b8ad5201638dc442849511e630044468048802b0054016c00100121cfc525873d156e2c0449e8449007e3ecc03c857b0b52165c5bc85a119422b1c11a8ad5021e020c53e852b135227c447988f1015236ac600882d1f0a038415c82d3170a159450889b91cd6070408081530d160d64579802d14c9020e56a8ac714962adc580803f164a3d1457c89f112b21e7405e885b0eb608fc1bb8cbb00f501e600080091f661cfc525873d156e2c04224803f00f204cc4f8807302822be40fb816b10c2) (ReplayFast.packedGroup 6 0x2c3c0e282dd03a106a60d4828a854b077c243402d8afa00b2008c55b0021003e2ad800e8243156c09041278ab6049a151c55b08d90a762ad846a8533156c23342978ab611ba091c55b02450a4e2ad85de81c315dc07042918ade0382144c57301c1045608a80e0850f117c07042838b3a0382088c11101c1045e08b80e08503165c070427f88b2038213dc59b01c109e62ee80e084eb175407042738ba60382138c59101c109be23180e0842f119407040af88ba0382053c6ef014d028e05180ae81bf085c06f40f18f5e03c2136c0e70f4d09a668381c48357150c0d5411d8f42047202ec41b00b900a643b80288457015c1ac41a78a6e10f20c0c181034d017e115805e8147028c0c442618b52361212fc969031109760c187251e490956055817a8013002425e424580123ed211fc0090c8908ee004900a821f002408741fd801207f204fc009013d08e60048f7c846b002469f422f801221ea114c00919a508960048cea8443002444f421b80122c4210cc00917b9085e0048f1c841f0024176420b80123dd2073c00901cd082600487a4840f00247c341ff80120c7a0fdc0091e0d07de0048b0a83eb002478941f38012358a0f5c0091b01079e004897083bf00244ac41d580120c820e8c0091421073e0048ad4839b002449e41cb801229f20e4c0090f99071e0048af2838b002452541c180122be20dfc009152106f60048558836f002455b41a7801214520d1c009145d067600489f0832700243a1418f80122baa0c5c0090cc906260048ae0830b0024333418380122c1a0c0c00912b200b4585417b89e613dc29b891a82eb11242b3416d80123a94525908f14f905ae00485cb14f901f6316807c82d309ac2b4415d98f229d20accb9d0f09055e202875882a3067481e414f91e2050641680c6827b19fc38f4133896e12ac3004131891e1f92096c4490ac5047e6e08450823b05dc1c283ac821b3f241c08c991cdd03ce0798a64807b00f4580410b81fe3822044c4d7007d00961bf8025074e03fc11b8326802f0de446988d111ba206459387e3179a0c9c19483ad075608dc044801681eb0cdc1118b7881df129438d40ed86a20ae415a83090365005600a83e680b716ac02d40b588ea056203bccf3017202d403b405f8452088c02f800d08ae26fc2d840eb87220f2a070c0e1157d03a65bd8158805b00cc2a5802d1eb503860048725158d031e000856281871e3475140bfa0de418a05dc0010ced01860308836810f000435540838a0e33ca03cc37f00a300042c7404b8e4a2a2201ccc5900f200e43b589230d5e02ac02584f707e6004c0358860807301e404d836718b21e3404382c51d3a2c94337843f0ef2013c5bc80510486087427481e3017625c402280ed0f4a00e480488f31716027c66c874a8073020c01c40bb86160aea052ca871e4e2b3a028c07906ce1de42d48b790b56026c21f8c590f1a021c1628e9d164a19bc7a2806b12e2029405d8f9f178624640d182d300a202fc041900911e62e2c3a5809f813e2992041cd1301060fda05fcb01152a2bbc4fa8a15149e071441340518f4a00e678489710af600e457c8a9115d627c456385bb00a100e63b1872515be04f455f892f151200e47ff40bb8d0e1a2c4a484b1031e00347fc826d055e0f12052cb250d0e1a2c7b28cc481370d9c1628c591d3a2c9404d80a51e262de41118cbb05060ee40a28918814b316449186af19ba02ac03583b9112e26e46ee409b8b2e03d400540879d3a026a041c6c7087501e674e8fb480e71c9405140698b562cc202dc5a916f2165c7448e770e21013e2d48b790b2e088408540419e0a146c017c725159900b6020830f014a1382011c2e306d6300c68a401d99ae077a002c0050bea14644ef401590da06da000c0090001001628e85f480070014164400180023ecc000802d158e0054575893d089200fc77c8003003a2be45da8ea3164a2c0456a878d14fa16ec011811b194203ac4f8811f02fe2adc29b8741017e04745258b1101561de44d482df00b215ec47888f900d208d403c882d0fc607340618564804700040168ac7007e3be400e8af916022ed456a85bb164a29f4751878d0006008c19f835d0ede1db4532807306fe35346f588f111ee27c44b88819115205fc194855f0bdd008e01f8003013a00bc000802d158e00fc77c801d15f22c045da8ad50b763a8c3c6801515d62a442018b2514fa000c4f88971009e292c0118960809f00fc17e9099056a2de4055802796621de2011cbfd1802000453e817f160216ec49e802f14962c444d482df009e23dc47c80b911521f8c0dc847902f60eb41d8823b01fd007e0548b790ede04ba00ec0830dde000c77c8001005a2b1c00a8aeb005e00fc58086c7003a168402d8a7d003e10942d68665156e0f4c29a8deb09e2168c4f8804500461de415682b10262081c1348902804712346508059036242641268a4b040a0b7c0dd8524803f000477c801d00b629f401f85a10bd200545758b010d8e020c0018ae1005a2b1c49e802f08922a442a18f5b13e2008c34780271942021c1f5801f156e0f4c0ae8067046a06c484c86b1048e065c5258b1115e60a0c3c18bdf089e11342258a6511e21034135881910d60a7c63e401f8d8e172448988f311ea23dc5fe801f11dd021e278803e804f00fc2d085430fc9)) (q (ReplayFast.packedGroup 6 0x86615a84f707de328209bc02d026e077210ac741005906060b4812082db0db484c40098012014209bc03d039600b416984fb018604140fb875d045d041638a875b06ee0dfc079835d06720ad41598137028a1cfc0058008818700f427d818903960b4c14080c3015602a40ce82f103a204145da81c102c603cc095837f0892164c0e3800b015e32820b1c0ab05020d7474582150eee09d402c848307da17dc148410581520a040de82191ab604ac0708e8b0b0e213a061c28109f60b4c15a84f309ee0d746508d5b091a0384148877302ce17ec0e480d50d0a0412016c2d302da02a41458deb005a1d741558181025e2de427b8d5b01860a5c0e581c5036e03cc15b8379007a0ac43ad816301c1030e0618fc8856f05b4059875d02320ac401e412f86da04ba14bc29702d50ac6169816d05560a2c3ae8deb015205ac14b81c504762084478881901e636ac156c33f194231f42d4810109ee0fb415b81ad01250aae1ae8daa854300b405486db019e370c00f81da852f0b8458d428b8516245c0e5428585021d747ad81c904323a8424682aa83b309141b381d90ef105e60bc8284852b13cc27b85fb08fe0a420a1c6bb00b22de427981430ef10a36122827986ce3d1212bc281067e17a42db85c105220a2412b810103920d9c4a3847f09ee33c4684832914ad04466ac8b77050209e408889470f0a1e0c5d085b7052202bc0da873d051904466ac81110f090a0e1f58fc282232ddc1408d590b6e1704148828902220a0c1468d590e7a4122146c3b7127e2aca141c281001604dc0edcd5b09ed0446140877905120a446ac828300161ac413782170cfa044409b81150b0e003427b817b085e10e47b481db0c490a0e2248d5920921cf478883b70b262aca13cc2811ab207245d882578ee61ddc129829105122d1c12b41598af60a042dd81591a21080e3c684df01cd080610082030cc2011213ace9900cd076616981d91b560744171819c84e31e7461d425b8b6e0a42125c131128d08f624484dc835309d414840618b8e17143bf86fb047a359403081a8848302bc1484233822e038205dc8f1117202ea113c50f0a6a089c0db422584ea180210ac271109d084e120829502c9018e01f80630d1e089446682ac841f158c67b85ee84170e1c079406380c606220a0c141114907ce0df81cf039a06dc0fb8d57098209aa0eec741036d05de141817683231124148417784f601620a8c33b06aa05420b4c06d02a20172031c51700c505863ba877304f6251a031c225055a001c592806281ff059c0914063844a001c0e3803d055a1a3c0e5811900c60a043bc833f01fe03cc1bf8103031e2d7c4788819027213dc279809101c204041054139807a072c079837f0232071c0c78b5f11e2206419f812b023a13c409c8289095e14242db850f007a0dfc0e3818f16be23e43f181cf036e25e407e86ed037e152c0ce817f1a5a0ebc65f82f104fa12ec0e886610e3504e6079833f02020ca2081c03d039603cc1bf82810ef20cfc08c81cf020a04ac09c828902021cf40db8103174104e62578233007a072c079837f0232073c13c81b7174223e43f181390152091209cc33f03960674696873f02d904ae1488ff101c1047663a8c5120560a22082c03d03960a043bc833f023213dc279809105020384080810f01e60dfc3c2810391e22064105409198ea11fc6ad8091051241ec21a813918ad03fe140884f0e66068a07ec1c7031e00240ee82a0815b152c5c740638232089400381cf0d1e04140568063007a16ec0e583830f1223c441680c701fe03ca031c0ad044a001c08280f3039e00f408c868f00c603f407fc57b109e091207ec1c70b761e04478882d089a158a031c0ad000e041407981cf007a16ec08c81cb044a071c34e869b0d22073434780fd031e324c47988f111ee23e45fe882d11521f8c07f82bf00c63ae408e810b099222040c881030ac9018e0be817700c5047631684270c2903fe0e581cd0af6160c3bc884f02c203fc19f81a3106e06e41c28177023a0ebc0f9828c81fb089408280f3039e00f408c81c70d3a1a6c347812b01fa073c01e85bb0232053c3c4412b8b76072c0e6857b0b061de442780ff067e06e41c281770f1205a442f40ad839e00f42dd81c7001219c405680fd0ad2073c2dd8119105a187a07ec73f043502b60e38671007a1b4c00486d1044a001c08280f3039e16ec08c81cb0d3a1a6c34881cd020202b41bb8385104a092c0d18169106203f42c1817d069204ac2b18899113a20ec3f18bf504b502b60e7803d0b760464347878511e223e441687e3015a2d7442740ad839607340d180ad02d3068c39f820e815b16ec05680ff037204745f48562820b073c01e81cb020a0ac2083c327065a0a7c1614105800200f40e5837f039e16ec08c81cd038e1a6c34e81050f1223cc45c882d10320894156868f0cf6158c10982150af6160c0b485690ef203fc1e88107064a06e412282bb092632840df82970235041641685bb0da21b4c33881050b0603fc0dc81070ad1041636886d30ce2159c083810500c50b0e08381b885771a6c34e80ff064e0ca43398213042a041c13581b907c60ff41eb42b191e20492001c2ad1dba27042dc818310362b7456d89e908121a5c34a840b00050abe29b84f2855b071c0e086910311068611881a08517) (ReplayFast.packedGroup 6 0x20605480c280f3033c01e807901f61d0404086f10152151c27c8d5b109902060db81c1037e067439f818f0e4e02bc095829480f303cc01e837f039e1d040db81bf0e7e2d640c7403b802a00ec03c85a10a86168c00540798012135c0ce81cb039e05fc00a80cf007a072435487790af60a042dd874103be01e201dc009002a072c015803b016216843bc800b0d621abc05582b9056a0bf40d980518026398a01dc1bf09ae067407d86a9039e079c01e877902fe15ec1408b790b7642642f781d1114e228c01d880916ce03940928785012a03cc1bb87a2802b01442d081cf039600245bc836d09ae06740bf81c7050215ec01e85bb0102109406081b703be17442f7820f114e228c227844d111a2d9c648826504c60052060c741001102060e781e700f305042f740518396002402880c101020d740798063038e072c01e807b00f1040e0d68fba810300f403d8063038e040c0c4803d00f6071c0e0828f021607447208081118e0ddc45c908d1bb9042e17e816d1f7606b415a8275163205a4090816281832ed4028c00900a202a426b8d53194206dc06180c1037d03f6138803c818306240e78009007a1cfc07e4051839e072c015819d00a203040288104820701e407940c186ba00f4079833f038201ec1bf8d2d10ae215440c8b67178a16ec12b4051833a073c0e5802b007a0144060833f06ba3284079826106fe34b487081b6818301440c48425007a1bbc0e781cb033a05fc0e38009039a1de435a8b310d6604a405582b9056a0bf40e881b31372004c0bd81b70476077c08180f31b420b6c38580c08207353447988f511ee22340d288a908f217cc2df810a81830cbc19d8ddd022e0ddc151829316761d62028c1c7007a073c0e5819d02fe00ac028833f06ba328407986b306fe34b484b8855031e2d9c092810280a301440de87790c7a2cc2028c0090ef21ad459880ab04aa0ae415a801307510026060875d001203042d080510a8602d406480dd86da0dbc0d540c9801602ac15c82b5035a0752028c19d0012033c060821b007a168402881c5037e0324055800b12460d7465080d701b206dc0f580bd0eb6036e057812a81b314d427880e91ab61a1439e82771292063409940c9837e00f42d083d3036e07ac05e875b1ace13dc2fd8d5b0521030602880090163072406740518012033c33781c5039600ac07d86a9039e00f410d8051015202c42bd828116f216ac3b7801f135216ec0e888f311e2300441680c101e6088436d8e65048607fa060c22304561c7c08081751cf502c605481cf038a213c83d87791aa603cc061833f036e08ec667808311e623c447b88f901823004446881911521f8c1608c7d064e0eb41d5819902fa08dc0f9814c80a3086c01e800901f6073c35481c5039600ac0ce80b100a10316354804f019e1dbc5bc84d503fe05140fe4051838a213c83d877901e60cfc696885710aa20645b383291352040405780e0801300f403181c7038a072c1c08051176a07140e581cf001202c62bd8281135216ec0a74009839607140e78009036e14ac0ce8e9701621ad4598876d1eb602fe0548df309ee246c009882b0366413a058c1c7039607140e78009036e2214478881911e62234600852b033a02a411d838103120734015884f20f61de4079847101860cfc5c281bf03ee31f419380fd1aae0664108826b020500260e581c50702018c0e3873d0011014603d8050815b139c73d406596620722015c065005602fa016c1bd09e500ae05685a90162015401682d30de202a401584d71db603140d684f708fe0fb40648093027e03dc0f882d11d9a0e7409185e505210316032816b05e61c9450440c387de04ea058c75d00ca02c417a85ca816302c403240bf8b960bd4058c72513d102b6032802d05a6328426b82b5056602ac02c81b1017d02360558b3080cb0194042c119176a08e2032c02d05a6023405980b10de202a426b824f19422de46a981b7010a0194168873f06ee404c056818f007a073c5ac81be810b02c4054802d09ae1bc41278b791aa606dc1b78ca10056036404680b3057a0aa40f28f5b035a0be427b884707da20140428093018a052c09180c28163072c01682d3033a0bc40e8816d0162328402c80ab056902c6169802d0396067417881d102da2de405882b504320d7406e40b180aa0b4c01681cb033a0bc40e8816d16f2036c15981ad01d202c40d5877900aa2cc4082c1c90eed02c601681cb033a0bc40e8816d16f2002c0e3873f031e062416981bf0c5a02c459881050eee00f40e4822702c5041606e819c816300b40e582f10162074206ec10501e5036e0ce835d01e6037406d83ef020903761ae80f300aa00b40e5873f031e1a3c62789230382071c36180790079036e1ae80f301ae0cfc02a82d3005a072c0ce82f103a2023439f816d16f2036c06e803d020a0dfc13081b70356073c11d8ba111ee23e445487e30be60ebc25d827d09221dcc0e4866104021c6c0eb81d30962019c22d86ec820b072c01e837f020a08540db4105807a06fc016808d0e7e063c06e8157018502360e5802d026e04140e882f1033a1bc405484d70a96093c6508b790119041609b8189039600b4169816d16f23d6c01e873f0e8208640db80ab035601640ef810505160724359811b0ef2169c057813885171ddc5a3835d0255))) (q (q (ReplayFast.packedGroup 6 0x194c1ee8c9080970024006800500de15ec140805716f2426403c81df0b5213bc275804300e200ac02d806700ee1d2c313804b0c7101de46988d111b620b45b388a900ee01ca03ccad915022b944fa8a15014a308203bc0c10b92375a039caad014a0a92038c4a70e7e0612037c0ab001a009e013810480d33e3c0608fef03c1015e00680558012014e392820913d2022c557404b882a0a0c268829c801b0014004802b0b42150c05a800d002a01cc0258bb5020608fc016c74b11a22d9c0168208809f23445b387250069012e00285a10a86002400680151da207ec2e4872501450056095811d09e1003600285a10a8602d4055800d0356004e10f871100ba0cbc09a800f099e0892006c02b0012168440880050a8602d405581ab0026015c0d7821f0e2201740b2800f00e211a44d68291030616dc0398ed10e962da44ba4005802a2de400286b1019e16a42d582810b42002401581c9001a02a426b812f04ce00440258ed51ab621344d2404b8c3a07dc08c40119976088c115805d02aa048414c80ac801b001400a800d00221d0400a800d00762de2008cb790d6216840de84f51ab612e442682b8801b001400a800d0e820054002800d16f21ac4027806707a216840f380cf03920a042bd80090056031439e861d00ca234446d8b67164e202c4548019002202545bb85790bdd004630e8ad913ce290452d8d27159e128c03b400d96f216ac06785a103921ac40278067001a01bc1f881e70dde19bc140857b001200ac02580a500221cfc032842111a60f7c416812c80231684140829316f216ac06781c9001a065406280d3073200440b7400d89ce2eb47328461043a0032025c1e715b22a1c5398aad13ce2b343218e750b92174446887db1c260922002c0150b5216ac5bc82810b4215ec004802b000a02a426b812f04ce014c76a83f300aa00bc034816b0ee2012a034c61d11a22d9c5bb820880ab0ed40c0822a80a7099c0fb874b11a623444168b6700a61874061405384561e8c080837701822b640528564808b1e1456c4005802a16845bc800521320a0402287410009011601581e70012099c3a588d10fb62364459873f01321c940284005802a2de400284ef0075001600a8b79000a00ee15c81af00a500160158009002a16841408005008a1cf401d4045802a00ac00485a10502079c03c8069008a2de42bd8213028a01540a98065033e23440508b67005e02543898a810a6227d204ac5bb1da101e611a82090e9623644688c3516ce2f542dd8375073e29040868782800b00542d48b79000a13bc1f9801300a70ae40d881fc800b00ac00480150af61684140800503ce014c0de804509ea025402a8078800b079c03288d911a2236c45987db115202640528005054902962dc85bb157502662b880a480f31c9406f405580d22de42d0805b0426051403381ff0caa0814311862101de0f7a029c20900f205aa028ca89155e350c56d4015802a1de4354800b0156015406781c900a60ae415a82fd00a22182029c0150ef2033c35481c90eba002c05583d300a60154004802b019213cc27b8e630bfa17ec6ad83d902920a4405c8099032502e611a822f0e9623445b3812700da08b434686c10e4a3ffa04cc11f076a07f40f781f9027a1892046c5bb1f1d00c6103803111e62e2c05c40319a9a347c3c0402d8216026200ac0150e821de43bb801509ae00c4016808d039100c610480090056005426b822f176a08d43a588d116ce046c018809994f229bc04c8a7a8063005408d80090056135c1178bb5046a1d2c4688b6711b230d4018810b82162acc55a8bf314ad042e2e480971a9a3f5c04c8a6280631de45da828f0d1e042c39f81b512262acc55a8ab10062280a08dc0090056135c1178779176a08d43a588d116ce234c45c828f0d1e1ddc08d8125123613dc2fb812b00ce0a242418e1100de11a2092c125052203840b389d2824b112439f81b5209219dc7eb411b8ef22ed414787770236246c2fb8291125a377439f83772091046e3bc8bb5051e1ddc0098cb902360cbc1998247052217ec2c3411b850e06a203cc2350e9623445b381250235005603c801502d600240158779176a0a3c3ae8209046a08bc3a588d116ce2c9c08d8bd50b6e0494148892d025104c61fa8a628253046c31f8129127e427c523412993de2f4452441258b922f5208dcab3147a2ad41c0893e82331d2c072c8d116ce030e76880c196ee025c55640bf8e4a323a03cc0150ef21ddc0e48b31015600b435a80be802b002400a80791da102e63a5872513d214cc544407980123b6c29a84f107a602ac00e80450ef204c448d814300260944126873d03fe062c10281bb03c60974038806d0b6e08f4746401b83ce00bc30e8b770b7623cc47888f704522024600882d1152006439280c713d22a24521815d14ba15fc00d8c5b01720eb41d8829f04b206e201dc1e700ca23445b382090c3a2ddc2b883cc802b002476d81e700561ddc3bc81c9002a2cc435986b51ab60fcc009873d005e3b4401d861d00ca23445b38f8f16ee096a032c6370e9500ee58c8233020216ec38988f1105a00042b4401589ee13c4055853500c9002601581cb00120054067803b06ba32843b7876d00f23284067876f0102067413081b706ba03cc1b7836d067e00f405881ab039d02c61bf8ff51741) (ReplayFast.packedGroup 6 0x914042816b000a32842d4800d010202a41ae80170de2002435781db109900260158009000a32842d4800d01023b6c00781f7002e009446887db16ce0bfc1ae801101ca0ddc00980a500322aec6a68a568033029403f80b305a21cfc0dd808d00a22bbc03e8a9480272b641bf8a5a8023003400b82ff0de2003c0028ca10b523b6c04080a906de0d74142801109ee1acc0488013052204fc712897918c203dc16881f1008d005e0028ca10b52003404080091db6003c0fb835d0056187400b80cf0392006407280650e960a8413340198d5e16a4057829101c2059c2738684802f00141ae861d194216a4006808100123b6c00781f7015200ac00b8209018223cc478888d171620643a582670e4a0c3c5668aaf1486297403f80b30559005e0028ca10b52003404080091db6003c0fb80a908e20d7419f802b050a004427b86b30122004c1f684850522059c2db841f01aa005c032874b0c4e099c38d853f03da272a00bc61d11a22d9c0228989128a293c00b8a68801f1d74006c00f000a3284006826106ba0cfc004802b02d61c9410489e9159a2abc0588a5c801b00343a0800f03ce00340028ca10b5211c41ae833f001200ac0de80e9032e004401288d116ce1f6c013866f003229ac54089dd14e6294453781e101820e244e08b7d1aae00a200cc8d10fb62d9c469882d03ce008400d802d00960dfc00c84a11922295a013c8d116ce00bc0138a80805f23443ed8b67032e079c010801b004e00b65348a9515762b641bd85b91dba27046ab84010051009e39f8068804b1cfc032402191a223745b387e30036030476583ac802316a400a80db09e5003e002836f06da06ac5da800506ba00240088e81001d006e4f189db03d227d200cc38507060dfc0dc8a57105e038c05b802080231d04006400f800a328411a800d08e20cfc004802b045e1d2c46888db11ba2d9c40587e30032003c0088025004e006c540809714dd006e1d5801b0759009e3a588d116ce128c104402593c6025c4fa401b82e605e2008cafd012e2ad2007c0110e7e4124104400d800a3284004800f004e003c002835d001200ac006801b04110036007800d019e07240028ca10b520dbc057829101c2059c026400f800a0dbc1b681ab000a003400880fb19421abc2d4847106de0d74004802b046a003c1e980d701b1003e30e822f0e96234c46888db10322d9c593880b026200640128a8113ea003c52740258f06128c04b86c10d9a29bc52b8927041a041a008cca10b520d74057812b002100360028ca10012003401380248037006c0b5402580560024002835d194200340298471067e1cf431b81e700ca236c405801911ba1f8c4688b6711a6206430e802f004a2a5454080f113e900963c187c920da0eac1d6817d0049005600a84f2804f0984029400d800a03745da800c801f29a45e78aba801b00141ae861d194216a419f8009005608d4006800f0a6a13c42428209006241242db88f90c021f8c0b883ad02d5003e11a822f009e1d2a006c73d000a32842d4823506ba187419f8009005608bc3a588d111ba2c9c3f1800d00220054095828b01ae003c2fd827f04d20a2403382c11e3206ec03681a0802316a427b8295091a3a82007cca10b520d7406b801502560a2c2fd827f0512019c78c841d00da08c2006c22f046a00b2002c027000a027400680a9057226e42a584d7019e0024015803b001e16841408b790b5616a43b581c9035e13d400883eb068e18e402080cb012603fc091850d02b603e2020c0410e9623445b38b2701822282013c02b0012003c2d0800d004e1cfc5bc90990086236c45488d116ce234c41680cf050215ec0e4874100e601e42e4804b0ac61b042248dc2804f003400780cf050216842bd80090392031430e8725159a2b9402e8b76801f003400580ab0ef21aa40678005001e0722006c0050012003405484d7001e02744d289b9004e15ec140803b00aa1cf41048639017d0156768805d018100ee1bb8ddd0c39009e0068f5b00090036006802716f201543a0803a80ab009c5bc82810af60014006800f0012015484c807903be00043928acd1e2205741074027801a001415780268097244c3c085bb1559009e002800d001e009c025800900560b6c3878057056a0bf439f8043005e3b4439288d1014a3ccc621405789e613dc21782b9056a07540f786250325012e0078104804f0014006800f001200ac3bb8779004e13cc27b81c90e121bfc1f5842f0572004c08b8115035a066c31280431da21c944688add1fc63d7456d401381c231d4144400f8b42150c279400d801a1d04002800f001a012c2bd828100ae002402d82090e7a004c02ec8f1105a1c9406385bb1599016e277828104c2016c0a281ff00ce198420981a709a20a741ef4057800a02ac13080590012082401785bb0211012e00780ab004d010e31c874b003b1c9412f4013811a3f74568400f81560014006826100b214dc2d080b50026003c3a0801d00121684768873d0c3a06d4000872515ba00dc2c7400f843e1c4402e800e802716846aa826100b214dc139801500261c4414880d1030e3142006c005001200ac00681df00ae01bc2bd828116f216a427784eb2132010c0388079009601dc3a586270e4a05ac2238acd1e22297425d837c80ef077c46888db16ce1f6c454806900e6)) (q (ReplayFast.packedGroup 5 0xfc00e8244804f002c0738003007a06fc0e281cf033a00fc1228003038200140af809b04160562005c00b0489006e00d8245000a1eec1b3891116e500860b086b5166205dc5d7401b848a000c00d80e7007a008403181c700f600fc0178183004e00c60018189039e07040df803117b2043c463844911721aaa017c03f000600840e3801b039e091401e802f004e00c60c481c1037e08d4138402f839e00142dd828102bd00861228005007e1cf40138038803700fc29a801a801700143de83148007000c10440098af6002a001c5d7000a09141b38009011200bc004801301ce000c11f872504be27a456e8a0905ee1d2c4688b6717da1d047884003805e0024002824505f62f0c1b3801301ce4264392892f159a097c3968add0e7e060c3a08f11155e2fb447988f111ea23dc01f8001111a2ff445c8c35115201ac13a8b790cee000c010827f025500be00482450026039c017872504be27a4018823f14121cfc3a082f715b63c443a586c720b500c61228009000a2f0c1b39099007e02ac5bc800a805f00141b3800909ae2c12016c00506ce02ac140800a804300141818357071e214c6448117078a3ec402c827d04f600dc37b40098012091401f801f84f2001200ec00518b200e400f815e8013175c00e800919b208fc00980e70e4a290c12f8a5d0e960e1c468863116ce2b6c0108984803b175c58d801d0012336411f801301ce1c9456e825f14121d2c46c88d111662d9c73f8bed15b6008639e8f10803b00fc002809b048900661408018801300245824019800a0d5c3bc800b046609bc34080eb11810026009801d00120a0400c802b048900260048019048a004c010802b0af60172015c005004e057c0c94021800a009c00980e7009603043bf80212011009e002826100d5002600980e7000a0d5c122830901362ecc14d80cd12322de4004815102d2019c66e815f0242060c0da82910e4a16dc52189e905ce01d2012c00506ae2edc07a800b11820ce402f8283022500661228005003200e4010c3670612057c32b8b788033091411a801301ce175c00c87251f5e1d2a00cc23503ca004c07380050746234c46c88d1117230d45b3802116d600d401281110b7601846818281003100961368a5a804323445b388d9186a0014184836701ce2ecc14d80cd16f205440b480ed00ce33740fa815f02421a3c0da8017014d006e2d080050f7a137c12587728027004c01f401997da1aac2db8190802f2fb449f85b706ee0a4475a86e4802709140248004802300143de85a1181a0b140b084df04a61b944a3812b107d0016002803e801f16dc006c27b0481002637281f4800b) (q (ReplayFast.packedGroup 4 0x39c0c4823f03821cfc0c786c703ba00141b381cf0002074427d85c10f0223cc4468bfd0386357420486d5007e3d1401681df033a00a40714007800a1eec0104001807e000459280048003000c01e80110006002c0c78189003606dc0e080050d8e00fc00381c700020914355836709d2426403588bb117a06b45bc8bfd11ea03a475986e9037e150c0e74007807e000c0058189000a001c004800d0d5e01ac122400d850200143bc8947015e00341f7849109520a9a004c01b0006001401f82c5047631643c6800b0382063c0088303036e1394478882d048a031c1b38cdd00110046001803d00060704005818f0032071c0c4801b036e00fc0088027039d004600181c1038a00143de80110b42172460680f3004a051a00cc003007a000c0c4800b000e063c0e080050d8e00fc00c80330489006600d8005058a08ec62c878d038a06dc0ef819d017a1c541408019005603cc16c81a2800f000c00280390e62001a005c73f000600f40018189001600740e381cf003606dc0e080278dd2009647888b9010d007600e8003038a002c002803d01ce00fc14681cf003606dc00281df033a02f401282810032076404180f2804b006c0db87150eb61b041bb8387004a03ca00ec0030036002c11d81cf0312070411a81bf003a03f40e3401d804e) (ReplayFast.packedGroup 3 0x8f00260014122803f000e2c9400181cf007a007c0ce8001047616ec007810f005a0a0483d821702f50006122803f000a001c5928003007a039c04d80f3001207144c288f31802000404f838703a20b8c59c873d036d001e122803f000a0d9c00480010016001c14082030006070411f8779038a018c0e3803d0d8a3d14018819d001a02ec00b400d838e00040e8828101e600540118537036d002e00681c70312073c01e85bb00160704073802517d9003601f8005164a000a004c009001710b40024009800606240e781c1007a00240e380250dd20772004c003007a091400080051786)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h58 h114 h123 h127
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3405,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z998,Z4037,Z998,Z998⟩,Z1751,Z2483⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3689,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1168,(R Z4101 u127 127),Z1168,Z1168⟩,(R u70 Z1940 70),Z2736⟩,⟨⟨Z580,Z3901,Z580,Z580⟩,⟨Z1405,(R Z4166 u127 127),Z1405,Z1405⟩,(R (R Z2194 u41 41) u59 59),Z2889⟩,⟨⟨Z771,Z3970,Z771,Z771⟩,Z1541,Z2332,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3509,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1037,Z4053,Z1037,Z1037⟩,Z1797,(R u123 Z2638 123)⟩,⟨⟨Z453,Z3756,Z453,Z453⟩,⟨Z1210,Z4118,Z1210,Z1210⟩,(R u7 Z1977 7),Z2765⟩,⟨⟨(R Z628 u69 69),Z3917,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1426,Z2232,Z2911⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3987,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1586 u127 127),Z2367,Z3274⟩⟩,⟨⟨⟨Z187,Z3577,Z187,Z187⟩,⟨(R u70 Z1086 70),Z4069,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1848,Z2660⟩,⟨⟨Z490,Z3823,Z490,Z490⟩,⟨(R (R Z1344 u25 25) u59 59),Z4134,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2022,Z2806⟩,⟨⟨(R u70 Z674 70),Z3935,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,Z2257,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z903,Z4004,Z903,Z903⟩,Z1628,Z2388,Z3308⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3620,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1129 7),Z4085,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1890,Z2692⟩,⟨⟨Z551,Z3868,Z551,Z551⟩,⟨Z1382,(R Z4150 u114 114),Z1382,Z1382⟩,Z2062,Z2838⟩,⟨⟨(R u71 Z721 71),Z3954,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1517,Z2291,(R Z3104 u122 122)⟩,⟨⟨Z949,Z4021,Z949,Z949⟩,Z1693,(R Z2431 u127 127),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R Z4041 u114 114),Z1002,Z1002⟩,Z1760,Z2487⟩,⟨⟨(R u1 Z379 1),Z3716,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1181,(R Z4106 u114 114),Z1181,Z1181⟩,(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨⟨Z599,Z3905,Z599,Z599⟩,Z1412,(R u123 Z2202 123),Z2896⟩,⟨⟨Z778,Z3974,Z778,Z778⟩,Z1549,Z2342,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3517,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1045,Z4057,Z1045,Z1045⟩,Z1820,Z2648⟩,⟨⟨Z463,Z3762,Z463,Z463⟩,⟨Z1269,(R Z4122 u127 127),Z1269,Z1269⟩,(R u71 Z1993 71),Z2781⟩,⟨⟨Z633,Z3922,Z633,Z633⟩,(R (R Z1451 u25 25) u61 61),Z2236,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z866,Z3992,Z866,Z866⟩,Z1608,Z2372,Z3280⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3591,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1095 70),Z4073,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,Z2664⟩,⟨⟨Z503,Z3828,Z503,Z503⟩,⟨(R (R Z1348 u25 25) u59 59),Z4138,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z2034,Z2812⟩,⟨⟨Z682,Z3941,Z682,Z682⟩,Z1493,Z2263,(R u58 Z3068 58)⟩,⟨⟨Z911,Z4009,Z911,Z911⟩,Z1636,Z2394,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3642,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1142 71),(R Z4089 u127 127),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1901 u69 69),(R Z2696 u114 114)⟩,⟨⟨Z555,Z3876,Z555,Z555⟩,⟨Z1386,Z4154,Z1386,Z1386⟩,Z2154,(R Z2854 u127 127)⟩,⟨⟨(R u71 Z729 71),Z3958,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1522,(R (R Z2302 u41 41) u61 61),(R Z3182 u61 61)⟩,⟨⟨Z976,(R Z4025 u114 114),Z976,Z976⟩,Z1720,Z2435,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1013,Z4045,Z1013,Z1013⟩,Z1773,Z2594⟩,⟨⟨(R u65 Z405 65),Z3722,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1190,Z4110,Z1190,Z1190⟩,Z1952,Z2754⟩,⟨⟨Z610,Z3909,Z610,Z610⟩,Z1416,Z2224,Z2903⟩,⟨⟨Z789,(R Z3978 u127 127),Z789,Z789⟩,Z1562,Z2358,Z3266⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3545,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1054 u69 69),Z4061,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1828,Z2652⟩,⟨⟨Z472,Z3787,Z472,Z472⟩,⟨Z1312,Z4126,Z1312,Z1312⟩,(R u71 Z2000 71),Z2788⟩,⟨⟨(R u6 Z648 6),(R Z3926 u114 114),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,Z2242,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z882,Z3996,Z882,Z882⟩,Z1612,Z2378,Z3284⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3603,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1102 70),Z4077,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1874 u5 5),Z2678⟩,⟨⟨Z521,Z3858,Z521,Z521⟩,⟨(R Z1369 u89 89),Z4142,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2043,Z2820⟩,⟨⟨(R u7 Z695 7),Z3946,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1508,Z2267,(R u123 Z3085 123)⟩,⟨⟨Z925,(R Z4013 u127 127),Z925,Z925⟩,Z1640,Z2401,Z3318⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3653,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1150 71),Z4093,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2703⟩,⟨⟨Z567,Z3882,Z567,Z567⟩,⟨Z1392,Z4158,Z1392,Z1392⟩,(R (R Z2164 u105 105) u122 122),Z2872⟩,⟨⟨Z739,Z3962,Z739,Z739⟩,Z1528,(R Z2324 u105 105),Z3204⟩,⟨⟨Z980,Z4029,Z980,Z980⟩,Z1741,Z2459,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3467,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1778,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z434,Z3737,Z434,Z434⟩,⟨Z1200,Z4114,Z1200,Z1200⟩,(R u7 Z1971 7),Z2758⟩,⟨⟨Z618,Z3913,Z618,Z618⟩,Z1420,Z2228,Z2907⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1582 u127 127),Z2362,Z3270⟩⟩,⟨⟨⟨Z141,Z3563,Z141,Z141⟩,⟨(R u6 Z1065 6),Z4065,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1839,Z2656⟩,⟨⟨Z480,Z3803,Z480,Z480⟩,⟨(R (R Z1320 u89 89) u122 122),Z4130,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2005,(R Z2801 u114 114)⟩,⟨⟨(R u70 Z667 70),Z3931,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1477 u89 89) u125 125),Z2252,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z897 u114 114),Z4000,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1620,Z2383,Z3304⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3616,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1116 7),Z4081,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,Z2682⟩,⟨⟨Z527,Z3862,Z527,Z527⟩,⟨Z1378,(R Z4146 u127 127),Z1378,Z1378⟩,Z2054,Z2829⟩,⟨⟨Z709,Z3950,Z709,Z709⟩,Z1512,Z2274,Z3095⟩,⟨⟨Z931,Z4017,Z931,Z931⟩,(R u65 Z1670 65),Z2413,Z3328⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3661,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1156 71),Z4097,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1920 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z575,Z3886,Z575,Z575⟩,⟨Z1399,Z4162,Z1399,Z1399⟩,(R Z2169 u122 122),Z2883⟩,⟨⟨Z751,(R Z3966 u114 114),Z751,Z751⟩,Z1535,(R (R Z2328 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z992,Z4033,Z992,Z992⟩,(R Z1745 u114 114),Z2465,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z4038,Z999,Z999⟩,Z1752,Z2484⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3690,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1172,Z4102,Z1172,Z1172⟩,(R u70 Z1941 70),Z2742⟩,⟨⟨Z584,Z3902,Z584,Z584⟩,⟨Z1406,(R Z4167 u127 127),Z1406,Z1406⟩,(R Z2195 u59 59),Z2890⟩,⟨⟨Z772,Z3971,Z772,Z772⟩,Z1543,Z2333,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3510,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1039,Z4054,Z1039,Z1039⟩,Z1798,(R u123 Z2640 123)⟩,⟨⟨Z457,Z3758,Z457,Z457⟩,⟨Z1212,Z4119,Z1212,Z1212⟩,(R u7 Z1978 7),Z2766⟩,⟨⟨(R Z630 u69 69),Z3918,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,Z2233,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z845,Z3989,Z845,Z845⟩,Z1587,Z2368,Z3275⟩⟩,⟨⟨⟨Z188,Z3578,Z188,Z188⟩,⟨(R u70 Z1089 70),(R Z4070 u114 114),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1849,Z2661⟩,⟨⟨Z493,Z3824,Z493,Z493⟩,⟨(R (R Z1345 u25 25) u59 59),Z4135,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2025,Z2807⟩,⟨⟨(R u70 Z676 70),Z3936,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1483,Z2260,(R (R u123 Z3050 123) u127 127)⟩,⟨⟨Z905,Z4006,Z905,Z905⟩,Z1629,Z2389,Z3309⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3625,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1130 7),Z4086,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1892,Z2693⟩,⟨⟨Z552,Z3873,Z552,Z552⟩,⟨Z1383,(R Z4151 u114 114),Z1383,Z1383⟩,Z2117,Z2839⟩,⟨⟨(R u71 Z723 71),Z3955,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1518,(R (R Z2297 u41 41) u61 61),Z3158⟩,⟨⟨Z950,Z4022,Z950,Z950⟩,Z1696,(R Z2432 u127 127),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,Z4042,Z1003,Z1003⟩,Z1763,(R u58 Z2552 58)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3718,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1184,Z4107,Z1184,Z1184⟩,(R u70 Z1949 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3906,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1413,(R u123 Z2206 123),Z2899⟩,⟨⟨Z784,Z3975,Z784,Z784⟩,Z1550,Z2354,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3522,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1048,Z4058,Z1048,Z1048⟩,Z1824,Z2649⟩,⟨⟨Z466,Z3763,Z466,Z466⟩,⟨(R Z1290 u25 25),Z4123,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u71 Z1994 71),Z2782⟩,⟨⟨(R u6 Z638 6),Z3923,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),Z2239,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z872,Z3993,Z872,Z872⟩,Z1609,Z2374,Z3281⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3593,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1097 70),Z4074,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,Z2665⟩,⟨⟨Z504,Z3829,Z504,Z504⟩,⟨(R u123 Z1355 123),(R Z4139 u127 127),(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z2038,Z2813⟩,⟨⟨Z686,Z3942,Z686,Z686⟩,Z1494,Z2264,(R Z3077 u59 59)⟩,⟨⟨Z913,Z4010,Z913,Z913⟩,Z1637,Z2395,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3644,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1144 71),Z4090,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1902 u69 69),(R Z2697 u114 114)⟩,⟨⟨Z556,Z3879,Z556,Z556⟩,⟨Z1387,Z4155,Z1387,Z1387⟩,Z2156,(R Z2857 u127 127)⟩,⟨⟨(R u71 Z730 71),Z3959,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1523,Z2304,Z3198⟩,⟨⟨Z977,Z4026,Z977,Z977⟩,Z1721,Z2446,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1019,Z4046,Z1019,Z1019⟩,Z1774,Z2601⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3724,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1191,Z4111,Z1191,Z1191⟩,Z1958,Z2755⟩,⟨⟨Z612,Z3910,Z612,Z612⟩,Z1417,Z2225,Z2904⟩,⟨⟨Z790,Z3979,Z790,Z790⟩,Z1563,Z2359,Z3267⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3546,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1055 u69 69),(R Z4062 u127 127),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1829,Z2653⟩,⟨⟨Z474,Z3789,Z474,Z474⟩,⟨(R (R Z1317 u89 89) u122 122),Z4127,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z2002 71),Z2793⟩,⟨⟨(R u6 Z653 6),Z3927,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1462,Z2243,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R Z894 u114 114),Z3997,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1613,Z2379,Z3301⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1103 70),Z4078,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1875 u5 5),Z2679⟩,⟨⟨Z524,Z3859,Z524,Z524⟩,⟨Z1375,Z4143,Z1375,Z1375⟩,Z2048,Z2821⟩,⟨⟨(R u7 Z697 7),Z3947,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1509,Z2268,(R u123 Z3086 123)⟩,⟨⟨Z926,(R Z4014 u127 127),Z926,Z926⟩,(R u1 Z1647 1),Z2409,Z3319⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3654,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1152 71),Z4094,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1909 6),Z2710⟩,⟨⟨Z569,Z3883,Z569,Z569⟩,⟨Z1393,Z4159,Z1393,Z1393⟩,(R (R Z2166 u105 105) u122 122),Z2878⟩,⟨⟨Z745,Z3963,Z745,Z745⟩,Z1531,(R (R Z2325 u105 105) u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z981,Z4030,Z981,Z981⟩,(R Z1742 u114 114),Z2460,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3491,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1032,Z4050,Z1032,Z1032⟩,Z1784,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z447,Z3739,Z447,Z447⟩,⟨Z1202,Z4115,Z1202,Z1202⟩,(R u7 Z1973 7),Z2759⟩,⟨⟨Z622,Z3914,Z622,Z622⟩,Z1421,Z2229,Z2908⟩,⟨⟨(R u65 Z821 65),Z3984,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1583 u127 127),Z2363,Z3271⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨(R u6 Z1071 6),Z4066,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1841,Z2657⟩,⟨⟨Z481,Z3805,Z481,Z481⟩,⟨(R Z1321 u122 122),(R Z4131 u127 127),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2011,(R Z2802 u114 114)⟩,⟨⟨(R u70 Z668 70),Z3932,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1479 u89 89) u125 125),Z2253,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z898,(R Z4001 u114 114),Z898,Z898⟩,Z1621,Z2385,Z3305⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3617,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1118 7),Z4082,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1884,Z2683⟩,⟨⟨Z533,Z3863,Z533,Z533⟩,⟨Z1379,(R Z4147 u114 114),Z1379,Z1379⟩,Z2059,Z2833⟩,⟨⟨(R u71 Z714 71),Z3951,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1513,Z2276,Z3096⟩,⟨⟨Z937,Z4018,Z937,Z937⟩,(R u65 Z1673 65),Z2419,Z3331⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3663,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1158,Z4098,Z1158,Z1158⟩,(R u6 Z1921 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z577,Z3896,Z577,Z577⟩,⟨Z1402,Z4163,Z1402,Z1402⟩,Z2170,Z2884⟩,⟨⟨Z752,Z3967,Z752,Z752⟩,Z1536,Z2329,(R Z3210 u122 122)⟩,⟨⟨Z994,Z4034,Z994,Z994⟩,Z1746,Z2467,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,Z4039,Z1000,Z1000⟩,Z1754,Z2485⟩,⟨⟨Z368,Z3707,Z368,Z368⟩,⟨Z1174,Z4103,Z1174,Z1174⟩,(R u70 Z1944 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,Z1410,(R (R Z2196 u41 41) u59 59),Z2891⟩,⟨⟨Z775,Z3972,Z775,Z775⟩,Z1544,Z2340,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3512,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1041,Z4055,Z1041,Z1041⟩,Z1799,(R Z2643 u113 113)⟩,⟨⟨Z459,Z3759,Z459,Z459⟩,⟨Z1213,Z4120,Z1213,Z1213⟩,(R u71 Z1988 71),Z2778⟩,⟨⟨(R Z631 u69 69),Z3919,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1436,Z2234,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z858,Z3990,Z858,Z858⟩,Z1595,Z2369,Z3278⟩⟩,⟨⟨⟨Z189,Z3579,Z189,Z189⟩,⟨(R u70 Z1091 70),Z4071,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1850,Z2662⟩,⟨⟨Z495,Z3826,Z495,Z495⟩,⟨(R (R Z1346 u25 25) u59 59),Z4136,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2028,Z2808⟩,⟨⟨(R u70 Z677 70),(R Z3937 u127 127),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1484,Z2261,Z3052⟩,⟨⟨Z907,Z4007,Z907,Z907⟩,Z1634,Z2390,Z3310⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3632,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1132,Z4087,Z1132,Z1132⟩,Z1895,(R Z2694 u114 114)⟩,⟨⟨Z553,Z3874,Z553,Z553⟩,⟨Z1384,(R (R Z4152 u114 114) u127 127),Z1384,Z1384⟩,Z2135,Z2844⟩,⟨⟨(R u71 Z726 71),Z3956,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,(R (R Z2299 u41 41) u61 61),(R u58 Z3169 58)⟩,⟨⟨Z951,Z4023,Z951,Z951⟩,Z1707,(R Z2433 u127 127),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,Z4043,Z1004,Z1004⟩,Z1768,(R u58 Z2556 58)⟩,⟨⟨(R u65 Z396 65),Z3719,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1186,Z4108,Z1186,Z1186⟩,(R u70 Z1950 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3907,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1414,(R Z2218 u105 105),Z2900⟩,⟨⟨Z786,Z3976,Z786,Z786⟩,Z1553,Z2356,Z3264⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3531,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1051 u69 69),Z4059,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1825,Z2650⟩,⟨⟨Z468,Z3778,Z468,Z468⟩,⟨Z1307,Z4124,Z1307,Z1307⟩,(R u71 Z1997 71),Z2783⟩,⟨⟨(R u6 Z641 6),Z3924,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1454 u25 25) u61 61),Z2240,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z873,Z3994,Z873,Z873⟩,Z1610,Z2376,Z3282⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3596,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1099 70),Z4075,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1866,Z2666⟩,⟨⟨Z506,Z3830,Z506,Z506⟩,⟨Z1365,(R Z4140 u114 114),Z1365,Z1365⟩,Z2040,Z2815⟩,⟨⟨(R u7 Z688 7),Z3943,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1506,Z2265,(R u123 Z3083 123)⟩,⟨⟨Z916,Z4011,Z916,Z916⟩,Z1638,Z2398,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3645,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),Z4091,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1903 u69 69),(R Z2699 u114 114)⟩,⟨⟨Z557,Z3880,Z557,Z557⟩,⟨Z1388,Z4156,Z1388,Z1388⟩,Z2158,(R Z2858 u127 127)⟩,⟨⟨(R u71 Z732 71),Z3960,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,Z2306,Z3199⟩,⟨⟨Z978,Z4027,Z978,Z978⟩,Z1724,Z2456,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3446,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1022,(R Z4047 u127 127),Z1022,Z1022⟩,Z1775,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z421,Z3733,Z421,Z421⟩,⟨Z1193,(R Z4112 u127 127),Z1193,Z1193⟩,(R u7 Z1962 7),Z2756⟩,⟨⟨Z613,Z3911,Z613,Z613⟩,Z1418,Z2226,Z2905⟩,⟨⟨Z791,Z3980,Z791,Z791⟩,Z1571,Z2360,Z3268⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3547,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1057,Z4063,Z1057,Z1057⟩,Z1836,Z2654⟩,⟨⟨Z477,Z3791,Z477,Z477⟩,⟨(R (R Z1318 u89 89) u122 122),Z4128,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z2003 71),Z2794⟩,⟨⟨(R u70 Z661 70),Z3928,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,Z2250,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R Z895 u114 114),Z3998,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1617,Z2381,Z3302⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3614,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1105,Z4079,Z1105,Z1105⟩,Z1880,Z2680⟩,⟨⟨Z525,Z3860,Z525,Z525⟩,⟨Z1376,Z4144,Z1376,Z1376⟩,Z2049,Z2823⟩,⟨⟨(R u7 Z700 7),Z3948,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1510,Z2269,(R u123 Z3087 123)⟩,⟨⟨Z928,Z4015,Z928,Z928⟩,(R u1 Z1653 1),Z2410,Z3320⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3656,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1153 71),(R Z4095 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),Z2716⟩,⟨⟨Z570,Z3884,Z570,Z570⟩,⟨Z1394,Z4160,Z1394,Z1394⟩,(R (R Z2167 u105 105) u122 122),Z2880⟩,⟨⟨Z746,Z3964,Z746,Z746⟩,Z1533,(R Z2326 u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z987,(R Z4031 u127 127),Z987,Z987⟩,(R Z1743 u114 114),Z2461,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3501,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1034,Z4051,Z1034,Z1034⟩,Z1786,(R u123 Z2625 123)⟩,⟨⟨Z450,Z3741,Z450,Z450⟩,⟨Z1204,(R Z4116 u114 114),Z1204,Z1204⟩,(R u7 Z1974 7),Z2760⟩,⟨⟨Z625,Z3915,Z625,Z625⟩,Z1422,Z2230,Z2909⟩,⟨⟨(R u65 Z824 65),Z3985,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1584 u127 127),Z2365,Z3272⟩⟩,⟨⟨⟨Z162,Z3572,Z162,Z162⟩,⟨(R u6 Z1073 6),Z4067,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1846,Z2658⟩,⟨⟨Z484,Z3806,Z484,Z484⟩,⟨Z1322,Z4132,Z1322,Z1322⟩,Z2016,(R Z2804 u114 114)⟩,⟨⟨(R u70 Z670 70),Z3933,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),Z2254,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z900,(R Z4002 u114 114),Z900,Z900⟩,Z1625,Z2386,Z3306⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3618,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1120 7),(R Z4083 u114 114),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,Z2690⟩,⟨⟨Z537,Z3864,Z537,Z537⟩,⟨Z1380,(R Z4148 u114 114),Z1380,Z1380⟩,Z2060,Z2835⟩,⟨⟨(R u71 Z717 71),Z3952,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1514,Z2278,Z3097⟩,⟨⟨Z947,Z4019,Z947,Z947⟩,(R u65 Z1679 65),Z2421,Z3333⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3668,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1163,Z4099,Z1163,Z1163⟩,(R u70 Z1935 70),Z2729⟩,⟨⟨Z578,Z3897,Z578,Z578⟩,⟨Z1403,(R Z4164 u127 127),Z1403,Z1403⟩,(R (R Z2191 u41 41) u59 59),Z2885⟩,⟨⟨Z755,Z3968,Z755,Z755⟩,Z1537,Z2330,Z3221⟩,⟨⟨Z995,Z4035,Z995,Z995⟩,Z1747,Z2480,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1001,Z4040,Z1001,Z1001⟩,Z1757,Z2486⟩,⟨⟨(R u1 Z370 1),Z3708,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1178,Z4105,Z1178,Z1178⟩,(R u70 Z1946 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z596,Z3904,Z596,Z596⟩,Z1411,Z2201,Z2892⟩,⟨⟨Z777,Z3973,Z777,Z777⟩,Z1547,Z2341,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3515,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1043,(R Z4056 u114 114),Z1043,Z1043⟩,Z1804,Z2647⟩,⟨⟨Z460,Z3760,Z460,Z460⟩,⟨Z1214,Z4121,Z1214,Z1214⟩,(R u71 Z1991 71),Z2779⟩,⟨⟨(R Z632 u69 69),Z3920,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1450 u25 25) u61 61),Z2235,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z860,Z3991,Z860,Z860⟩,Z1601,Z2371,Z3279⟩⟩,⟨⟨⟨Z190,Z3581,Z190,Z190⟩,⟨(R u70 Z1093 70),Z4072,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1851,Z2663⟩,⟨⟨Z501,Z3827,Z501,Z501⟩,⟨(R Z1347 u59 59),Z4137,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2033,Z2811⟩,⟨⟨(R u70 Z679 70),(R Z3938 u127 127),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1485,Z2262,(R u58 Z3066 58)⟩,⟨⟨Z909,Z4008,Z909,Z909⟩,Z1635,Z2392,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3641,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1139 71),Z4088,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1900 u69 69),(R Z2695 u114 114)⟩,⟨⟨Z554,Z3875,Z554,Z554⟩,⟨Z1385,Z4153,Z1385,Z1385⟩,(R Z2139 u41 41),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z727 71),Z3957,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1520,(R Z2300 u61 61),(R u58 Z3175 58)⟩,⟨⟨Z975,Z4024,Z975,Z975⟩,Z1715,(R Z2434 u127 127),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,Z4044,Z1009,Z1009⟩,Z1769,(R Z2564 u49 49)⟩,⟨⟨(R u65 Z399 65),Z3721,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1189,Z4109,Z1189,Z1189⟩,(R u70 Z1951 70),Z2753⟩,⟨⟨Z609,Z3908,Z609,Z609⟩,Z1415,Z2223,Z2902⟩,⟨⟨Z787,(R Z3977 u127 127),Z787,Z787⟩,Z1561,Z2357,Z3265⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3543,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1053 u69 69),Z4060,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1827,Z2651⟩,⟨⟨Z469,Z3784,Z469,Z469⟩,⟨Z1309,(R Z4125 u114 114),Z1309,Z1309⟩,(R u71 Z1999 71),Z2787⟩,⟨⟨(R u6 Z642 6),(R Z3925 u114 114),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1456,Z2241,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z876,Z3995,Z876,Z876⟩,Z1611,Z2377,Z3283⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3602,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1100 70),(R Z4076 u127 127),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1869,Z2667⟩,⟨⟨Z507,Z3854,Z507,Z507⟩,⟨(R u123 Z1368 123),Z4141,(R u123 Z1368 123),(R u123 Z1368 123)⟩,Z2042,Z2817⟩,⟨⟨(R u7 Z694 7),Z3944,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1507,Z2266,(R u123 Z3084 123)⟩,⟨⟨Z919,Z4012,Z919,Z919⟩,Z1639,Z2399,Z3317⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3652,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1148 71),Z4092,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1904 u69 69),Z2700⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨Z1390,(R Z4157 u127 127),Z1390,Z1390⟩,Z2161,Z2859⟩,⟨⟨Z735,Z3961,Z735,Z735⟩,Z1526,(R (R Z2323 u105 105) u125 125),Z3200⟩,⟨⟨Z979,Z4028,Z979,Z979⟩,Z1730,Z2458,Z3375⟩⟩⟩,⟨⟨⟨⟨Z35,Z3465,Z35,Z35⟩,⟨(R Z1025 u5 5),Z4048,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1777,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z425,Z3735,Z425,Z425⟩,⟨Z1194,Z4113,Z1194,Z1194⟩,(R u7 Z1965 7),Z2757⟩,⟨⟨Z616,Z3912,Z616,Z616⟩,Z1419,Z2227,Z2906⟩,⟨⟨Z792,Z3981,Z792,Z792⟩,Z1572,Z2361,Z3269⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3550,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1060 6),Z4064,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1837,Z2655⟩,⟨⟨Z478,Z3792,Z478,Z478⟩,⟨(R (R Z1319 u89 89) u122 122),Z4129,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2004 71),(R Z2800 u114 114)⟩,⟨⟨(R u70 Z664 70),Z3930,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1476 u89 89) u125 125),Z2251,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z896 u114 114),Z3999,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1618,Z2382,Z3303⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3615,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1113 7),Z4080,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,Z2681⟩,⟨⟨Z526,Z3861,Z526,Z526⟩,⟨Z1377,Z4145,Z1377,Z1377⟩,Z2051,Z2824⟩,⟨⟨(R u7 Z704 7),Z3949,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1511,Z2271,(R u123 Z3088 123)⟩,⟨⟨Z929,Z4016,Z929,Z929⟩,(R (R Z1661 u41 41) u49 49),Z2412,Z3321⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3658,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1155 71),Z4096,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1914 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z574,Z3885,Z574,Z574⟩,⟨Z1395,(R Z4161 u127 127),Z1395,Z1395⟩,(R (R Z2168 u105 105) u122 122),Z2881⟩,⟨⟨Z749,(R Z3965 u114 114),Z749,Z749⟩,Z1534,(R (R Z2327 u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z990,Z4032,Z990,Z990⟩,(R Z1744 u114 114),Z2464,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3505,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1035,Z4052,Z1035,Z1035⟩,Z1794,(R u123 Z2629 123)⟩,⟨⟨Z451,Z3749,Z451,Z451⟩,⟨Z1207,Z4117,Z1207,Z1207⟩,(R u7 Z1976 7),Z2764⟩,⟨⟨(R Z627 u69 69),Z3916,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1423,Z2231,Z2910⟩,⟨⟨(R u65 Z830 65),Z3986,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1585 u127 127),Z2366,Z3273⟩⟩,⟨⟨⟨Z163,Z3575,Z163,Z163⟩,⟨Z1079,Z4068,Z1079,Z1079⟩,Z1847,Z2659⟩,⟨⟨Z487,Z3817,Z487,Z487⟩,⟨Z1339,(R Z4133 u114 114),Z1339,Z1339⟩,Z2019,(R Z2805 u114 114)⟩,⟨⟨(R u70 Z673 70),Z3934,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2255,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z902,Z4003,Z902,Z902⟩,Z1627,Z2387,Z3307⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3619,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,Z2691⟩,⟨⟨Z550,Z3866,Z550,Z550⟩,⟨Z1381,(R Z4149 u114 114),Z1381,Z1381⟩,Z2061,Z2836⟩,⟨⟨(R u71 Z720 71),Z3953,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1516,Z2285,Z3098⟩,⟨⟨Z948,Z4020,Z948,Z948⟩,(R (R Z1687 u105 105) u113 113),(R Z2429 u127 127),Z3335⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3670,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1167,Z4100,Z1167,Z1167⟩,(R u70 Z1938 70),Z2730⟩,⟨⟨Z579,Z3900,Z579,Z579⟩,⟨Z1404,Z4165,Z1404,Z1404⟩,(R (R Z2193 u41 41) u59 59),Z2887⟩,⟨⟨Z758,Z3969,Z758,Z758⟩,Z1538,Z2331,Z3231⟩,⟨⟨Z996,Z4036,Z996,Z996⟩,Z1748,Z2482,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
